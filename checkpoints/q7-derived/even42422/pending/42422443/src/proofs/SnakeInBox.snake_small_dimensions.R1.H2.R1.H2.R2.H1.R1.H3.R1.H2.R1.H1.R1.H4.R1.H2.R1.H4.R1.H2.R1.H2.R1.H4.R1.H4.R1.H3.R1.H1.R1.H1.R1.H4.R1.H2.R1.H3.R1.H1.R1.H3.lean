import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s25701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971125838446656) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 129754385448992) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794255) (lf 1062934181703303194) (lf 1794255) (lf 1794255)) (lf 2023655)) (node (node (lf 9740205143286557491204) (lf 864785696119324716) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664227982) (lf 846751500763136008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711852233) (lf 770140) (lf 16711852233) (lf 16711852233)) (lf 3211529)) (node (node (lf 99516071190661) (lf 9371846795140289593372) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558541550665754) (lf 76974404141068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1108016365720617126) (lf 3342663)) (node (node (lf 51131384569883) (lf 9298185943824139583560) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819226783) (lf 8781532962685419290638) (lf 12819226783) (lf 12819226783)) (lf 110621361578709332567638062) (lf 125357412974692))) (node (node (node (lf 1335431) (lf 1080980471888609364) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 753715) (lf 11745419399) (lf 11745419399)) (node (lf 13893165199) (lf 103360267517984) (lf 13893165199) (lf 13893165199)) (lf 17114816747)) (node (node (lf 1206980094170578948) (lf 1080969473349779520) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103916265447573) (lf 129751499767816) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718556701) (lf 107760730226756) (lf 68725718556701) (lf 68725718556701)) (lf 3227925)) (node (node (lf 10671546503) (lf 9298059819944828796958) (lf 10671546503) (lf 10671546503)) (node (lf 35738221977629) (lf 8707754992490189996044) (lf 35738221977629) (lf 35738221977629)) (lf 8120999977) (lf 3244381)) (node (node (lf 103364630364308) (lf 9372063014101892137072) (lf 103364630364308) (lf 103364630364308)) (node (lf 565315) (lf 882786895388737556) (lf 565315) (lf 565315)) (lf 7584211053) (lf 878304192388087836))) (node (node (node (lf 4630814725) (lf 1135033563021803622) (lf 4630814725) (lf 4630814725)) (node (lf 102266259734690) (lf 103360401735731) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698569875) (lf 103365099356196) (lf 14698569875) (lf 14698569875)) (lf 1139548161054703804)) (node (node (lf 96217938927759) (lf 1117024658647875696) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564851) (lf 1071931485487611912) (lf 1564851) (lf 1564851)) (lf 106993846205060452603936802) (lf 3260709)) (node (node (lf 12416393365) (lf 9150611973642008690728) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021037) (lf 84671925010446) (lf 139100906021037) (lf 139100906021037)) (lf 16040943843) (lf 3260781)) (node (node (lf 104464276209806) (lf 1112479277309526028) (lf 104464276209806) (lf 104464276209806)) (node (lf 8412670170696942895236) (lf 846758099980615700) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023603) (lf 900827139132686376))) (node (node (node (lf 2617368583) (lf 900805697045331996) (lf 2617368583) (lf 2617368583)) (node (lf 103915460010125) (lf 639585920051429384) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470535) (lf 12617220156) (lf 52232641470535) (lf 52232641470535)) (lf 70927023808625)) (node (node (lf 10403111059) (lf 8412471988117571960860) (lf 10403111059) (lf 10403111059)) (node (lf 8120705081) (lf 6051225687487578062860) (lf 8120705081) (lf 8120705081)) (lf 130307497435301) (lf 3326269)) (node (node (lf 120409073901723) (lf 9298185936127558189114) (lf 120409073901723) (lf 120409073901723)) (node (lf 9298023808193998979228) (lf 8707601871202370748430) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 132507057873125) (lf 3539321)) (node (node (lf 29140078370853) (lf 16577101844) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512069) (lf 90170288537626) (lf 13490512069) (lf 13490512069)) (lf 16980582645) (lf 900827139937992756)))) (node (node (node (node (lf 548869) (lf 954873085252239432) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 891802890870874148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925339) (lf 90166127788064) (lf 1925339) (lf 1925339)) (lf 16712114361)) (node (node (lf 92918464454789) (lf 1080958478233501740) (lf 92918464454789) (lf 92918464454789)) (node (lf 417827) (lf 74773099184136) (lf 417827) (lf 417827)) (node (lf 2039961) (lf 15838576734) (lf 2039961) (lf 2039961)) (lf 3195149)) (node (node (lf 7822230220957885309074) (lf 9298185919634883772444) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685107355) (lf 103363488743436) (lf 12685107355) (lf 12685107355)) (lf 6913040457) (lf 3260747)) (node (node (lf 33537319477261) (lf 9371981927318366765128) (lf 33537319477261) (lf 33537319477261)) (node (lf 1581121) (lf 891790800135438350) (lf 1581121) (lf 1581121)) (lf 140203907735783) (lf 139651064135806))) (node (node (node (lf 1597603) (lf 1026938375871692886) (lf 1597603) (lf 1597603)) (node (lf 2751766537) (lf 1466462) (lf 2751766537) (lf 2751766537)) (node (lf 1974473) (lf 107758448312352) (lf 1974473) (lf 1974473)) (lf 9372081034554964132026)) (node (node (lf 95118293082253) (lf 1026930675867746376) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322458773) (lf 8781496930589865377800) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492372788973043740) (lf 1071965570348073030) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3490073)) (node (node (lf 1253401) (lf 8412526037910170271784) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 1071933684510867468) (lf 68723570810909) (lf 68723570810909)) (lf 7583899689) (lf 3162463)) (node (node (lf 18144022454287) (lf 666607515064238088) (lf 18144022454287) (lf 18144022454287)) (node (lf 1630403) (lf 81372450652180) (lf 1630403) (lf 1630403)) (lf 16175194349) (lf 1026927927893983260))) (node (node (node (lf 13221568645) (lf 1144046259834699888) (lf 13221568645) (lf 13221568645)) (node (lf 128655344124066) (lf 135805658841180) (lf 128655344124066) (lf 128655344124066)) (node (lf 51132995624981) (lf 11006623780) (lf 51132995624981) (lf 51132995624981)) (lf 139104597409980)) (node (node (lf 927837191354318991) (lf 1144050654458658936) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564823) (lf 5682263784414951669772) (lf 1564823) (lf 1564823)) (lf 8634112179769926238370) (lf 3375413)) (node (node (lf 32437673631771) (lf 9150666016837537234984) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472885) (lf 738668406630514702) (lf 139101174472885) (lf 139101174472885)) (lf 2056427) (lf 3285391)) (node (node (lf 35736342732825) (lf 1112496869495832588) (lf 35736342732825) (lf 35736342732825)) (node (lf 98530627489893313900199942) (lf 891794096388620308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1859795) (lf 1080971124227833896))) (node (node (node (lf 11208302727) (lf 1134992877669023772) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 7305577260705321746440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134471) (lf 12617515068) (lf 14430134471) (lf 14430134471)) (lf 70926889590849)) (node (node (lf 29139004497941) (lf 7084360458003596869660) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 693631314737446924) (lf 12416622745) (lf 12416622745)) (lf 1062975421309026468) (lf 3547567)) (node (node (lf 981886983818403986) (lf 9371846814931498893376) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523358271) (lf 108861181181966) (lf 8523358271) (lf 8523358271)) (lf 139104127590573) (lf 3539325)) (node (node (lf 88253503491431971867082756) (lf 84665818152986) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512009) (lf 108861986488346) (lf 13490512009) (lf 13490512009)) (lf 16980549861) (lf 1116999922052169780)))) (node (node (node (node (lf 286739) (lf 1080973874818842696) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 16577429564) (lf 6912548903) (lf 6912548903)) (node (lf 5302181903) (lf 12616957984) (lf 5302181903) (lf 5302181903)) (lf 8389615723)) (node (node (lf 7379454313395251101828) (lf 837768496401563700) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466531) (lf 738665111853760520) (lf 1466531) (lf 1466531)) (node (lf 6376104027) (lf 15838740588) (lf 6376104027) (lf 6376104027)) (lf 3326221)) (node (node (lf 2080579607) (lf 9298239962830412316700) (lf 2080579607) (lf 2080579607)) (node (lf 16845856923) (lf 9396011020) (lf 16845856923) (lf 16845856923)) (lf 7584145449) (lf 3375445)) (node (node (lf 51129237020685) (lf 9298276015816687157320) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 78073916276750) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 131407411994799) (lf 1026927927625547800))) (node (node (node (lf 1409359877) (lf 1144031966183538774) (lf 1409359877) (lf 1409359877)) (node (lf 101166412513444) (lf 15838666860) (lf 101166412513444) (lf 101166412513444)) (node (lf 131955221397648) (lf 108857825738784) (lf 131955221397648) (lf 131955221397648)) (lf 70926889492541)) (node (node (lf 94568470151309) (lf 1026937272937513044) (lf 94568470151309) (lf 94568470151309)) (node (lf 9002839869819446395028) (lf 891787499184635912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364353055) (lf 129750962896988) (lf 69825364353055) (lf 69825364353055)) (lf 3326235)) (node (node (lf 31338296188937) (lf 8412616109902717845544) (lf 31338296188937) (lf 31338296188937)) (node (lf 95509714830349899516968988) (lf 6051198666989325418510) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 7449976939) (lf 3318163)) (node (node (lf 52229017165839) (lf 12013600776) (lf 52229017165839) (lf 52229017165839)) (node (lf 55531042054213) (lf 107762072190996) (lf 55531042054213) (lf 55531042054213)) (lf 111830139851395718072385586) (lf 1144021518205829148))) (node (node (node (lf 11074183301) (lf 702645114417414168) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 5460866824533992112136) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308434414017740820) (lf 882795693226885156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 115457138711704186634747966)) (node (node (lf 9731940489) (lf 9150287705672744402968) (lf 9731940489) (lf 9731940489)) (node (lf 2023575) (lf 7231790286609372577804) (lf 2023575) (lf 2023575)) (lf 7315693605) (lf 3522869)) (node (node (lf 85232590957988797898440714) (lf 9371846803936382615596) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103915996946589) (lf 78071499849742) (lf 103915996946589) (lf 103915996946589)) (lf 68726792478765) (lf 3424627)) (node (node (lf 1297071879269613592) (lf 806225706689396750) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 7896134315035445444742) (lf 1062930883168419860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121131093) (lf 878307491996762156))) (node (node (node (lf 13355835527) (lf 900806796556959774) (lf 13355835527) (lf 13355835527)) (node (lf 1360121175480778766) (lf 666607520231620616) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 16711868629) (lf 129755526299716) (lf 16711868629) (lf 16711868629)) (lf 14167680481138641338432)) (node (node (lf 83417800140907063963435012) (lf 8855301932278463594524) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711688377) (lf 9395503116) (lf 16711688377) (lf 16711688377)) (lf 1892455) (lf 3260741)) (node (node (lf 18143888236557) (lf 9298276011418640646208) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341871) (lf 130851414065166) (lf 8523341871) (lf 8523341871)) (lf 1135037413930598572) (lf 3539327)) (node (node (lf 88255274414894044026257412) (lf 84668703989786) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495625) (lf 130852219371546) (lf 13490495625) (lf 13490495625)) (lf 16443547829) (lf 1080971125435793466)))) (node (node (node (node (lf 1204357) (lf 1144024264971190339) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 16577495108) (lf 11342766215) (lf 11342766215)) (node (lf 1695943) (lf 770080) (lf 1695943) (lf 1695943)) (lf 17114833147)) (node (node (lf 106507) (lf 1026922979286351930) (lf 106507) (lf 106507)) (node (lf 93091568025198314593337380) (lf 107761266884616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 1062952873400959036) (lf 14698569883) (lf 14698569883)) (lf 3260687)) (node (node (lf 10671562903) (lf 9372080982320913285148) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026781) (lf 846753701934104588) (lf 35738222026781) (lf 35738222026781)) (lf 8121098341) (lf 3359063)) (node (node (lf 103914386186389) (lf 9150621013826612281444) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115624304824) (lf 7231817312605183361044) (lf 106115624304824) (lf 106115624304824)) (lf 8855513644349823500462) (lf 1135014318682636312))) (node (node (node (lf 2483134469) (lf 1135032463510175844) (lf 2483134469) (lf 2483134469)) (node (lf 11745468579) (lf 1466496) (lf 11745468579) (lf 11745468579)) (node (lf 14698586323) (lf 129749620588576) (lf 14698586323) (lf 14698586323)) (lf 114852675792889672658288700)) (node (node (lf 9961593105863866925062) (lf 1035953268285292644) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564857) (lf 1062924286098636808) (lf 1564857) (lf 1564857)) (lf 12913288357382577569822) (lf 3326241)) (node (node (lf 10268893333) (lf 9298059825442386935848) (lf 10268893333) (lf 10268893333)) (node (lf 139101174472891) (lf 666610816350584846) (lf 139101174472891) (lf 139101174472891)) (lf 16040960235) (lf 3309929)) (node (node (lf 105014032031887) (lf 891787497708085256) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940565910645915652) (lf 129752305074196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2007251) (lf 1080971123556745246))) (node (node (node (lf 1105927) (lf 711654512695427100) (lf 1105927) (lf 1105927)) (node (lf 15906218149) (lf 630578723212591112) (lf 15906218149) (lf 15906218149)) (node (lf 14295802005) (lf 1062939679261442084) (lf 14295802005) (lf 14295802005)) (lf 140204243271870)) (node (node (lf 5570207763) (lf 7379409283991684235292) (lf 5570207763) (lf 5570207763)) (node (lf 3825639449) (lf 8707529812508821061644) (lf 3825639449) (lf 3825639449)) (lf 130307497681061) (lf 3359035)) (node (node (lf 120407194837147) (lf 8486367063997741006900) (lf 120407194837147) (lf 120407194837147)) (node (lf 9298023808194401697964) (lf 78073915768846) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13429734148749317144620) (lf 3375481)) (node (node (lf 15235063971) (lf 16577052686) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 846761396367786010) (lf 4899528773) (lf 4899528773)) (lf 8389566517) (lf 1026927929101942830))) (node (node (node (lf 1122313) (lf 1026913083681701928) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 7231817306008113594376) (lf 16040583343) (lf 16040583343)) (node (lf 16711868569) (lf 13288325190) (lf 16711868569) (lf 16711868569)) (lf 3514795)) (node (node (lf 83418980840616371656237060) (lf 7822320292945868685340) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9150449853405299277976) (lf 76971988221964) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 131407143297191) (lf 3211591)) (node (node (lf 33537051025429) (lf 9371909869724328706120) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114341567) (lf 8781496933888400261134) (lf 17114341567) (lf 17114341567)) (lf 69826438324327) (lf 107213927612460)) (node (node (lf 99517413531813) (lf 2023456) (lf 99517413531813) (lf 99517413531813)) (node (lf 647179) (lf 8781541976481743814682) (lf 647179) (lf 647179)) (lf 974951) (lf 954870336271843392))))) (node (node (node (node (node (lf 90117) (lf 1116999922857476160) (lf 90117) (lf 90117)) (node (lf 8412526040113757855906) (lf 135805524607008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925327) (lf 1071941381092261914) (lf 1925327) (lf 1925327)) (lf 2023639)) (node (node (lf 9740205152082650513412) (lf 900814493138354220) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 882780298318970888) (lf 1466419) (lf 1466419)) (node (lf 16711852185) (lf 15838576732) (lf 16711852185) (lf 16711852185)) (lf 3227913)) (node (node (lf 117110136348821) (lf 8412670146501176623132) (lf 117110136348821) (lf 117110136348821)) (node (lf 11585104750433446281242) (lf 90169349013516) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 9076870067985174806694) (lf 3162443)) (node (node (lf 18143888187405) (lf 9371972920119112007752) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 891790797853736974) (lf 17114325167) (lf 17114325167)) (lf 110621361578709332299202606) (lf 131954482741360))) (node (node (node (lf 1597575) (lf 1117009268907638868) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 1466460) (lf 15503581351) (lf 15503581351)) (node (lf 16040714383) (lf 1062952873400696864) (lf 16040714383) (lf 16040714383)) (lf 17114816731)) (node (node (lf 1206988890263601156) (lf 1116998270368809024) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716973625493) (lf 130851011411976) (lf 101716973625493) (lf 101716973625493)) (node (lf 1567320846287716436) (lf 1062958370959097926) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3277077)) (node (node (lf 14429708439) (lf 9371846796239801221150) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311925) (lf 76972122931212) (lf 68723839311925) (lf 68723839311925)) (lf 6778593321) (lf 3277149)) (node (node (lf 103364630364300) (lf 9372081028500401651824) (lf 103364630364300) (lf 103364630364300)) (node (lf 581699) (lf 891794094777696276) (lf 581699) (lf 581699)) (lf 70926084202605) (lf 878307490923020316))) (node (node (node (lf 9463472261) (lf 1144040762276560998) (lf 9463472261) (lf 9463472261)) (node (lf 128654538801314) (lf 1112497972765573188) (lf 128654538801314) (lf 128654538801314)) (node (lf 8043744303020015894674) (lf 107763145932836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139105000128700)) (node (node (lf 96217938911367) (lf 1135039057157390448) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466535) (lf 74775381393416) (lf 1466535) (lf 1466535)) (lf 15504023779) (lf 3309861)) (node (node (lf 12416393353) (lf 9371972902526925963304) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021021) (lf 6936669404126758780942) (lf 139100906021021) (lf 139100906021021)) (lf 16846282987) (lf 3309933)) (node (node (lf 104464276177038) (lf 12013633548) (lf 104464276177038) (lf 104464276177038)) (node (lf 1026937276495052932) (lf 882786896999645204) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056419) (lf 954870334661230632))) (node (node (node (lf 4764852231) (lf 954848892573876252) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884133) (lf 666607513789169672) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232641372183) (lf 12617236540) (lf 52232641372183) (lf 52232641372183)) (lf 70927023808577)) (node (node (lf 14161240211) (lf 8486258964412544385052) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 84671790792716) (lf 8120639513) (lf 8120639513)) (lf 134705543946405) (lf 3350935)) (node (node (lf 120409073868947) (lf 8486403099391829803072) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592315) (lf 8781388847497343172622) (lf 4362592315) (lf 4362592315)) (lf 139104396091621) (lf 3187075)) (node (node (lf 55528357437477) (lf 1112492471986126868) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 738675007592628250) (lf 13490512069) (lf 13490512069)) (lf 16712114405) (lf 1026927929504596020)))) (node (node (node (node (lf 155655) (lf 963880284506996808) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 90166262128676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128657491869890) (lf 90166262005792) (lf 128657491869890) (lf 128657491869890)) (lf 136905708437688)) (node (node (lf 92919001391241) (lf 1116987275252531244) (lf 92919001391241) (lf 92919001391241)) (node (lf 417811) (lf 1062924286098145288) (lf 417811) (lf 417811)) (node (lf 16711753881) (lf 15972810846) (lf 16711753881) (lf 16711753881)) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 9371972895929856196636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845873339) (lf 107761535320076) (lf 16845873339) (lf 16845873339)) (lf 6913040425) (lf 3293515)) (node (node (lf 51129505521677) (lf 9150666034429723279432) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222010401) (lf 1071934784022478862) (lf 35738222010401) (lf 35738222010401)) (lf 132507192058031) (lf 878287699444989976))) (node (node (node (lf 873787397950718084) (lf 1080981571400237142) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 92919941079177) (lf 2023518) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646737) (lf 1062957271447273504) (lf 1646737) (lf 1646737)) (lf 2072701)) (node (node (lf 774704907479523460) (lf 1117002668415320136) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 6936804533563976614036) (lf 7305793433487435923464) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1567320846287667228) (lf 1062958372301406278) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3162395)) (node (node (lf 18143619768329) (lf 8412553059507934543912) (lf 18143619768329) (lf 18143619768329)) (node (lf 95509714830349899919687708) (lf 76974404648972) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 8120770601) (lf 3211615)) (node (node (lf 52229017165851) (lf 693629112828510216) (lf 52229017165851) (lf 52229017165851)) (node (lf 1728707) (lf 90169885884436) (lf 1728707) (lf 1728707)) (lf 16175186156) (lf 1080971123422527516))) (node (node (node (lf 10000375941) (lf 1135043458626453624) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 129754385449054) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 129753378816036) (lf 64327672045637) (lf 64327672045637)) (lf 2089087)) (node (node (lf 927837191354310790) (lf 1144052853481914492) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 2023615) (lf 666609712812425228) (lf 2023615) (lf 2023615)) (lf 1876069) (lf 3391797)) (node (node (lf 32437673615379) (lf 9372026945722454507560) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115557073053) (lf 9529720846) (lf 106115557073053) (lf 106115557073053)) (lf 1941613) (lf 3309935)) (node (node (lf 1297054836638056472) (lf 98415686680588) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 98531217785703672605851654) (lf 8781541973183208931348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859763) (lf 1116999921246863400))) (node (node (node (lf 13355786375) (lf 1144000076923781148) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 666607517815701512) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 108864805060676) (lf 14430036119) (lf 14430036119)) (lf 70926889525313)) (node (node (lf 46731190542357) (lf 7084387479601361141788) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 8707556834106585333772) (lf 16711622837) (lf 16711622837)) (lf 1099004218327990436) (lf 3178821)) (node (node (lf 981886983952621714) (lf 9150666030031676768320) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341791) (lf 9530212366) (lf 4228341791) (lf 4228341791)) (lf 1135039063399416036) (lf 3359103)) (node (node (lf 88255274414894044227608610) (lf 10335182874) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490512009) (lf 10335518746) (lf 13490512009) (lf 13490512009)) (lf 16980549845) (lf 1135014320561684532)))) (node (node (node (node (lf 548883) (lf 1117002671837872200) (lf 548883) (lf 548883)) (node (lf 6912598055) (lf 13153894451) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 13153894432) (lf 7449862223) (lf 7449862223)) (lf 8389615675)) (node (node (lf 7379454317793297612932) (lf 864790094165835828) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466515) (lf 738665111987978248) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 15972958318) (lf 8255152219) (lf 8255152219)) (lf 3162383)) (node (node (lf 5838675991) (lf 9372026939125384740892) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 129751768203276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8121016393) (lf 3391829)) (node (node (lf 51131384569877) (lf 9372062992111659581512) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 8781713106670514438158) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 140203773485231) (lf 1035935126880305176))) (node (node (node (lf 2483101701) (lf 1035953271707844708) (lf 2483101701) (lf 2483101701)) (node (lf 92919873962120) (lf 15972810803) (lf 92919873962120) (lf 92919873962120)) (node (lf 5839167571) (lf 108857959956512) (lf 5839167571) (lf 5839167571)) (lf 70926889361469)) (node (node (lf 94568470126724) (lf 1117009265485086804) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002857884217955877012) (lf 891787499318853640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12913288357382577635406) (lf 1071986461069115486) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3178785)) (node (node (lf 10330428900450345598996) (lf 8486403086197690269736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115557187765) (lf 81373390077966) (lf 106115557187765) (lf 106115557187765)) (lf 7315742819) (lf 3342687)) (node (node (lf 52231030448159) (lf 9127780360) (lf 52231030448159) (lf 52231030448159)) (node (lf 11953940565910847266882) (lf 108861583835156) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 2023669) (lf 878307491057238046))) (node (node (node (lf 13221666949) (lf 774702708455473176) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 76974940848136) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916741) (lf 8707745998485074772004) (lf 14295916741) (lf 14295916741)) (lf 140204511772910)) (node (node (lf 79724123619464) (lf 9371702677753190219800) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361316282518) (lf 7305577262904345001996) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6778560549) (lf 3359031)) (node (node (lf 85232590957989897410068490) (lf 8855464070661142249516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139100905971885) (lf 78071634067470) (lf 139100905971885) (lf 139100905971885)) (lf 62129722662957) (lf 3506547)) (node (node (lf 6644080675) (lf 135799215751182) (lf 6644080675) (lf 6644080675)) (node (lf 8486430125394151096454) (lf 1071938082557378580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121131061) (lf 1116999921515298860))) (node (node (node (lf 13355901063) (lf 1026907586123563038) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 693629111553441800) (lf 11745419407) (lf 11745419407)) (node (lf 14430150809) (lf 130855037943876) (lf 14430150809) (lf 14430150809)) (lf 3227907)) (node (node (lf 83418980732527781374738436) (lf 9150449837458353291292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416524441) (lf 846753699786391564) (lf 12416524441) (lf 12416524441)) (lf 7449927751) (lf 3293509)) (node (node (lf 33537319477275) (lf 9372062987713613070400) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953575611) (lf 9530507278) (lf 12953575611) (lf 12953575611)) (lf 1135039063399366828) (lf 3178881)) (node (node (lf 88255274414894044227608580) (lf 90163376324640) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1646729) (lf 10335813658) (lf 1646729) (lf 1646729)) (lf 16443416757) (lf 1116999922454822970)))) (node (node (node (node (lf 1335429) (lf 1144024269602144328) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 13288128563) (lf 15503532199) (lf 15503532199)) (node (lf 1958095) (lf 15838576672) (lf 1958095) (lf 1958095)) (lf 16980599019)) (node (node (lf 122891) (lf 1135009370343440442) (lf 122891) (lf 122891)) (node (lf 93091568025198314593337364) (lf 108860778528776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846119067) (lf 1062957271447470148) (lf 16846119067) (lf 16846119067)) (lf 3326223)) (node (node (lf 10268893319) (lf 8412471989217083588638) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311931) (lf 882782498953134092) (lf 68723839311931) (lf 68723839311931)) (lf 7584129097) (lf 3408215)) (node (node (lf 103914386186381) (lf 9150666049822886068324) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953567420) (lf 693635712649740308) (lf 12953567420) (lf 12953567420)) (lf 9372026984762365821102) (lf 1144021517937393688))) (node (node (node (lf 4630618117) (lf 1144039662764933220) (lf 4630618117) (lf 4630618117)) (node (lf 12550791341) (lf 1048695) (lf 12550791341) (lf 12550791341)) (node (lf 14295916691) (lf 8590688288) (lf 14295916691) (lf 14295916691)) (lf 139105067180221)) (node (node (lf 9961593105864873598986) (lf 1080989264559079524) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515687) (lf 1071931485487595528) (lf 1515687) (lf 1515687)) (lf 12913288357382309134366) (lf 3178789)) (node (node (lf 10268893321) (lf 9371846801737359360040) (lf 10268893321) (lf 10268893321)) (node (lf 103916399665309) (lf 666610816484802574) (lf 103916399665309) (lf 103916399665309)) (lf 15906726115) (lf 3178861)) (node (node (lf 855771350710796430) (lf 135798813589512) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276696404162) (lf 130851816718356) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2007219) (lf 1116999920575774750))) (node (node (node (lf 1006706695) (lf 756690508969213980) (lf 1006706695) (lf 1006706695)) (node (lf 12684992653) (lf 639585916024897544) (lf 12684992653) (lf 12684992653)) (node (lf 16443416725) (lf 8781713118765142343716) (lf 16443416725) (lf 16443416725)) (lf 70927023841401)) (node (node (lf 10134659219) (lf 8412426952121298173980) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 8781316788803793485836) (lf 8120639541) (lf 8120639541)) (lf 125909316706469) (lf 3440955)) (node (node (lf 120407060603027) (lf 9371810779537410097204) (lf 120407060603027) (lf 120407060603027)) (node (lf 9298023808194401697948) (lf 90169483231246) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13429788193594314407980) (lf 3408249)) (node (node (lf 1368227) (lf 81367283269652) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 882790193923620890) (lf 40136939708425) (lf 40136939708425)) (lf 7852564565) (lf 1080971124630487086))) (node (node (node (lf 40134925950983) (lf 1080956279210246184) (lf 40134925950983) (lf 40134925950983)) (node (lf 16040452239) (lf 693629115579973640) (lf 16040452239) (lf 16040452239)) (node (lf 1745097) (lf 129755660517446) (lf 1745097) (lf 1745097)) (lf 3547567)) (node (node (lf 99516071190675) (lf 8486403079600620503068) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 76972122439692) (lf 1531963) (lf 1531963)) (lf 1108016365720846534) (lf 3227975)) (node (node (lf 51129237069845) (lf 8486529204579442917448) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 882783598464761870) (lf 12819325103) (lf 12819325103)) (lf 69826438324271) (lf 107215269789760)) (node (node (lf 125905692598437) (lf 103358119960608) (lf 125905692598437) (lf 125905692598437)) (node (lf 876635) (lf 84668704325658) (lf 876635) (lf 876635)) (lf 974935) (lf 963877535526600768))))) (node (node (node (node (node (lf 155653) (lf 1135014321366990912) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 11006271524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 11006148640) (lf 1794243) (lf 1794243)) (lf 2039929)) (node (node (lf 92918464454791) (lf 954857688666898476) (lf 92918464454791) (lf 92918464454791)) (node (lf 434227) (lf 891787497707929608) (lf 434227) (lf 434227)) (node (lf 2040009) (lf 15972810844) (lf 2040009) (lf 2040009)) (lf 3326217)) (node (node (lf 6641530511650192507012) (lf 9150539909450900865052) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819341499) (lf 738667310877016076) (lf 12819341499) (lf 12819341499)) (lf 7584145509) (lf 3195211)) (node (node (lf 33537319477269) (lf 8855473093253559795784) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325151) (lf 8707754993589701623822) (lf 17114325151) (lf 17114325151)) (lf 140203907735787) (lf 136352529252472))) (node (node (node (lf 1335443) (lf 1135023667417153620) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 2023516) (lf 15503515783) (lf 15503515783)) (node (lf 1974479) (lf 891820483057057824) (lf 1974479) (lf 1974479)) (lf 17114816699)) (node (node (lf 1206988891270258698) (lf 1135012668878323776) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915996881045) (lf 9127854088) (lf 103915996881045) (lf 103915996881045)) (node (lf 1567303803656110108) (lf 1071965570348056646) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3375385)) (node (node (lf 14429642887) (lf 9298185920734395400222) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 1062926485121892364) (lf 68723839311917) (lf 68723839311917)) (lf 8121098313) (lf 3293533)) (node (node (lf 103364630315148) (lf 9372081032898448162936) (lf 103364630315148) (lf 103364630315148)) (node (lf 811075) (lf 81370034733076) (lf 811075) (lf 811075)) (lf 8657969263) (lf 900827138327379996))) (node (node (node (lf 10000343173) (lf 1117024662070427760) (lf 10000343173) (lf 10000343173)) (node (lf 128655344124076) (lf 1112519962998456388) (lf 128655344124076) (lf 128655344124076)) (node (lf 1744981) (lf 108862657576996) (lf 1744981) (lf 1744981)) (lf 139105000063164)) (node (node (lf 927828394321764486) (lf 1144046256412147824) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466519) (lf 1062924287440945160) (lf 1466519) (lf 1466519)) (lf 15772475619) (lf 3326245)) (node (node (lf 828746454143238280) (lf 8855473075661373751336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115557138605) (lf 7231817309306648477710) (lf 106115557138605) (lf 106115557138605)) (lf 1958123) (lf 3342701)) (node (node (lf 18144022470681) (lf 16577036300) (lf 18144022470681) (lf 18144022470681)) (node (lf 1630279) (lf 8707745989688981749780) (lf 1630279) (lf 1630279)) (lf 2056403) (lf 1026927928699289640))) (node (node (node (lf 9597689991) (lf 1026906486611935260) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 81372987424776) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672278) (lf 129754989428796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70927023743041)) (node (node (lf 7748434236364146507923) (lf 8855193845887406506012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 7231817308207136849932) (lf 12953526453) (lf 12953526453)) (lf 1099008066820260036) (lf 3375425)) (node (node (lf 837756402579759250) (lf 8855337980866691924032) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362592303) (lf 103363622961166) (lf 4362592303) (lf 4362592303)) (lf 132507057823917) (lf 3219847)) (node (node (lf 55528894308389) (lf 891794094777851924) (lf 55528894308389) (lf 55528894308389)) (node (lf 110514274869385) (lf 103364428267546) (lf 110514274869385) (lf 110514274869385)) (lf 16712114389) (lf 1035935128759353396)))) (node (node (node (node (lf 286727) (lf 1026930679290298440) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 12616958003) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1062939679260966944) (lf 6375989319) (lf 6375989319)) (lf 2056315)) (node (node (lf 6198790635083801870468) (lf 1135001673762045996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1482931) (lf 74775380885512) (lf 1482931) (lf 1482931)) (node (lf 1117010369560772760) (lf 1048670) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3260685)) (node (node (lf 7822230220957683957892) (lf 9150620974244193681436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 138001394393243) (lf 108861046964236) (lf 138001394393243) (lf 138001394393243)) (lf 8121098343) (lf 3342667)) (node (node (lf 51131384602653) (lf 9298239987019668127816) (lf 51131384602653) (lf 51131384602653)) (node (lf 70922862567457) (lf 1062927584633536526) (lf 70922862567457) (lf 70922862567457)) (lf 140203907735759) (lf 878307490654584856))) (node (node (node (lf 1089541) (lf 1117010368419266646) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 15838576691) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174882961) (lf 1071964470836232224) (lf 16174882961) (lf 16174882961)) (lf 70926889607261)) (node (node (lf 85771571798148) (lf 1135017066924834888) (lf 85771571798148) (lf 85771571798148)) (node (lf 9002857885867424759972) (lf 882780299929878536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909938719) (lf 129749620605020) (lf 52232909938719) (lf 52232909938719)) (lf 3195163)) (node (node (lf 18143619751945) (lf 7379562412976084877352) (lf 18143619751945) (lf 18143619751945)) (node (lf 95509714830349899919622172) (lf 5682263785514463297550) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 13282160192310947151912) (lf 3277151)) (node (node (lf 18144022421519) (lf 74770213502984) (lf 18144022421519) (lf 18144022421519)) (node (lf 1859779) (lf 7231862348601457147924) (lf 1859779) (lf 1859779)) (lf 1007733) (lf 1116999920441557020))) (node (node (node (lf 11074117765) (lf 1144050657881211000) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 135805524607070) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995510293) (lf 130852890460196) (lf 51132995510293) (lf 51132995510293)) (lf 70927023726687)) (node (node (lf 9731956877) (lf 6198808653873847435288) (lf 9731956877) (lf 9731956877)) (node (lf 1368215) (lf 81373255860236) (lf 1368215) (lf 1368215)) (lf 6778806341) (lf 3424565)) (node (node (lf 85232590831888008332066826) (lf 9298023798844391161900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139101174472877) (lf 846754799298019342) (lf 139101174472877) (lf 139101174472877)) (lf 68726792478821) (lf 3359091)) (node (node (lf 1297071879269629980) (lf 135799082024972) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 98531217821732469624815622) (lf 81370169442324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224480056518695862450) (lf 1135014319756378152))) (node (node (node (lf 10134610055) (lf 756691608480841758) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 666607517949919240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108003719927611542) (lf 13154091076) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70926621089857)) (node (node (lf 46732801155093) (lf 7822257242551085383708) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 693631317019148300) (lf 12953526441) (lf 12953526441)) (lf 9003074083391570215076) (lf 3195205)) (node (node (lf 1286173) (lf 9298239982621621616704) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 9530228750) (lf 8523341883) (lf 8523341883)) (lf 1080994218402152620) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 12013748250) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646789) (lf 10335535130) (lf 1646789) (lf 1646789)) (lf 16980549813) (lf 1144021519816441908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135017070347386952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 13154803780) (lf 11342766243) (lf 11342766243)) (node (lf 6375989263) (lf 13288128544) (lf 6375989263) (lf 6375989263)) (lf 8523833451)) (node (node (lf 7379454317793767399558) (lf 1135006071808557108) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482805) (lf 8707601867903835865096) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 882808887232200764) (lf 6241869851) (lf 6241869851)) (lf 3211535)) (node (node (lf 5838725143) (lf 9298275991627431346204) (lf 5838725143) (lf 5838725143)) (node (lf 1548349) (lf 130851279847436) (lf 1548349) (lf 1548349)) (lf 8121016361) (lf 3424597)) (node (node (lf 51131384569869) (lf 9372081006510169096264) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115624304824) (lf 693635708623208468) (lf 106115624304824) (lf 106115624304824)) (lf 140203773452463) (lf 1080971123154092056))) (node (node (node (lf 4630585349) (lf 1080989267981631588) (lf 4630585349) (lf 4630585349)) (node (lf 101166412513416) (lf 15973376110) (lf 101166412513416) (lf 101166412513416)) (node (lf 102157552558725185994768402) (lf 1062958370958917664) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 68727329235005)) (node (node (lf 1171471) (lf 1135023663994601556) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123072213014) (lf 8781541966586139164680) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 12913148743045081579550) (lf 3211553)) (node (node (lf 10330428896601853558792) (lf 8855337967672552390696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557187757) (lf 6936642382528994508814) (lf 106115557187757) (lf 106115557187757)) (lf 8255283307) (lf 3514795)) (node (node (lf 52228882915343) (lf 16577003528) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953868501719538221060) (lf 9932865556) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2056437) (lf 900827138461597726))) (node (node (node (lf 13221798021) (lf 864774701003046936) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 7231754255613330292744) (lf 12684992677) (lf 12684992677)) (node (lf 14295916693) (lf 8781541981979301953572) (lf 14295916693) (lf 14295916693)) (lf 1148555360443678910)) (node (node (lf 1204243) (lf 9371846792941266337816) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 666609716838957068) (lf 4362543157) (lf 4362543157)) (lf 59930162274341) (lf 3408183)) (node (node (lf 87421711769747) (lf 9371846805035894243374) (lf 87421711769747) (lf 87421711769747)) (node (lf 139100905971869) (lf 1062927584633028622) (lf 139100905971869) (lf 139100905971869)) (lf 68726792429613) (lf 3539315)) (node (node (lf 11208532131) (lf 9529876494) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 738675003700281370) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389566565) (lf 1135014320024813612))) (node (node (node (lf 13356032135) (lf 774711504548495400) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 84671522357256) (lf 16040452263) (lf 16040452263)) (node (lf 2040023) (lf 13154385988) (lf 2040023) (lf 2040023)) (lf 3252619)) (node (node (lf 83418980840616371656237074) (lf 9298023790048298139676) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16711622825) (lf 882782497342226444) (lf 16711622825) (lf 16711622825)) (lf 61029808136231) (lf 3342661)) (node (node (lf 51129505521691) (lf 9372081002112122585152) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575599) (lf 7305757407988951777294) (lf 12953575599) (lf 12953575599)) (lf 1957999) (lf 3309953)) (node (node (lf 99517145063587) (lf 417824) (lf 99517145063587) (lf 99517145063587)) (node (lf 745551) (lf 846761398515499034) (lf 745551) (lf 745551)) (lf 991351) (lf 1135014320964337722)))) (node (node (node (node (lf 1597573) (lf 1026937276360065108) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 13289021510) (lf 11745419427) (lf 11745419427)) (node (lf 1695887) (lf 15972810784) (lf 1695887) (lf 1695887)) (lf 16980599003)) (node (node (lf 221195) (lf 900825488254632000) (lf 221195) (lf 221195)) (node (lf 93091568007182266614972436) (lf 9127559176) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 137453652033690) (lf 1071964470836428868) (lf 137453652033690) (lf 137453652033690)) (lf 3178773)) (node (node (lf 10671546515) (lf 7084360459103108497438) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860085) (lf 8707745985290935238668) (lf 68723570860085) (lf 68723570860085)) (lf 7584129065) (lf 3178845)) (node (node (lf 103914386137229) (lf 9150666050922397696102) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953567416) (lf 9932374036) (lf 12953567416) (lf 12953567416)) (lf 9372022478413690945710) (lf 878288799225069596))) (node (node (node (lf 2483200005) (lf 1080990367493259366) (lf 2483200005) (lf 2483200005)) (node (lf 12550774947) (lf 2023552) (lf 12550774947) (lf 12550774947)) (node (lf 14698602707) (lf 129749620604960) (lf 14698602707) (lf 14698602707)) (lf 139104664527037)) (node (node (lf 81605370723245044522893318) (lf 1117018061578109028) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515671) (lf 74775381377032) (lf 1515671) (lf 1515671)) (lf 7181475939) (lf 3195173)) (node (node (lf 101715094446217) (lf 8486529186987256873000) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021045) (lf 8707529813608332689422) (lf 139100906021045) (lf 139100906021045)) (lf 16846266603) (lf 3195245)) (node (node (lf 87421510402190) (lf 74773099339784) (lf 87421510402190) (lf 87421510402190)) (node (lf 954873085387358340) (lf 9933160468) (lf 954873085387358340) (lf 954873085387358340)) (lf 2056439) (lf 1135014319085289502))) (node (node (node (lf 4764803079) (lf 774704907478728732) (lf 4764803079) (lf 4764803079)) (node (lf 15906349229) (lf 78074452492296) (lf 15906349229) (lf 15906349229)) (node (lf 1098995421161226388) (lf 107764756545596) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70927023841393)) (node (node (lf 10403094675) (lf 9150296715071022415900) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 666609719254876172) (lf 4362543145) (lf 4362543145)) (lf 134706081079493) (lf 3522875)) (node (node (lf 120409073885339) (lf 9371846808334429126708) (lf 120409073885339) (lf 120409073885339)) (node (lf 9298023808194401632412) (lf 7231862345302922264590) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13429788191944845590572) (lf 3449251)) (node (node (lf 1859747) (lf 9932529684) (lf 1859747) (lf 1859747)) (node (lf 4899528713) (lf 84668569616410) (lf 4899528713) (lf 4899528713)) (lf 7852564533) (lf 1116999921649516590))) (node (node (node (lf 40134926082057) (lf 1116985076229275688) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384938639) (lf 693629115714191368) (lf 131403384938639) (lf 131403384938639)) (node (lf 2040021) (lf 130855172161606) (lf 2040021) (lf 2040021)) (lf 3383707)) (node (node (lf 117108525670547) (lf 8855337961075482624028) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455804051482) (lf 1062926485121400844) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1108016365720846502) (lf 3260743)) (node (node (lf 33537051025421) (lf 8855464086054305038408) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325087) (lf 882783598598979598) (lf 12819325087) (lf 12819325087)) (lf 69826438291503) (lf 109964250185800)) (node (node (lf 125906229469349) (lf 108856349188128) (lf 125906229469349) (lf 125906229469349)) (node (lf 12175328519692063621130) (lf 1062934181703286810) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2040055) (lf 1026927930309902400))))) (node (node (node (node (node (lf 286725) (lf 1144021520621748288) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 12013830180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 882795691481792544) (lf 1925315) (lf 1925315)) (lf 13872528070710259515448)) (node (node (lf 84122371432581) (lf 1026915282704957484) (lf 84122371432581) (lf 84122371432581)) (node (lf 483379) (lf 74772964966408) (lf 483379) (lf 483379)) (node (lf 1646745) (lf 1048668) (lf 1646745) (lf 1646745)) (lf 3178765)) (node (node (lf 7822122132367603810436) (lf 9298113862040845713436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105016045559963) (lf 8707601870102859120652) (lf 105016045559963) (lf 105016045559963)) (lf 8121016421) (lf 3244363)) (node (node (lf 51129505521685) (lf 9150620998433449492552) (lf 51129505521685) (lf 51129505521685)) (node (lf 9371810785588751483038) (lf 8781541969884674048014) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 132507192090799) (lf 138551552508028))) (node (node (node (lf 1597587) (lf 1144030866671910996) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 770099) (lf 1384489) (lf 1384489)) (node (lf 16174932113) (lf 107758314094624) (lf 16174932113) (lf 16174932113)) (lf 16846119099)) (node (node (lf 9887652997285959254020) (lf 1144019868133081152) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702859460757) (lf 846751502910849032) (lf 134702859460757) (lf 134702859460757)) (node (lf 1567320846287716380) (lf 1062958370959114310) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 8412490009113151242280) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311901) (lf 1062926485121908748) (lf 68723839311901) (lf 68723839311901)) (lf 8121098281) (lf 3342685)) (node (node (lf 1302559) (lf 806222407751811080) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1062930883167911956) (lf 1614019) (lf 1614019)) (lf 8657969261) (lf 954870333855924252))) (node (node (node (lf 11074084997) (lf 1135039060579942512) (lf 11074084997) (lf 11074084997)) (node (lf 128655344107682) (lf 135805524607068) (lf 128655344107682) (lf 128655344107682)) (node (lf 51132995625029) (lf 11006607396) (lf 51132995625029) (lf 51132995625029)) (lf 1139548161054703804)) (node (node (lf 927837190414786694) (lf 1135043455203901560) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1564839) (lf 78074720927756) (lf 1564839) (lf 1564839)) (lf 15504007331) (lf 3359023)) (node (node (lf 1269787) (lf 9150620980841263448104) (lf 1269787) (lf 1269787)) (node (lf 106115557138589) (lf 7305604285601620901902) (lf 106115557138589) (lf 106115557138589)) (lf 1925347) (lf 3260783)) (node (node (lf 35736342749209) (lf 882803942651101196) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630687899719) (lf 891794096254402580) (lf 56630687899719) (lf 56630687899719)) (lf 2056371) (lf 1035935127954047016))) (node (node (node (lf 10134560903) (lf 1116978479159509020) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 7231790284410349322248) (lf 130304812884109) (lf 130304812884109)) (node (lf 12618104419007622332438) (lf 130854501072956) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70926889590897)) (node (node (lf 1220629) (lf 9150341751067296202780) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 693631314603229196) (lf 12416622761) (lf 12416622761)) (lf 1099008066820260004) (lf 3522881)) (node (node (lf 981871590655615122) (lf 9150485886046581620800) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362592287) (lf 107761669537806) (lf 4362592287) (lf 4362592287)) (lf 139104396091565) (lf 3416479)) (node (node (lf 55528894341157) (lf 81370169106452) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646791) (lf 107762474844186) (lf 1646791) (lf 1646791)) (lf 16712114357) (lf 1080971125033140276)))) (node (node (node (node (lf 548871) (lf 1035937878545055816) (lf 548871) (lf 548871)) (node (lf 3154452519) (lf 12617932860) (lf 3154452519) (lf 3154452519)) (node (lf 7449731143) (lf 1071946878649925664) (lf 7449731143) (lf 7449731143)) (lf 8523849851)) (node (node (lf 7379382255801213173892) (lf 1144008873016803372) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1532083) (lf 90169080578056) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 130857722298476) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 7822230220957885309060) (lf 9150666010240467468316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819325083) (lf 9395994636) (lf 12819325083) (lf 12819325083)) (lf 7584145481) (lf 3342675)) (node (node (lf 33537050976269) (lf 9372026963314640552008) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 1071934784022495246) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 140203907735727) (lf 900827138058944536))) (node (node (node (lf 872488965) (lf 1135024766928781398) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 15839158380) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1974417) (lf 107760730013728) (lf 1974417) (lf 1974417)) (lf 70926889492573)) (node (node (lf 94567664820356) (lf 1144024266179592264) (lf 94567664820356) (lf 94567664820356)) (node (lf 9002857885867424759956) (lf 882780300064096264) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418591) (lf 130849266450524) (lf 69825364418591) (lf 69825364418591)) (lf 3277083)) (node (node (lf 31338296188949) (lf 8412580081105698816040) (lf 31338296188949) (lf 31338296188949)) (node (lf 95509714816837451367415836) (lf 666610812324053006) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1925227) (lf 3293535)) (node (node (lf 52229017165847) (lf 9127223304) (lf 52229017165847) (lf 52229017165847)) (node (lf 1613893) (lf 103364025614356) (lf 1613893) (lf 1613893)) (lf 1007699) (lf 1135014318951071772))) (node (node (node (lf 13221601413) (lf 1144052856904466556) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 16576938078) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262509879316) (lf 11006902308) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 69827243663455)) (node (node (lf 9731956873) (lf 7379400274593406222360) (lf 9731956873) (lf 9731956873)) (node (lf 2023591) (lf 6936642381429482881036) (lf 2023591) (lf 2023591)) (lf 7315693637) (lf 3506485)) (node (node (lf 85232590957989897477251082) (lf 8412616112101741101100) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139101174472861) (lf 882783596853854222) (lf 139101174472861) (lf 139101174472861)) (lf 59930565189677) (lf 3391859)) (node (node (lf 1297071879269629976) (lf 1112518859728715788) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8486466157489772093634) (lf 1062930883168403476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8389599349) (lf 1144021519011135528))) (node (node (node (lf 11208351879) (lf 864777999537930270) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585039) (lf 8707529810309797806088) (lf 61027123585039) (lf 61027123585039)) (node (lf 1761493) (lf 13154107460) (lf 1761493) (lf 1761493)) (lf 14167680482238421401664)) (node (node (lf 46732801187861) (lf 7379562406379015110684) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 738667307118886924) (lf 12953526425) (lf 12953526425)) (lf 1099008066820014244) (lf 3227973)) (node (node (lf 18143888236565) (lf 9372026958916594040896) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228243487) (lf 129751902421006) (lf 4228243487) (lf 4228243487)) (lf 1135039063399415980) (lf 3441023)) (node (node (lf 88255274414891845003001860) (lf 891797393312735258) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495625) (lf 129752707727386) (lf 13490495625) (lf 13490495625)) (lf 16443547861) (lf 878307492936286266)))) (node (node (node (node (lf 1106053) (lf 1144024264971190283) (lf 1106053) (lf 1106053)) (node (lf 11745435815) (lf 13154312260) (lf 11745435815) (lf 11745435815)) (node (lf 7449731087) (lf 753696) (lf 7449731087) (lf 7449731087)) (lf 8523833403)) (node (node (lf 7379454317793767399556) (lf 864793392700719162) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538661720085) (lf 103363220307976) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087579) (lf 882808889648119868) (lf 6376087579) (lf 6376087579)) (lf 3244303)) (node (node (lf 10268893331) (lf 9372062967922403770396) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026805) (lf 9396289548) (lf 35738222026805) (lf 35738222026805)) (lf 6912811049) (lf 3490133)) (node (node (lf 86322065875085) (lf 8855473108646722584676) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304824) (lf 84672327663636) (lf 106115624304824) (lf 106115624304824)) (lf 9372026984762366017742) (lf 1116999920173121560))) (node (node (node (lf 1409392645) (lf 1117018065000661092) (lf 1409392645) (lf 1409392645)) (node (lf 101166412497032) (lf 1048627) (lf 101166412497032) (lf 101166412497032)) (node (lf 14430150867) (lf 6308986912) (lf 14430150867) (lf 14430150867)) (lf 68726792364093)) (node (node (lf 9961593097067773902854) (lf 1026938372449140822) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515699) (lf 74773099675656) (lf 1515699) (lf 1515699)) (lf 12913288357382577635358) (lf 3277089)) (node (node (lf 84122774184073) (lf 9150485872852442087464) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557187741) (lf 7305577264003856629774) (lf 106115557187741) (lf 106115557187741)) (lf 7449960547) (lf 3342691)) (node (node (lf 87421577519247) (lf 846751500763291656) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940559313576148996) (lf 9932881940) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2007267) (lf 1026927928028200990))) (node (node (node (lf 7231862348606289805445) (lf 1116976280136253464) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185293) (lf 8781280757807751200776) (lf 11611185293) (lf 11611185293)) (node (lf 16443416773) (lf 90166262464548) (lf 16443416773) (lf 16443416773)) (lf 140204511772862)) (node (node (lf 1812111379) (lf 9150666008041444212760) (lf 1812111379) (lf 1812111379)) (node (lf 3825639465) (lf 666609716973174796) (lf 3825639465) (lf 3825639465)) (lf 130307497681093) (lf 3424567)) (node (node (lf 102815008792731) (lf 7896071253637961613364) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100905906333) (lf 1071934784021987342) (lf 139100905906333) (lf 139100905906333)) (lf 13429788193594314408036) (lf 3252619)) (node (node (lf 1351843) (lf 12013649934) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 10335027226) (lf 1646665) (lf 1646665)) (lf 8389566549) (lf 900827139535339566))) (node (node (node (lf 7305658333200028598407) (lf 864783497096069160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819226767) (lf 6936669400828223897608) (lf 12819226767) (lf 12819226767)) (node (lf 1761433) (lf 13288308806) (lf 1761433) (lf 1761433)) (lf 3318163)) (node (node (lf 83418980840616371454885892) (lf 9371810766343270563868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622809) (lf 891789696731185164) (lf 16711622809) (lf 16711622809)) (lf 131407143526599) (lf 3162439)) (node (node (lf 15944730714125) (lf 9371900862525073948744) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 846754801445732366) (lf 12953575583) (lf 12953575583)) (lf 69826572574823) (lf 107212853870620)) (node (node (lf 125905692565667) (lf 1466400) (lf 125905692565667) (lf 125905692565667)) (node (lf 876623) (lf 882790195534528538) (lf 876623) (lf 876623)) (lf 1040503) (lf 900827140743299136)))) (node (node (node (node (lf 1204359) (lf 1035944475614822484) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 16577511494) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 1048608) (lf 16040714439) (lf 16040714439)) (lf 16980598971)) (node (node (lf 1155085) (lf 1026926277821235264) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 9127575560) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718605909) (lf 1071964470836445252) (lf 68725718605909) (lf 68725718605909)) (lf 3195157)) (node (node (lf 14429642899) (lf 8855337962174994251806) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977645) (lf 891789698207891468) (lf 35738221977645) (lf 35738221977645)) (lf 8121000009) (lf 3195229)) (node (node (lf 86321998758028) (lf 9298276037806919712880) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953551032) (lf 846758097832902676) (lf 12953551032) (lf 12953551032)) (lf 1974385) (lf 878300893853155356))) (node (node (node (lf 4630683653) (lf 1117019164512288870) (lf 4630683653) (lf 4630683653)) (node (lf 15772115119) (lf 891816085010481203) (lf 15772115119) (lf 15772115119)) (node (lf 14430134419) (lf 129750962896928) (lf 14430134419) (lf 14430134419)) (lf 139105000128748)) (node (node (lf 96216999387271) (lf 1135032460087623780) (lf 96216999387271) (lf 96216999387271)) (node (lf 2023609) (lf 1062924286098653192) (lf 2023609) (lf 2023609)) (lf 7181492323) (lf 3227941)) (node (node (lf 10268876937) (lf 8855464068462118993960) (lf 10268876937) (lf 10268876937)) (node (lf 103916399599773) (lf 8781316789903305113614) (lf 103916399599773) (lf 103916399599773)) (lf 1941739) (lf 3244397)) (node (node (lf 104464276209814) (lf 135799081533452) (lf 104464276209814) (lf 104464276209814)) (node (lf 1026930679425286276) (lf 7231970434992514236436) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2023651) (lf 878307491728326696))) (node (node (node (lf 1543626759) (lf 864776900026302492) (lf 1543626759) (lf 1543626759)) (node (lf 15906218125) (lf 7231763262812585050120) (lf 15906218125) (lf 15906218125)) (node (lf 1761367) (lf 108864268189756) (lf 1761367) (lf 1761367)) (lf 70927023841345)) (node (node (lf 14161191059) (lf 7379454319987958022172) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 693631310576697356) (lf 4362543129) (lf 4362543129)) (lf 134706081079461) (lf 3309885)) (node (node (lf 120407194820755) (lf 9371846811632964010042) (lf 120407194820755) (lf 120407194820755)) (node (lf 9298010295745849426076) (lf 738668410388643854) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13429788193594314358828) (lf 3506553)) (node (node (lf 1351717) (lf 12013699092) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 1062934181702795290) (lf 4899512329) (lf 4899512329)) (lf 7852433461) (lf 878307492533633076))) (node (node (node (lf 9740061028098481635332) (lf 1144006673993547816) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131404458745999) (lf 9127067656) (lf 131404458745999) (lf 131404458745999)) (node (lf 1745049) (lf 13288603718) (lf 1745049) (lf 1745049)) (lf 3178761)) (node (node (lf 99516339658901) (lf 9150485866255372320796) (lf 99516339658901) (lf 99516339658901)) (node (lf 11585104751533025091634) (lf 1071933684510359564) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1108012517094375590) (lf 3293511)) (node (node (lf 51129237069837) (lf 9150611991234194735176) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 8707745986390446866446) (lf 17114325179) (lf 17114325179)) (lf 110620845065368920025317422) (lf 116561319952468)) (node (node (lf 125906229502117) (lf 12013240352) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695939) (lf 1071941381092245530) (lf 1695939) (lf 1695939)) (lf 2089207) (lf 1035935129564659776))))))
set_option maxRecDepth 524288 in
private def p25701 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8f40b44e138dda1a02708c41f0815368e0238da28e971cc43a54e0f8076094426a86749c1b187c1234e0b80ce01a41694e09876e381e68985588d0b010c05640978dc61a1204ac095002e025a702c637094d338e02e8d9e84170ad42d88ce30da9080e105801b0405380e037827d018d191e2f486469c0310e424e4dff836e0b4a6fec6b3039937ee6c6855c8d5b1d943564dcb804a042a5fac5471b950ef61d383bc97b32f640b8818b17e92f66610817f17b137e634086898eca1a226fbc1fb0465325e1d38055077d325664a862f192d1c8e39187490de137d63118cbe9be709dc1694313851e0df4189417d82fa06240b9818d15cd37c613d8cba82fb05f40ca818115bd05f657c817d17b937be14783129bdb09ec2a28242987718c431b8c3a8d571aac07987630d3937ae2a485cc9bd3095c6f3c1d7048d37962a282448e9f1d3c2d8494d929a23d26f1c01f02d5373e13d85451b9d378601d84cf0ce9377e6ef842f085222726efc8a1085625926eec02308151a7e3b2869e9bb71a346ecc6b703a1375e07b86a18eae1a826eac6ab0ec61baa6e9c065019e03126e8c6ab0ec61aca6d9c27b1b651ae637186b88a87102c2a0c5430a8217326e7c2490042032a3a1c03b0e86028a3a6c3a700920fc41df47438d1e1cc43a18d068e271d343894dcd8252041a6e5c1dd049137262db85c30c8d36d60268db49b8f0eb42e64dc58a8a370e12b89a09b83075c1204dbf83ae08026b9c2a302150fe61fc83f51ae536f600c81689a2b095c68a4daf809a075c6d74dbb819a34526dcc065019e330a348c6e30d2136de01080c69b6b095c05946b78e921ada6cdc5450492366c122471f8eca1c7a6d9c5450b3536c62a2840a9b5f095c1004dad84f636ae2a289a09b5306342534da78a8a09224a6c94d015222926d2c02f0145368e0eb802a98b7133c2698c5a9b430b0c2e584fc8e7300d426982290e720eda6cfc02f010536760838347021535be0b88d8501ae35ba357c7490d5d366e0eb82689b33075c1244d9784aa36560eb82049b2736240514d918c6e094c0ca855b199202926c7c55b1b1b16343924d8b85260a440154d899992156a6c3c27b018d35ae01d8d6a9b0b026401b81830141360e01b80a7199215622c6c7310e8516162c685850815195e2ff837f0cad36061a0861f0c8135fe02483f1078135f614680ff05d20aba349c0810d261d8c33f4d7b95e205fc60b470d8e1a0ff2341c7570d051cf63b2873c9af30de41ce4d7783162faa180c28702920c023b5c76d0ed5182e2fe82f50c1535d624b81b502990b26164839c9ae7035c0a64d719ad2028a376c7650dd935be0a68d6d999a1a1a6b5c0a1076a35a634886e30de9359e37d87570d2d359609f808e8d9b1d743664d6381da0a6a36cc76d0db129ce0bf8a729ac3086c27f4d5f97422b440b88b989abb045421984669ab70d5c2b64d3981d234e414d4d598bfa182a699c5fd1a65355e1f982349aab17a42b1863e9aa70ddc1ce4d518bfa0bd46994d4f8b8a190a6a6c3830b311b461bc83968cf719ec368429b850a0a6a6a5c5ff0c32194a6a4c7670e252f6e0bd8bda9a6b180469a4d478ace19126a2c5e90c850ace14682b28383159c32041bd837a0b240e04d4382f62b7a35ac6890eca1ad26a0c4e50b8618fa373c67b0dcd34fe07381329a7b17f42f18d350576182a69dc5fd0bce0bac3054d399a6e04ca3a6c7670d4d19f633e874d0b611a9638c86a49a6f1b2c3534d35898613fa365c7670d95195e31286568da719f436982b494d301f453383d914d11406111858b0a0134ce2f0860a972b062c5ca4d318be20ac21c7c6e5071d1aa60bf8171174919e633c86a89a5f0a3c2ff86250b990ab614682ac85630a341584d2d98e218bc6364d2b827e024a694c61305ff0a1c17f47198eda1c62693c6190ca9349629f89a183ae090a351c6f10c931d2435142ab851a0aaa322c6490b6a19124cfc5e90c8e13be2e184e689d3180410f84c709f90e7e27485b709dd0e6e1cf82b9073525ae4b5899f0cbe2682691c0dd02cd348602780ac9a3f17bc2724d1d86f2195a68dc04b0159346668484cf0e731bcc29686778cee1ce268bc2651a2b01340574d138e7e1bbe3ab86ee9a23013c1df43d387520f4a687c04f015d08de10d8500846708cc15d82369a1b088c26184fc997b03140638091011e048c1c082f3197933b61ee8cec9a1710641d48071019a00ac0568cc3018a04740aa8381037d34261d084cf006a0eda33ac0a30d1619d437783b69a0f133c2ac4d058d1a340e3a487229a030e8426a8041076d33fe2f485cc99fb00cc114808299f714fc2054cf98052106c67bc539081533d60ee85cc99e7097c2b64cf18de61b0e39886c299df16a429c856c998f00e466380a38132028a676c05d010533ae00d8ce984be02ba05cc09b0171339e177839c99cb11942d8871b19c71d9c3a746f78ec61bda670c2b50d921db43694cdf825a072a66ec02900360efa66dc063017133662d48cd7883610c266ac38519a7186465f4cd18d0e333e3b18692999b1d8c3554ccb8d5a1d9434a4cc98e861cc43474cc783da331634586bf8eae1afa661c41d018d33062198464997f17fc32b4cbd8c02086c1694cbb8846032a65cc2230a0532de65b899d0a3a251a65bc5050a16252265ac21b09f9) (q (ReplayFast.packedGroup 6 0x1fa36bc58d0dad3bde02084d507713bd60318411016d3bce37d87049de311ac1e84dcd806a0ed46e680809ddf15442534dcd888a3732776c1ff05593bae22c8ebc9dd312d422f83d08a87107c2a14ee59dca0ed23abc42100d60f4c3ab83d09dcf11347288ee58e463922771c62f09553b8605e826b04893b7e385871c9dbb1bc437a8649012e3b740794e13807e01741ed8e129dbb002c0404edb81ae37fa76cc3df1daf016c01f8e139d22384c7284ed586fa05a2728c03f1ca13b4e03a84fd079d3aae0d88eaa9da3126c24c8ecf89ae13742e64ecb80ba00c41ee8eca9d9b340c1fe4ecb9d223b2633f8ec78dee35aa762ce491d421a6c3934ec380b60fe2760c03100b63a44340867f0d5a333c1fc4ebf8352346275ec3e307793ace34880a6828701241d38dd3077a135c7378eb31c9504ee0a1813b05a53aee24a8dff199a383a75cc4130da939f673e80a69d6f0ec43fe4eb5804a0354103829501e109f613e827f05a5397e0eb8e5e9be709cc6f94eb38936102a758c6810d123572757c68b0dde342272dc2b9037d37fe0d58497029935ce0c18e5b1d2135260a08d728e3706e46ff4465886611942278d490e351abe24a81a90d5e0532756c14102720b4a708c3a91c213aae7508ea983963a9e35b86989d4b333c7504d2b808a34aa751c07505a53a8620a8ea087f306a41fc80b69d4306c405b4e9f83063a761ec8e949d37018c20881a902e23a6605b8cd101413a5e02d80809d2b00ec2678e939cfa0282748c12d01013a3e1218247042e3a361bd82809d17099402680b29d13097c0594e879ad210d2264c1dd09913a1620a81b5017507d606e810503ea00aa2f9c1050be6041a6c3c4231b0d3a0e17382ac9d0303743b14e7f814639f66b483b69cf71a5434480a29cf314f429dc53b0b9939de06b81770e2939d60ee84ea9ce7080410284df055d39c61e5826b09e21662737c53d0a76392a736c27b049139ae26583b69cd31c0c3954e67874e102a71fc40f1c7d399669a85989cc70f7c6cf40df81be110a708c5391c2139862708c969acf38f466d410f8796359c66d4109821e00640844e5f84b208126cfc02f045239047098d9e9cbb12642e64e5b9bf2028272cc191089a1d5272bc44d01e539561ec8e5389a60eda728c44d07691896315856a86ff0dfc31286549c9f01741ed8d6b881e35aa726c4c309f91afe35f868b014d392e22984570b99054624a81509c9312442524e478dea391634880a09c7f134c1ec8e3e9c871bdc3754e4189a60f7c1db4e3f876e13cc37586f7079538f613587489c770dec6f74cf582ba126424d8cf5048d38e626e85710bd60f0a71bc6f91c6b1a240504e239c4638c2704c03f1c1110ee21d80e49c6700fc26784349c63035c0bd814c9c5f189c1894e2d85a6048608e8121005538ae66780b68d5f1abc34c80b69c530b1c1184e278d2a1bb46844e258a9a12a22a7c44d007e15442a784a90e4610d2711cdd50869388600f808e9c3f11641de4e1d877a386e2f784e69c330fc41de4e1780d600aa70ac3db0769383e38e84a49c13156468984349bc3146c28e80829b9f1244386477183aa00aa36ec6dd0ee136ce0c88037014d11861fd84a68893136c27185cc886b11341dc40d98892118406c84349b47178c6c1c4c309cd35d63a5857e8027333424a8013029935be15a876e8027004c36a4d6b89e60f2a6aec02f0141346602d80b69983016c05c4cbd884201c46c34775884201c4065476d836a1c543b3c00b016d1d96210807101891d8e03583a91b451d762118dce8eaf019465e4755813235aa3a9c09d1add1ce61ef87388ea302646c14675807619d23a7c3a11bc11cde1ef8d188e6b0e8470747318bf6357238ac09d1ae91aa60bb86a8876b0e841da43b987420ee21d9c3a107650ede1d083b685fb0a1c17e44658bf61192303c5fb198117d62fa860688cf17ec23346518bee1942181c2870605054e04e815282a302740a8414f813a053a1e6c3a307990f2e1d183ca829b02740a640bb813602ea14cc28505310a76142829c817b026c05e40b7813602da1e4c3a30791028604c80a0814b026405240a78132029a374c4231b651b7637486dc8e0f1d7438342b58eba0ad2371c75d0e291b8637186e08d8b1b8c36246b18dc61ac234dc6e30d351c0e3b287028d7b1d9435e47178e6a1c5a394c7670e9d1b1e3b686c68e1f1cc43ba46df8e621b7a00ac75700291bee3ab86fa8dab1d8c36a470b8ec61ca22d8c7550b611c263a985b08e0f1d442d844c18e6e130221ac70f08690ff638483fc8e0b1c1c1fe47038e0a0ff236bc70b07f91b5638183fc856b1b5c15a46738daa0ad200ac6730029380e1d083df099e00d47044cdb8822026c66d4dd380920efa6bfc3a71afd35863008d609a4f17fc69345018c02140268ec5ff1a3934363008d0c846f180411b4d0987be34221eac3a907a90f3e1d483ce8ca717fc32946558bfe1952221c3ab088519662ff865881cb0a4c07242af851a0aba27fc60109fd32e63008cb88a07180428144fb8c0213ea65ac601196913f630084fc87a30ea41e844c9875a13221ddc3a707750f0e1d383c287830e9c1e043bf874e0efa236c60308d936862118e029a4b17046d04d11883a374a3a4c2591a491d1e1d38d108b03160425c87470e5b1d24396423d804a) (ReplayFast.packedGroup 6 0x8e606680af1e6608e46854edb82de3b6a77fc4a70a5e3bfa824c41907c210c2823c3ed0e8d07b603f800d03d9411623783cea0870e8c248840d0da919de1ee86769c3f132c1dd405380a60fb470f5041892212a281fc53f048540f620a8ee8a077106467d503980920f941de4e2f82c238ba7fcc1b1082a12447fc5037882a02da81ac04b01653bf677e86f4a067124475c503187ba35aa7f8c5310b4215627b0c0651a223d847f846dd86da185c17f86dd0ca12dfe06e81648ee30ea403a877085c70b8c5bf4d298db234a2817cb9702fe2b32816c5d9053540ae2f682ac85b7174c16d4e2b870619626aece2b1ab93bce01d8ef31ad23bda662ccc503e140a61c18cd29d6300bc02d8eb10105409e17385f103fa0ac2812c51d1d250fd61fa814c855f0bac157502385d6179c1564e71882239c21fac3f5016d1b4617886d09ec30e047b04fef81a23fba6b2c0451ac940861118280a03f178c3054ff99ff212d280ec69b0e65406e1a5839aa033062c052429f808e0a7c1168200a02f06647a3501580e200aa809c1971a353e9620a8fa4a013013480450118096403e12d80b2a01b033468a500b809a0984057500984c202ca66fc18719bd401e21080710eca0f440d3845f096906b6203802a80bf017c0d680b6a00b04fc04a4f179e2e0202801c02109d20f4a800c40f1f953ffe20c83e91ffb01ac1e94ffb898613ea7fcc7330d3602da7cfc4171f3d3fde01281689feb195c2ce4ff3892a06a40a74ff180ca330a7f7c043015d3b2602e83dd1d9233b27f6c3850b350aae17382aa9fd70a9410049a184aa26827f4c22b03aa08027f3cd0501493f96131853f1f9d3f8e26f84d90b99160606280c7034e09ac2c04fe18c6e14c46c44fdf83623e7a7eec30904893f6e12c8de69ce3018c66786f71ce202e27ecc26701613cb61f9804301a210647964fd7892a05d40a64fd5808638627e9c18d092238127e8c04304b602ba774c4910e16333c75081b100b23ba26cfc3df00b6367a7e7c1d71f9b0c241234fcb80ba0f2a7e4c21b05da08d27e3c3b50e46128a7e2c6f30b1a155a7e1c18b1d393f060c58e45894e39143934fbf8b9216dc26183bf08b93dbe7b780a68beb35b4050413385b204ca16dc2db0be93a8e7c681c280e701cc7514fb19f6231927dec2cd04693eee04582f302893ee602783c29f6f01741ed80809f6b009400d810a9b9701446e582089f67075c1044fb1871a306a7d7c433089d3eb60b88ec29f5701c421083d09f5310bc4bf4fa787c60eea720c0411c810f2620883c89f4b06d468c4fa3849a029a7d0c86110c60ec44324b7f8ba217d25aec5eb0c7d261e1c28658811302245ae84cf16c1022626984d116fd01a60348405042a022249bc987126e14344994f9f80b63c5c0414f9d9f1e2c4a08bc11b022e00aa7cdc03b01451a4e02d869301713e662c583d29f2f09d413c82d28edb333466784150ed933c667881f29d2700ec7494f95823e00aa39cc3a10e713e4e30085ff0b393df67be8b089f23094c1288c409f1f31941268c4a811302240154f8d87020df46d34f758cf616c205ec063082202f24bfcf7512fd261e2938511130d3e2e28785250a52251a7c4c03b1ae20ed27c3c6010bfe165a7c2c06300b62a6a7c1c05b01053e0620480b31eff006c1234f7d849e2c0a7bdc07307a53de602881048ceb0e8433a4f77880a0b1403b8d8a9d0b3a1438acccb0e293dd67ba8f770a52146c4a04f779eea2524291899a9eeb1494295851f127d25fe7ba897f12fa14844c5497f8a3a149c4bf4f75926a24dc28c89309ee71a1c0514e2b80b638ac3434f7183223d2c7b7cd0509493db63768e509ed7018c1e54f69819a02b2760c16f1d813d9e204816104913d9630f83129ec700ec78c4f61811e024410b813a9ebf340c2554f5d8c9a12e26c4cd89014d0f2603183c89eb718dc2544e31892a38c27acc25f1eaf14fc1234f558e4612a2370c6e10e4d1ac635887269ea70ed47a8c723094904f609e8f4f854204127a6c025048d3d2e01b819101413d260bf8ec380760282712c3a1007611340c880a10d0e1a2c34686d50dde340c71283b88d3b04b40b780d701e61a746678ccd1d853d1e06e8f45861205a27a1c29d1a6e04d27a0cd3b04013cfe11184fc9e7b085c118461d8056362c10e82d28c37186c30e840a9e7713ac775c0531dd53ce61b886509e2300e42688f109e6f186431f4f35868e0e62799c0710842031a798c60f0ca13cbe2eb82df0646358a796c06b07a211dc0474d278706163c6934d7d8bda187c6f782b906f61d24156435586aa35f2795c111026703b4099431382ae0c4a794cf29126e24cc28389309e533ca4290851512f53ca64c3850b12fd3c9e29c856e9e4b12442534f03813606d424b8f03016d3c8e01c8ef384a2028a37fc001014119de1d18ef28a5b14b433b86fe9e4314e42b54ed59daa348a78fc4090ad93c761358cda9d2300c47484f1b805e3c660c580a09e2f38ac33f453b8ae615b430d853a802b00543454ef39ad614c47794f1580ba35ce0178d729e2700bc788c5591e1f33240514f0d892a1c0a785c415036202ea2a1c3a90a853c266678ef49e0f007c0494f058a72166a781c69b0e193bb62f88eec9cdb15147364f019cd212d277fc62b0ae13bf604b80829df700841214ef98016))) (q (q (ReplayFast.packedGroup 6 0x423e6d68a8ea11b1524121508b85ca0b4a711c4951c4542263778e40a10f1bac68442a988b60aa408546b1a1021ac471850859b1a157a841ce510e46420624a844d02f6129283fca7517b22a5a6bacc7709e63212397cd750e5d41f604b8e90a0f70edc689855ca0f314c4819505ba0b60eda7bcc0251ef141de298840f0da93396298840f0e05112e225844719c93b7601a812d1ca211340c38edc8d4739443518eb8a0eb089c7c546e186f21962198c6e1066141ce5eb8bd9182141c67af86f0a0df06ac24b84b8a07740ec340506586a6042282fc5310ab5416e2658d95809a095c6ca503b8dda39027f9c58d0abd0386070802a9fd30a3414882069fc300147eb4e538082394a7efc52111813f6e14682910b76172c2728206826f011409b80db020d3f4616381be845b08b411582d29f9f06640b44fb382320b4a7c5c1d71f1537ce01580db1be53e2e12a8fea9ed709546d64f5184aa3daa780c27f0ee90f5621083d49d7305d401a812d01ae395a0f6c6c30d0607b271dc01101ed383e06e8199020d375638e8fd29a17075c6854dbda086363e2488187089a383a685c30904aa0902355c12d1db605bc06b86aa981316342ae4bdd9fa618dc6c74bd984b60c240cd8f811b7a02ca5cfc187173d2f5606e81991ef12e7e2268e48972b12447804a2789ca17c41004a21871a073250dc065008e362a502c6a9140a28360c1819117b928163548b95173527d61468291041105f604f817d17b1277668280a693ab12540bf84a6936f10242b743d58c02180c03883d48eaf1d5c0ca8191173d1d5e610818f174915ce2268f511ca10cae24a849114f90a267288dd51c610a0e30083d483eb062c72441ef8d161a0c34386f7081a342c6714151892e06ac0a74069981205fc5ea401593ea005412e8a0d0312283400a81f504b2281200ac069002a275203dc1d713d5005600a8a2105060ebc50689f513ba06547b1868f0dbe26dc50280510a7e01ec2658e9307ae41bc1ef8a1b0eae26ba03dc287050a15c4315832b146d00562b984cb05120a1401d83a1013227d4510815113ba062c7b180dd03320054749868f0d161b0c37783b9088a01ec0f78a27140901ee1eb8059044e01ec69589ae8eaf033c3ab4a3381ba0664513c051054a04322b9c9f5074202645108f6303161a1c3468a271a061244253862b0ae615c42d4852f1d7228ca6ebc49b1cb927ae1238e3b04850a2e29f828a93bb27746eb8a2082a327ac0a88a209eef14fc2b84f6b80a20a947d94f4f803a00a41004f4d8be20ab27a4c5b50b8613aa1b0c35902ae0d82195c38d06551afe2b684eb0bd215ba0fac03b049a1afc0fa4e758a7e091c4f98e749e8f0a941014f4384a63f8279ac2d91e853c0e20a8f0287f305bc1fc46af82ea1aba67ac40919e9388e01f8e22802702740094f2b882a3f7a788c2d91e553aee1288f109c7f010471f4e8182ea3aea2a7c3fb0a9d03661d180d89b2302646c84e5982ea3fca34ec0310d3924de7c58936827b011409e4e5585863dda703c2e51e6935f60208e5489830e8472c43a5874a130221ac03f086935b612e905a9483011c7f44a3f88223daa505c2551f9d28260688fd093fb0cf46be49fb9c0e0eda4f9c53f1fb527c602783bc8993151c26443558bda0d524f7c5a90add27a61ec83b682a7332c0a948cb9192229c33488ca80d301a451049e787b235aa4dbc4d3007609344db80a293cb04640e149db8d1a3b0a25dc1b10c9a12ea4dec375050126e6172839c936f1a3c3619064935b124425a49ab875240ea034c0691466105c1d0809b144e12444fa8f6303621a1c667870b0daa02ec4d4c57b09710a2e1848f4d02c905060a08f4e80d3106c1d0809b1e920054761806300b61a1c03489b907ce26a2034c41b1bae026c1d08f49002a018c761868700d23a4c269828b02a226aa145ca09051626b2034cf491d861a3c361868701360e8400a805b00c605446eb841b07ae01a40fa89a9135628244d6c9f3207a282a4d5c9dd14363a044f549a9937226f420a8ee9135907d601d8289050a134c12681f080d30f5c7a48ec30d0e026c1d0801500b6018c0a88dd7083601a44dc89ab136e26a40cc89fd207a26f2034c3d71e923b0c343809b0742005402d806300b205446eb841b13b6279409f80450126023c0fa806893cb0f5c0a889fd13d206644fd4069808a27bc51f80dd033204f408282a51e8e01a411841f5808a024c20d83a920be13e481e804513e2290406e8199027a07d24edc9e513b640f44f349fd82a235b44d6804513d227ec4fe80dd027a0ea482f813f1a5613e40fa4d6d9ada26b27a4c18b13e935b61d0805900d600540c589fc83eb07d4118415182fe3d246b6815085170fac504415185160a1c0a8401585160a2401d80151d8541be1ec8a129a9b35342cb506d808a0ea406e9003005541ae01b80a0a0d3130c65a506787d634aa6ebc03b05160a147a5844d1bad3fae0288fea9d0f00ec7438f4aa0cb0a24142803903e1375e0c88dd70d151d561d08754a0c7013c059506187ca374a82fc4191ff941760c38ee6a0b714fc1828244a0b3099c0574f61819e3d8282bc4911ee104ee09d8092a0ab10641e8505384be3fba342c0d10d0941462698878a09f016c7504dc78756371a826ceaf1ec5412e29c82650b5215b2685c50b1f95) (ReplayFast.packedGroup 6 0x3b0a37fcee91ff21a1c37f518187d63592087c59b0b2e09ac278810e801f105404d8ccf0daa003c750517f89223c6c343870b200d1cbe799826b084201c41e9900709e21cba83bc3a320ed45f61d38db0a2f7097c2b85179876e1c8c2535089a1121a2a735c6811cd615b28bbc25f0a7e02bc205801b1c5e091a8bace0d0ae145ce2e484e6a2e3165c6a68df4a2df095c7f7516d81a611d47d5516b88de3eaa8b4c3f319b144466e9804909960ef42ae84452221459e1ed8e70a2cb325c8b1c3bd09b6392a6c9c2510b4614c46c95161a2b61baa8afc41d1b0e151413d80210046102c0648e2f1b4d45762c58d0ca2b71bdc4f3473d80920fc404743b3899e14c41d0873d0dda1c0c1d990a6a2b318bc31b8c689c4300647104de784aa379a8abc971229a25a28aacc710b4e31d28a9c039014545461a58337048d3e4600c801f01213e3e7c88f8ea2934524638514f86f6091a8a6c9a312d626964d189a492e325c44b589a3229925c633086650cba25c24d2c66b1349268e336866313454536330865b12d9268e33489a2a2971344621514984a2310a723c03b1c8e0ee2583c4cf09a62c1a8a3c1871d5543f60318ec48b23164411190fca28b07d40c58ec50e4e00048a1c6911e310c3624d830c9d03035c7404f5b83263d6a8a0c25f1e4d44fe0248dd3077a17bc89c4e8980963a2289ec03b0742026424a86d50d0e047a89dc01700ea39341df51398a8e139a89bc19d1a353e667cc8cd6a26b0f9c21844c78336402210fc21f098e13fa230c0a50d1e1a342c68d0308c215726f9c1d71be50a7616c80ed053944ce62e824d1885046e02882a50411046608c811b018910ee32d88a481fb04740aa80fd0875418676790609b2718bc6c95131818e0e0406246178c2e0bfa08fc17f0141039621f811f01c940de02d9036a25f01c421083d2829b1ab40a6512985860adc11a91289bbb108c6ee8cbaa25b28d447589d6a25708a44d8512985220a3402682650401405614882930752405288ec2c305824472893c4d3140d449616182b7046a4482891c28f13e54486148828d09c2081a88fc53f2175447629f8281217523ae148828f1cd923a6147828d11d623a288dc25d22330a441478f56a22f095c889511583364422889c2c305820a441478241048e15141404897851e0a34449c893112e0c744524f5985220a3c7ac511187f612a2887c3a7009e362a886c45913e1437601e90dca217010c70b510985820b141478293220f070c0b24f099e121a1a882c0971f05440e1358da693ff06444ff51018c56129a70bc29105260ea470b48f580ca4392475c8f5063a23aa87fc26701653f3e3438f629a0f00ec053868f0b1a341a186c0dd061a3f3a6b7c18d1add43f626284fca1f7072c4d6870b0d6519be319838d0cdd3b1e85c8d0700023b1c39d4237846e3fec2748204a1f303740d150d183ba434287bc44513e142c685883b4a1eb18ac255503180ba40c286dc1ab1db6125c86d50f38a7e399a6dbc3091fba09042018db6a1e30bec0b54e4f87b63c52296c3db09a613cc114852d1c9d19de06e8fce874b12540ba909883a7074c1d2440f80ba103c33b50ef806608a47644eb39d661d12721c05d13ce390c68450a98c5e42a2876c05d1c7d43ae27985a107ba08a426890018a5a4002874c1931adf18dc255438b871635ba873c3f31ec143961d380491b153e8e01c8fa2a1c70fcc84b50e180920fbc7b04b7789a22dda86fc03d030a0a5c07850dd852e07c2662c039006e2eb224fc18f052e331405343b3893e0eca35fc3ad080e1afa86dc6ad0e5612e286cc47f012933c672984d319e1432e0c590ca80d3062c0344d4f8b72353a500ca0114060b4a86bcd3106b1435608c81be93fb15c430f89fca1a313ac2f885ef1f6927f64fe8def068604125bbc2510a6216843a84a73a1a22d440c48b76930b29cc0c5817114f524d649b898b130a145449a506780d6419a7ebc351021532660318e3e8ecf06a43b38fd69847308c0c481951871308e611818b1931415603583e920a903ae07583b4a19b14fc86650d382fe1db2706ce0d13d504de0228137021a0a4c16950d1831606545a649dd807606544ee90cf8c663c9278bc4151e2d4336184856f0c7a39d2865c17117f92f7e61c817f17bd43260d48fd694e729cc54350c7882e125c0da8f5ca18b06c477a4d238332348a802c3f32009430e1f988a8a18306240c58aa69fef0c247ee824108123fda85fc11308c9422e146908aa17b1dc438d4e6b8dda39aa85dc28f0522092285cc531099e16844fd505f8c62417a83dc4d520f535a66d98d6908693c3e787855ea16f135470450b5882a1b52859c62f20bd42c6378864901f13fce7f9868ea15f008400d808e87fb0ff468184a8a15b171431f50ab867a091a854c5310b46155a853c5310b42155a78bc05b1e2d3de61528f78a14b009400d810c9ef33de47f550a38b4614c4318818f1b11417e2d1905ea143063c05347438a6216843a14f0f80763c3a84fcdd702d53d0e0ca8f42a13b13542ae509b8316426631784a6a12f01147b04bd5854a2f526f5c24917ea37aa683c5310b42341a4f4c03b099e27a27adc44d09223d6a6ffc3db19c535260288d488beb05c42fa8dfea12b133c1ec867483b30eb40ec802aa1270c241344dff82e237fa848c45f0919)) (q (ReplayFast.packedGroup 6 0x10540ecc18b0dfd032e0b58bbd00a631d40988c7f0196324464381d916e608e48268b1683b305ac5de805318ea04c463f83e70196324420c8c87207a421a065c0cb097e2fcc51e813118fe28e40b58bbd088e2dcc7748aa5190e014c11c8c75162e00d460f8f1b0bea1a2c06a86ef147a28e40b58bbd1dd22a940298c75006a0f7c038841907ce0f44091912f1ca60ed4627844500a207646a4877104fa13f416985390b523fb2065c4bf17e628f40988c7f147205ac5de844716e63ba455280710832321c3b280cb019a2c5c60f802f1e3617d4345868d01aa1bbc68181f5088a09f225fca3d026231fc51c816b177a111c5b98ee9154a01c420c8c8701ba307c25f80cd162e3c6c345868d0dde340c0fa844509ea032c13eca3d147205ac5de8ee9154a01c420c83e700a60f448978c7508d6088c1ef8e53189e01440ec8d4904fa13f227ac13118fe111c5b98c1f190e12fc0668b17147a28e40b58bbd1dd22a9478d868d1a0607d4222868b0dde03740298c7507be394c62780511a9242f225fc13118fe307c51e8a3902d62ef47748aa520262c5c1f3917f19b2104c6494447826231fc20c8c87075205ac5de8a39147a10542238aa5008a01ac1f483d1183e117c0d889ad0e561ccc34486ad0d361d9c5f980dd0056400c67c8cd9093612640689061162e3d8c63a4447882a321c24884bf162e307c0d88d190d2a1a6438f86ad0d6e1cb42238bf302ea0544792444782d62ef46788446897f04c463f83e7026231fc20c8c870796307a223c05318e90f2e81e86871e3508e60258238835f05c43b686871f5904c6643816b177a04c458b8c1f035e324c20683a30922111c06680d116e62a9404d80630362413c34a86970d32014c38186fb0e5a31d425c83db0af20f2a223c16b177a04c458b8c1f035e324c02580af202644dc5f98c69013a39ac1c8c49120ee37520d9c3ef19b106be0d98695183e06bc8628b72836706cc1f9839103661bb40988b1707ae31d45528035076e132c6848e411922412c627439182d6014c5de41b382622c5c0b58bbd0366443463a41b3835e1bb40d9871f02622c5c0b58bbd190e336460f913719223f4c63441b382622c5c0688d95154906be0988b17019a04c458b816b177a44dc8af4131983e321c0b58bbd00a631d401d8099081a28ec51b818b1ec61a1c345868d199e1bdc38590430d061adc6818f2503ea175c30884470722069c0d881b3035e2dcc6888aa500ba0f6c7e58dff010204c425f821104150e463088491081a05ac51d8a371dea26b425c81cb039a2dcc231864b06d20b7c1c887090e0e1ca433c876f0ce604d479883db09ea3f2a1c8c5330a6e324464985a90dd105460d581510972072c0e6836d06360b7c1c886e505f31b6430b423f9cee332c7d2416b990e3e7c63a816b154a01241f78c8d077a111417c416b991a08fc58b8c1f1e361a3468186b70d0e333c0b58f9f18ea07d48278cdf088a2dcc0d383ed083a031400b83bc9c33012470c42f9847e415c58b423f983e3e7c63a83ed190e27c46468445047e3a045f9423f9f3e31d4643816b07da323460f8747099627c42228d2102da343c125804f147228f40cd8c691a2a313c01e8297047e04a40968aa521c2023c04a8b7300b2089c0f98ea50d7508fe01e829701f21a843908fd31cd505ae7cf8c7507da307c6439191019a2c5c7a58687199a05ac5f98edb191905ae7cf8c75183e321c8588aa5025a46440668b171e961a346819193077a015400b801907761adc20e8187074e28e451e8cdf03a2069c1c480cb1e2a31fc8978fab08d611a423b916d05f2102c11f816a85f3130c24d85cd046634342f882f904f93c561ee8f14a327061c2228e491919464660f90b1154a04b46438b7300b6451c64650b1990e3e7c63a804907de034406783bd162e2dcc222914519193e7e6439191191a42c458b8c1f1e5a3e7c82e5191954a307c8c7c3df1db944165ec8c68a163027c8584e258132124420a8e24a163323458b8c87206b113482b4f9f87b231fa65dc02502d509fe13f8cba9f07099c81a4e6b84be32426cac07907be00d4069809f220a313c7358227076e132c6ca4e6b99e22fcc01a83df216209940668f9f16e6324c7c185a90a7239aa882c229006a0f7c0668b73207740ec7c14cf1a20a313c1148cf0a20b0f7c6da8197177a321c76e8c1e99e300d41ef8cf12162441437a80971f0603345b951059ca60ed46278e8b032e2ef42268c86a16300d41ef8c91019a34245b991050de933c68c79013177a00d41ef90b10162096c1258c69052e33c2858c03502da066c6438c69183e113414b812d21613e7e0668c1f16e606a47cf518f9a2a313a6cacc4f1b2a2c5a4adc2e72055255e14682e705a524760fc9022895f256c4ab84af1239268e1888dea92d725c44b589a312dd463615d82cd00a605121f2c04907ca01ac049518b8316060c5e049718c9625c2892c05522493b1e1ec8ec68d7f0e9c35f42a980a20aa2355c0310d550a2e12e828a81b3124406c517d883645f28c4c2f11ab13b5606e8ed493ff060c4ff512180aa448214ec5df0539185e1b68616a30f23d48704cc5807633122c0c4130b013ad600c8eb49bc337841db51858c42102a742c0d702f63a128aec419019a3ccc897915d0861460e31385cc9dd30fa484b46b58d6a) (ReplayFast.packedGroup 6 0x147441b451b8af232dc4cd86171331143e28d850f0a2214a44bd450f8a3624c4287893c8a37141428e851b126512c61b9839484333f7c45d421584320852112c3d721ed0766608801f98c21cbc63186fb152e124437f8b65082a026c0ec8c5f0746018c1128c65003e2c240c58ea10d2a1a2438f87031dde4062112c4b117e6089200fc6fb152e1a1400f8c5d13e211140b686ff16ca076487e8c5e803f1bfc0ec8c5f003e2ebc438c3d920b9007e37f81d918be2d940d888710d3202f413584910df62a5c342816d1fde010c2588a11141e404c8028d65027e2f9400f802100ce2474222845b08aa129438e8ccd1cb20bec6f5491d82160b9c0fc9023055a12342dc846c90e31bec54b868502da3fbc02186ff16ca06c420a84b11a061cb45cf8e49135a2ebc222845f200a359409f848d003e247408546fb8dfe2d940d884b1209e1a5434c86890d6e3c6c66f8b09175e404c0de887100a6076437d8c5c8dff318c248872f0dfe2c240c58aa5152e3c6c3468d03156a319484c8c68956b1cbc37f8b09154a2a5c78d86870dee318c2588cd918ce104c818917f18bd2a963978c631422283c8708f61212e31740168047175e31042268b9f0e421bbc26983b88e5f318c63a83f3152d1bfe63184b122be319c2098491083a10c42cf86ff18be0ea43b2872f22ee14c463246ff8962318c248915f18ce1074218859f0dfe317455a8fef015e2a5c02583db15492ad62588d151882010420e84310b3e457c6338a11141e092c12f8c6509aa14c44fd8e0907b62ebc84b8a968dff348468789f10e8e05b4125825f088a132c6328531094a36342ac46fb87b6317a25ad1430e4d12c625884b501a22c2225ac4b1096a317c06781d9182112d625884b5019e2d9225ac4b518ba31840318c111ec61a1c6678ea118c512d625880d118222c2463084b516ca12c402483ef077a11148a28c62896f061c76244b5819e12c625b8c5d0df6317c1f081511822034c7d5845f152e2c240178c611e321a3468186b70316014c5d78c63025a3c9425a8c8d039618ac2588c668df72a5c0a88b09182212dc62e805d00a62ebc1ee8d728b2718bc79244b79822054458484b7152d054654b859318ba03346088c6107be076462f815118c5164e54b80cd16ca016c608859318c244345d78187025a3aac6314593952e31846088c7518c512de1ef8592844b336463341d998c22d9463181d908be089425b8c6883b310541f3841918fe2a5c79681d91611089663183e708320f3c1e8806b044a2a5c82783cb0d2e2c2472686fb0e8e2ef225bcc6318c230441f38419096e2a5c0358f2d07a22c2422f846f031640e462e8ab518ca33640678b65082a1bfa25bcc6318c230441f38419096e3eac5b2904f03620f2c34b869916121bec35b8cdf175e3bac5decc5d07be2ef225bcc611822318c22f8c7f16ca0f9c4b780cd16123c6c3468d030316124425a84b7220212c24b7c07108323e6479944b789223c6c0c586870d1a1c2c35b8d03096e129a258c3e7225e069c25887750b16165423a8c690736455c8a689730a4a25ba25ac3e708be31fc5b2912f191a319c2488c8716123c6c0c586870d1a1c2c68184b50966129c0d3862b0eea162c23a8c69073625c2646c4910826321c5848f1b0d0e1c2c259864d18d1321e63f8b65047203345d78765030e04b40d390fa98ff016c7fc4c7598ea0f9c62f4c7598ea0fb462e4c7587ae05462c98b0902a22ef45b287010d36413a627c1b11e2d2fce5f9905316112fce6278bf318b9313e02483ef077a11146308c63228a304260fccd11d412fce03183d91c7e35ac62086f90e021bb434d89e91ace319237ec03b1cf63a820a8c5931612033476e8baf2026346c5f2816d092a318c5de840d03561be437e871f0d5a1adc39684a7039a12e432f81508b27318c2c98c5f17e63b0c603c1ef1d252fce0c58c60977b318c01a8bbd019a2d948278f2b0d2a089c11486ed20b631025decc63177a317c1f38c611dba2ebc809823917ca06f40d58870977b40c42068c671f962ef4667904f22be2d925dec0350cfe1bac676850b076d164e630818b1d26132c78d868d1a061adc343870b199e318c8278b6507ce3eac22f818b18c63c94315849108ea31a41cd909b18ca12dc0d387650eea10bc8ab856b0b2638aa25bc1cd0cbe12da2c1ce3d0b05153e125854f02da02c25b9c53f04b227cc0eb856d0ade137c26c8e0d0c3e371c2e6849908152ad620c8c11099e00ec5088a0f07e63c64343868b0dde27a421a8c5f175e3ba481e8b64954b41745d7410f80c610440874a3d9e36062c6ed495b83f2256a10ac215005528ee3108652947311347b84a37852e001a4cbc03b032a39f2439c21705011dbe2118cf6823b195c1c281bd038637d408e816883e714fc12241eb806601fa003c1f3000e07aa394c62713d51c26623822915391c1e0d5887289df16d427746e58b92170c24e4673808241ea30bc511128114ce1d485328af315e430b893f0a0e251230bc5210a2a265a2bcc5270a1a146449e44f589ea30342698c2a8a67106420544f5899e134460344bf878e2ad2223c19d1f050ed60668ce88197032c646416b805e38dc51f41318b36165c11184fe8197307c0988c7f07ce1064643816b177a28e451e80cb154a01ac7748f2d07a22dcc58b845f04fb)))) (q (q (ReplayFast.packedGroup 6 0xa3c1468293019627dc39b804d040202a4130910702a219044f68173071a23a239bc9b1056e0b0c11a85cb0b76139c50386fb0e8e44ac27887371429225e15b82c3046a172c2dd88972016139c503912b09a221e244bc0cb0b8e16ec16082b7051e0a341cb8641141e18c4383889691370f843a3489987ee172c2dd910b0b52034442e8a2f143a139450a83d9099e430a42ec0d110b922563c488878cc61e121fbc8eb0b3e0a4414785a9110e275c4e183f71ffe162c6d343f7945e287444a80a30d161bbc3438ccf0d1e163403189e907ee28542ac84cb0e99225601b803b13be014c50a4887856e0b0c11a85a911d6167c4eb8a2f138626c402d8da50d1e1a1c345858d199e1bbc6848a1507ee3aec2ac8a0709961c6e02a8fe887ef0a4414783f70e352196475911290bb0fcc7f785cb0b761d347ea84e703f64362397c513106d1c6e88180b88e0f225418b889a8cef336c50e436f86de044436946558b32195230bca9d14a6064453245618ac2239c47f8529121d15862b088df0a4a23922b0c52b0a4e23f21b5c3ef09d50d2601d8d7107710d1e2b0913882030b1c1ce406985d201a408081fd1c520e72080c2e907360d143098101066607ca080c61706920e6c1a3833305d204040a28685090e19da080c10107360ba423f8613054a01a42f88333090e0daa30bc2e907360d1430b80691a620ccc3098dc08c2f121c1cd82a5020211fc03485f10c2e130c38382e9128a0e6a33bc67701f51c1e1de84ec8cef354c0b2842f1f21185e24488ba869312241cd834706920ba430b885b10ce14ac24388608c2f0e741bc842f0c2e243c48980ca8c2f032c48988fb0cba245a309c37507390f061de84ea86d70ef45fa84ec845702cc06941d580c6279a0d6c44d190103ee502888715ce2b540b78af881572c5c3178b1280d311fc034408b808e0752043c08717b62e82043c175030e2e62034c069090e021c1cd82a5011612247d44069810e04041cd8345068e02ac24383c1054a01a44a3822b01f62bf457a84d515dd03ee174839b06660d1c1a28947090e01a404382a502020f040d680ab0456184c14680fb06d62c2c7d0817515d613545704613939e270426a89c88457021c080839b068a0d1c05581ad090e0f0407d8069128e0ccc1a482e9051a184c6a98b7f0c2e2bac5728aed0c5e08aa30bc1751212236c0d58b270c5e2caa309cafd137e2c041b5862f12322b7c4928909029225820d6c08702020e6c07d8069068a0d1c19982e9051a06b430980ab15f202ac4e6861706d72dfc33b872f0e361004202836a8c2f02ac57389190e0e2c8a309c087027e01a430980cd161d184e069839b010e04041a28347016506b6243808702020f041cd82a500d2251c1a2834701662c9458d84d51609021e1cd8347068a021c174814510ba01a4587808707360d1c1a283490c26121c1748087028a0e6c1a3834510ba185c0d680690692219411588e310d121962aa862f16022b740c38864910f221c6a18aca910f061c0ba8ac8910b05ec57141ad810e01a4243894707360d141a382e9028a185c69d81ad10bb010c05541ad95fa2c9458e8ad9089a061c481890511f1021e1748145010e3eec243839b068a0ccc6cb82b10bce06b448686fa835b09046f284e90df501a6243848900d206b47dd8fa88d531aa45e18183184d1aa60c58191174106b6034839b054a022c0d64303a1962f7a045c08b046506b624384891f5201a6243894707360d141a3833306920e2417481290606184c42e8145020203ec15283c10d52062c0348b7f06ee06b41288c04835b06b450046a990d221947d086a90aaa00e4629485d87360d1c1818489090e04fc42e886110ca147c433485d83161b8e0c88b9c8d5321a44328fa1014215543468dd9185501a60c5806904a22f7a309c88d10ba128444243038912121c1cd8345068e0ccc1a48315110e22ac43288bd1162226445f85cf0c2622b412888b308ee1aa445b83030db61b8c7d78183182d22ce1cd82a5188d22b64a3839b068e0ccc61c897b02e2060c1bb8bfd16fe2f3a455c39b06920d142438489110e251c45688ab1166231c1d88555133122b61cd8349068a121c2448887128e22b449b8555196122b61cd8345090e1224443851f07360d1c1a488ad10c2155432d897b06f222ba482c51f120926661dd8c9a92f7251c1cd83450666291c61c908b03062f3c08080fb035b06b40ed82210481252633b830d1cb906b60ed81ad048d22d6202802a845722d445f83b11159075611581d4928f0e6c1a483451eed25161ce83751ad90dae037836a9283294c49ec22916050dae16382cf06d5238e57a818715a11876203857086d71874063430186d60c023d4c7a900551bfe47186fe910f220c445851f110d24de45f88c70a3e22b249acc37030a2f3248cc377037d244e47d86670cb6244a0eac1d5040924560ba8b429223244464a8c64922318cc3188c9a91f7244448a8661123122ee45d8935126e144c29589448e5f0ddc39748e391f6144c29588e291f7237c28a88fa923b0e9c2b184e4921b0dd43008223211522ee49a8937133a145c4a4472fa20e06ea37fc8ff11ce145c48646179afe05122bcc4cb0c2e15e237dcf290df61424291851f128d1bee37d85130a2e250237dc93d0a56266230bc5210a321f222bcc7cb108a) (q (ReplayFast.packedGroup 6 0xcfc7bb44bd8baa184425e85b091cf124430a48e38c5e42142c948d3888a387a33ec5310cf922fe25c826b0c96166a45dce0d0add125e0cb8e8882a706d47d2849702a51c5638a8fa49173085c42e8234829b3e940da849701ae053434a48b3848609140ee830b1c95036e7c580db045922c62a4830b1bcd22b63b6871c9157343481f489987da398244bc309048e07744a4421d843a0a0239bc03b0e6d219689881be90bb0ae4140476b80ea13e41e947698b52166a3a2c25f207d1cde7388f728e3709446d2467d8b423aea328c6371c89185604d90b48a6f01446f94299850a0d9c67082988a1f1dac30a867d0a6e1942194c32901de143a36ec37306720e622e8c2e10ba2071c7888d371ac51a961bc8df48d3b0e04716467787023eca14cc5d906460a6231cc43301da11422d6c29d1a6e04ca227c5ad0b5e113a2ddc0a9034915661c4914d18d10abe2f382ae85d7179c17582b0824b04947ca4135822604d228dc113086603b423386a50269143e2eb829b0d9e19ec38b8769089e16bc31c45038c563912201c3e707a50dae20c913485230944317846084c305c40d488588473193486d42259d82089434e422f85860b04148828f045e100c20e841b05020922117c22f026e10c413083f3136108be13089b1045e281c02389f71c2e287411c8a1505820b14147829301a2033c4e189d700763a6c03189ed0a36441c34a816d1c6909861178a07051e09844f98a2e84c308e450a822f140e09844e1836b00a2277c4fb8d850d1a340c5118b9f14510dae11c854b00f208bc50382c3056e08d47ed4261845e281c88b822f201a281a11cc22f140e098489282b7058608d411c824b145e1c6c4d88055026e0a3c12b825513860dac8be8d9b04f63954069904886d728d429885a11e2509861178a07074e04dc2e585bb05860adc1498a1b0e9a0fbc889876303f61562117c36b045e09846928ffe84c32874117850f0d2a098450a88f513ae018c28d89f684c30dac281854b04c2092c1d787368a070dac16185cb0a0608bc0ef85bb145e447447a80cf142a13ac26988971171143e117826104961a2436e89d711ea28540208677145e3d6428746778d120984125854b0ced1b76344836b04c2092c16182c1016a0a0488f8677a2a6270c1b5822f04c2092c42e87368a373a84514436b845e0dac47a89d700921b744e1803904c2092c148828f01461a1c6678da71c2e09ac33b436b83be0dac09b85cb0b760b0c15b823109d617044bf436b845e077c2e585bb05860adc1b583e9046213fc28d46dd845e04dc20d859581a20fcc218450f8146270a273c971229a25d2117c1df04c2172c2dd912b0a1e139c275856907da0b0c15b822f0b2a17042dd85cb05860adc11789b1026e171c16082c51e76277c0658cbf13ee0e740a2812d12e2234a2e0c5bb056e35622cac1370b9616ec16182b70ab313fc6ac88ba8a1f0b0c0ef82b7045e04dc2dd850f09a628541f68d5912fd146e09b85bb056e356428d450fa2560b0c0ef82b7045e0b04147828d125624a42878a2f22361564507450f8586077c15b822f225604dc49f85c103b2168451a85a7051e24ac4d88261052244b46d386dd04b6250c4e185951b3e22b428745c1851a24a4147892b05820adc18a8559862e0e54497426183be04dc2e585bb05860adc1189119145e139c2688559225624fc2d082608ab3446451784d103be16ec2e584e7056e0b0c11881371fde15644e184ff04a20fa44a989270a52253a2acc5bb056e077c16182310b9644642738137145e13447f783f31386143c128895284c3219451a4137826e092c88c8261026e092c2e585bb05860adc5178251140e08e411a804713ea444c47a84e484c3098409b824b1386281c806911284c304dc1259119145e04dc125824f03b2270c8898bd9019a27b45048d0f226e26c450a89df07be288c35189f68473172c2dd8291051a0804101805509c905461f683be826f22640a88559026e270c11c88f522163d6439b423982a2156409b89c31eb2054444c8559026e270c2e089b10b3e28bc8068a0700661d1450a89fb07b6287411c826113bd1d160a888990ab204dc4e1900d140e28bc51a859f0b960b0c88780710a0622fa2e0c5c10e3628ba2e0c5bb05860adc8948d25046a35644588a068ab328d42dd82c3056e0a3c2988a2f13e644646928d590462159421486fa826f22640a8859f0b9616ec16182b7051e22ac45988f5026e156451789f31a4a356411884eb07e61bea09bc8f5142a00ec16182c1056e1704146873f0e8a1bbc34883b9014e11140b6813713fe277a459c9b11156054444c859f05860adc69282351166281c89588e311cb0f9c89748e3946a287444b83dd200122fe70190eb142a287445bc3e1225d22ce51a88b3145e380c2ac8a150e76015437b901520622872459c02f224228541ef8e7e915722640a885bb05860adc147871b145e34946ac88ab046a22c44f98a069163132c37d84d3115b0fb450a48ab91ea448c8938a1487ef00bc1fb80a28e37132c16182b709a2133c5038a150e9a08d438d489985860b040a8828102a2447c2d54897946a13cc50e4737946a28545178ec714390fde6fc8dfe84c3281c50a90b7144505461fb8f59145e22641fb859f112e033421682b705820e742dd8d59058608d42e38291058a) (ReplayFast.packedGroup 6 0xbd436345af874e0eac42285bb106e174c2b48a15143216ba302c38901960eac302866d0cc616ec41a88490ad217fc30c86bf1fc60b0465f48198bfe18646e348179006141c3fe472f9072142440a47138e261cbc40647138a121c4a3b4c8090a1220723b0c0ed17591d7e2d487568eb744cc58547599026205432d881a8eaf0e9c1d48c7309e631aa33dc67b0f991cc61d683a7005200747a087198bc613aa389c50710251b9e1d483ad09f60e9c5218a4509e6169441e42ff8052007417f46e1908a20f4365c5150f9114ee1d683a707563d3c275853a8d8f101c6998d590bc615aa353c6191a8919e633c88408d27204c28a880e8cf71efc33487ca8cf320fc33487fe8c8f1fdc4098669102918362e98849108a198c40045bb8b76211c42286691001174e2e986650cda2132303c6070cca19ac42746079092197c42345d3900e198440145cf80fa1e622ddc5bb100a199c40145bb8cda19ac42545af8d7e18647f1455983623a6225ec40711f227ba258c0630df912a6017869288f3143428887ca88cf149c3e3444f8a524092212cd610f7d0fd61a1824687e33adc3fc4393906a1f14293883686cf142c4074319880e0c621aac01d015e0d2c05641e9802207a2194c5e909c90a4e008800d199a333c149432784520f7c81d42c9857a0b2218fc18f1f450c660148246862f14e420d87688627063486742ffa03e3d02149c1a907e9038e14980e31fc507fe2488fc6837707fc0dd8189031a061456a42fd926e34d42cb42e99eaa10d2171c017003211a4221840107a10b8616384ff1a990b6e085890320450ab64f88747088a132c84284a8855709e42a2824904860c14134414387e201241de814308ae114c6e984011d9e0c4465d89a2853f307c6c2429b85e6245a138c177110a2c3a10dc2ed1af108360eb8255053d07fe3ab81bb1596064c57c41f98bc613920e0cacd030e2c3a0ddc1bb231624bc58c41bb8eae2bca070c06701c1055e1bb8375019104d608883670da504ce21981350e261142081d1890bce25742f289770bc226543048489026625a40818315063a12c44af41338bce257424488d50bca25dc07682850bc6260c2f0899502663cbc36486cf0cf61c6438b81ba8207040c4aa85e712ba0a142f18983132a175c46a80ed05b20a6c36486cf0cf61c6438b8157037711d446a85d7102e20644bc85fb0866044c30384671f5e12f420684911cd212e20abc7190bce257416c82850b6e250c4c4847512f217ec398836f078a083427f413382ae071c099847d12ed04ce69d895d05b2177c2d681330d4e1b2c6b18f2f063e0c5c4ca895112be17846a88d81127615a40f2898282af044408a88d508f225e2081c37505e20e7207fc99302ae257408180ff03820cfc4af8357132a25a4334836305b634a43ac4157820603fc4b4899306a206ec4c781570ab1040e4c9810312ba06ec4c785270a32143449d898313120b9c0fe821b046106ee21788ae8207264c07f8901020626544b4866905c206ec4bb84a1065106ee33485cf05b60b843ad86cb053603a423f88d48207264c081898f02af14640ab85e91305055e29385190a1a24ec4c1898903f615a46c14103920203fc4c9896905c2040c4ae81bb12ee11fc0ab847f08de23544bc8113127d06ee4c9896901fe24040e08567020625742e982e1120a1b3c38b834112be1b2436c836305fa06ec17f85af01de096c12a844f02fe18fc2f489830ba62c1c22841c181fe07620ddc60d0c3e0bfc4af41038ace206c2f68353084903fe4b48993062a03fc4ca810312020c64190895f12ba187c2f681bb0382263a0ddc32112ba254c293893a82af072446a4103932625a407f8995062a040c1aa895d062e257c30f81571306351c28c898e82af15a43234103932625a418a80ff132a2354081895f062e25740ab80ff132a2354081895f062e257418a81bb0b7622ba0ddc95312760a8c29085271306263c2b1899e82af254c49d89471325040e18a80ff132a06ec11d8f6512aa248c081895d12a6055c49d41bb8cda19142b3898e82070b6c0e3836505c21d84373839281ff0c541708669064e0c8c18d890112ba257c07f88d502ae24ec17382ab03f2040c15689770b6a0b8c189875f124619e40dd4157862a0b8429089830be207fc77682b3057a0ae4081897705c61d643b086c70dce055a0ddc111038e34fa0abc6e106ca083c1c981c71246055c0dd80b504e103fe17480ff1dda0aac4c185211275254e1a9895a855707e415549479dda14844c144258c82109430d46e184762552310c4cf185d16161cd825b06f20e74176894719ce10b43528d1d0dc218842c785851bba008c00e809301a5251e3708379073a0af41cd834b066a251c65f494f9abe05dc57a816f15c9251e2c78623037e05a40128da6928717e44a1494585e235e24a1c21306dd24fe2e98d38926f165c111859a925f061c0c68ace925700e412680a29253087c27f83ad0055249e80e84b8923312540c0824f210a129a48bc2170ced244e15290a511f5243e1f584f71ff905de0bb8a0c921b180c30083ce92130af415c81c2920b03bc14d49039fae041a47fc19d201123f619d824691f7098c08d48f98c7618f46e348f587f6155a475c4910c5e128a474c1db04e640fa308c2c7057208d22b6c56f0ada18ac26591788b63))) (q (q (ReplayFast.packedGroup 6 0xcf631c85dd0aa5021e19e848b02da0e9c1d580870bd61cc422e433d83c61912103c1e502da078c065801d004e195c10385af0c3e0cf45ae810d0aa5081e06583390cae174c0f2816d03c60e9c00e802710062004403865b100a187c19e8b5d0fbe04343fc80ef0c8a35541a082070ffa12043e846558fde0e9c0a48bf68c831014013865702d116be2d786690cc6213a31cc1e3067a122c32245df8bfe186409b8dc68bbb07940b687308ba310bc056455383c619140f2816d074e00742a981e30c8a07940b68405004e3d122e7c3a702da00742a9d00f129d13b641380ef0fd90cf62f6861f067a1902245c40700520d4c1234087904605b400e80270fd2043407780868903079c5d64087874e2f0c0b68405004e05a4043447181de2f0a0fcc3ad074e07e21fac42f0f090d46334835086ab10bc3be42078ffa0eb4014801d0752081c6b085070ffd07960f282f9874e032c0f18d2c83cb101c0f282f903c619141ab802907e907960f28350840b289c102435181960ce42dd82ff885e1e1a00fc38d003d079617c835505fe154c0f28351204507962a987eb03ca182c0f184ed10720e9c00e80270bca209423887990ba20b6c07684d1178911c61d683a90916358440a8509108107963f581e309da20e42ee87cd03ca12241d383ab0f32174423885e508ba20bc07381130902173c79a45d18f320e9c00e8027104a0b6c3b044ed875a0e9c276455383c60eb41d381f903be20e469d87eb0bba11f441284890f320a74367871708ea18e441742ff805200742a982ff1a7608222a9c2f903c60eb41d385d10aa613b62f184ec8ba3101c01488fd2045154e1aa88390faa078c20383a700521fac0f38c530aa6211c121865510821214397435585f2078c20380290c8a178431f861f06ae091a17cc2f90f3e0d543d68489004e007423e8107055e17f414685e71b8e22c417542f986aa1eb419c87a303c60e9c00e83ab004e0a5416a85d10f16041436387af0c8a178418a845d0c7e3cdc3d3861f0f62177c6b187a105f21b22363c29506aa1eb419c87a303c6032c1d683a7075618ac32f89110f620d6c6388d2f0c5e17945e180ed0f4d17461aa84890f590d5619c87a303c6032c014801d0046009c33486630cda1ebc3d887ab0c8a3cdc66a86191aaa0c542f585ed0f3a1ea43d3879f0ba21e2c243851f0f490d1642288490cb6211a19cc39b080e00a48a881e3074e1b2c363839b06aa032c20383450ef21b9c6f38a0b06660ce43ab434586aa10140138345066a0d340b48757874e007401387850f0e1ddc32d894f0f1204141778d788e630074013810508fe0432365c39b0d960d2c1d391890bca10143638355004e0cd40b4801d1a7604344a787768d9746242f18d3b0d8e0e6c1aa81e3074e00a400e82090d961b9e8a48b0a8d971b1c3bc44fb875a0ea427d46c78736101c01491510d8d15e63e688150a4620e21c9c57907251b1e36381e3080e0e9c01491550d9610bc370861304851b861d683a905760bb427f86e08d9734ec1788d3306be0dcc1ce46c783c60e9c8aa86c7085e1eaa363c1e3074e45540138405066a05a41a68345003a10bc42387e70d8e04143ca894f01d240245d68bc5073e134441a46c781961224673884506f2196c42446bf880e00a412e82468cab0eb41d4858b1971181606583a90b7634f43ff83c708ea1fea2e7c5cf102918061a990aa8b5f213432f884a8ac731741c68c128a770ce41a6824685c312f417087cc897b1f241768800872f407c39842e18cce1f2a0f1c3ad075212f4170853b0b5e159c2b181e3072e1804290851f101e35843e041e3875a0e9c014801d075220fc41b87d31ac21f2c10281e31885180621482e089f7162427d4425875a0ea421287fe872f158c09b80cb075a0ea4419860109f613fc2c488f905760b1c41d83970cc61ff22d7c53b05c212f41d683a90c0a16bc32a46a78a4614ac41b4655907e14ac214880e8c0b14ec17084bd0196181441f867910821f1c32d82ed1af2210a302c3ad0752181427d4609875a0ea44198d610f8918161d683a91ac216243e587cd0cb61f3a29dc2e1075a0ea429d85af8b5213ea29dc4bd1a761f941d3801d004e122423e87930216207c0768bb085c312f40658407075a0e9c1ff83a90d9614ec2d28a1518e60b8436382bb05e2182427f8dc70b2e1ffc30c866b10810b861d380cb0a76285436584bd075a0ea417085bb0ba623e435384671ac215e42d787fc88cf20fc28c883285c30e9c065853b0b4a31cc17084bd075a0ea41ce82bb05da13fc233883e85c3101c1d683ff07520b8229dc4bd075a0ea441e8d6109fe0aec16386c70af216bc1ce8800897b1d7c29d88850c0a032c3af86cb0a76221423c84f1080e0e9c1ff86550a1a28543ab8803106e35342cc82ed072e085c25e81fb04611956065875f0d9614ec442847909e220d442288010a260bb440886550d7e0b0c6ab46558196101c1d383ff0ade211c0fd865b1e9208c442482c7042e1952365c40707fe3e1c37346bf8ad21afc1ff88f916e511e623c86cb10892216363888505e2200428887be8a771d7c06588af0bfa34ec2e086c7110a182429d88d51246144433587c50ad21f32491c7c90a2e245e242881091ab141428587c8915f1d7c2d786058a0e141442245af8712032c30285ae910b) (ReplayFast.packedGroup 6 0x78406586671022032c333811501d2040c0fc837902220e7429584bc83f32134333884883c3040c08a80e901960eb41d481e10436358442687590a26210a0f0c10303c213ec0fc87cb0f82144c3e341f989f61a4c27d852b0a2e20fa0f0c10301d2032c42687590a561f3a081c48508fa0454074808707520784108810303ca209c3f6901f1a7a11d424487cf108620c43cd82d7042507864a2811483931e043be83b10efd045608a811103c21f7c0e484850fed072608881c908ea1fec23e87f9010e0ec43fe901f0c0a1efc24482d70f1a01f428d41c988fa1fe40e48086822b044440180cb01d2201c2dd8429022a191a0f1c1b517ad078669d8111019616ec074880703c217c427d88170cf107862ff828d1b8e16ec40184fb0cf2205c1d38f4903fa145433d411589f607e2089c56503f60e7a074c1110196044c0f1865b10060a1c065865b022a0dcc3f48029003a009c1cd839d066a0cdc17682ef0fa61eb43e582010f2e04140f080e917550456065865b0fd2183c2fb8407080a00a401387f306da0e6c18c834b0f5a05a408a87cb05da184c124411585920c742ec828505ae0abc3ee820f053a0e741bb87bb0602052436d8bd70d9a0ad40e28905022a1e5c411847310590a7614282b905de1e5c074902d0d920dbc14e42af85ae0c741ba861305de1e5c074902d0d921b64180829d837e1eea143c1130222032c0f1865b1006101c01482e50c260924103c2e506e60ccc1cc41e38226032c32581e305fe0d120f1c6610cba212a089c64b0196078c089847d040e084414387eb0533021c1d48475090a122441788150f320ec416c8839203e34f43e682131081084623e828d04210a1e065865d022611f4103808707521f9c23a8485091220ac408879501de0b6480f8d3d0f9220f4109c07d078e146a103c8250cba2082089c485026a081c0898814840f04dc0f1864b040e11f41088489026a1f8c242847d003a009c085847d103a1e4407682d9101a021c23a8829042618241e383df0a35084e1d3801d00460ea4113809314d1081e2428207042611f41d683a90a461f0c6b08509103d084e23e8808840f183c2fb8206842317f42038405003a009c24485e71b8e18a41b983331c0e041c1574207810e0ec42ea84891a7611d43c787e1101610cc14284d3099a3dd414e41e38222021c06588050cba11f440087f9039304d424287fd07621fda088c08701960444325865f0b5e181c242847d026a205441283b11071044608881c91096032c1c481e30c8e081c295867a840f212c0658647075a0ea46b081f98a2619e20f1c1c901960e2421485ba839304441d481c9203e34f409a87cd1082144442341c9822220e40438485102a0ec423e8824822720e404383d7076220942f2860b0af1044608881e3010e11f408981c9090a07941c1858f0cb1072608980cb0cd6021c07789168227032c33583ad07560ea480f85e31a7a122409a860710421f243ca883d08ea34bc2eb82dd0bf2084441587f102260a1c1b1831b0da61b246b18d3b0fcd04460f180cb010e044423e81c903f2181c242813503c907e6065866b010e101c1ff83a9130e12140fc8d3d026a16620fcc1f910221f04406858906cd07e6077858903f20ec43e28517106507e63b4881e8393021c80f848503ca07242da860a83cb206c41d83b1104d04d60f283968223078c1c48087075a0ea409a848503f2092c19283970c3a11f41038d3b1ac21224190855518ca0d6419c87d70f6a203c3f0878f0bf2084c16a81e702220a62190c81d0fb21edc41987e30f220d942fc8213050a0b54797811119c1081e09a81f90496078c1cb861d064a12141c48087091234ec23e82070aaa31941ac832106730ec432b88268643206c3e084fb06cd081e40e87b70f221f143f181c7022207842d6413583c6032c33583ad0756181c3ed87b908fa11d41b28821105617ec1038835203e178c3e484891a5e0b7410787950fe2071c143831b026a0e3a103c0cb0cd6021c1d8891683f3078c242835508fa021c21787790efe0ec43c081e58aca07e20f1c0cb0cd2032c1c4820683930e1465f40ef906a0ec4410408781960e9c0f181e5010e07241a08351067a31c4077884f0c5e2f0c23e84ec81df032c19e80ef074e07940b6835106820ce432f87eb06420fd43cc80e9177e0d6c18485ce87eb122404340ef83ca021c19e835106820ce40f180cb074e20143ef8c710c5e2f0c07480ef0f1a120c3fc4351868217720e4c0871a76021c0f2816d003a009c0e4810d090604120e4c33906a207243ef8805010e07940b681e301960eb41d383ab12220d6c69785e50ff212842384351810e0be62f085c11031072617c81e502da00741a08027010e0724241810d074e1fac412832101de2efc32085ce83930be40f2816d068200740138105074e1e643f581c901d22e821a0cd3b010f0ce40658341010e081e1fa85ba810f0794103808706830cf41a0835101950d061a0802703ca05b4202820702d20ce40f180cb075a0e9c21285bb100a31c427d862f0cf219543d98385197e16d42728816884b0ce44018341045e20642f487fd0a42141c2124341804e07940b68405040e05a419c80cb074e174c1a088010902122c2ee894e8917032c19c83411006201c32d8639100912060f2816d003a17421a0c0cb0b5e)) (q (ReplayFast.packedGroup 6 0xeae1148c4a875321ec43c851910f90c9601a8efd076d0c161638d351a99083612981d8824f3de40ec411783ae00aa06dc2a500a2075c2a282551bce08344d08a41060a3e5c1928e0b01b6045c0928126874f18cc632408b84b21d244f9808b1d190e667b686f8872f14fc12e8fdc872b0974631439389960aba1c7c01b07790e2668190f50ad50cbe17d832e86f30654867432f852e0cba1bbcbd918c50dd62a082c886e7320c68b8c4685670acc22b85f11f710dbe82c81a086870d0c2d8436d84be14fc675917486cf123c164436584c63d1a1b1c54514150d5621182f8803f007c0654011802243721a9c637009e27c41df8445099637ec6b743518c6e36a21a7c30918c50486127818502410d2e0968c4e868b006478343418a7e33ca198c18d06623c9219ec18d1e490cde0c68914866b06340ba8a768667027478643298616091a193c2d70939038609f8bd4803b00740704325803a1a72092c01d0249085600e8214822f007408b4319803a1dba180c01d22ed0bfe00e853685f300746d842e1803a362a16bc01d0c350b5600e8cfa85930074205402b803a00aa160c44d09490a663948246843b091c1c0821c850b096c8af42498a7e22ea0bcc179029900ce0198326847b065470242078a7e09220fec353205507863508e3a839338746e94171a0aa3ffc3a68e1920d211cc1f24169892a1d4a0a4c25b1a1d04e631b891882430a5c71d90dc81f3007406e804b02ce3b540e1823d024103d632f8663118d001607c800501e904d603184110d5e001474d411585ce07f47a64111803a37d48c28cbe8207123c8be40ef81de05c46bb40ef9af62f5a074c06b083e0fac1e8408788320f841e8913b079d01a61f38faa805308a46244027849e076200ec01d010d008e0c58558803b03bc08a801d08fa11ec0e4401d81d204d401486d1039210b401480e906f20074011802707521b441ca82bb05da0782014c407005200740138103022204e403491510219040e074837901de101400e80270292040c41282850fd6081c7038169016603ec3d74285820603bc14c828502690ade2d08c8481d303bc074428588560722088c01d004e3672077c0ef026a072421682b702220eb41d482e11ac20e4a088c3ad074e0ca2077c28505f204d4203801d00460ffc1d480cb05fe10ac244847d08ea04440778d3d203e165c04982c105921efc3c688010ff61ffc03e8577097d0b26332883d0a2e1f22160c7cf0a2e210a15bc135080e00a4215842f0392178415b80cb08fa0b0440c82c905e203bc2b48246859304d42158d3303910b0609a842b03920adc2f085c70d7e190a15bc28f0c3e17f42f08dc683cb0d341cd41e192520782077c11107e203bc33281e4851b066c87f41c9851a07241d683a7019603a42f482c90c1a0adc16082ed073a0e6c16588f909c90b060e480cb0592183414680e90bd20eb41d384eb09ca15a47a7820713e50ade15b82c107390b2614681c901d217a419e428d82220eb41d486a70e260b5c3048d610a3e1f2a0e4c2c906020b542ff8407074e0eac30c828d039217ac5ae8643068211720e4c0cb06320c0416a811101de19b40e44319864a0c62146c3ad07560a3218cc3010392200c18c8379056e0e72180c2c9045e0c02192c2d502220eb41d4852b0a26149419287c885930b541648110864b358441e42c982060c920a4c10306f2406c19a8ce705921ebc32087f50f3205240df87bc864b211c292884a85ab044409b810305aa13ec18088410a26212a16ac10302220b54425851f10710b5609a82d50b0a101c0148d2704850b5609b8111022a0c6418081c90a560b52180c5e910310b5627d82d682230bfc40883010222204c1d683a90a1a3584407411186020bd40888d331029044617f830102222044407862b05aa141440643018602040c40a43018602204c17f8811080e00a406582f9103619943fb82f10c261b7412443018f820bfc293881085ff10bc09a41c9868a208a09ac325039204d43bf8325026e0bfc2f58819066e225406541c988fa072209ac337064a032c180813506650c061808324868b204c1d888368667221c19282ff0bd20cca19ec3ad12390c96065832505fe1dec3c1833d0cda0be43c243419ab61cc219ec0cb064a1dec3c186650f110a3614685ed0b990ce61ab8d46866f0c943bd43338bbe1e22192c2ff080e00a429d839a86430d3c1cd43198bd62062180c445060107260438135090a0722180c087085207220f0c1e108f21f1a17fc1030f0d0b86170884505c220f4283883485c3119c282850d106d0b7615e8fbc85b30dec4f942d78e261824407851f107d03a608180e9109d0b5620383ad074e0b542f181fb0ade139216ac3ad074e1c620f0c1e108f2149c41e4211807a0842149c17105250ad601a8fb6841f19941074201806e0802157c03b076d0a7620f890e850f106420142858bc2462210dc41f0ed5040e3158102842709748664211849a127a0f7c3dd03dd083e2cf89a48403094c85141f9874633920e2c18d144104461d683a91ac1040e0888429020608020a4c1c502922f5a081c0cb0cce0454074810303f20de4370839c8403045406580e9020607e41bc839d05760bb40f0c3ad075211e427f883e8223040c08a80e90222032c0f081f906f208044098845073a0bb429482e08403) (ReplayFast.packedGroup 6 0x1b3e5f581af19011b367058478859703740cc83092212252416882cb220d02e602d8417017209ac3a48cfd18091ad612b86b48d9733247f846c99bae14ca363c1b107151afe42b842f11ad1af6123859104811ad624c849b1fc63c7a357c449192d16b67548d1883cf061c29885a30c5e3b8c39287210b1a1a84859855703ce00121bdc53f04b227cc3a481d71d1e0dec2d646a78bca0832100c0cb04022eda34ec06322c11a4e29f825f19d627aa233c19308cd17767f285dc83d309340f440f9832e03e233dc0391b2502de20a80b681c7093c0714643863e31222e3c3e10c8510062048400887f171c21f467988363c12196c18d0659119e01f846683d300dc0f44143a23e050a336c20d1b4919ae16b863e8cd3311c6368d9f1539196633e8c828cab36348544653980a43bc60a417782da3fdc0bb464784a6029a0d4c1a917d9190e20c83d3208a005c75e46418856263a31cc549131d0b3616684fd1ef518c60d88630840b075c102463183522ba2008c69f0d7a004200ec76313e60c3c00e45178a2e3e2a316cbd31d0e32ba2e9c1d90ba6032a314c24f089a064c0714625827a08522e2c4d50b890d66194830b0a32076c4de83588237046c8348fea8c3f3fd45bf461d80fa21422d6c5ad1ce5045e02c81168c2b097c30a461b84ba185230cc53f04ba3f9408685dc8c2b14fc0108075048e3a3481f450d8a7e45ea19ac25913e61d2472f850d11d20dec4ab418183022a9c543817314f506060c083351501184e5ec8a74821b04341848f7e85ff03bc76142a380a21d2428682a305fd06160c28a208b9b0a9c2e643338e3e125477f833287cb01441f2460f84a23122306c24b20bd108e12984228c170a546d74609859a3f42303c1e3206d181622381d884e309c48174181831a06045eb4603845230122ffc6890d5a3f8478c42e389ba135c00d82e3065217320b4c1a902d117ee48685f789ba17da2fcc1bb034a21a22fbce79075917b6129823c891706342a9805e88431084038846b0915003e248800e8bcf11dc7d545e59416177e20490168bbb446c12e853f072e0c24123802503b6077414089bd05960ae41c0909f0c7a435c2b845d9892a05d4160456f8a7e097c1a0856f099618ac83883b881c718dc26a8ef701c61bcc1fd8c0881c73d5477b401d83ae27cc0238311003a038c1168e5e81fb03f4015423d9b220fec11e41e1806e07822eac763061e03922e9c6310c66320a2e8c4d31d0d173e29f825d1d1d17167e284348b831d2416c90208a230f44801851088b7133c17442a7854e116a29ac5171cbd0e2e78480a486e3374466f406197b2076202fc41509223f4c02f871d0a62003a02fc1b109223f4c0c6871d0e4e333c385800f0d723a8402f80bb097214d40e680611e720dc41c542e18e3a07d2162c5a11e8504ee116813a816f078c05b42c3858a0b0c03b82e08b773d6c3918e508b631a2c37789e88b5f105424f454d8d0e1a3430a8d030a9a410224fc02f093d16b615d82808b372f2c06e8bf8847b06547f3823c8b1f16e48b9458980c612da2c2c02f1f8107860c781e08af310540114577a0ee1a1c6d94019804a00622b9c4d1099e3142008c01121bd15a61f18faa8ab3105c75f45538362413c7538a208a9328ec3298623059112fe84f8025087d115625f81890d690dfe319845483e70dfc71581f28a7724ac68283788a6f3e9480e90c68a27144c6a583a88a4f25944c58663131d147629f82590add146e4c5898f0cb6263228bc74909270b644394401880245c2205c493081503be04f80ee887f171428b4125851e10fa00cc019024901ee204807a8533102414c43298a920ca228cd0bb1165112e2fd844a86870d0c6f7450f8bee143a28bc5bd134511560ca8e4481bf115406f44438b6e170c32142bf857e0b3c11a4441916a110a21fc62708821732092c43f0249140617282028437140437d4125824a11b209dc41f00d60a0c1f5821b0275144e28985170cd619b446345179146199c4524073921a01cc77882d280f7189c03d451590be219c331886a87530ea428a866d0cca232228ac8c10cc62312289c8c3118219a4450451181ca00aa21dc41f0a123c0207ac8cb01ea10ec4514385870a044222dc45b021109fe0dc827e8507180c14143a99142228c33088a686470ea410cc2190a4e147445e431b91261c1c18d8323112114360eb8259041114261c283810b35139e22a8fe2841f25c4273896b041e199c4b94331852e0cc2283c4d3058114160c382c089f704b402d914689db076414b8b32871b064c2b9432d8c6607141c681a721e20cb225fc1b10312288225ec193219d12860c0876c893f016c011448b90ca0312241c0d500551206035918088f301141f2447184ba3f32160c4350e460b02174c44d05d107a614b818f03d10c7e12681d884233d241828cbf05f9078614b831f04220784345432984ba0ca210ac215046105fe24a817f1edd119e226829703d307a407b445d93ba032a212c7490d363c720f1c1b103c5108e01b90a0881718b4253440789961892202c11f1e322f5a201c3d90981043680b8897061a116c08643ff84c60a946e543f59e921b9424e85b909d507f60fe856a821b16e4153849d01ba066408643f18dca0b221f2c0dd005506ce06881b2878f03448b443b18856262a1d6ced10591))))) (q (q (q (ReplayFast.packedGroup 6 0x101c29c841b059216a47c3822f0d6a1daa0f8c0ed0276101c21a8c81006a07c20dac7371ce2092c375839319dd04ee09d81b501da2ed45ce8f630d0e0e245db41b5827606d409d8a64836b03b42d4841b07e61e0c566413b81da16a429c813b036a305c0768d850d0e32041c4c41b0a7206c41b380ba836b11347438f4b0322132c1c4868c827703b409d81b519b2101c0688a9d14fe10d6226803f0b52128a203caf1161e03b420d85a90a72061c2038ccf0e161dec5884407889a1bac38e8435080e12aa0dac3d707e60f9c5598a8520ba2ac209dc0ed083616a429c813b07ae0fcc73886eb1ca22a7209dc41b0b5214e466c813b01a20b24247856f036904ee20d85a90a7204ec2b7c3d91ce104ee375813b161d128e0c3856e836b1bac38e8a9d089a10d420384a281db06d45d880ed036a16ee6368c1309f631ba0dac1b5177206d42dd80ec8dcf130460b45bb8b7630f41ef8ed7195916ee1ef80350696306a2a7c62f0b4e1d7c2a7855e836b06d45db81b501da2e740ffce27209d06d60da80ed19023b6460c41b581da06d411f8e2500f219a45f583df0dcd06d607681ff051213ec1ef85bb036a41ca144c03503e2305a0ffc0ed161e113401a80ab07be07fa0dac1b5051116261ef8e948807016c1ef8d7283e30f7c1a540ed83e22a640f880ed153607c453281f1153e2a7453f844d0b1107c60f8840318e11e0e0688430880703b40f88c13080631ac031877f97621dde14f8c6e88070fcc58580d119ae167c6368c6f1fde092c342816d01a2032c4718d15229507c607681f108062e743bb8bb28ef710540d88491117e3c2a3bbc03b00c610443bb8bcf00462f423bbcfc3176917560318411176a008c5db440383e2100c60d854d8742305c60c8191089a3a1c7a584910a99100e07681f10806141663b8c79089a4512201c1f11d3e018c14f8403195907c607681f10a0a2ee406886851fde2ed4125816d07e6335c2cf80cb176e133c471450581da07c42828c830d0a05b43bb8c350baa30f23bbcc7b10e23222282c0ed03e2141460b868502da305460c85d587b23b9a282cfef0d0a406c06884cf1a2a28241cf801f113d07c656681f116422bf45928063089a12dc59341f195e200fc28284cf03e1141658f8063099e0f641db86eb199e3a8459141f1830e113421a85050de212446818ee3165504ee1ec8e5081db03b454c80ed0baa04ec0f88a6f152a174455c41f18baa03b409d8a65099e2a3c1288d69153903b62ea80ed20aa117c1f4877e81db175413c813b0baa415422f83e9198a03b45ce841f176e09f45da40ed899e1a941288d69182e060c791868f0d861a3435b8ef304a235a464081b1053e00340f880ed03951a962678e87188d185e62481af17c117562ea8a990baa2a842ea877b153917567968b0b1e5a0fa420f85d515b22c9c57e86a5164917567968777161d116e0d88b948277175409d8a9908b62a822a8ce871539116e532809f153e2a7430b84910742133c22d8d69086a154447386ea8f030f9c53f86a515391dfe20f8c130efb31bc13e8c6c827704ec82a4279a0aa117c1f4841f1836322413e8c82827711ac20f806b0506011c13c8e1702751dbe5db827d1739175620f85d50ede1df45338a550a8a37146f48db505f22abc135815d1d0a29e23bec41f07ce294c3be8a8b14de1a9455f477d883e1dfc5318a8d1b6a0be4317816d0ef91dfe1f3841f0efe29b4538903d1b6a18bc38e816d1e491dfe20f81870d4a2b0c31782f90efb123c22d477b94fe29940658187089a3b8c3bcc7210dde38ca3b7ca9d0bab107c023806b20aa0a0c3b787791e5a11ac4e385d48ef30fa420f87791e5a2b6459386a515f91de6796877796222bc456681c1099e1244160476f883e01ac1419055008e3cb423589cb0ba91a9681e8d8e8bab04ec13cc54504f217546cc4679883619b62d485390609165e352834d088604c211dc23b0cae0c5a271c4d3160503fe07f85270cca19844b34211883616a429c82110cf21472224c41b0b5214e42cb8d4d19a50c1617e83050221110631781fe867710441d1809b0daa14bc73842dd8b7242b2161ce011d790afe3178e4484eb169c4714271806a016c34880971b4a19b47618e970106092c0b68129044e3de45da836304e101ee12d8c2080ef151402782c304ae37140eb8de91b6a09d4313815d00f60cec6d7820905ba0afc26d84e3089201dc0928439087a11021d3c3a722b230fa38cc8ff0e311dae0198c048ed330ec6344761841a265c0ec475f8c5e169c2ab475997fe3a6c6524757884e0b223a9c41b05f11cc606988588e5f16a429c8cef06ae15aa394c41b0b5214e433c821104c63c9a292c8f311e2149447747238bd2130c2754327864e0b2233cc2fd060a334a05dc4150b52333c38580bb097209ac32586788d9b14e420d85a91f0e0eb43a645bf9dea32921c0c5f3059703740cc813d22120c241658b7f0b7e07745fa83810d990e9e8ac83a68e33095c0eb8db505f2065c14c419d833a4042147cc01026a329a06dc5451bce0a3c06d47179c160854049471397da08945db47079b1a3b8a373c74f06c60832370c41907d201ac836436f80861a14068836e8dbb062c0e046db81a22a7236cc25d0a7e3ffc27486d3a07e1b468a790208517066410ec53f04ba0c241cb821d0515) (q (ReplayFast.packedGroup 6 0x7c40ec415398da017e05d805f005216a406b80e702a609c463d415387e604fc022803b085e023c02c8c1518f215e463b40b7a1320fec3af405f8176054c014841b0b52035c15380b507b209944f48e9d016e1bac0b6805f199e1bdc66d8ef5147e09ac0d384f10c3d06d65f78c1b035e322205bc0630e6a27a43a786eb0496333c66d80b704d636ac6244153817600a406b85a900c6104401d810f1836320c0118c88821f0f6409f80b504ca3a540b6815301dd02ee05d82cb021e00a405d821882cb14e43948cef0ad61cbc832411d83123572087c165023a00a205dc1650052035c0878c6b0052035c05a8c6d1826032c63781350316124407085630175043e20d8539021d047629c841b07b206d2087c3a1021e305463c8c7704223f3a087c0b507b2043c73886570d0e3b0c0b680ef023a2dfa0b2c22f02ca07fc165c02918da31ac6098a990822127c63741ff82ca31c40b28c6b02ca00a460980b518da062c09a80d7027a31bc10686c682cb05940ff4271813e2a6c1ef8d091b3e1bd41388c4483ff00a406b81ff18f600a4153c411051f32246418aa1093e306a0ffc1ff043331dc60a8a9b0b5e31e20ffc41b016a0f644f482651d3a1bac10c80ee82cb035c01483a1083605940ff8c3519463d8c3438211194d07fe0b2841b016a07fc09e8c15041a3e6c34383a118ee31e4108c70b199e239c297877a83ff0bfc108868682cb106c01d841100c605940ff8c231d863a6434386f707b20cec1e484ad191107fe0b28063082200ec05a813d03fe0c0c0f18e9882cb0594132c20d2129059605a8265027b0fcc20d813f008a03742f2819900be04f40b28f870e2d09962d882fe845706645ea86248433017c738413598262f9c09a8c6c842331dc5f490d318f107fe61e828f19590596183850902c907f60b684451c8d06067be8f9c805300a406b81a903f900a601481fd182631c40ff818117ce31bc0ec8c6d1fa6128438e41ff982631c406b901301a2060450b8a1318de2a64636848b03b107f60148b0a83870f5c67e403380662f82020c5e91a8100a606b8029008206a624b81238a72106c22385a9035209940918f26835314e420d82c9088e16a41fa856b0247353c1934041808200a420d85a90a7201e405a82c901a633641b583d7090a0c14677856b0b2e048c580832307520506308811082472c4401a82191e5500a602081230052106c06b87190ed500a6091804101ae02d420d8029037a070c0d480d70e320e7c0a041c38836035c0ff8719209e1a5c341805b07be33f462540298246010420d80d7032e03740e18029035300cc38c8c58805306a4020812301ae065c06e81c318c601e4640818d1b6a0e7c11984cf005223820e1c0d70096016c82786950d2e1bb434183df1b9906a60918181833a035a0a0c02900f208cc2b981a91235048e5788b110082413c34a86ed01bd041e1d08dce81bf3424589405f833244242048d231daa070c4f282d102460a9c06f85408083017c2d4841b0082165453f841b01ae125c2d48595088e060454f80d7088e14e420d82c9091e007c05d404180be294c57880d7027e0102076c5a919de351479340bb836202ec6fe40e1827e011420d85390b523e1c06e819917aa0b240a085f3020a44242008dd7098607f46774041883616a429c80d716222c3c06581b109220b2405d86b30dd61c740e281d900822b8c0ba84a70c563c9c2b5826307e9010602280dd01c206640838b03088a010427183b880bf03b41088a7f04222a8402f821101ae2a7454f8a7502ea06740ec88ad1fa5017e1088aa101ae02d410881970096404c11580f9091e1b6c54f89af136606c45ec81d906a2017c39386b90389084606b841b07e603443428fef1e5a1e0c802913702da0ce480d824b0b3e044c1088c831836319400f894d0c6632ac1ec8dde842302d406b9013037a44dc20d821105960cf41d38c33099e0f644c0433d81ae078c38c84f5124a238c3b442cb816a06f461b8c311842078c1ec8c3b1241084600f84cf113d03b652980ed15e107c609f819902a70a9c16540ed96262c440768b0f15c605d43b6813b8e3a0e9406540ed96262c4406b80ed161e06c420a81d91fa61c74667870b135a117c0748ef5161903b606e813f008a02d40cc838081af035c5d880ed01ae16ea076c0d7176204ec06b8c1301da106c06b86a9006e14e40a98f4b0d0e0e2465082c9091e39142d4862b0c660e54793415381ae31b209dc0d702a604ec1f983e71555054e06b80ed083616a429c841100c604ec1eb83f3021e2abc5418aad0c963a840d88491124d04ee06b80ed19b204ec0688a9882772c2c06bc13b02a6027c06b807901da106c2d48539016a034c1b5821119de092c6d2868722ce2f2420a8bc7093e2e8a0a9c0d7176e035c09d803500b601e407685390b52106c7c380b502a60f9c1b580d3059207c40de860703c61a5434b86ed0d060f7c6f0891e83e30f7c01a822f173a1ad479582291755054e5da83df176614e420d80350b5239c4375871d076e132c677856b0c562b341338b9d067a076206bc13b01ae03b404f805b00f202d40698cd907ae35cc37340d7872604ec07681f117ae035c203815307be420a0a9c53908360b2406b8c3702f21c540a98c2102da0bec1338f80880f2f5c57d80fb0e290e4e0f8813b01da) (ReplayFast.packedGroup 6 0x3914076c62f019502a605280610052009c0298e19088a415c5ce40a5982e0186014802700a60fb405280ed00c22edc01b8f4b02061a1c3458445199e33343418e19077a2a7c02a80a8820700a40818f7080c303b40528027013e00a41f6841b016a05340698cd9086204dc6448053176e0fb420d8f4b0d1e1a342c68d0300c20eec265816f816e032a0a6c02900a6106c3a68e19045611142298457029a2f445268a4b0a820d9c7b8414d8052014c0a68f4b176d05360148e19088a1a346818ee3019503b664080a5804e00a41f6841b082a02948a284451c320ef401680231e3209c434340a58052009c02980a5176a00dc14f800b0bea2faa052c027013e00a41f680b5014a03b40698cd9190503b605280290e9a08ac64140a58362105401481a31aba02941c58687199e3a8402c8c77153a106c1f6890d1c3243942298457053a375c2a140bb94c62a3401b82be8153016c09683f900fe08a45f1407b94da05a453e40678a723e1c1d64061888a114c22b84a51dc6123c5278374804f00a40298067004e05b40b7868520c601845eb807b02f62e7203dcc37174a2a1c0bc807a80c3305c5ce819300c1009e033816f183200a41f68053004e02ec5eb80a9151a05345d440a98052014c0138bd707da02ec05481e301da1c744f88453088a106c47584ab0c6605cc0d081ff03b106860a68ba682e72a2c0ff8a8081db333c6668e311f4a298a054cc37174a053454340279832032c05a802907da305c0b9841b004e06840cd8c1b0a72336473380a9093603b20d0c3ed13e2114c3a3804f0836442483181cf0836115c229805307da280c2a082c91bae37dc7df847d0dfd009e01483ed13e2114c22b8c17092206840cd862f083608bc4fc85410592126c3578c050b4e009c15641a180520fb460b87470996418c125827482e70fb43a384cb13e2013c029841b0d0a06cc3c180d11fde017c2cf846f08fe092c80d8e21012a409c0fd821509de0ae44848cbf0196238c5d38c651f62303414b84ae82df2bc4033c02900a60fb403381a1039202ec0b7818702ea2e5a0b7c16f02da418c0e88b9b02e6096c5e041d1844a2faa0b7ca6b02de29ea0e4c05301f50686033802900a60fb40d081c9017607443898a9e83a300a41f680530176106c0e841ff8a7216a413383271e4d07461f68278839300a40298067034202d40de8631033e07440e48b1083a302d439841c980520fb420d8e19088a08420d0c0670052014c1f68b0f017607fc55b8bfb044a2f3205dc04f08361a140d980d10342402c89f83f10391019e014805300ce02ec0e88187031a0ddc56b41d1964624d41bb40bb816a019c0b691090052014c1f6841b0176061c0c681c10d0a27c43a3844508a607445ec8c6513c617da0e8ca65209e1a5438f88eb220902ee03380bb161d073e2fd867882fb26ec0be40bb805205b434281b100a62a7482786990d6e2f6400f80bb039d019e01483ed00ce08f41328b1100520fb402981d107da1d1c20d8c890a7216a47c3822f0759074601489f1088a032c77187270d722a7c5ec801f03a204b45db42658052106c132827993e211147248ec50e3a09c681e8f8484cb06c4014841b016a034c1088445077a0154119894110da216c0ac917c847b00a402983ed08361d3470c822b047a2c443c180d10d0a3fbc02f847f012a406c19c81fb18c6409c89f82c902ba0c6a11ec1b100521d3470c84450092019c1f6841b016a084406886851fde017c23f901b003e388404a886f03f6242410a422b809219e470b86cc8423124476284a500c61c7481e8b0c80cf019c640802900a607fe06b8a9c82fb17dc55c40d7836210542d680bb825a2ed2033cc81036200a470c83ed016a2c3c068805f08fe0e6c00f873d215e21bc0338ea280bf066c342402981ae31bc01480d700be02ec54c83e718da107c1e58c1282673c9416f85d70265035e05d805f00520f9c06b80b5013e034c66c813d9912105414740e9827a2a1a06bc05f07ce00a405d841f01ae0bfc343868d1a0603a475782fe81d326140748bd7150e434c54440e9827a40f407440d78052035c0be81ff182e1dac06585e50b4e083411e81d883ff413402d81a30dfa32020d1c251041a0d8c623417d817629fc02f83e7083e00a454e8f630d0e05ae81e8a9e827b2adc0d78a7a81d32b0c1959098817702ec609805f083e0fac074845f0efa00a209ac27d18dd02ee06b805f090203a41f58029013e00ec05d8153080a1a1c09a81a302fa04f45eb90d3183104f61cd801f085e11d42924135805200ec02f80d7017604d40a984050d0e3334074846902d604f41818bd70eda30f20b5c5a90a72107c1938e111e4e15ac24e82631e9104f620f83eb01d2117c13e8469027e011413c8bed0a7216a419390c908de3c9c06a89028177017c06b8029026a02ea070c0dd008a08aa05dc03b016a09e470880e10196123c0ec837f017504d606b805f090210bc11780d7005202d40658135027a0bfc077868d1a06054c3178f2513aa2fb20a9c6cf182d04d6065854b0c8a0e6c10681d90ba602ec4ee8c19003e169c4b640bb9902115460b405f817616a402f8c710b3e00a409a8c6b18262a640658c6d07ba3c6c0c5802f0c5e1a3c0b58eb11c8a163428588f4826b00a402f80bb0b5231c406b8c6b0b3e054c05a81350bda))) (q (q (ReplayFast.packedGroup 6 0x39400e8c890a6216842bf826b1a1601ee1068d0680eb022c7ff8d2501d6361434586a10d0e011c20c806b05060fa482a80b508d601d403d80f1098604a4049822d02a640f4226853501163ffc26283e901d6060c20c8037013e02d4801804700d6039c3b18e8f0a22035412a830f01ee37240d28c6311da0c7448340f1808e022c03d8fff098601ac1f38419200603ac0c180370286092c1048295090603c20a1c03701161064075818307ce01ec2e5900302862434053868702fa0864636417d808e022c0358153090607a20a9c1830116054c00e8d07190503a60d68c6e80f703ac04583e70832400c0ee807b1ffe3cfc0748d850d1a340c34786df08be05f4100823d81d63614343870b0457105c06584bb190105f66c2868701161064641903d191103a6045807b1ffe13f479f8cb502fa0f9c0758531011601ac6c2868b0d42060c20c803701ce03a4023809302521dc42888d0b01aa3ad410681e909960adc3a840e98a96133c3528e870cb101ee075817d02ee08ac0bb807501d6022c1f381830832039c04f823d00f606940748781156d03a605a844d01a6218a03dc08b07ce03ac297807b09a6154203dcd850d0e01ec0748a0b152101ee045841901ce40f403d8a0b152508f66c286870d220e8420b808b0832026c386848f047a40f44d58abe847b26ac55c422b9b0a1a1c66781830a62168468384cf1d76094c7438a91154e03a455b8d0b04d63c2a10cd03d18dd077676983d082fb022c0be805907ce10641e8845f02861df4075417d82861ddc0754177828603ac073805b08061dfa03ac08b07ce1064073846f07a20f3c00b80751f7e13f20a1c08b010e11bc045808702e211a422f841907ce2434075818301ce027c1de8fa7002e0a1c6928e4d20d20aec8c68143025a05dc26e85f71ab2067c46788cd0a5623420bbc12d00b6022c1f383bd002e0a1c02a8fa70306368c755817718ae19f4656417780b604b401b8f191ae61a2c341807f0a5214ac35f414381160f9c1de80551f4e106448680e702ee2adc0a185f700f505de20b808b083209f455e823914f62a4433e817c82872afc55b8a930cf62b0a075cc190286307410c822f011610641f39003121a105c53f8c05047e2f5c60b8f4b0d0e333c660826b03ba1d240bb80eb1825086604581711826050c602808b07ce08ac2a682188457011c045806b0832039c288421981163ffc692841907ce243400e8c1a83d300dc0c88e568287022c0f48171028629fa0f4c1e9183a19f460d41e98286022c05a8a7f1826306406586d903b20c7c4ee8c168287367c609814317ae08fc60c414382863d2c60b4143983a19f460d805b01ce02d40f485dd03b1022e0a1808b040d07860148c2c8117022c0a18c168117022c0a18f4b0d0e1bdc8188c14831f18640ec408b828629fc0a1818f01161d340c9c0291839022e0c7874d0286022c60981931829022e0c7874d0052050c05a8c1503c2022c60241e180c6050c71f8c12831f063c0a184cb03c2305c7438c128327064c60d41e187e638640f08c170746026c7a58687040e306c2988211a0663062103c027183907862658899088a009c07380b5180a27e40f081d103b1063e0a18c1482d31c2c66784170455050e11e814318d6050c11e80630eed050e10c806307da099420b8169030600dc0c782071e32008c74c868f0d0e1a340d3858d199e340c66d822f145609ac0a18211191209340bb860e840f018c14f8c80831f0864031820707da08bc6408a9d1d4233440c742078432018c1328417006e3c6401186870dee081c54f421998ee086470c8445228a31e2132c02718fa090c01380370822018c0118c8a849b0fb470c91111c9618dc1a78bf48487009c6424169804e00dc12187590486009c0b48bf0848700dc20b824302d22fa4031802317d9090e5f580371d3631da11ec23d1b0a1a1c37b81d50a0908f66c2868d1a061a1c66783af005208f40d88b9f0b7d08f61d78029191508ae24881b1001e26a478541e98d161a84341868f0d8608a4126829719fa07a400383d711a508462da85c3062212fa103d03118f10806065903f04ba076425e80cb0322039c18a82010c6632243a482071892190c19741dd8b6a10fa0c7cc81144a08fc5f5906b031e07640ee8c830e3606cc62341dd944a009c05a861882ef01548b240eb882e00dc1ef84c101d6320c13590b91d2a092c0bb820c83b740c463540eb806e330425486950d121bb40758ec283a3446c12e853f08a607440ed8e4b1d9e13240ee86d083b7097429f84570c760ca41ac81db10ba0ac20ffc3bd05c60eea0e8c25d0a7e40fc28c838e839f22c435741c9804e2a8a0d9cc9700aa22c48b141a395363e140d0c9e707b20e620c9c69d13d105ce01c817282f30654328417384a2134436580a6829b123c28189b681770144151806d066901868be8061017602a209bc4150362249c8274077a2fa106c02a8545222e37a403b862707c2243475e84390d5d02a62a280a88207094454740bb99ba077470d40a98486369c134830b06123802052c5451f26460c6cc4061a2fa15141de83bb003613bc2c782431b4e424c24e40278052014c0138061014a1b8c60b80a5804e00a402980610306062c5da406180c230640528491004e018405a8029013e014c1f680a901a6336460d80bb005e) (ReplayFast.packedGroup 6 0x8e0008125161600a4208813d0136008a092c063004a009c00080531c3211140928aff15b612dc5944125827a018c000809b026612440fc86951d422bc208ec11d1a263422012c00114a604f40928019004a009c0008b11082a124458a83a10002026c29887050dde037a092c125027b00040128b12824b00a409280011622014c01380010136124409e8a5118fe103c22f808715a504f60b4871d0002061c27d859314b104d624a8ecd07490096013802502670004588410b80022c32012c025082e04940d8810b01960394395871f06260762085c0cb2236097409281b10a7e12440128417000202d432680e5026e1cac39986ad0d36271452986190db22b8c58681752192053c031810a824b0004578411f83a207fa07bc3a10dae03da08ec4cf214d003e7e9800f0e39045e1ed83b682170bec0a58ee081ef093c84e4029804e00960008b1480470f640ea801d87661be200ccb0b00030004011400d9dbe0392000c001003200940068063075e00a400e8bbb1c7e2eaa006c025001a00041d78029003a02d45ce8bb3176e032c22a86d903b101ae87c8108804b0094006800100760ebc014808b18fa305463b806b18f1022e8338fff13561b843728cb4804b009400081d9011603ae0ca8189182d022e031841100760ebc0148ec31d321a1c8ad8074804b003429f813f008a006400083af016a09740f880ef1d861a1c6678cdb04d640fc6b68245004a43444fe4075991606c460e4033820a07f408540198032003400083af005202d41f980470a7e03dc0eb85350e9227cc12c837b0b9e137c26c82d91f2236fc1408601059e147409287568033011c0068001075e00a405a813f07e6022a006c001075e00a405a8033027e0fcc03a824b001a0834075810f1f16075c7a88e8f0a8e139468f82a90bc60064246410f9ffe1064801811a81d702d40198075001a03ac12880010c2e3012075c1f1041900360008c1b190600347b1407580ea00047cd800d8d0e1bdc006800101d6075463d40eb806600041d780290dc206d203ac00d0e860002006c001075e00a40068033191e09441068c4d1ea201d40878c7c801b00041d78029183a00040198045001a03ac08b8f9b0d161bbc1d780290239045e1d78029003a06bc25886fd0b36045c62a411d995227a465940eb80020ebc01480330dc2322c1d78029035e2fc2006c001075e00a40ef8c5b006604fc0228001075e00a4075811d1f360d24663868f0d0e111400682930d861bf4003829502160374601411d80020ebc0c940eb80020ebc0148227183a00cc8338001075e00a47cd868b0dde0abc1eb8d2b00b21bf46be8ca8806700cc82a845f08320fcc00e876f176900ce000803b003a2e742ea8bb280030074000803300a62eda019cc6f0003009c03c801d00a206c4019805318e603ac0c5914500d605a400086b30e3a3fe47558133039903ae0298c6c81171d2407b8493068901d683390691ffd01465ce8053182500ce00e8bb11c3211148a28bb48047022c09a8053004631bc60985af18d9008e075808b00a2047c02883a10116008c0198531026a014c02d807511ce421a03acc170cd21a9c37e40518066022c60c904d190100ce09e808b003a00cc029811c80670144019813501ba08bc045802f004615d405a80cb00ea050c4fc8c1709220dfc0c74143806604d406e80cb00ea08bc04580230aea02d42d78455144a063a03ac22f011600bc01184170aea02d45158c8118323d8c34786870d1a1b7c66786b7198238f430c864318c601d41bf41358116007408ecbb7173a16bc5da4033806603ac0458023082e07645f68bd703c60472019c0eb0116008c2ba801d016a2e5c28b8032823f2f5c2d78bea80a303ac5f3808b005e008c20b805101461a1c6678d1918de06c46094051811600bc011841700a202843438ccf198209ac1cb8e3d22650146028816d004615d405a821c80a3027c3ad801d1762008c2ba80b500a104362ef810c80a3037402880f78e92075c16c802b04420a02078c3df055d03ae045802301d61a1c66785591f4a3062075c08b005e047c0a3809f016a034c0de80eb00a6305c7d68c6c81d7051c00e809f174a067c13040e589223d72049d021050d022e54f8023011629fc01d806b1539022e04580531531022e00e8a648047009c64281c9004e022c02d8415005e008c60e408b804e322a03ac48f065901ae78c81690d0d007601380eb1b0a1a1c045841907ce01ac00e816b153901ae035802702ee322a035c02700b60a7c075401d804e0074642801d0116415422f823c803b03ac04583e90832415422f827d003a3124075808b02e2174404583e90832415422f8134803b009c0458fff07d2011c0359055003a131465a847701250076045905507d21064801804700d600ac073851100ea0074299815b02c6057c07280f708ea03c207bc08b02e203ac82a845f07d2106464f827d193903c6075801d01ce03c431684cf196503c60c1808b07d206c446d88d90a3e2372072c08b1ffe34346cc4075811602d47ff83e91cc200a42e0401d81163ffc05a85750b82022c1f484190aea03ac82a845f003a09f43b1817101ce03946368d850d0e333c7858c8304d6342c1068074803b022c2ba817118de03ac6c2808b0306105c347874b1ffe13c420c806b05064154073822f0ec6)) (q (ReplayFast.packedGroup 6 0x2ed40c18db91202242c1ec8d0d1ffe31da008c39b003e069447b400f80e244c43b28ce90a7e097c16a8ceb0602013c12380b102b20ca41fa8342800f033468b4001817a00040088053003a016c20a8019004e001c04d80b5190a31b460b85310742413c34a8f030e062fac247800e803b000400880530096006401380070db632146368a9d015e120402c401180ea00740088001004600640038c6d05122a747f78f2d00b3092c7638c76803b001c121401180020fb44f880b9002211fc000868502da03440d8873d00b23a8434c86b7003e0732008c0b900020fb44f88445208e132c011801d00b600c4096904f00221a5434b869f0d0601fc1138db502da182c0024011800e311c00881d8817300040118007017208945ec8bea81730074504800080230064127812d209e004434a409387da06ca011c007176900760038a9c803300640038a9d0046414c0004019804e01d405e904f0d2e1a0c00e805b0386035403a80bd209e1a6439686b70362024c05c80230002001c5da80cb0032035c0c28419045605b40ec845f021500660038c6d003231da06ac075017a413c34c872d0126008c0008007092e2fac86380ca817302e405ec007190102e600e81df000e01e4384807500b6413c34b868303d604b40298bb48127001c6424075800e305a00ec01d0002008c0038d170db6305c745816d0196320400385530c0a035a02fc1d700be081445c8611048242346f7405f8b86151c4f5403f88320f9c4864023800e320a000c00700022c3a00ec007188d006601f83db0695003e025819701f202ca003c00f000e007463783a10046032c02f84170032026c64485310b4618bc09a8bed00ea066c0cb81d9003e0e6c3228bb70c5225b407490e9189210bc392804d015e16343064075800e0074065805f004600643428a9f00ea02cc025804d176e3124074812d03cd01d6003801d18de00643428a9f006a026c1d0805f0a62105c01180cb026a2fb405a824b21661cec39f8ccf0daa1a8468c848f034e03e40b38bb701aa061c0748063825a03ca007c007003a31bc0138019016a003c05c8c78803b001c51580cb045e017c01380230032014c1f6874713e22edc26585ef088a061c00e8c89113239bc03180070046017c065801907da1d1c26589f1088a014c5db8187003a3224389836f153d018e62484d7176e013c515822f051a0acc36481d9003e0e6c14b8c791ff613cc4ac401d8caa3b8a007c063000e017c20b809b003a075471f8c890e02109462440078196006400380d1004606c4248805f082e193407281370e561ccc35686b90d3607143b3907e800f017c00c800703b2282489b8bd90292003c03a8a65172e14dc0654075804606c427d86b114e9003e06c8022800f008c02f8019013601d40498007044e003c7f78f2d07e6414c04a824b017a31c423f8fd480eb006468a805f0046026c03a8a8f1e5a414c62283911895001e01180190126001c007c00f01ee33a4025804f01b32a6427d8bb0801f017c0118531001d001e011805f0032026c7f78f2d07e6414c1258007017b14c41c8835318d5001e00c8fef04963cb4011818d0362124402f841718e231ec5188a2d00a63f543a68bb9088a132c14b80070d761b043628ccf0e16192468180d9017a12e44d68005095609b4137857b0afa193c231812f0c6a074c10540938922017c20b80190136038c0498f2d20a6326463d409380be009c00c80b501ee33a4675804b012601d40d18a6481ef01d455040e38a6218dc07b4075804606342a980ca80bf009c0118019026604945518075191603447f783f30d0a010c20a816d027a31cc02f8bbb027e44dc8098e2103b22fc40a18c4d04be323c09d80e30e1611144d682db2121050e00c8027024a45bc551405f804e026c00c8023026604945518c8b027a31cc7968c7d1fde092c03a86b1173e36f45f887250e3a1c84297805f0d86333c35081d9017a119c1358dc3189904f6342816d1fde092c06880531faa1d345dd844509963924392871d0d86333476d8bf117b234540ec8a37189904ce011813d0266009c6398053177613ec645413d8266089c013801918e62a8c1f68fd501a24362099c227004e008c00c8125154603448028c8b1776061c248905d0a460b02092c1250046009c00c8c8b09f6413c5dd86990d6e06740ec81c501950496013807482170f4400b90fe803b0f6400e89e68047009c00c81250216008c02783bd005311bc0434023804629fc6098207005203b408e41258046081c014809b14fe305420784911831042e014820707ae0fb41f38c13082e026c1d986f903aa3052014cc1b004e006405a8029017310641f390030127097c29f87450c2a453c0494029982a00a4103903107ba1c0404b869b017100a60118a7e804b19344a5842f10fd008e0118c1b20a60062011c3f300323cb401184cb0e8e00941d083a31849009600c83f30046132c3a3809b004a00a461484d522de302a014c3f309961d1c7f7824b0a6240cc39d90b30c41009600c83f30046132c3a3802703c213548b78c0e804700647968027004a008c60e402587463052011c53100323fbc125809b1fe2084439d4019804e000458a800115e204f42988417005200641d080250002026c011905508be116c58840238046042a014c023004a009c00081711619) (ReplayFast.packedGroup 6 0x2b400b80c5034e388c3094139953a06bc5518531038a107454c80cd07ae10c42cf8d15151e04e453280ed0b8904e654c81c5019a345454784d507ae1074218859f226e404c0ec813914e906be0e280cd035102b689b80ad033629fc54e8a650bb229d20d4c27b1b0e15141428efa834316a4374827b1ada37d20cec18d023a062c49e86dd03b23f8c47d4197845231120c2c05d034105ee01d802f1531059e2f0863e82bf032c09e864d01e5054613d85450dd2195c6cc414f87aa135c68682cd09fa34943ba82c7075a06fa05fc5a9063202fc0a783e11f5610f424e86230dd1053e18c85a90cf21004677821f047639b205fc5390b5210740a7815f002e01c403780bf0b3234d40a8415f8b5210740af822f00cd057e0a88319003609ec7b38df0829f0c6420e827b1b0e0324010806d1f1a3d9c0df4143883a152209ac72919dd04960968a3c8247006409e411f87c6398408f411d80b6042e02783b50099038e1c1811080b7013402d853d0216107406682c909360db402d80e30099042e29e804d04ce18ec2b880e3800e3d2202dc53f009a1074164805b0b72172424c80e3009a001c06682671fb2416400b801b083a44c42758343048d016e026841d0592016c071c04d083a0b24066825f19d6091c349815d0161016e02680cd1fb2066c24e4059803a2aea026c17b0b520d040bd841b0b52013416b9140809b05ec2d491411a8a05ec20d8539059216a402680e704ce3c9c677862b0c76132c07180590216047202cc0e300b2013402d83df1dba0722071c17b0b52099c793863d19de106c29c82c91f0e44546eb84c30891016e0bd85a904ce3c9c31d853908360b24071805b0217380408540e380b205ec2d482671e4e18ec29c841b0592013470080e3021705ec1338cef009e3af433c405982f6099c67784cb0b523c9c31d862b0a72106c164848f1f0e414c026815f02ce01640c382e90216013c1d682c30cf104760978135029d038e0c281e301c50136091811d009a050a08ec04d023a048c0928053028d048e0d1849700a6048a08ec11d039105ee026813c823b01340bd8147088e04720bdc17b035a0ebc0d4417b832e05ec1e381c4832f06340ba819703c2125c0ce41978a72106c16485a91f0e099c2238f2719de06d40d784010bd2130c6eb417b806a14e42d48491023a099c1ef856c823b013412f817b092e047409e83af08360be41fa8cee82f7051c20d85a91e4e33bc16b8d44826b2f5c24a8134823b345c0eb811c826b06b40bd8bd6823b0a64124842705a9027629f90030da60f4a026c04d02d2027444c80f8813b07240a9825f1fde07141ef8edd0346111c065839b003e16946ef404d813a03e42ba81df04be3fbc0e282330452013426983df01aa106430a83e720060f4c4558930813b15d429f81c3045e097c02790631c72013406a8419135618541f08ebd19ea1164288404d9fde43bc0e24029825a3be40114019809a077c00c854b0aea071411984d121d608a406a809d009e00a475e409d81f20e7c04e405f80a603e2026c169023a00640e2805f02a6072407c817d009a23fc0f381a2809b017c08e8019009a071208ec1690392017c07c84c703b218dc00c811d0389017e0a981c90032017c0e28169098e23fc0be81a303c603ca02fc019038a054c0e4853103b218dc2d080f31fa61c9438e858d0dee155c81884cb11360352026c0190a62152c2ba80f902d21684701804d0496017a04ec3df07ce24c200cca0900320fbc3a384cb13e21114342816d1fde092c03c8531003a076431b855d1ebe1d0200cca0903d61a1400c819703450066079815300323cb409a80d502fa02741c8413581f23fbc1258f2d1d8e04d20f5c0f9003211347f7824b0d0a05b40f580ca811345bc04441ff80ba0c92020c98d008225f20fec5eb0cd5021620d836b01a6021423c832682f705ec17441f18a7216a479381fb0ad504262d48f20820b066408440dd808a04fc06e85f3020a07c474141f9896a07d20f5c707216507a68448ec283cf0f7c35141e39db606ac1b84001800213b20f0c001066d07760008a728113000404441d580022e120e9c00116dd07460008b54839300045b541c5800229720e1c00113b106f60008b3c836b00044e841b380022ce20d8c001167506be0008b2c835b000459741a380022cca0cec0011669064e0008b86831f00045bc418580022d120bec001168105de0008b4682d7000459b416980022d6a0b3c00114c1058e0008b3082bf000452d415b80022d620a9c0011695053e0008b4e82970004563414780022cfa0a1c001171d04f60008b70827700045ab413780022e2a09ac00116e904ce0008b4c825f00045a8412580022e02085c00114bd03e60008b6681ef00045c140f380022db2074c00116a5038e0008b7c81b300045c640d780022e4206ac00116d102f60008b88817300045c940b580022d8a04dc00116c101d60008b4880c700045af405b80022dea02cc001134d00c600089d2804f193420990da804700c4031401d953a00660008b6b144a08bc1f990e7182e425c0218047176a2c3c6238183003205cc641401980022dac1178a2507e6425c5da8c171a2210742ba854901963204209864d04722fac00c815905a900660008b6b045e28948738047188e461c63684d300862c3c60b83f3212e)))) (q (q (ReplayFast.packedGroup 6 0x1340a580f30922006651c81a280270724009814b1e5a000c00c803507be068c0188edd01d100c6226905d02b611040e84019800203e2009c1c90002068c07c8e87099e40d406c40058b4a06ba000c0f303920004002805902e2064c009814b009a00640ea401382d6016470c844520ad0016000800500063864222801302d6415c01840139c32111479680370295001600280130072015475e8445006d00e600983e100f2027c2e380d3209233642c580608027052c02683e113e2226c0098e1b09ee171a009c07900ed001606a80018392004c0498445006e052c026815303a6032c0d18031030e3b8c0018721025a1aac350817d000a01dc5ec800102d100de82b81a28063106c0a5904708ae0134335804f07da03443428fef203611fc23e80951c4207ec10a82b9022203d40654013812608bc22280310296072402c8fef04ae072402c868502da034482384cb009a004c0a3813b016a02e401e8e490e4a1c8436186a1024205240c74031888a02a401c81df006200dc0d980871d9604da01bc3a3092200dc7b88146806f07d438e8491013241e47b881bc806304bc0d6813b03a200dc1628030807302641d18063007204bc0d6813b03a212441288576807302741d18063007207e2031c09900c602d404d807520f20b82054c3ed01520efc22284e1013a03b482b816281db111401c849103f23dc40d6409d813a021a054c04900aa000c02c809d813a04f2049ce190126000c02c813707da0ef402a809da1de018a049c1a31c320fb41dd89f1077a01540a584cb00060f1433c8f15025e056c0e880750322094413a4087803a04da02cc0f3000604f402c814b013a02a40178086806304cc03a80310125021e2488099045e070c07c83ed00a6068c0c880ed0d0e41dc06a808716ee0b142348169039e0762076c0530346070c11784231b660764128809302d102a604c83a120f2421a052c0a902f902760768003027a074c0528103013a145c06a80f9030a068a081c09d02d2035487680f8813b097420c809c81db000c09e81d301e6029411783ed1132014c11980ed0832243408f40ed84ba07cc065864d02d2035411483dd127502a614585dc813b0f9c30d809c814b032c0018059029603cc0ec8491005e0dfa02cc13d0027013400c81d280230f7c0178f190316301a001c1c5021a2a7410081e1002205ec0018103014e1a1c54c83a101322a7c83c800300222a640f08aa3151e02a426a80ed08c1000e0088a9903c2000c0528f6b00b2004c5198a7515462a7c29884132279004e0018f6b02a201640088a9903c2004c083844d14c9041e0838a9e8027000c7b58aa2802307840018011002505ce0f38fa680272a8c0098a8f02a205ca009c22f136a024a008c0130022000c7b5802d84f60fb403040099ed609ec20e8d87019200840368e6d05560c240df4003802200b454e8179153204340048003157e31940298a6f1b661a3468183791589000e0ec8009153a2a7c2d086370a623d0c2ad80030e7505e60098a53005a2a742ba8099001200ec0f0817902a2029a0bcc3a10d0e41e454f402d80222a8405280110026081454c820700b22b045548a5709220fb41de802d02f1081e20e854504f645f48af8d9b1c5e37c43ba801700de0ef41e1842d1cc908160098aa3040a092c0548dad1ef908160098a5300220ebc0bd801314fe4304053868b0dde09ec6cd841d099e27a4102859f1e1e0be48ac8e2f0eea2ac2102c011002609ec6cd86570dd10026008820d1541000e001800920f105461008058814b0294222801100262a7c5298aa1154601640a88a99020e08060c58a7e82a32a7c248801314a6014c7b88a64820f1244209853101320e8401d810720f20ff434886eb014e15541dc40a980222a841258251211e0712052c1c5021a11140088013014a2a640a880a9004237c413d8545083600441aa83850b3a087c034846b03d609141258349099e134c54a41eb86fa05840df40a984f6151405480ac82a305447b5842f22bd029613d822f08360fb4229845722fa07ac64b84db014907ae13d806083cf343445b41e180222a820dac53d015906be326842f0c8104e621783b0821b004c52940e58826039205fc2d719fd02b620e82c8802329fc0098a5300222a6454f80ad02722a72056ca9f015a29d40d5801314a6071420e853f0592032c05f81a11546104c326906f0e5617fc54e40bf8196004c52981d90532075c547853b153902b60088a99153e071420e853f059208bc4da801314a6126c24c8a9d015a29940868fe3151e04e405f410d815a299454f81c5153a004c5298011153208bc4da80bb151e043409cc24b04ba11740ec410d845e02fe08681d9063e1172056c53f038a107454e801314a60b240088a99091e28e2008ca9f0a7e071420e822f136a004c52980bf15460fb40298a65019615240c180270c9a29d41d6801119ba11c2009c013023a2a82009ca7f153e06bc551853100b202b40e280cd1a1e092c0278f69002629d40cd81d90b422f72009c1af00b22a7c55184130a6202b40e280cd1a1e092c0278f6902da06ac009873b2166032a056c1af154614c40e28a99019a2a7409c80ad14ca44dc02581d9015e18dc12586731a2a2a3a056c139153a2a6472886f11a0602b40ec8f5b153d02b60e2841d153203348058a8f09aa) (q (ReplayFast.packedGroup 6 0xbc6418bb5030604b46c2868b0d061a8403f800b004611141de8055188e094405b402580a608bc0288049000600bc04f806b017200dc0128f1907da2ed409b818307ba3b2446f8c85033e16a40334025804a1a2c3418049000600bc6768137814631da012c68b0d060124035803709c2014c0288003005e132c05c818b019633b40518bb3188a04b409280b7003e092c879813b029a152463e8c790b3e0092051c3e101fa041401f806b09ba012401b809f017208bc02984691cf217dc09b8a05033e028a000c143000100260048000828f05cc000413d91ca0002056c0ad000100b60168000827706840004137829e0002099d0e30001001e0038000801f003c00040bb81760002097ccbd0001049e2108000824709fc00041218876000208fcdbb000101a60348000823306a400041159be20002089d0e7000104460ab8000821f25bc000410da2ba0002085d15f0001041e08c8000820b44bc0004103a2620002080cdb7000103f67d5800081f3361c00040f78eea0002079cdb9000103b6799800081d3401c00040e38b020002070cf69000103763b2800081b7368400040d99a220002063c0c70001035e0dc800080df01bc00040d584e60002061c0c30001034e13d800081a309dc00040cf819e0002032c065000103260648000818b031400040cd99860002060c0c1000102f6066800081731074000407180e2000205bc68f03da1a2a054cf231b0a2eaa050c01f10aa227403e887680a3000402880cd014101461f6804900060144054804f15e102a6000841d0862012403580a9004202dc01b823303f637b42d540b7816e345405040b7800202a4038806b00de34d41de85ef083a10c4024800300a2180c05a8af715f20f7449984f315fe16a43358afd160218bc49c40b5800201ac2f7841d08620d1c05684390216348470d84ef016612740008d21021601ac2f78347015a05743ae85aa8153000403583bd0bde107421880c501520d1c05680a10216348470d80b382b21b92054c001083a0ef403580c50142343c69081f701f90286024800300a22bc2024c3ef009101461f683af014201541de8445182e014482b8c188143028403584cb075e01440658c051836305c0c882908143000444c806b09ba01e401b841d07da014c117809f13f20284897856908d217ec73c80ef033e053c051c5a908ea1582050c66d0151025e0178227182e307460a903100ba1be43808689012e0284051808102da06541258129024d02a63298c1c814f092c1b08018814b0bdc33b409d800201bc10b8cc281372c3c0ec818d15e1024e15d8100811700041c280e3019102266f68000810f000c0ce870880d70fb41dd806b08fa25fc1f68c970e9a08ca035c42f00d502161ae89b906bd01ae00083ed077601ac23e841d08620efc00b8cc3192e1d34119821a80f7070457840498002012403280cf1c3211fc04740778002108403440758002121c2f3406d857a396a035c00108f645aa031c51b00be2654330899080bf1974333899280b300bc0fc404d85420412025c8610c3a216a01ec485041d00ee000806d036e031201cc001093606d2006c413001a3c9201bc4e1046500ce68486f5182e41f45da403187be0f7463540199f1e0602009c1650885000601880130246052c2a581c900b20fcc00080530b5603e4065813d02a600ec267862f0b4e14c40c580411b1201ec1ec824b0032043c06a40138066004c0a5403383a600dc12581c9006201641f98001027e011402980f9019604f40a9803b0b4a062c0798033007a03541ec84f31dca0edc2228038807b072402c808b000100ce37980330dd500e60a980010996134c0b483ff046e0e6c00f8962806f0724018800100a603e4065813d02a600ec2d2818b014e1a3c34380338e1e1c2c065813d02be03cc337841303b241bc05240318066074c0658031006e052c01d81c90c5e133c2d3803903b208340ca8ff30c8d00e60e185a7099e0724317803b02a6062c2c4800300723acc2af40398002036c00c4037806200cc20d80cb03a6000402581c90c5e133c2d380370006342437986f10b1a340c2af824b016605b405b40378b4e133c0e4862f0002014c09f83f31412034404a8f2d0d0a3fbc2ca864502da092c089898111c60f6407b4033806201340a585a9000200dc1f3836b01a6011409f9067053a41542378039006600f42f882a5078100f600085a906d60134069813f20ce052c022905508de00cc07084690a72106c0298fb5010a0b240f883f48067132c08a806b006500e62d4836b009a034c82a846908de0004833813f0a7233bc2b589531f6a021201bc031009a052c2d4800100a600dc66c83d707e611ec243800302ca077406a8ec31d2607bc0794037809a052c018803b039214e42d4841b0856034c01b81dd01aa0f6474984cb0ad618ac1b38e44806f000409f804d029600c401d85a90392014c09a872902ca092c131872f088a11f47c4817f12fe03741ec81768063017c000401984a205a2009c04d03a5000600080f9039203cc24880130032052a009c0130392000401881b101ee0f6472886f30b1a00e40688037000500e602680d9099e153c06b40379c2603a2018c1a3006201340ea844d017a1de4475403189220134018868502da0224160403180060f6c82e81528027000400980f90392) (ReplayFast.packedGroup 6 0x15602e802707b6015460d8735180a016419290750ec1016601384cf183501560138011004e3c6c34586ef13d23222028c01f005e02f4016802717662e745da8bb907b61b7474a401f804e00bc016801f17662e745da8011176d00a605d8c44804b00a4013401f804e00bc00f8227004a31dc014c3db07ee07fc12584cb19de0142012c01f044e0094013802f00f208bc78d818b0d161a0c6ff8a1f04660f7c0144025804e00bc60a83db07ee338c0ff824b0cfe132c67786f72062307200fc027005e00d400f802507b60fdc67181ff04961a042658cef0d12014478d8ec91839014601380351d923212012c02f18ee30540c58a1f004e08bc1ef81e91d260094622401f819600bc013805118ee305478d818b07be065c227868f1d261c3c265852106ca076400f86330ce101460178079004e0ebc1ed805100a606540c581d90c060d94394809680a703bc01c822f144a305c384818903b20d942738a3280a3017401383db019600bc0168ec30eaa3a4c343868b0bb61bdc34182b500a204ac00a850b03de11941e64051804e00bc76183db1d2601360f78c18802b009c761868b0d060ad43468d03002a102c0958ec30d0e1bdc1ed8e930eaa0174266850b03de112c1e6402f809a02f4586805d004e0f6c01a802f010600b45668079044e3e2c4a0404d817a009c02680df009f2c4c0ec8af1161e1bc46818fd31621013605e809b03b22c340138035161e013426581170de2340c58890cf0195013605e8b0d00ba009c1ed8035005e020c0168acd138a01e411780bb128100be05e8b0d00ba009c1ed8b0f005a2b3457880350d0219fc38f86ed0dee045c70a84cb088a2c44206802f03b2026c7e98f25162618ac08489e7162900be26586ed004e00bc58984e3004e0e844898263146605b41998ae2805f009c6808f51160500b60168c81005a00bc63b4049823216aa019c027162a390c589402f805e00b4587802d004e393c60b4031930e38ac064402f881a017401383db005e3a4433f86f71f9602f402e802707b600b40738079075e00cc6ba8d1519060dcc119870902161ca4828402f982e00b6013803100920f6c017802c809301240134031804e00c4024d18f182900c60138e13183100be01380350922009c22680e71ea60e340c881d917b201ea016c0271ca21bc46818649005a2e7c8408bd6805b009c5f68eb91831009e0058c6d182631bc065802f005a2c2c02780270e16039408c8c72805f00b4585804f0172069c0d580c517ce005c80980e1015e2ec40cd824b03b2032c00f863306623454621402d809e02e40c5802d00063c6c02c802f0d1a111451e81250d6e340c0948bb1039a069c0d580c517ce005c70781d906f2032a016c0d9034e009c38580cb01ca00b4639402f8316026424880270e16284c78d802f00b21614345868d088a1a0c35b8d03009231ac02e9043081a01340e38031010101362eb849119be12e44d683690cbe10cc228850f0e2101260278027017208bc03880dd009203b403b83e7050e040c0d38c71044601cc66f81cb1fa62ec4094804d03b1013e02780bd1616304c06780031e361a34681818b18de164c065404f809e31cc63780cb019e000c013870b0dee1244209864d0966117c03481da809f31c406580bd1616033c001802f0ea6123c1bf813b03b1009e3438c13004e02f40678b0b1e36000a013c0cb18261c740138c7118de12447e98593213607640c38b0b226e2ec2013cc6f009e31cc05c85a518261dcc3438a19045e1244326866f03b2016c5858f1b00060194099811301c62ec400d852f1b66009c1258fcd17cd013e6098687005a000c78d81191615012638583e70922002c66c80e9082631ca01ec0ef161e05d457140378a7e02b2016c0d301e500a67498025899602ea011c0b9007a10c2005c06b0092000c028800b017a343c6908df707da008c4f8847f2036402c050400b801601240018029161a0f7402e8b1100a2014c566802d004a032c5898e910d021c7c58781c10b2500b602880490006002c0298acd00522c347658b1480530f84014806b020a130c08680fd007e08bc00580510092000c5888b0f005a17bc21b85431bae014c57181e3159900b605c806b07c200a4016810f018200dc0868ebd00aa018201bc5a90a721d4c18b85091be900b6038811500530f8407e845f00d60414086800b00a201240018b151a1a03dc0d38b1100a6104c566812d161e070487d40258cf201aa011c04f017a02d41de400b80a6012400180230016015402883ed077a2edc22280591769008e005805507da0ef4011846f01f9008e00580550092000c01183ed077a11140288c7700b231e2011c04900063c54028400b8046002c024800304522eac02480030016014478a80a3032d008e035800b0092000c02883ab04522eac0c180a90d1a340c347858d099605bc384400b804a014c0288049000600bc03584cb07da00dc0c58f190d161a0c350800b00aa0ef4222805900522eda005c0510092000c03584cb00a600941f68037013e002c5d58bb90cfa00b45dd400b80a20124001802f1e321a2c3418ced0d1a340c350868f0b1a062c012806b099604b403f800b00461114033816f1895019e1f683bd003600940248003005e01ac26580b704960c7c1288c7b011204140a38e4d0d7a03dc1848608806f))) (q (q (ReplayFast.packedGroup 6 0x2784028400d8012092c05c805b001a003c058811d05ae005c190864505ba059c5ec849d019a013c289400d800e0034009c0b90052040c062803f00ae011a006c0090496016c01e8003017200fc01480c5034e009c01180470c5608bc022802d001a3124515864304a2004c1848c8900363d5a006c491001a2eec2838c4c808b307460c804b001900f6004824b00b600d631580b9000e2c545788b0f0052000c062802d034e00345884023803a3212004c0090002000e01f8002803f02e40148103007e010467385ab041d002605c808b003e002405c80f500aa00141778007007e010200fc00900ba008c12d80b90bfa007c01e804500be00d419f819f0092035c0688386809302e412d819f007608bc02982d2808b02e400f800900ba008c12d80fb02da0c2469d835a807b0bdc17a8485000e010200fc2f100a9002605c82d700ba008c12d834d007a007c2b3816706ae10a428a804500120162022c0b904b603ec01d842905ae159c31f85b703fa059c16e8d550092036c02684ff0df611b402240498ace16aa022c0450919008e02e80b90736008c6a3803d003f007c24283a88047017c1cd80230376069401a40238736008c024805d0aca1432022c10705e60112030c5b30b7a18fa01ed02919aa032201ac86b10be197c4344003807a00d40014015813a08bc2fe82f5002a0144118405d80be223c03088810cca197c3318889111a222c6a8848908520172030c05f111e02e402a800505de0bc402e888b0cc210a4444405f8172022a02ec85310ea220c03e804080b7022401080f880b300cc2d5801e80af43540368003008200bc79e405582220e72002c1110009014e03780d50199005604e801480a302e40148033008e00fc01780130189013e05680370b0e16aa026c0ed0b1604f2025c07b0dc6305a023c0b9005200cc063401380260a6c001404580f20512021c07900ad005603c82348007005400140138026000a008c0110005010604a8002807f0fcc001403d827e000a01cc043000500d602280028067033c001402f808e000a014c065000500962fe80a4803f02e4218401580ca023a009c06501210046032808c801f02f4057400585da0e72000c02707be001c05e8001000a2bc409e8c1909e2003c76181e91d263a543478c050996306c3a58015183a032c32684130b4a160a007c001000e001409e84f1004e02f457883e700d20f7c03c83af002203bc60b84c1173a003c1198c050c06134c39a87391262306c2cf8212801f28cc2398bd4800b004c002802707be001c05e8001007e01c403c80b9075e08bc034813d07ce11a401484e90a92032c01e802d00720f940438233001e24ec26989311c9a1c8c04989390cbe24b2009c005000204f4278802707be001c05e800100e20f9c01480130b5613a4012801f007a00b40c583e50e72311a014c00100d211a40b68007017a00fc038822f09ee13e4014803d024600b41868ead0b9900b60e086dd03062ed2014c007017a0042012c007017a1684589818b1905004e27480bd004e323c58a874f0e6a060c125820d189a046c5dd4005804e0f7c00380bd00262c440128b1501720012012c007085e000409e84f7000e02f4034846907ce009c1ef803f017208bc23a80cb003e1d4c29c8015024202fc6fa8062803f032c5878027075e2c4c05584cf0b4e0102009c013004e3b0c3468d0307be3a4c2658e95000201e405c806907ce00546418c891e4a18ac00f8475019625fc0a08062803f10bc003401580020f9c03485a90a7233bc08481210196334c0f2847501fd004e00380271d861a3468183df1d26000405c806907ce032c2a4801319160054642847500be3c9200ac0cb1916009c761868d1a0602e42178475190a18e409c865b1e49004e00083e7019604f403484cb004e0f7c00380790b4a10bc23a897f1f92149a007c02707be001c05c8c4d1892001606585490009001e000812f000204f4076800f07ce001c0138d0d002a22a426784d31895003e000813d01da01a423583e7000e037403c80b9006e003c11990031e7e07ac03a80b30d7a012c12e8011813603ac0ec4007800203b406e8007027a164403b853302c227ca003c001025e00040348127000203b406a813d09fa16440eb8d1500e20f945058dc90ba617e2000c011003e001c0099137023a032c1cd85ab0c8a0004011401587be009a009c01f02320046003801f0172009c1d78015002216a429c8cd901160bf423d84870262004c0844011802a0044013801f01be0024027401580222c5401389c5161a001c01a822f006640c487686f9004a2c0a003c0cb005a00445668bb3003e001c08c8bba800f009c72185a50a5a2ee40038baa802300540168bb7004e2ecc5da80111739009637680bb0996045a00ac02900aa00a402e802707b600b403c8015004a089c0298ec30eaa3a4c343868b0bb607bc28586f70d060f3485f82b4802b009c014802f03b2065476183db1d260054026402f8052017401383db006a0ebc00a8e63180a098c09a8c1d012e3b2200ac0271e361a2c3418dff031600540654029804e08bc50f8c77182a00bc265805118f6134c014405198ee30548268026805f009c78d868b0dde03c200fc027005e007c028805518ee30548268c7a80ab009c1ed80551906133c0138735188e3a4c33a86a701dd) (ReplayFast.packedGroup 3 0x240018015014e0bac00640058076001405382e712ae16cc1584017817200740628103002d00760038028802f000c004824b0a7e15c402f8037017200ec00581eb02b239d404285e30736003200ac0170012092c00180b9002a017c07a8055000a140200ac0170012092c00a8d3b0405005e00b80090496008c00e81d700be3d040064023803a017c001901f01e9007605c8017000a02e4004824b1b7e0b9402a4017800e00ba006c0f500070024125800d00b6000c08f80348007001c013800d00060074117803f00a2018466c8a4880070034117800313f20142001c00d0c56062c4ed818b045e340c255844d0006)) (q (ReplayFast.packedGroup 2 0x14c004824b00b6000c00a80b9002e0064080830901a200c40428199001a091c20480051bc60312002c009002a005c00c83090496014c08080d100b602e40188003010a0664006822f0016030c0aa80050056010c01f8041004a007a006c009002a000c05c802100360314002800d00aa0bbc0038010801b) (ReplayFast.packedGroup 0 0x32c00080330012092c001800f000e00e2001c0070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25701 : (runProg 6 (evenMask 217) (s25701,get4 s25701 0) p25701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h85 h88 h102 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u104 Z2466 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2472 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2478 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2479 104) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,(R Z6338 u80 80),Z930,Z930⟩,⟨(R u101 Z1895 101),(R Z7389 u111 111),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z163 u8 8),(R Z4802 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1199 u88 88),(R Z6782 u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2263 108),(R (R (R (R Z7673 u24 24) u88 88) u110 110) u111 111),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3352⟩,⟨⟨Z499,Z5156,Z499,Z499⟩,⟨Z1470,(R (R Z6945 u80 80) u128 128),Z1470,Z1470⟩,(R Z2645 u116 116),Z3651⟩,⟨⟨Z681,Z5777,Z681,Z681⟩,⟨(R u91 Z1596 91),Z7135,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2830,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4608,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),(R (R (R Z6469 u24 24) u88 88) u110 110),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1997 101),(R (R Z7438 u80 80) u110 110),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4855 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1345,(R (R Z6826 u24 24) u88 88),Z1345,Z1345⟩,⟨Z2348,(R (R Z7762 u111 111) u128 128),Z2348,Z2348⟩,Z3415⟩,⟨⟨(R u91 Z555 91),Z5275,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1512,Z7006,Z1512,Z1512⟩,(R u52 Z2662 52),Z3745⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z5870,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7192 u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u52 Z2860 52),Z4144⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4704,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z6513 u111 111),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2109 121),(R (R Z7501 u24 24) u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3206 u128 128)⟩,⟨⟨Z334,(R Z4898 u8 8),Z334,Z334⟩,⟨(R u91 Z1383 91),(R Z6876 u111 111),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2511,Z3493⟩,⟨⟨(R u108 Z607 108),Z5405,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1535,(R (R Z7056 u24 24) u88 88),Z1535,Z1535⟩,(R u101 Z2738 101),Z3814⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6048,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1762,(R Z7242 u110 110),Z1762,Z1762⟩,(R u121 Z2938 121),Z4276⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4758 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1138,(R Z6742 u110 110),Z1138,Z1138⟩,⟨Z2181,(R (R (R Z7637 u24 24) u88 88) u110 110),Z2181,Z2181⟩,Z3269⟩,⟨⟨(R u65 Z443 65),Z5082,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1401 27),Z6918,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2586,Z3604⟩,⟨⟨Z660,Z5696,Z660,Z660⟩,⟨Z1552,Z7092,Z1552,Z1552⟩,Z2780,Z3864⟩,⟨⟨Z894,(R (R Z6188 u24 24) u88 88),Z894,Z894⟩,⟨(R u104 Z1845 104),(R (R Z7308 u24 24) u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 Z2973 121),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4556,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,Z6365,Z934,Z934⟩,⟨(R u101 Z1901 101),(R (R Z7405 u80 80) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z179,(R Z4809 u8 8),Z179,Z179⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6788 u80 80) u111 111),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u112 (R u108 Z2268 108) 112),(R (R (R Z7679 u24 24) u88 88) u111 111),(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,Z3373⟩,⟨⟨Z508,Z5181,Z508,Z508⟩,⟨(R u85 Z1481 85),(R (R Z6971 u24 24) u88 88),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u52 Z2650 52),Z3666⟩,⟨⟨Z685,Z5782,Z685,Z685⟩,⟨Z1606,(R Z7144 u128 128),Z1606,Z1606⟩,Z2837,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4628,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z1005 52),(R (R (R Z6474 u24 24) u88 88) u111 111),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u112 (R u104 Z2054 104) 112),(R (R Z7448 u80 80) u111 111),(R u112 (R u104 Z2054 104) 112),(R u112 (R u104 Z2054 104) 112)⟩,Z3155⟩,⟨⟨Z287,(R Z4862 u8 8),Z287,Z287⟩,⟨Z1353,Z6837,Z1353,Z1353⟩,⟨(R Z2354 u38 38),(R Z7789 u111 111),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3437⟩,⟨⟨Z565,Z5346,Z565,Z565⟩,⟨Z1519,(R Z7029 u111 111),Z1519,Z1519⟩,(R u52 Z2666 52),Z3750⟩,⟨⟨Z726,Z5961,Z726,Z726⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7201 u80 80) u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u104 Z2888 104),Z4168⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4720,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6668 u110 110),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2124,(R (R (R Z7507 u24 24) u88 88) u111 111),Z2124,Z2124⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z350 u69 69),(R Z4902 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1388 91),Z6901,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2537,Z3563⟩,⟨⟨Z621,Z5412,Z621,Z621⟩,⟨Z1539,(R Z7068 u80 80),Z1539,Z1539⟩,(R u101 (R u85 Z2746 85) 101),Z3823⟩,⟨⟨Z789,Z6064,Z789,Z789⟩,⟨Z1787,(R Z7260 u111 111),Z1787,Z1787⟩,(R u121 Z2942 121),Z4300⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4766 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z6755,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2198 108),(R (R (R Z7642 u24 24) u88 88) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3277⟩,⟨⟨Z471,Z5116,Z471,Z471⟩,⟨(R u91 Z1423 91),(R Z6927 u111 111),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2590 u116 116),Z3620⟩,⟨⟨(R Z669 u69 69),Z5716,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1560 27),(R (R Z7109 u24 24) u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2797,Z3879⟩,⟨⟨Z904,(R Z6233 u80 80),Z904,Z904⟩,⟨(R u104 Z1851 104),(R (R Z7334 u24 24) u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2977 121),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4576,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),(R (R Z6452 u24 24) u88 88),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1971 37),(R (R (R Z7423 u24 24) u80 80) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3110 57)⟩,⟨⟨Z190,(R Z4826 u8 8),Z190,Z190⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6800 u110 110),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2278 37),(R (R (R Z7686 u24 24) u88 88) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3380⟩,⟨⟨(R u27 Z518 27),Z5188,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1493 85),(R (R (R Z6977 u24 24) u88 88) u111 111),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u52 Z2654 52),Z3707⟩,⟨⟨Z689,Z5786,Z689,Z689⟩,⟨(R Z1628 u24 24),(R (R Z7166 u111 111) u128 128),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2845,Z4100⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4648,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R Z6483 u24 24) u88 88),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u104 (R Z2060 u102 102) 104),(R (R Z7455 u80 80) u110 110),(R u104 (R Z2060 u102 102) 104),(R u104 (R Z2060 u102 102) 104)⟩,Z3173⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4870 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1357,(R Z6850 u110 110),Z1357,Z1357⟩,⟨Z2402,(R (R Z7841 u110 110) u128 128),Z2402,Z2402⟩,Z3449⟩,⟨⟨Z582,Z5376,Z582,Z582⟩,⟨Z1526,Z7039,Z1526,Z1526⟩,(R u37 Z2703 37),Z3756⟩,⟨⟨Z733,(R (R Z5982 u24 24) u88 88),Z733,Z733⟩,⟨Z1726,(R (R Z7228 u24 24) u88 88),Z1726,Z1726⟩,(R u57 Z2929 57),Z4188⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4733 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z6714,Z1114,Z1114⟩,⟨(R Z2141 u44 44),(R Z7526 u111 111),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3233⟩,⟨⟨(R u104 Z392 104),Z4918,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u91 Z1392 91),Z6907,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2554 52),Z3570⟩,⟨⟨Z643,Z5472,Z643,Z643⟩,⟨Z1543,(R (R Z7076 u80 80) u110 110),Z1543,Z1543⟩,Z2762,Z3837⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z6102,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1813,(R Z7284 u111 111),Z1813,Z1813⟩,(R u57 Z2949 57),Z4328⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4774 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1169 u21 21) u24 24),(R Z6763 u128 128),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u108 Z2252 108),(R (R Z7649 u24 24) u88 88),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3290 u48 48)⟩,⟨⟨Z480,Z5144,Z480,Z480⟩,⟨(R u91 Z1427 91),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2594,Z3637⟩,⟨⟨Z673,Z5750,Z673,Z673⟩,⟨(R u27 Z1571 27),(R (R Z7116 u24 24) u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2804 u102 102),Z3886⟩,⟨⟨Z908,(R Z6273 u111 111),Z908,Z908⟩,⟨(R u108 Z1859 108),(R (R Z7341 u24 24) u88 88),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2981 121),Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4587,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),(R (R Z6456 u24 24) u88 88),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R (R (R Z7429 u24 24) u80 80) u88 88) u111 111),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4843 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1329,(R (R Z6819 u24 24) u88 88),Z1329,Z1329⟩,⟨(R u101 Z2320 101),(R Z7720 u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3386⟩,⟨⟨(R u91 Z544 91),Z5192,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1503,(R Z6986 u110 110),Z1503,Z1503⟩,(R u52 Z2658 52),Z3716⟩,⟨⟨Z703,Z5854,Z703,Z703⟩,⟨(R (R Z1655 u80 80) u128 128),Z7178,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2855,Z4116⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1069 85),(R (R (R Z6490 u24 24) u88 88) u128 128),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2096 121),(R (R Z7476 u80 80) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3181⟩,⟨⟨(R Z323 u8 8),(R Z4889 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1379 91),(R Z6871 u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2406 u48 48),Z3475⟩,⟨⟨(R u108 Z595 108),Z5380,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1530,(R Z7047 u110 110),Z1530,Z1530⟩,(R u101 Z2729 101),Z3799⟩,⟨⟨Z764,Z5993,Z764,Z764⟩,⟨(R Z1737 u38 38),(R (R Z7235 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2933 121),Z4240⟩⟩,⟨⟨⟨Z88,(R Z4751 u8 8),Z88,Z88⟩,⟨(R u85 Z1128 85),(R Z6730 u128 128),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z2158 108),(R Z7558 u111 111),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u1 Z415 1),Z5063,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1397 27),Z6914,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2574,Z3589⟩,⟨⟨Z648,Z5603,Z648,Z648⟩,⟨Z1548,(R (R Z7081 u80 80) u128 128),Z1548,Z1548⟩,(R Z2776 u38 38),Z3858⟩,⟨⟨(R u65 Z866 65),(R (R Z6124 u24 24) u88 88),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u52 Z1821 52),(R Z7296 u80 80),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z2953 57),Z4400⟩⟩,⟨⟨⟨Z141,(R Z4793 u8 8),Z141,Z141⟩,⟨(R u85 Z1189 85),Z6769,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2259 108),(R (R (R Z7655 u24 24) u88 88) u111 111),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3337⟩,⟨⟨Z485,Z5148,Z485,Z485⟩,⟨Z1446,(R (R Z6940 u80 80) u110 110),Z1446,Z1446⟩,Z2639,Z3644⟩,⟨⟨Z677,Z5767,Z677,Z677⟩,⟨(R u91 Z1586 91),Z7126,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2817,(R Z3992 u8 8)⟩,⟨⟨Z920,(R (R (R Z6304 u24 24) u80 80) u88 88),Z920,Z920⟩,⟨(R u37 Z1881 37),Z7368,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 (R u27 Z3014 27) 57),Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4544,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z931,(R Z6340 u80 80),Z931,Z931⟩,⟨(R u101 Z1896 101),(R Z7390 u111 111),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z164 u8 8),(R Z4803 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1254,(R Z6783 u80 80),Z1254,Z1254⟩,⟨(R u108 Z2265 108),(R (R (R Z7675 u24 24) u88 88) u110 110),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3353⟩,⟨⟨Z504,Z5159,Z504,Z504⟩,⟨(R Z1472 u21 21),(R (R Z6947 u24 24) u88 88),(R Z1472 u21 21),(R Z1472 u21 21)⟩,Z2646,Z3661⟩,⟨⟨Z682,Z5778,Z682,Z682⟩,⟨(R u91 Z1597 91),(R Z7140 u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2831,(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4612,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),(R (R (R Z6470 u24 24) u88 88) u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z2000 101),(R Z7441 u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4856 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1347,(R (R Z6827 u24 24) u88 88),Z1347,Z1347⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z7784 u110 110),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3417⟩,⟨⟨(R u91 Z557 91),Z5276,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1513,(R (R Z7022 u110 110) u111 111),Z1513,Z1513⟩,(R u52 Z2663 52),Z3746⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5871,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7193 u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2861,Z4148⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6536,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2112,(R (R Z7502 u24 24) u88 88),Z2112,Z2112⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z343,(R Z4899 u8 8),Z343,Z343⟩,⟨(R u91 Z1384 91),(R (R Z6877 u111 111) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2516 121),Z3495⟩,⟨⟨(R u108 Z611 108),Z5407,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1536,Z7057,Z1536,Z1536⟩,(R u101 Z2740 101),Z3816⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z6054 u24 24) u88 88),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1763 u102 102),(R Z7251 u110 110),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2939 121),Z4280⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4759 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1139,(R Z6749 u80 80),Z1139,Z1139⟩,⟨Z2188,(R (R (R Z7638 u24 24) u88 88) u111 111),Z2188,Z2188⟩,Z3271⟩,⟨⟨(R u65 Z450 65),Z5083,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1404 27),(R (R Z6920 u24 24) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2587,Z3613⟩,⟨⟨Z663,Z5712,Z663,Z663⟩,⟨(R u27 Z1554 27),Z7093,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2790,Z3866⟩,⟨⟨Z896,Z6192,Z896,Z896⟩,⟨(R u108 Z1846 108),(R Z7315 u111 111),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2974 121),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4560,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R Z6381 u111 111),Z935,Z935⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z7406 u80 80) u111 111),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨Z184,(R Z4810 u8 8),Z184,Z184⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6790 u80 80),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2269 108),(R (R (R Z7680 u24 24) u88 88) u111 111),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3375⟩,⟨⟨Z509,Z5182,Z509,Z509⟩,⟨(R u85 Z1482 85),(R (R Z6972 u24 24) u88 88),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u52 Z2651 52),Z3668⟩,⟨⟨Z686,Z5783,Z686,Z686⟩,⟨Z1618,(R Z7161 u110 110),Z1618,Z1618⟩,Z2839,Z4052⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4636,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1018,(R (R (R Z6476 u24 24) u88 88) u111 111),Z1018,Z1018⟩,⟨(R u112 (R u104 Z2055 104) 112),(R Z7450 u80 80),(R u112 (R u104 Z2055 104) 112),(R u112 (R u104 Z2055 104) 112)⟩,Z3158⟩,⟨⟨(R Z294 u69 69),(R Z4865 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1354,Z6839,Z1354,Z1354⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z7795 u128 128),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3441⟩,⟨⟨Z570,Z5357,Z570,Z570⟩,⟨Z1523,(R (R Z7030 u111 111) u128 128),Z1523,Z1523⟩,(R u52 Z2667 52),Z3752⟩,⟨⟨Z728,Z5965,Z728,Z728⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7203 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R (R Z2907 u88 88) u116 116) u128 128),Z4176⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R Z6678 u111 111),Z1095,Z1095⟩,⟨Z2134,(R (R Z7509 u24 24) u88 88),Z2134,Z2134⟩,Z3211⟩,⟨⟨(R Z352 u69 69),(R Z4903 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1389 91),(R Z6902 u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2541,Z3564⟩,⟨⟨Z630,Z5414,Z630,Z630⟩,⟨Z1540,(R (R (R Z7070 u24 24) u80 80) u88 88),Z1540,Z1540⟩,Z2753,Z3824⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z6078 u110 110),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1788,Z7263,Z1788,Z1788⟩,(R u121 Z2943 121),Z4304⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4767 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R Z6758 u110 110),Z1148,Z1148⟩,⟨(R u108 Z2205 108),(R (R Z7643 u24 24) u88 88),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3279⟩,⟨⟨Z472,Z5127,Z472,Z472⟩,⟨(R u91 Z1424 91),Z6929,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2591 u116 116),Z3632⟩,⟨⟨(R Z670 u69 69),Z5747,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1565 27),(R (R (R Z7112 u24 24) u88 88) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2800 u102 102),Z3880⟩,⟨⟨Z905,(R (R Z6245 u24 24) u88 88),Z905,Z905⟩,⟨(R u108 Z1853 108),(R (R (R Z7337 u24 24) u88 88) u110 110),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2978 121),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4580,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z954 27),(R (R Z6453 u24 24) u88 88),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1972 37),(R (R (R Z7424 u24 24) u80 80) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z191,(R Z4827 u8 8),Z191,Z191⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6801 u111 111),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),(R (R (R Z7687 u24 24) u88 88) u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3382⟩,⟨⟨(R u27 Z522 27),Z5189,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1496,(R (R Z6979 u24 24) u88 88),Z1496,Z1496⟩,(R u52 Z2655 52),Z3708⟩,⟨⟨Z690,Z5787,Z690,Z690⟩,⟨(R Z1631 u24 24),Z7170,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2847,Z4104⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4676,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z6485 u24 24) u88 88),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u57 Z2067 57),(R (R Z7456 u80 80) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3174⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4873 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1358,(R Z6851 u111 111),Z1358,Z1358⟩,⟨(R Z2403 u48 48),(R Z7846 u111 111),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3469⟩,⟨⟨(R Z588 u44 44),Z5377,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1527,(R (R Z7041 u24 24) u88 88),Z1527,Z1527⟩,(R u37 Z2706 37),Z3757⟩,⟨⟨Z734,(R (R Z5983 u24 24) u88 88),Z734,Z734⟩,⟨(R Z1733 u38 38),(R (R Z7229 u24 24) u88 88),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u121 Z2930 121),Z4212⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4736 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R (R Z6719 u24 24) u88 88),Z1115,Z1115⟩,⟨(R u108 Z2145 108),Z7528,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4951,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1393 91),Z6908,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2557 52),Z3572⟩,⟨⟨Z644,Z5495,Z644,Z644⟩,⟨Z1544,(R (R Z7077 u80 80) u111 111),Z1544,Z1544⟩,Z2766,Z3840⟩,⟨⟨(R u1 Z840 1),(R Z6112 u80 80),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1814,(R Z7285 u111 111),Z1814,Z1814⟩,(R u57 Z2950 57),Z4360⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4778 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1186 85),(R Z6764 u80 80),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2253 108),(R (R Z7650 u24 24) u88 88),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3321⟩,⟨⟨Z481,Z5145,Z481,Z481⟩,⟨(R u91 Z1428 91),(R Z6935 u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 Z2600 52),Z3639⟩,⟨⟨Z674,Z5751,Z674,Z674⟩,⟨(R u91 Z1580 91),(R (R (R Z7117 u24 24) u88 88) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2805 u102 102),Z3887⟩,⟨⟨Z909,(R Z6293 u80 80),Z909,Z909⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R (R Z7342 u24 24) u88 88) u128 128),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u121 Z2982 121),Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4588,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),(R (R Z6457 u24 24) u88 88),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R (R Z7431 u24 24) u80 80) u88 88),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4847 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1330,(R (R Z6820 u24 24) u88 88),Z1330,Z1330⟩,⟨(R u101 Z2322 101),(R Z7756 u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3390⟩,⟨⟨(R u91 Z546 91),Z5202,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1504,(R Z6995 u110 110),Z1504,Z1504⟩,(R u52 Z2659 52),Z3718⟩,⟨⟨Z705,Z5857,Z705,Z705⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z7182 u110 110),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,Z2856,Z4120⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1070 85),(R (R (R Z6491 u24 24) u88 88) u128 128),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2100 121),(R (R (R Z7478 u80 80) u110 110) u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3193⟩,⟨⟨(R Z324 u8 8),(R Z4890 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1380 91),(R Z6872 u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2407 u48 48),Z3488⟩,⟨⟨(R u108 Z600 108),Z5381,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1532,(R Z7048 u111 111),Z1532,Z1532⟩,(R u101 Z2732 101),Z3810⟩,⟨⟨(R Z771 u80 80),(R Z6008 u110 110),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1759 u102 102),(R (R Z7236 u24 24) u88 88),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2934 121),Z4244⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4752 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1129 85),(R Z6733 u80 80),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u108 Z2159 108),Z7564,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3265⟩,⟨⟨(R u65 Z434 65),Z5067,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1398 27),Z6915,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2577,Z3593⟩,⟨⟨Z651,Z5607,Z651,Z651⟩,⟨Z1549,(R (R Z7083 u24 24) u88 88),Z1549,Z1549⟩,(R Z2777 u38 38),Z3859⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6173 u80 80),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1822,(R Z7297 u80 80),Z1822,Z1822⟩,(R u57 Z2954 57),Z4408⟩⟩,⟨⟨⟨Z151,(R Z4795 u8 8),Z151,Z151⟩,⟨(R u85 Z1190 85),(R Z6773 u110 110),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 (R u108 Z2260 108) 112),(R (R Z7657 u24 24) u88 88),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,Z3339⟩,⟨⟨Z488,Z5152,Z488,Z488⟩,⟨Z1447,(R (R Z6941 u80 80) u111 111),Z1447,Z1447⟩,(R Z2641 u116 116),Z3645⟩,⟨⟨Z678,Z5774,Z678,Z678⟩,⟨(R u91 Z1590 91),(R Z7131 u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2821,(R Z4008 u8 8)⟩,⟨⟨Z922,(R Z6305 u80 80),Z922,Z922⟩,⟨(R u37 Z1885 37),(R (R Z7383 u110 110) u111 111),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 (R u27 Z3015 27) 57),Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4548,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R (R Z6353 u24 24) u88 88),Z932,Z932⟩,⟨(R u101 Z1898 101),(R (R (R Z7399 u24 24) u80 80) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3052⟩,⟨⟨Z173,(R Z4804 u8 8),Z173,Z173⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6784 u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u112 (R u108 Z2266 108) 112),(R (R (R Z7676 u24 24) u88 88) u110 110),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,Z3359⟩,⟨⟨Z506,Z5162,Z506,Z506⟩,⟨(R u85 Z1475 85),(R Z6953 u110 110),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u52 Z2648 52),Z3663⟩,⟨⟨Z683,Z5779,Z683,Z683⟩,⟨(R u91 Z1598 91),Z7142,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2834,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),(R (R (R Z6472 u24 24) u88 88) u110 110),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u112 (R u104 Z2045 104) 112),(R Z7444 u80 80),(R u112 (R u104 Z2045 104) 112),(R u112 (R u104 Z2045 104) 112)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4857 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1350,(R (R (R Z6828 u24 24) u88 88) u128 128),Z1350,Z1350⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z7785 u110 110),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3432⟩,⟨⟨(R u91 Z558 91),Z5301,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1515,(R Z7024 u110 110),Z1515,Z1515⟩,(R u52 Z2664 52),Z3747⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z5872,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7196 u80 80) u110 110),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u52 Z2864 52),Z4152⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4712,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6564,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2117,(R (R Z7503 u24 24) u88 88),Z2117,Z2117⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R Z348 u69 69),(R Z4900 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1385 91),(R Z6882 u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2525 121),Z3496⟩,⟨⟨(R Z612 u80 80),Z5408,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1537,Z7058,Z1537,Z1537⟩,(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨⟨Z778,(R (R Z6056 u24 24) u88 88),Z778,Z778⟩,⟨Z1765,Z7254,Z1765,Z1765⟩,(R u121 Z2940 121),Z4292⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4762 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z6752 u24 24) u88 88),Z1140,Z1140⟩,⟨(R Z2193 u44 44),(R (R Z7640 u24 24) u88 88),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3273⟩,⟨⟨Z455,Z5084,Z455,Z455⟩,⟨(R u91 Z1421 91),Z6922,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2588 u116 116),Z3614⟩,⟨⟨(R Z665 u69 69),Z5713,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1558 27),(R (R Z7107 u24 24) u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2792,Z3868⟩,⟨⟨Z898,Z6197,Z898,Z898⟩,⟨Z1848,(R (R Z7332 u24 24) u88 88),Z1848,Z1848⟩,(R u121 Z2975 121),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4568,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z936,(R (R Z6449 u24 24) u88 88),Z936,Z936⟩,⟨(R u37 Z1969 37),(R Z7408 u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3105⟩,⟨⟨Z188,(R Z4811 u8 8),Z188,Z188⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6792 u80 80) u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2273 108),(R (R (R (R Z7681 u24 24) u88 88) u111 111) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3376⟩,⟨⟨Z510,Z5184,Z510,Z510⟩,⟨Z1483,(R (R Z6973 u24 24) u88 88),Z1483,Z1483⟩,(R u52 Z2652 52),Z3670⟩,⟨⟨Z687,Z5784,Z687,Z687⟩,⟨Z1622,(R Z7164 u111 111),Z1622,Z1622⟩,Z2840,Z4080⟩⟩,⟨⟨⟨Z35,Z4640,Z35,Z35⟩,⟨Z1029,(R (R Z6481 u24 24) u88 88),Z1029,Z1029⟩,⟨(R u104 Z2056 104),(R Z7451 u80 80),(R u104 Z2056 104),(R u104 Z2056 104)⟩,Z3161⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4866 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1355,(R Z6842 u110 110),Z1355,Z1355⟩,⟨Z2395,(R (R Z7834 u110 110) u111 111),Z2395,Z2395⟩,Z3443⟩,⟨⟨Z576,Z5363,Z576,Z576⟩,⟨Z1524,Z7037,Z1524,Z1524⟩,(R u52 Z2670 52),Z3754⟩,⟨⟨Z729,(R Z5969 u80 80),Z729,Z729⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7205,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2915 57),Z4180⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4728,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R Z6680 u111 111),Z1112,Z1112⟩,⟨Z2135,(R (R Z7510 u24 24) u88 88),Z2135,Z2135⟩,Z3219⟩,⟨⟨(R u104 Z383 104),Z4905,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u91 Z1390 91),(R (R Z6905 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2544 52),Z3566⟩,⟨⟨Z640,Z5462,Z640,Z640⟩,⟨Z1541,(R Z7071 u80 80),Z1541,Z1541⟩,Z2758,Z3833⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z6080 u110 110),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1789,(R (R Z7278 u110 110) u111 111),Z1789,Z1789⟩,(R u121 Z2945 121),Z4308⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4768 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R Z6759 u111 111),Z1167,Z1167⟩,⟨(R Z2222 u111 111),(R (R (R Z7646 u24 24) u88 88) u110 110),(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3282⟩,⟨⟨Z475,Z5129,Z475,Z475⟩,⟨(R u91 Z1425 91),(R Z6931 u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2592,Z3633⟩,⟨⟨Z671,Z5748,Z671,Z671⟩,⟨(R u27 Z1566 27),(R (R (R Z7113 u24 24) u88 88) u111 111),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2802 u102 102),Z3881⟩,⟨⟨Z906,(R (R Z6246 u24 24) u88 88),Z906,Z906⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R (R Z7338 u24 24) u88 88) u111 111),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u121 Z2979 121),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4584,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z964 91),(R (R Z6454 u24 24) u88 88),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1973 37),(R (R (R Z7425 u24 24) u80 80) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z3116 57)⟩,⟨⟨Z192,(R Z4836 u8 8),Z192,Z192⟩,⟨Z1307,Z6803,Z1307,Z1307⟩,⟨(R u37 Z2285 37),(R Z7691 u110 110),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3384⟩,⟨⟨(R u27 Z531 27),Z5190,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1500,(R (R Z6980 u24 24) u88 88),Z1500,Z1500⟩,(R u52 Z2656 52),Z3710⟩,⟨⟨Z691,Z5788,Z691,Z691⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7173 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2850,Z4108⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z6486 u24 24) u88 88),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2086,(R Z7458 u80 80),Z2086,Z2086⟩,Z3177⟩,⟨⟨Z300,(R Z4874 u8 8),Z300,Z300⟩,⟨(R u27 Z1377 27),Z6854,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2404 u48 48),Z3470⟩,⟨⟨(R Z589 u44 44),Z5378,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1528,Z7042,Z1528,Z1528⟩,(R u37 Z2708 37),Z3763⟩,⟨⟨Z739,(R (R Z5984 u24 24) u88 88),Z739,Z739⟩,⟨(R Z1734 u38 38),(R (R (R Z7232 u24 24) u88 88) u110 110),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2931 121),Z4216⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4740 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1126 85),Z6721,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z2147 108),Z7537,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z406,Z5020,Z406,Z406⟩,⟨(R u27 Z1395 27),(R Z6911 u110 110),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2560,Z3574⟩,⟨⟨Z645,Z5550,Z645,Z645⟩,⟨Z1545,(R Z7079 u80 80),Z1545,Z1545⟩,Z2771,Z3841⟩,⟨⟨(R u65 Z859 65),(R (R Z6121 u24 24) u88 88),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1817,(R Z7293 u80 80),Z1817,Z1817⟩,(R u57 Z2951 57),Z4364⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4784 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1187 85),(R (R Z6767 u24 24) u88 88),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 (R u108 Z2255 108) 112),(R (R (R Z7651 u24 24) u88 88) u128 128),(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,Z3322⟩,⟨⟨Z482,Z5146,Z482,Z482⟩,⟨(R u91 Z1429 91),(R Z6936 u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2613,Z3641⟩,⟨⟨Z675,Z5752,Z675,Z675⟩,⟨(R u91 Z1584 91),Z7119,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2806,Z3891⟩,⟨⟨Z911,(R (R (R Z6301 u24 24) u80 80) u88 88),Z911,Z911⟩,⟨(R u37 Z1879 37),(R Z7347 u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4600,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),(R (R Z6458 u24 24) u88 88),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R (R Z7432 u24 24) u80 80) u88 88),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4849 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1331,(R (R (R Z6823 u24 24) u88 88) u110 110),Z1331,Z1331⟩,⟨(R (R Z2325 u110 110) u111 111),(R Z7757 u110 110),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3412⟩,⟨⟨(R u91 Z550 91),Z5236,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1507,Z6998,Z1507,Z1507⟩,(R u52 Z2660 52),Z3742⟩,⟨⟨Z714,Z5863,Z714,Z714⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z7190 u24 24) u80 80) u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,Z2858,Z4124⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1073 85),(R (R (R Z6492 u24 24) u88 88) u128 128),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u121 Z2102 121),(R (R Z7480 u80 80) u111 111),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3202⟩,⟨⟨Z326,(R Z4891 u8 8),Z326,Z326⟩,⟨(R u91 Z1381 91),(R (R Z6873 u110 110) u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u57 Z2493 57),Z3489⟩,⟨⟨Z605,Z5403,Z605,Z605⟩,⟨Z1533,Z7050,Z1533,Z1533⟩,(R u101 Z2734 101),Z3811⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6009 u111 111),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1760 u102 102),(R (R (R Z7237 u24 24) u88 88) u128 128),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2935 121),Z4248⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4753 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1130 85),(R (R Z6736 u24 24) u88 88),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z2168 u110 110),(R (R Z7633 u24 24) u88 88),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3266⟩,⟨⟨(R u65 Z437 65),Z5070,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1399 27),(R Z6916 u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2584,Z3596⟩,⟨⟨Z654,Z5616,Z654,Z654⟩,⟨Z1550,Z7085,Z1550,Z1550⟩,(R Z2778 u38 38),Z3861⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6185 u24 24) u88 88),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u52 Z1828 52),(R (R Z7301 u80 80) u110 110),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z2955 57),Z4412⟩⟩,⟨⟨⟨Z161,(R Z4796 u8 8),Z161,Z161⟩,⟨Z1193,(R Z6774 u111 111),Z1193,Z1193⟩,⟨(R u112 (R u108 Z2261 108) 112),(R (R Z7658 u24 24) u88 88),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,Z3341⟩,⟨⟨Z492,Z5153,Z492,Z492⟩,⟨(R Z1468 u21 21),(R Z6943 u80 80),(R Z1468 u21 21),(R Z1468 u21 21)⟩,(R Z2642 u116 116),Z3647⟩,⟨⟨Z679,Z5775,Z679,Z679⟩,⟨(R u91 Z1591 91),(R Z7132 u111 111),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2824,(R Z4012 u8 8)⟩,⟨⟨Z924,(R Z6313 u80 80),Z924,Z924⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7385 u110 110),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 (R u91 Z3029 91) 121),Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4552,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,(R (R Z6354 u24 24) u88 88),Z933,Z933⟩,⟨(R u101 Z1899 101),(R Z7401 u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z3075 u44 44)⟩,⟨⟨Z178,(R Z4807 u8 8),Z178,Z178⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6787 u80 80) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u112 (R u108 Z2267 108) 112),(R (R (R (R Z7677 u24 24) u88 88) u110 110) u128 128),(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,Z3372⟩,⟨⟨Z507,Z5163,Z507,Z507⟩,⟨Z1476,Z6956,Z1476,Z1476⟩,(R u52 Z2649 52),Z3665⟩,⟨⟨Z684,Z5780,Z684,Z684⟩,⟨Z1603,Z7143,Z1603,Z1603⟩,Z2836,(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R (R (R Z6473 u24 24) u88 88) u111 111),Z989,Z989⟩,⟨(R u104 Z2047 104),(R (R Z7447 u80 80) u110 110),(R u104 Z2047 104),(R u104 Z2047 104)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z272 u38 38),(R Z4858 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1352,(R Z6833 u110 110),Z1352,Z1352⟩,⟨(R (R Z2353 u38 38) u48 48),(R Z7788 u111 111),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3433⟩,⟨⟨Z560,Z5321,Z560,Z560⟩,⟨Z1516,(R Z7028 u111 111),Z1516,Z1516⟩,(R u52 Z2665 52),Z3749⟩,⟨⟨Z724,Z5958,Z724,Z724⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7199 u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u52 Z2870 52),Z4156⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z6664 u110 110),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2122,(R (R (R Z7506 u24 24) u88 88) u110 110),Z2122,Z2122⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z349 u69 69),(R Z4901 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1387 91),(R (R Z6889 u24 24) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2529 121),Z3536⟩,⟨⟨Z618,Z5409,Z618,Z618⟩,⟨Z1538,Z7059,Z1538,Z1538⟩,(R u101 (R u85 Z2745 85) 101),Z3822⟩,⟨⟨Z783,Z6062,Z783,Z783⟩,⟨Z1773,(R Z7259 u110 110),Z1773,Z1773⟩,(R u121 Z2941 121),Z4296⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4765 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,Z6754,Z1141,Z1141⟩,⟨(R Z2194 u44 44),(R (R Z7641 u24 24) u88 88),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3275⟩,⟨⟨Z459,Z5085,Z459,Z459⟩,⟨(R u91 Z1422 91),(R Z6926 u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2589 u116 116),Z3619⟩,⟨⟨(R Z666 u69 69),Z5714,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1559 27),(R (R Z7108 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2794,Z3875⟩,⟨⟨Z901,(R Z6213 u111 111),Z901,Z901⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z7333 u24 24) u88 88),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u121 Z2976 121),Z4456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z941 27),(R (R Z6450 u24 24) u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1970 37),(R Z7409 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z189,(R Z4812 u8 8),Z189,Z189⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6794 u24 24) u88 88),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,(R (R Z7685 u24 24) u88 88),Z2276,Z2276⟩,Z3378⟩,⟨⟨Z511,Z5187,Z511,Z511⟩,⟨(R u85 Z1487 85),(R (R (R Z6976 u24 24) u88 88) u110 110),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u52 Z2653 52),Z3706⟩,⟨⟨Z688,Z5785,Z688,Z688⟩,⟨(R Z1627 u24 24),(R Z7165 u111 111),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2841,Z4084⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),(R (R Z6482 u24 24) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u112 (R u104 Z2057 104) 112),(R (R Z7452 u80 80) u128 128),(R u112 (R u104 Z2057 104) 112),(R u112 (R u104 Z2057 104) 112)⟩,Z3172⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4867 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1356,(R Z6843 u111 111),Z1356,Z1356⟩,⟨Z2401,(R (R Z7835 u110 110) u111 111),Z2401,Z2401⟩,Z3446⟩,⟨⟨Z577,Z5367,Z577,Z577⟩,⟨Z1525,(R Z7038 u80 80),Z1525,Z1525⟩,Z2700,Z3755⟩,⟨⟨Z731,(R (R Z5981 u24 24) u88 88),Z731,Z731⟩,⟨Z1712,(R (R Z7227 u24 24) u88 88),Z1712,Z1712⟩,(R u57 Z2924 57),Z4184⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4732,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z6688 u111 111) u128 128),Z1113,Z1113⟩,⟨(R Z2140 u44 44),(R (R (R Z7511 u24 24) u88 88) u128 128),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3225⟩,⟨⟨(R u104 Z386 104),Z4911,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1391 91),Z6906,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 Z2553 52),Z3569⟩,⟨⟨Z642,Z5467,Z642,Z642⟩,⟨Z1542,(R Z7072 u80 80),Z1542,Z1542⟩,Z2760,Z3835⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z6092,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1812,(R Z7280 u110 110),Z1812,Z1812⟩,(R u57 Z2947 57),Z4312⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4773 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,Z6761,Z1168,Z1168⟩,⟨(R u112 (R u108 Z2250 108) 112),(R (R (R Z7647 u24 24) u88 88) u111 111),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,(R Z3288 u48 48)⟩,⟨⟨Z478,Z5138,Z478,Z478⟩,⟨(R u91 Z1426 91),(R Z6932 u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2593 u116 116),Z3635⟩,⟨⟨Z672,Z5749,Z672,Z672⟩,⟨(R u27 Z1570 27),(R (R Z7115 u24 24) u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2803 u102 102),Z3883⟩,⟨⟨Z907,Z6257,Z907,Z907⟩,⟨(R u104 Z1857 104),(R (R Z7340 u24 24) u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z2980 121),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4585,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),(R (R Z6455 u24 24) u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1974 37),(R (R (R (R Z7428 u24 24) u80 80) u88 88) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z193,(R Z4838 u8 8),Z193,Z193⟩,⟨Z1324,(R (R Z6818 u24 24) u88 88),Z1324,Z1324⟩,⟨(R u37 Z2291 37),(R Z7696 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3385⟩,⟨⟨(R u91 Z541 91),Z5191,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1501,(R (R (R Z6981 u24 24) u88 88) u128 128),Z1501,Z1501⟩,(R u52 Z2657 52),Z3713⟩,⟨⟨Z702,Z5853,Z702,Z702⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z7176 u24 24) u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,Z2853,Z4112⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1041 u88 88) u116 116),(R (R (R Z6489 u24 24) u88 88) u128 128),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u121 Z2093 121),(R (R (R Z7474 u80 80) u110 110) u111 111),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3178⟩,⟨⟨(R Z322 u8 8),(R Z4877 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1378 91),(R (R Z6869 u110 110) u111 111),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2405 u48 48),Z3472⟩,⟨⟨Z593,Z5379,Z593,Z593⟩,⟨Z1529,Z7044,Z1529,Z1529⟩,(R u37 Z2712 37),Z3774⟩,⟨⟨Z761,Z5985,Z761,Z761⟩,⟨(R Z1735 u38 38),(R (R (R Z7233 u24 24) u88 88) u111 111),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2932 121),Z4232⟩⟩,⟨⟨⟨Z87,(R Z4748 u8 8),Z87,Z87⟩,⟨(R u85 Z1127 85),Z6729,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2157 108),(R (R Z7552 u110 110) u111 111),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u1 Z411 1),Z5051,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1396 27),(R Z6912 u111 111),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2573,Z3575⟩,⟨⟨Z647,Z5600,Z647,Z647⟩,⟨Z1546,(R Z7080 u80 80),Z1546,Z1546⟩,(R Z2774 u38 38),Z3854⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6122 u24 24) u88 88),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1818,(R (R (R Z7295 u24 24) u80 80) u88 88),Z1818,Z1818⟩,(R u57 Z2952 57),Z4384⟩⟩,⟨⟨⟨Z139,(R Z4788 u8 8),Z139,Z139⟩,⟨(R u85 Z1188 85),Z6768,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 (R u108 Z2256 108) 112),(R (R (R Z7654 u24 24) u88 88) u110 110),(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,Z3326⟩,⟨⟨Z484,Z5147,Z484,Z484⟩,⟨(R u91 Z1430 91),(R Z6937 u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2632,Z3642⟩,⟨⟨Z676,Z5760,Z676,Z676⟩,⟨(R u91 Z1585 91),(R Z7122 u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2811,(R Z3980 u8 8)⟩,⟨⟨Z916,(R (R (R Z6302 u24 24) u80 80) u88 88),Z916,Z916⟩,⟨(R u37 Z1880 37),(R Z7356 u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4604,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),(R (R Z6460 u24 24) u88 88),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1996 101),(R (R (R (R Z7433 u24 24) u80 80) u88 88) u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z247,(R Z4853 u8 8),Z247,Z247⟩,⟨Z1344,(R (R (R Z6824 u24 24) u88 88) u111 111),Z1344,Z1344⟩,⟨Z2335,(R Z7761 u111 111),Z2335,Z2335⟩,Z3413⟩,⟨⟨(R u91 Z554 91),Z5273,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1511,(R Z7003 u110 110),Z1511,Z1511⟩,(R u52 Z2661 52),Z3743⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z5869,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z7191 u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,Z2859,Z4140⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4700,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1083 85),Z6497,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u121 Z2106 121),(R (R Z7487 u80 80) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z332,(R Z4892 u8 8),Z332,Z332⟩,⟨(R u91 Z1382 91),(R Z6875 u111 111),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u57 Z2499 57),Z3491⟩,⟨⟨(R u108 Z606 108),Z5404,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1534,Z7051,Z1534,Z1534⟩,(R u101 (R u85 Z2736 85) 101),Z3813⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6044 u80 80),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1761 u102 102),Z7238,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2936 121),Z4272⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4757 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1131 85),Z6738,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2170,(R (R Z7634 u24 24) u88 88),Z2170,Z2170⟩,Z3268⟩,⟨⟨(R u65 Z441 65),Z5078,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1400 27),(R Z6917 u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2585,Z3603⟩,⟨⟨Z657,Z5671,Z657,Z657⟩,⟨Z1551,(R Z7089 u110 110),Z1551,Z1551⟩,(R Z2779 u38 38),Z3863⟩,⟨⟨Z883,(R (R Z6186 u24 24) u88 88),Z883,Z883⟩,⟨(R u52 Z1834 52),(R Z7304 u80 80),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 Z2956 57),Z4428⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4798 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1194,(R (R (R Z6781 u24 24) u80 80) u88 88),Z1194,Z1194⟩,⟨(R u112 (R u108 Z2262 108) 112),(R (R (R Z7659 u24 24) u88 88) u128 128),(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,Z3351⟩,⟨⟨Z497,Z5154,Z497,Z497⟩,⟨(R Z1469 u21 21),(R Z6944 u80 80),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R Z2644 u116 116),Z3649⟩,⟨⟨Z680,Z5776,Z680,Z680⟩,⟨(R u91 Z1592 91),Z7134,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2829,(R Z4016 u8 8)⟩,⟨⟨Z927,(R (R Z6326 u80 80) u110 110),Z927,Z927⟩,⟨(R u101 Z1894 101),(R Z7386 u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25701 ok25701)
