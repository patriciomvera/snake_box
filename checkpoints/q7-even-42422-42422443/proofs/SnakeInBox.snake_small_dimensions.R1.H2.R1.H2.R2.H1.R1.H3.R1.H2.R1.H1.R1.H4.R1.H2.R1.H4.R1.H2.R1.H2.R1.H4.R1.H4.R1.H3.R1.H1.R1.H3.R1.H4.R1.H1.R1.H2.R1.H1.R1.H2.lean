import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s11181 : Store4 := (node (node (node (node (node (lf 57349) (lf 1744981) (lf 954873079682203720) (lf 57349)) (node (lf 83418980840616371656237074) (lf 1108013067185963174) (lf 76970511679500) (lf 83418980840616371656237074)) (node (lf 253981) (lf 68727732019261) (lf 127550328537102) (lf 253981)) (node (lf 1564823) (lf 3211609) (lf 84668704292890) (lf 1564823))) (node (node (lf 1409392645) (lf 66526426865737) (lf 1117015860944175200) (lf 1409392645)) (node (lf 84122707067016) (lf 110016382146554406048989228) (lf 76971719917580) (lf 84122707067016)) (node (lf 15503532199) (lf 70927023808609) (lf 129749620391950) (lf 15503532199)) (node (lf 8523341855) (lf 3211625) (lf 5906137136) (lf 8523341855))) (node (node (lf 11208302727) (lf 139103322218709) (lf 630578715562180616) (lf 11208302727)) (node (lf 51129237069837) (lf 70926084202601) (lf 738671705165299726) (lf 51129237069837)) (node (lf 59926672416805) (lf 3195157) (lf 1062970465587003406) (lf 59926672416805)) (node (lf 97926090784102505085681668) (lf 7822122132363240767512) (lf 127550328864816) (lf 97926090784102505085681668))) (node (node (lf 11544002701) (lf 7181492323) (lf 693629112627183624) (lf 11544002701)) (node (lf 121508719730843) (lf 16443416757) (lf 90163174998030) (lf 121508719730843)) (node (lf 61026184060943) (lf 3195205) (lf 81369766428692) (lf 61026184060943)) (node (lf 15638012041) (lf 9371846796239801221150) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 155655) (lf 51132995510293) (lf 9298122893429356281928) (lf 155655)) (node (lf 7822230218758660702340) (lf 62129454227497) (lf 1044912086343335948) (lf 7822230218758660702340)) (node (lf 1368227) (lf 139105067180253) (lf 103358656905230) (lf 1368227)) (node (lf 12416622761) (lf 3244381) (lf 90166262104100) (lf 12416622761))) (node (node (lf 4630814725) (lf 103972048137830297584173128) (lf 1144050653250650224) (lf 4630814725)) (node (lf 85232590831888008332066826) (lf 15906668716) (lf 1062926485121531916) (lf 85232590831888008332066826)) (node (lf 57727112224777) (lf 70927023611969) (lf 127550328717326) (lf 57727112224777)) (node (lf 17114325179) (lf 3244397) (lf 129749620391984) (lf 17114325179))) (node (node (lf 900812293645844612) (lf 138553297895580) (lf 738665108095483912) (lf 900812293645844612)) (node (lf 6241361941) (lf 111830139851395718072385586) (lf 81368558239758) (lf 6241361941)) (node (lf 59926403915789) (lf 3162395) (lf 7382745102) (lf 59926403915789)) (node (lf 12027736550504451858498) (lf 900803495874592792) (lf 120952588042288) (lf 12027736550504451858498))) (node (node (lf 122893) (lf 59930430971973) (lf 74772696662024) (lf 122893)) (node (lf 990878240020267148) (lf 2089207) (lf 990882084149297166) (lf 990878240020267148)) (node (lf 1482931) (lf 3342661) (lf 81371242823700) (lf 1482931)) (node (lf 12175328519691929403402) (lf 9150485872852442087464) (lf 12175328519691929403402) (lf 12175328519691929403402)))) (node (node (node (lf 1106053) (lf 52232775721031) (lf 9150611991234194735176) (lf 1106053)) (node (lf 10671546515) (lf 66528037642313) (lf 666609713886167052) (lf 10671546515)) (node (lf 88255274414894044026257412) (lf 139104127525053) (lf 1062952873400696846) (lf 88255274414894044026257412)) (node (lf 16711622809) (lf 3162463) (lf 103358791122992) (lf 16711622809))) (node (node (lf 10000375941) (lf 6376087579) (lf 81371846574094) (lf 10000375941)) (node (lf 102265185853586) (lf 62129856897071) (lf 76970512121868) (lf 102265185853586)) (node (lf 1044936279962452104) (lf 70926620958785) (lf 120952453791758) (lf 1044936279962452104)) (node (lf 8657575997) (lf 3285391) (lf 120952453644336) (lf 8657575997))) (node (node (lf 106507) (lf 12913288357932668993566) (lf 74771488423944) (lf 106507)) (node (lf 51129237020685) (lf 2056403) (lf 1062930883167813646) (lf 51129237020685)) (node (lf 15906218149) (lf 3293467) (lf 1153049056546455566) (lf 15906218149)) (node (lf 1646665) (lf 7822131141761518780444) (lf 129749620604976) (lf 1646665))) (node (node (lf 401421) (lf 130307766132901) (lf 1062924286098276360) (lf 401421)) (node (lf 6375596059) (lf 1153058410315284664) (lf 90167335747598) (lf 6375596059)) (node (lf 6936804533563976614036) (lf 3260743) (lf 846761396367917082) (lf 6936804533563976614036)) (node (lf 7315628109) (lf 900825486107148352) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 1335431) (lf 16510541974) (lf 1117009263874408532) (lf 1335431)) (node (lf 14429642887) (lf 108807456308923179341512744) (lf 738667307924226060) (lf 14429642887)) (node (lf 8412490009117514285188) (lf 140754603131070) (lf 5906137102) (lf 8412490009117514285188)) (node (lf 95509714830349899516968988) (lf 3318163) (lf 1062952873400696880) (lf 95509714830349899516968988))) (node (node (lf 4764852231) (lf 105180088500219139439820828) (lf 120952453488688) (lf 4764852231)) (node (lf 4093878299) (lf 13503584177088541540398) (lf 76971720097804) (lf 4093878299)) (node (lf 12483657890) (lf 3260685) (lf 7382695950) (lf 12483657890)) (node (lf 565315) (lf 3252619) (lf 7382548528) (lf 565315))) (node (node (lf 81000834017453136196747268) (lf 6510338137) (lf 1044909887320080392) (lf 81000834017453136196747268)) (node (lf 103914386186389) (lf 16712114405) (lf 84666958954510) (lf 103914386186389)) (node (lf 103915460010125) (lf 3309885) (lf 693635709696950292) (lf 103915460010125)) (node (lf 48933166964745) (lf 954848890426392604) (lf 1153051255569743920) (lf 48933166964745))) (node (node (lf 10403094675) (lf 1099008067021611172) (lf 693631310173945868) (lf 10403094675)) (node (lf 10671571094) (lf 17114833147) (lf 4698013710) (lf 10671571094)) (node (lf 1564857) (lf 3260747) (lf 990876586591256602) (lf 1564857)) (node (lf 1835208) (lf 9371954901322555981888) (lf 1835208) (lf 1835208))))) (node (node (node (node (lf 155653) (lf 51133264076869) (lf 8265105225299742343240) (lf 155653)) (node (lf 83418980840616371454885892) (lf 135255501365414) (lf 76971719639052) (lf 83418980840616371454885892)) (node (lf 794649) (lf 70926889492541) (lf 129749620228110) (lf 794649)) (node (lf 1368215) (lf 3277145) (lf 90164517273636) (lf 1368215))) (node (node (lf 4630618117) (lf 48933972287513) (lf 1144037459111051360) (lf 4630618117)) (node (lf 101165338640532) (lf 110016824881924623630434348) (lf 990868890009862156) (lf 101165338640532)) (node (lf 15503515811) (lf 70927023808577) (lf 7382532110) (lf 15503515811)) (node (lf 17114341567) (lf 3309929) (lf 120952453627952) (lf 17114341567))) (node (node (lf 1122313) (lf 139103322218653) (lf 630578717843881992) (lf 1122313)) (node (lf 51131384569883) (lf 62129856913457) (lf 81367081844750) (lf 51131384569883)) (node (lf 59927477755949) (lf 3227925) (lf 120953661784078) (lf 59927477755949)) (node (lf 97926681079912863791333380) (lf 8412471985918548705304) (lf 129749620555824) (lf 97926681079912863791333380))) (node (node (lf 94568470126724) (lf 15504023779) (lf 738665108900970504) (lf 94568470126724)) (node (lf 103914386137229) (lf 974951) (lf 90164517175310) (lf 103914386137229)) (node (lf 12752117926) (lf 3227973) (lf 990873288056373268) (lf 12752117926)) (node (lf 15570903176) (lf 7822320299542938452008) (lf 15570903176) (lf 15570903176)))) (node (node (node (lf 286727) (lf 120960574963860) (lf 9371909869724328706120) (lf 286727)) (node (lf 10268893331) (lf 66527500738633) (lf 1062926485121253388) (lf 10268893331)) (node (lf 1351717) (lf 141304224653533) (lf 103358791122958) (lf 1351717)) (node (lf 12416622745) (lf 3277149) (lf 1044925280483147812) (lf 12416622745))) (node (node (lf 9463472261) (lf 103971162662587912732344344) (lf 76969236611084) (lf 9463472261)) (node (lf 86871888846994) (lf 16913375404) (lf 76973196312588) (lf 86871888846994)) (node (lf 92919941079177) (lf 70926889590897) (lf 129749620408334) (lf 92919941079177)) (node (lf 12819226783) (lf 3260781) (lf 7382532144) (lf 12819226783))) (node (node (lf 7379454317793297612932) (lf 12913288357932669026390) (lf 74770012028936) (lf 7379454317793297612932)) (node (lf 4093878285) (lf 2056437) (lf 81369766199310) (lf 4093878285)) (node (lf 59927477723149) (lf 3195163) (lf 140746079059982) (lf 59927477723149)) (node (lf 12027664485213765386246) (lf 954846691403137048) (lf 1062970465587003440) (lf 12027664485213765386246))) (node (node (lf 122889) (lf 59930430971941) (lf 990866690986606600) (lf 122889)) (node (lf 990895282651873428) (lf 2023655) (lf 90166262005774) (lf 990895282651873428)) (node (lf 1532083) (lf 3162439) (lf 1153002877057630228) (lf 1532083)) (node (lf 6241755205) (lf 1026913081534218280) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 1204357) (lf 16510542034) (lf 1035937872975020104) (lf 1204357)) (node (lf 14429642899) (lf 66528037642281) (lf 6936642381429482881036) (lf 14429642899)) (node (lf 88255274414894044227608580) (lf 70927023726687) (lf 103361475477518) (lf 88255274414894044227608580)) (node (lf 12685107355) (lf 3211615) (lf 103359999082544) (lf 12685107355))) (node (node (lf 11074117765) (lf 104576584825608357357961242) (lf 3422945294) (lf 11074117765)) (node (lf 1286173) (lf 69826438324327) (lf 76971720081420) (lf 1286173)) (node (lf 12550774947) (lf 70926084087873) (lf 6308954126) (lf 12550774947)) (node (lf 8657575985) (lf 3309935) (lf 6308806704) (lf 8657575985))) (node (node (lf 122891) (lf 53332690051161) (lf 74772696383496) (lf 122891)) (node (lf 51131384569877) (lf 1728691) (lf 81371242594318) (lf 51131384569877)) (node (lf 12684992653) (lf 3326235) (lf 129749754937358) (lf 12684992653)) (node (lf 48933166964805) (lf 6641602571436743295004) (lf 140746079060016) (lf 48933166964805))) (node (node (lf 401417) (lf 134705812644005) (lf 74774173057032) (lf 401417)) (node (lf 6375596047) (lf 1121531563521933496) (lf 1153011673150554126) (lf 6375596047)) (node (lf 9002857885867424759956) (lf 3293511) (lf 84666959134746) (lf 9002857885867424759956)) (node (lf 6241755149) (lf 9371909865326282195008) (lf 6241755149) (lf 6241755149)))) (node (node (node (lf 1335443) (lf 66526426882121) (lf 1035945569556414550) (lf 1335443)) (node (lf 5972893717) (lf 136904835899561) (lf 846753699786522636) (lf 5972893717)) (node (lf 8412526037914533249156) (lf 140204511772862) (lf 120952453627918) (lf 8412526037914533249156)) (node (lf 103916399665309) (lf 3342687) (lf 103361475477552) (lf 103916399665309))) (node (node (lf 4764917767) (lf 105181121531399715726917660) (lf 120954265763888) (lf 4764917767)) (node (lf 6241361947) (lf 62129856946281) (lf 1044912086343794700) (lf 6241361947)) (node (lf 1417261) (lf 3326221) (lf 140746079010830) (lf 1417261)) (node (lf 581699) (lf 3187075) (lf 140746078863408) (lf 581699))) (node (node (lf 94568470126724) (lf 8657838175) (lf 1062924286097997832) (lf 94568470126724)) (node (lf 121506572230805) (lf 16712114389) (lf 84668301131790) (lf 121506572230805)) (node (lf 130303739076749) (lf 3350935) (lf 846758097833033748) (lf 130303739076749)) (node (lf 57730333745221) (lf 9371909845535072895004) (lf 140746079191088) (lf 57730333745221))) (node (node (lf 1220629) (lf 61029942616135) (lf 738667307118739468) (lf 1220629)) (node (lf 12751986842) (lf 16980598971) (lf 5905973262) (lf 12751986842)) (node (lf 1515687) (lf 3293515) (lf 1062934181702926362) (lf 1515687)) (node (lf 102157552558725185994768402) (lf 1116998268758130752) (lf 102157552558725185994768402) (lf 102157552558725185994768402))))) (node (node (node (node (lf 286725) (lf 51133264076821) (lf 963880278936961096) (lf 286725)) (node (lf 83418980840616371656237060) (lf 66528037642341) (lf 990868890009583628) (lf 83418980840616371656237060)) (node (lf 11208532131) (lf 68727329366077) (lf 7382368270) (lf 11208532131)) (node (lf 9076653869361316282518) (lf 3490139) (lf 90164651491364) (lf 9076653869361316282518))) (node (node (lf 2483200005) (lf 66526426865689) (lf 9372063005305799114848) (lf 2483200005)) (node (lf 101165338624136) (lf 110016824868412175078228012) (lf 76972122570764) (lf 101165338624136)) (node (lf 11745419399) (lf 70927023743073) (lf 5906153486) (lf 11745419399)) (node (lf 12819325103) (lf 3178861) (lf 6308790320) (lf 12819325103))) (node (node (lf 756688309476966532) (lf 138553499295956) (lf 666607512983814152) (lf 756688309476966532)) (node (lf 1946329101) (lf 70926084202545) (lf 846758097832804366) (lf 1946329101)) (node (lf 59926672416781) (lf 3277077) (lf 127550328913934) (lf 59926672416781)) (node (lf 97926681115941660810297348) (lf 756688307798474776) (lf 7382695984) (lf 97926681115941660810297348))) (node (node (lf 3154370575) (lf 15504007331) (lf 846751500763267080) (lf 3154370575)) (node (lf 121506572181645) (lf 974935) (lf 90164651393038) (lf 121506572181645)) (node (lf 26941189365801) (lf 3260741) (lf 81370169081876) (lf 26941189365801)) (node (lf 745549) (lf 8412616109902717845544) (lf 745549) (lf 745549)))) (node (node (node (lf 286739) (lf 134155184283796) (lf 1008916275210747976) (lf 286739)) (node (lf 10268893319) (lf 66527500738601) (lf 76973196034060) (lf 10268893319)) (node (lf 88255274414894044227608610) (lf 141304224522429) (lf 103359999082510) (lf 88255274414894044227608610)) (node (lf 16711622837) (lf 3293533) (lf 1062939679261065252) (lf 16711622837))) (node (node (lf 10000343173) (lf 6376104027) (lf 76973800013836) (lf 10000343173)) (node (lf 102265185861787) (lf 138554371768492) (lf 1152998479011119116) (lf 102265185861787)) (node (lf 128104447385737) (lf 70926621089889) (lf 7382548494) (lf 128104447385737)) (node (lf 17114325151) (lf 3309933) (lf 140746078847024) (lf 17114325151))) (node (node (lf 900812294652502150) (lf 12913153249393756520478) (lf 846751500762988552) (lf 900812294652502150)) (node (lf 6241361933) (lf 2007267) (lf 990873288056143886) (lf 6241361933)) (node (lf 12684992677) (lf 3244315) (lf 1062977062656868366) (lf 12684992677)) (node (lf 12027736542807803314182) (lf 963853890657894424) (lf 120953661784112) (lf 12027736542807803314182))) (node (node (lf 401423) (lf 57731139018789) (lf 74773099315208) (lf 401423)) (node (lf 990895282651824268) (lf 2023639) (lf 1044925280483049486) (lf 990895282651824268)) (node (lf 33538661720085) (lf 3211591) (lf 8117414150532183326740) (lf 33538661720085)) (node (lf 7315497029) (lf 9150611973642008690728) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 1335429) (lf 135254360342678) (lf 1117002666804641864) (lf 1335429)) (node (lf 10671546503) (lf 62129453998121) (lf 8117234002149041668108) (lf 10671546503)) (node (lf 6641602578041397330052) (lf 140754603163894) (lf 1153024867290284046) (lf 6641602578041397330052)) (node (lf 9224227824150620029082) (lf 3244383) (lf 990895278289027120) (lf 9224227824150620029082))) (node (node (lf 11074183301) (lf 1810525) (lf 127550328561678) (lf 11074183301)) (node (lf 1946378261) (lf 69826438324271) (lf 1044912086343778316) (lf 1946378261)) (node (lf 11678351522) (lf 3318163) (lf 127550328864782) (lf 11678351522)) (node (lf 140750441922748) (lf 3506547) (lf 127550328717360) (lf 140750441922748))) (node (node (lf 221195) (lf 6510338141) (lf 990866690986328072) (lf 221195)) (node (lf 51131384569869) (lf 8389599349) (lf 84665616777230) (lf 51131384569869)) (node (lf 15906349229) (lf 3195173) (lf 1153051255569743886) (lf 15906349229)) (node (lf 57729259987013) (lf 7822203199355556839452) (lf 1062977062656868400) (lf 57729259987013))) (node (node (lf 1812111379) (lf 134706081079461) (lf 1152996279987863560) (lf 1812111379)) (node (lf 52228882915343) (lf 1153058410315186360) (lf 103358119936014) (lf 52228882915343)) (node (lf 9002857884217955877012) (lf 3162443) (lf 84667093352474) (lf 9002857884217955877012)) (node (lf 7315496973) (lf 1008911877164236864) (lf 7315496973) (lf 7315496973)))) (node (node (node (lf 89070240841860) (lf 48934106505241) (lf 1117010363386036310) (lf 89070240841860)) (node (lf 5972893705) (lf 7449976939) (lf 76970377740300) (lf 5972893705)) (node (lf 8412526040113757855876) (lf 2105473) (lf 6308790286) (lf 8412526040113757855876)) (node (lf 139100906021045) (lf 3514795) (lf 1153024867290284080) (lf 139100906021045))) (node (node (lf 4765048839) (lf 105181121517887267174711324) (lf 127550328561712) (lf 4765048839)) (node (lf 33537051025429) (lf 70926084202605) (lf 1044912086343942156) (lf 33537051025429)) (node (lf 33538393350181) (lf 3162383) (lf 120952588042254) (lf 33538393350181)) (node (lf 680003) (lf 3219847) (lf 120952453791792) (lf 680003))) (node (node (lf 10470137988) (lf 6510321753) (lf 74774172778504) (lf 10470137988)) (node (lf 103914386186381) (lf 16712114357) (lf 1044919782924828686) (lf 103914386186381)) (node (lf 130304812884109) (lf 3547567) (lf 81368424251412) (lf 130304812884109)) (node (lf 48933166948361) (lf 8264952079822667284510) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 83417800140907063963435012) (lf 61029808365639) (lf 76969035284492) (lf 83417800140907063963435012)) (node (lf 12751986838) (lf 17114816699) (lf 120952453464078) (lf 12751986838)) (node (lf 1515671) (lf 3342667) (lf 84669777707034) (lf 1515671)) (node (lf 14430150867) (lf 1144019866925006912) (lf 14430150867) (lf 14430150867))))) (node (node (node (node (lf 90119) (lf 48933972254741) (lf 9150548940839411433544) (lf 90119)) (node (lf 7822122132367603810436) (lf 62129454227529) (lf 76972122292236) (lf 7822122132367603810436)) (node (lf 1351843) (lf 68726792364093) (lf 140746078683150) (lf 1351843)) (node (lf 8120639513) (lf 3178845) (lf 90165859450916) (lf 8120639513))) (node (node (lf 4630683653) (lf 66526426767385) (lf 1117018059967430756) (lf 4630683653)) (node (lf 1269787) (lf 16913375460) (lf 1044912086343614476) (lf 1269787)) (node (lf 57727649128485) (lf 70927023743041) (lf 120952453644302) (lf 57727649128485)) (node (lf 12819325087) (lf 3195245) (lf 127550328700976) (lf 12819325087))) (node (node (lf 900803497552822404) (lf 138553499295900) (lf 693629111150690312) (lf 900803497552822404)) (node (lf 4093878293) (lf 62129722695729) (lf 81368424022030) (lf 4093878293)) (node (lf 59927477723173) (lf 3326229) (lf 129749620604942) (lf 59927477723173)) (node (lf 97926681115943859833552900) (lf 9371810764144247308312) (lf 140746079010864) (lf 97926681115943859833552900))) (node (node (lf 9961448981879698046982) (lf 1876069) (lf 74771354484744) (lf 9961448981879698046982)) (node (lf 121508719730829) (lf 2040055) (lf 90165859352590) (lf 121508719730829)) (node (lf 3288703017) (lf 3293509) (lf 1062930883168043028) (lf 3288703017)) (node (lf 876635) (lf 900812291967615016) (lf 876635) (lf 876635)))) (node (node (node (lf 548883) (lf 48934106587207) (lf 1026930673720262728) (lf 548883)) (node (lf 14429659287) (lf 57731139051561) (lf 1152998479010840588) (lf 14429659287)) (node (lf 88255274378863047984037892) (lf 139104664527069) (lf 103360401735694) (lf 88255274378863047984037892)) (node (lf 16711622825) (lf 3342685) (lf 103358656905264) (lf 16711622825))) (node (node (lf 11074084997) (lf 6241869851) (lf 81367283171342) (lf 11074084997)) (node (lf 102265051635858) (lf 62129856929839) (lf 8117414146134136815628) (lf 102265051635858)) (node (lf 1044928033423917192) (lf 70926621089857) (lf 140746078863374) (lf 1044928033423917192)) (node (lf 4362575921) (lf 3342701) (lf 5906153520) (lf 4362575921))) (node (node (lf 900812294652502148) (lf 12913288357932669026334) (lf 74771354206216) (lf 900812294652502148)) (node (lf 6241624093) (lf 2007251) (lf 81370168852494) (lf 6241624093)) (node (lf 11611185293) (lf 3277083) (lf 127550731649038) (lf 11611185293)) (node (lf 12027736550504384708614) (lf 1116976278525575192) (lf 1153042459476590640) (lf 12027736550504384708614))) (node (node (lf 106505) (lf 59930162274341) (lf 1044909887320358920) (lf 106505)) (node (lf 2080595983) (lf 1153058410315284712) (lf 1062939679260966926) (lf 2080595983)) (node (lf 103915996881045) (lf 3227975) (lf 738675004505620506) (lf 103915996881045)) (node (lf 5167947789) (lf 1116985074618597416) (lf 5167947789) (lf 5167947789)))) (node (node (node (lf 1204359) (lf 135254360342678) (lf 1144024264971518024) (lf 1204359)) (node (lf 14429708439) (lf 66527500509225) (lf 693631311650439180) (lf 14429708439)) (node (lf 8412526040113757855906) (lf 1153061709118619838) (lf 4698177550) (lf 8412526040113757855906)) (node (lf 1548349) (lf 3277151) (lf 103360401735728) (lf 1548349))) (node (node (lf 4764803079) (lf 105181121531399715726983244) (lf 127551335628814) (lf 4764803079)) (node (lf 1946378253) (lf 13503521126143666995246) (lf 1062926485121695756) (lf 1946378253)) (node (lf 12483674284) (lf 3244301) (lf 129749620555790) (lf 12483674284)) (node (lf 140750441906360) (lf 3539315) (lf 129749620408368) (lf 140750441906360))) (node (node (lf 1155085) (lf 70925010329689) (lf 74773099036680) (lf 1155085)) (node (lf 86322065875085) (lf 16980582645) (lf 846761396367736846) (lf 86322065875085)) (node (lf 15906218125) (lf 3522871) (lf 140746079191054) (lf 15906218125)) (node (lf 57730333745223) (lf 9371846795140289593372) (lf 129749754937392) (lf 57730333745223))) (node (node (lf 10134659219) (lf 1062977070778040484) (lf 666609712007069708) (lf 10134659219)) (node (lf 104464276209814) (lf 8523849851) (lf 4563795982) (lf 104464276209814)) (node (lf 93696104730989123072213014) (lf 3195211) (lf 84668301312026) (lf 93696104730989123072213014)) (node (lf 1843401) (lf 9150593972437638709312) (lf 1843401) (lf 1843401)))) (node (node (node (lf 4630585349) (lf 66526426882073) (lf 1144031961552912470) (lf 4630585349)) (node (lf 84122774184073) (lf 68726792429613) (lf 76970511958028) (lf 84122774184073)) (node (lf 11745435815) (lf 70927023808625) (lf 127550328700942) (lf 11745435815)) (node (lf 139100905971885) (lf 3178857) (lf 4698177584) (lf 139100905971885))) (node (node (lf 10134560903) (lf 105181121531399715324264476) (lf 127551335628848) (lf 10134560903)) (node (lf 51129237069845) (lf 62129856946225) (lf 693635708220506126) (lf 51129237069845)) (node (lf 26941055082509) (lf 3178773) (lf 1044956066809085966) (lf 26941055082509)) (node (lf 97926681115943860034904130) (lf 6641530511643681980440) (lf 6308954160) (lf 97926681115943860034904130))) (node (node (lf 11543879812) (lf 17248821469) (lf 666607514862911496) (lf 11543879812)) (node (lf 121506572230797) (lf 16980549813) (lf 1062934181702746126) (lf 121506572230797)) (node (lf 1433647) (lf 3178821) (lf 81368558469140) (lf 1433647)) (node (lf 57730333745161) (lf 7896107270340352737310) (lf 57730333745161) (lf 57730333745161))) (node (node (lf 83418980732527781374738436) (lf 135255501365474) (lf 76970377461772) (lf 83418980732527781374738436)) (node (lf 2080612377) (lf 2072701) (lf 6308626446) (lf 2080612377)) (node (lf 1466519) (lf 3162451) (lf 1153006175592513562) (lf 1466519)) (node (lf 14430134419) (lf 9372062987713613070400) (lf 14430134419) (lf 14430134419))))))
set_option maxRecDepth 524288 in
private def p11181 : Prog := (q (q (ReplayFast.packedGroup 6 0xbc082438583da184a1abc1f30709045e0f6835703850106020811687db04b402643eb845a093209ec20303a604f2095c03502550fa606d8360867f032419f43e784b2084412643e5840e184a1e9c02f0bb90efe11783a783d60e9a1d7c203075d046e05a811a876702d430043ad85b60bba1c8c1bb05e507f60fe821285e708b417542dd8a2a01b42ce40c18ab20304248429781e616020c6c2dd031a0bca14ac0ef01e214ca149c311055503660738062815f0364057427f81ba0182031c03302b2018a0b8c18b02e1098e01c837e8313098c13f416f831205c2095c16f022904160958105022904de0c9813683b307741c841cb82a20eb20aec15d00c100de0ec803704220ecc0e54291845e02ec054411d819e095411681f102390a3e015815300bd04f60f78023038101160b6813d07a500660b683be8023004400c4017805a005c02241ad835a05ca146c28d09c613b413484ee851b0a34136826f0a990a36290826b0a3d02362ae80bd0ae5022e046808b00390a2e0b684c685130b6402c428781260072142c03900cd012e142804b05120a5414383ec8513012c1f7828f084d012e148829705160faa01fc03f00950a161428289081e0a3420a428985120a4c208428587ce0fa414283e4839b00e40e646278bd208fa312c2110c4700e40e54095845e0252310c205075d187e1c5823c8b1713b4036858a871f0d4c1c7461d83820e2c11c431582a60182057c079032602ba165c173062a05e416582f0866b09ec14c833506e50bee17d81388c37037c03042a385d60e9415141a7834e0d8230cc03101ca018a30bc3af045a183230ac5f10499022600f81eb040607741d3838b0381005e00b808886370da418d4613805209bc0e346118062035c02e431783d60c5c0e0460f8056180e06f805c867f07ac10484cd062f0e2c1dd42fd80ea009c3018605067e07941a480a8823701d408d41a985fa06a418b41a7834e02ba266c027099918362f481e88c170dbc1a643a784060e9a304c0970431177e14e85de841b0704106822a8c0f02dc11880f1049a0e4c1ca834b06de02a400481ca8c0b081c3018279038117e62fc8058868f0d1c1c741ff83fe085a1ddc2550775046e07882310151006600c811a856308141584603840e0ac2300c07500fd0ac604d807e85430a7415882a08bff04d409c811f034a058a0adc15b0066018a2fec343069917ee108827b039117e616c81c284eb045408c827502d117de18582aa8beb0dbc1c445f38422072a2f8c3750725010602081688bdf00ac2f044cd83d613322f6c1d504da070a266c20903810c660d482fd0631108e0fe8216877b00ac02f434f869e07a2154c26705510eee1168238875f08b41d743b9876e07021dac26d03aa0ed21dbc36b06bd0ed60e1827b06be0dac0e6427184e20aa20b5c1a502d50ece12683b186ba0dc21ccc0270731025603a80bf0151024604880950039011e00b8046875f094c11c439d870e08e21ccc2a105a20e0a1cbc347075d0d1611683448723080c0e0438581a2008402c43838412071a007c349045e02a400782ea86ff09ec0e6435b830a0dca174c207038d03d602a80f482630ba409841c1837207020e2c1b90389071e0dc81c6837f06e40df41c38372070a0e7c1bb039d07260dd81c8839b06ec0e640a980aa02a2033c05300cd072e0dd81ca80b3014402c435386b60d4a1a3c35b068d0dd61de837486ab0ef41aa4233873a08ca1acc39906b10dee1d8838286df0ee41b741fb877607ea175c3bb05d50de61dd839085930edc1644377876a0b22119c385046507ee1bf81fa83d30de40f4437586ee07a218dc37b03d10bae1ba81e885cf0b9c2f6412185d6048218ac2e906290c66174831a862f0ba418b42f385ce0bca177c2e705dd05ce174831882d305a40b9427f85d609fa109c2ed042508661768218853705441404265853609921aec3b1072d04ce00d8133015d06161cc83b2808300d408c403f807e01040c2435785a20a82027c02b00b901360268011009d0476183823a822f047400a811682ef05dc1ae835686970ef41a5438b87160ec41b24195860e0a8a0c8c2e7032105ae0b58194875b041c09c421785da085a1d3c25d04710d061de834086870ee41a143a38066053c03142f5829e0bd21c6c033020e0e3219dc35b06750e360a78114869f0ec41a7438185460df61c6836987320eb21a2c37d03d10bc617382f085f30ef41d340f5846203d405442d986760d6c1b440f7830603da166c0690a0d05d617482f9062903ee0b4817481f303e40c080fa8503041c09a427986ca09de1d8834482e305a40b8426585ce0b642f7412385d6048c1328280836f09dc1668278814b080c10384cc814302940be80a0836b06dc0bc81b486c70fe4211832f08490d8603c80aa866b0cd41d142f58066017a168c3a905070ee41b142158062039402e420d86c20ef41c0418f85ce063c17a41318262060418c420b84160b3c106413185d20854168831482430484141412f825e05ec09845ef831e0bca0c8c19105e917b616c82ee858f0b1c2f5c1ed04d20a8219cc3390bd30ec41c545e7837207b41378029038517960ab82a88bc700542f0c15700bd043e014812704da043a1b5c3bb06d5012600c80150091177e15f82a08bbb04b4024433d87760cf21a4c3bb0691) (q (ReplayFast.packedGroup 6 0x9ce117832e843f07bc1c1416984ba05a20b7c1d30171026607d82e1061e092203cc0990431007603c801c82d3080c197414b8296051408040c3845e030a020c16f055a06941878163022605ec020413782aa04da048c09101f904d627d820309f9046610f8414820b041c0a7802b025a04641c6827302d204140bc816302690a1e08382868363055c2f1828682df0554181411182de04740d88100801b00340884239888e09fc22641af85c60b940e4416f835e0cb2026c16f0099085e104823881ef06ac07b816282670e241a18002810b039430c8079006202ac0d380fd02660242040c2170102168c10385628103080c102855c800702140018080872705342c142cd828e0b321c1c0230bf10e062a9806d0bad0dd603484aa866f06940e5408783a6021a0cfc09b033d070e01181c2865f07ac30e42b183e20e02148c0bb052108ee06482b0834707c411d419f804e068a0cec19f033a04e208bc29d0b3a045a100c1ef040102e612c80b8862b01b4253410582f605a408242fd83d6133217dc2fb0196033c0638494817f031405f84a285f70dd425780c9019e124a177c07100d213da149c15505250b9e0be817901f90b6e07383148553082411c838905060aa40ff42d781b60fa40d380fc859b0504080428785f60aaa00fc1ed060e007c10185ec8117022c051409981320a1a0aec0e702b90ad601185ea85470a3c0804297897212d205fc0bf092d0a5624c806909c10766038806d0909063e0e981d90bea17ca00bc18f075a005a080c5930b2204040e9858e8203163c27a806b08ca040414a85950c1e08542b883330ab50a5619385910b260a5423284f501e608b402981bb07ce0a5c1c9833703e20a8c2cd410180d2126a01bc22d04aa02240808036852f01a42f7849a852b01ac27a41c383de070a054c2590151052617782e705ae0a9a08fc26f0291044e08f8162821b0a5414b84da800b044c002810c849f18941db85e68463076c10640a9846203c40eb80a90bb908f6014823c82e300c42f0411d8ba616ec0b8856b059a12b412782b502e215ac16684ad0bb600c402f861100b615fc16e8055070608b4197811c856b05c42b582cd095a08542e781eb0b59093e10a85ce82e316b40b8839b08e901fe03a80bd00fd05c612785cf076205c4307857f0b8e0bf40778506850b074c312424f8ba608b40f582db04aa141c2dd838700a603cc1ce833d06f2093c14282b50bb505c62dd81d30b8d05260a4817087630b34256439b80d6141a1c1c1570bb10dd606680c50ad902560f5809482e307bc0b8414d83aa05321adc1bb081d069e03c81a683ff07ac1c14097812e108a049c09303fd0cde2cc806d0a210a46077825d040607ac11783a70c3a0a441c3433381de0bf2197c1bb06e90c9e193850e865b06cc16e432780da165a192c25f03f1011e20083cb044e1062009c013008d087e10f83c8863f098c1ad82b7857609ec14e82b685a714940ea8534842f16842de82090ac105fe0bf82d3042d05c6011817100b10b6e0f58432832b17cc1d883e682d70a740f882bf0329005602f801502d5018e06e8062847f08fc16d83f7064e109216dc32506660ffa11fc32f065a0c7c1fc410f85b60bc2005c00b021d044601281108477033c11f414d8bd608ec000814d0749048e0908189024604620b8c171066d0e5618582a6871f03c408d82310c01095e069823f860e08fa126c24d023509461898257042209421a9c259071d093612683530735003e007838686df075c2fd41cf8012073a1a5c025018e05b403e408f811e0862088c16d022102e610880f1049a08c405c80a987260e541a5836f0be202a225cc4bd0976076c25c44bd83aa074c25e460186960e4c12744278422109a1c7c211069105c614181c6810f0964043404d82e20132186c30d071d060e0c1817b014517c600485f285f70bec0b5430386220ab20ccc303036206622f5c29d04d20aec08b423d84de17c20f4c1e90bd208f22cec26f04d2162a1f5c2bd0b390a2610883ea81ab008c0f7813d01aa0a2216cc26f054908060118245048e080405982d8871f0384123423b853a0aec2f5409584760e3c04a423b845e082405f823881870c1c061823a8be307b40e182d185a20a92179c29d05e50dd614e82ea85470a741ba401f83d6007a0d1c2070765050e0a183070545054e0d1817280c3039c03040878422021a02dc03101c6054c02d44cd899a082406485ed8c4e0d921f2c60308c10c5e14e82bf062d0d2602a82310be20932043c09b010d02d603a80b507c90a46001834905210c5e014826f0282045a106c203062d021e0138207041901de016809f00ee021a2eec211049904ae083812a829b0dac1bf412b829a04aa2cec29d022d06560a181948b0308bc2c042a3853a0afc1514581817608e208ec38702390e761c8822d04aa0324104839c8a2b037c12444ed86d20a92126c0f1046209321a7c05504620d3c08d4381823a0c1c1c0427f82a609fa219c0c904120eea213c22d04aa1852207c055081d02b607080ac85b3016416c81c08823133416c8356881f08c417543ef80e201a4219416b827205ac09a43e5804e18121ccc1f10731003e02a800e876b00a41da42fd816a0bf21d7c1ed07c907660f583ae803f007c0ec41fb805217b20dec1bd03f50e0e0138382820b) (ReplayFast.packedGroup 6 0x28a01ac06d0069036e2f78466806b00d40b880c2806b030c035803508ce168c072804e806b030c035825d08ce16a4027829d03e202cc06b80e30ae600d408040d380d200e2061c069093903060f88101059a0c1c069816d01820a9205cc1d3052102760dd805301e6109a007c0bb01de003c2c04035818603bc007401d806a072c14d8107034a044c0b1812b024a0074143402f805e054414d81070106044c08a819d0555020e0a881cb0536041c2ff81a5010502460f083ec811b00a4123408583e205ea03fc147044d01d60e8821a809b07c40a140198072003405e80050056078402783bd0c1e085405980e70276043407c804d00da08542c385610b7e164c2bb8075023605b41a8834d0bc20d641a185c303320d2c08e810304be0f72006c039000601fc042806b0142045c036845f04fe037c00c800d020101fe0018215022e01ac036845f08ce1184005830f08e101f612c80da803303ec16f82e10a29003604d80188007013c1de860f042a039c0ab806d0202003403080030b6e15ec0b785d080070404137807d040e000c0e9807e80fb1594127855e80c316140e980b8801b15cc04685830aba01f42d2400b875e09e40cf400585ea00340028137000a03d4002812f001601841618127042a02841e2809d01361112030c00b000a04bc22584f7013a04a40ef826d042a028426183c3000606dc0ae810080170184002c02b000a162c280851f0a6a14a411985e10a990016015804f077a0854073813b001613ec28c84e70a4a09b416980048017054c0af800b0a2e1324048850a8017075c00285e10519001613d812705860a641d0839f06aa0dac002837f001604e20afc4f909ee130c08081d704da000a0a9c4e309ca05342f084ee826f1404039845881eb13ec039845280c3112403984e0801b003409b8061017b01b4035846880c3018408b806d00d608540ae846708be0404048c26d03b6000a030c06d022e02f40358471012204ec03082cc817b01ac233400d80561784006407983a60cca001c0290136031c0b68207038a09e4001400d809e0ef4307821501ce04ec00680f500da170c2d0814d0b5d0036006858b00da169c21f843d0baa16d403c8100801b01b40a98101001a0db405e85b70122167a006c341001a16a42bd819f0acd00361aa8341012209ac006855c82a701b42c683930b0904de036806b08dd045e035806d08c503d603685c080ff04042af85b30aea026c03f4091857600a40ed811680f307b40334039807207642514039807201e412281b300f301e40f080f508fa11fc0a980f508fe122c0f6829d0372120c240848704b208440438349012211da07ac06d01e9048e12f830c81eb083c03cc02f01ea11f409b848909060b0c240827b090e0844083815100f2048c20d413789160a7423e84890586120c24081d7090e06ac1b6837305f206140b082c7056e09a40b2832081eb079407a81cd026e0c2c191413780da129c2528137023903d611581cd062a03d403684a9063e05340af813b050108ae11581d7052d09460f68086807300e40d9824588fa01cc220421d83ba0c5a0d9c06b00da110a01cc03903c2087423e825108fe054e241848704b212040e98211048a123c0d982c506260fc40a98416848b097c185840303fa0912128c21d08fa122c23d8483090211fc119c1d3062d087601c806d041f078425280f3093a128424f828506e20d740fc825104be047201cc03908fa11ec24481270586120c24081d708fe09b41908486807300e40f2c06d094100e601c81cd80da127a01cc0f5062a074c01c806d09320ed425281e505c503d6036849c817b075c1314067828e09bc14e81b900a600e40e9824f0bce08f41b3835f060a0c041b4833d06d60bac31181cd041e09f4150837700ce03bc119400d828e003203fc02500fd02362d085a50aba15cc046821d0b3d01fe03a80bd00fe17f407a424784de051c1f5422b897212c209bc1d700720dfc1b8835d06e6061413d82c1062604dc1284161896e12cc0b0847e8357098c1b784868337066c0898114812311e408380908327051c10480d3044d003604d800c82f7081412b4105840608aa06cc0d90209055606f82468273138c1458508821308140b6809b021102e62b780b90b11020e0bd827480fb01d4012816d017a03d41a683430106088c03e40c1872e000a05fc235017e030209bc065057104ce2c083470765042606481330345006e0aa8137032604e400d810902c606ac05842a983d6055c2f282ab04ce0bfc2f681c6844f0c1c0f3c1eb04de0e14113836703ce13b2113c1eb0c3e0e1210ec0750c4a182c07a416182c20aa210dc227043a086a154c1d7063d09360ed8269043d069e09d82a881b70844126407781b601da0c7c0dd020103f6000818e81230fa401a80db034e024203bc361034e01dc07e432983d6080c14281d30771093e0e9824e82f705ec0b1421b84360f3a190c33506dd00660638018844f10141e6822708390036006834a861f0a4c0d8421781a20d5c19c8216847f08fc187832106620ca42144321861e08fc1fe832107f50c8e0a882aa82270cdc089421783d6085a143c151050d030e0f880c2855307ac154430f847e0d8c210832307e905a60ed816885cb07ac172430381de0252172c1ff0716085a171c03901e60652156c5ef08f9))) (q (q (ReplayFast.packedGroup 6 0x67600184fc8337000c2254199800613ea0c9c00309a1063e00184ce8313000c25f41858006130a0c1c003098905ee001842e82f3000c2184173800614b20b8c0030a2505b600184d682d7000c26c4165800613520b1c003088d058600184dc82bf000c280415d800612020a9c003099105460018450829f000c270414d800611320a3c00309c5050e00184488273000c273413780061302099c003091904c60018482825f000c26f4129800614c2093c0030a7d0496001847e8243000c263411b8006134a08cc0030995045e0018486822b000c2a4411380061412088c0030aad043600185388217000c2a1410780061432081c0030a1103ee001851881ef000c29140f58006113a079c00309ed03c6001853281df000c27f40ed80061512075c00308ad03a6001851c81c3000c2a340db8006152a06cc00309f1034e00185288197000c29740c380061112060c0030a6902fe001854e817b000c2a840b98006147a058c00309e102b600184ee8157000c27940a380061392050c0030a6d027600184528137000c28d4099800613aa04ac0030a75024e00184368103000c21a4075800610aa022c10b01320112012c25d01360094102813280db0c4c12d838e80d301d408c840480c30864047821303fa05f416782f1008f011c0308415044a0f22030c22104460f3a029c0130036014c0fc405d8006145a029c003057e0b1412f855500e217bc01c40138006006c00984f70006014c27f84f903f2097c27d811d03a60af4189850300ba092415382ab0166099c09d821f05590176001825f048605d4188804f07ae0404065847c80a707e400184f909fe097c12084fb03fa047410881d308120c4c195840b0596101a009c00309fe004c08e825f09f613e412c840d03a613da009c00309f6000c27f8313063a13e4029801309aa000c27f821101e213dc0e983df02620f82029c00309fe13e41088313063a06b4304841e8027000c307847d09fe0c4c18e83e90986014c02e8173063206040bc80b10146004a02ec00309fe13e410881b5013604441e3808f07e5014e00183e9098613e41088313063a038405680ab0352024c06283da8037000c27e8019801e000c00c85410bde076200cc0190006078415f85270a7a14c4108851b03a608cc20284e9011e024200cc00303b214fc1de813b0a4e053428d400f88aa000e00d800f00a601a400182f50031006e029801a8083054414081cb020e0102029c053000701b400185c480a7003c00180bd00da01740368003001e027402d8593012a161c030822f00a607c414e83070102168204ec003001e02f40278061014e08d414780ea80c3003c00180610bde02f2030c06d000602742e180950006161c00780030142164c03280608143003c00186110ac2064c2d0409d80da000c2bb409585ea003e034800e810306e418d8080810709bc0ff4081828e0b62025c1890242012a03cc1a7042d01ae0d1837d02d5019e064819f068e0efa026c055045e0132032c0dd009d018600180bc80bb17bc2e14057837207ac1a2401b800601b42de400f83ca000e001801b00da003a00dc01b0bde000c0368374803701b400d401d860e033c10181e68037000c00d801d001e000c027860f01ca15f42b485b900f216aa00ec069000612aa00dc0690006006c2eb85cd0956007430885b9017215f200ec00300d611cc027825d0ad216e40e9829105fa15f4183818e8037000c2d5400f80d611ca006c1cb0536041c0cd8082800701b400180690072003c0ab806b077a11ac07a82710019000e036825d003a003c001806b00ae055c00d83bd08be0c0c230401b801e015c0ab8003003a080c12e806b0036040406783bd08be009c15440578006007411a820b0406015c05f80e900c201741ea40618006007411a820b040603cc07b83c107a2026c077855880bb000c00e805704ba01a40328491012a125a02bc00f0006007411a820b0406006c07682fb00ae0f5407983c1013601a42484057846a0074007801b05f6000c10180ed04160f640f581b900a60abc30b806909490076007817100da007201ac1eb037218341d3401d81a6003c00e806900060a5401484a50652127a007c06d000601ac01a800f08e2015c02e82150c1e159c199857a80bb000c01a800f00d611c402b804f0b960a442bd80d70ace0cfc2e8405783a616da007c03500ae01740078235000a003406c803500ba003c00181ed053a01ac22f846d046a015c0068003006606e4035834f07c9003e02e800303da003c2b185b1010e1722007c03500ba01ac00780b30192013c22f400f84ba0a7400181ed00ba020401a81b900d6014c30b800f08da0ef40ac8101060e15942d981d305f9003e0298003010206e40f6829d0c2e0974007806b00c20a8c03f858880c3020410584610142117c231809b04de0f0406e80c080bb00d4018806101660172030c611042a00c400181ed053a06e402f805b0202018410185c90af20d4c2d84061829e000c0f6806100fe10ec21c80670b6100d603484a9053a1294001803903d6027424f400380da000c061806b01b5000e03680c300d6119c2d483bd006a053c0014035818600d40358467009e0ef414e855d0b46020412e81f1001e15cc06e81010212053c2c140c380da030a07cc235000903d6002846a81e7060c0b1818102f2) (ReplayFast.packedGroup 6 0x660388023019a002403d819902be068c0b4824d045e02ba00ac0430035002e05980cd006100260048001001a00540048001001a0084005802b004e007c1168253005e083417281d3003201aa017c0490075007e00f811480130134005802b004200240c7817b02f2001c0a940098042002c015800904160294027805100ca03b40ed8411028a04fc070802f013101960688023041a076c032405181a2008c0af823101dd013e02781d30079013e0f080d10046083420880ef02ce04fc1f1812d0131002e004800a80430024010809a809302cc0688031809e0002010c02b0012019c09080f701d2094c1168049000207cc0688621070e0de403a824b07120d0c1b5802100a20174018823b0566073a03ac21100b900ae004802b0017002c00d402b81e2046401580fa8093003400281a4805708b403a8001009200ac068807880eb0034024406b870209bc02bc2f50161012607d810d01420824002800101a2012200cc005034d0026004801900d6000200cc00d002b064c002811a801308d400a8033003201bc000800d0012015a036c00d004b01040004015808a00540068001008200340008025007b01c406c4015808a01d403680010c1e00f400a81730702094408a4015809e039c30782350012007c03e8015034e05bc097403d821a00f4050406d846a011403a81e100d901f60f0832480eb01d40008041018a00940d380d901a60514126402583de021c012407581f205cc1c0811504a20432036c0710027010c0098112808b01b402281a480db03cc01a800501ed01ae03881848023036400880ee806f03b4069816104b200da033c0a501360814090406581da049c04980810172001c069401b8036042a031c11300bf003401a4039801a000401c811080b70c2c12f85f700b304ec100403b806600ec0068019000a00cc02bc0730345006600c803280ab0854000404d80de00ce0cd803300690126116829d03ea01440dc802300ae0bcc0f4833b06be016414f81c6808f01a40fe8046808b00341778000808301c40cc403b80de000201cc1ef019602f401c81c303f6099c02080aa8073032c04a80bd06be0dac1b780da806700cc00281a8806f08440e98606806b01c40004033801a06aa018c1bb0c2d001e003813c8057095412e80f0804b01c4077401f801a0014070400d801a044c2f7801e801f002c007401f80e606a200cc0730225005616e832700da05b2006c01f02ae00940ab83bd0062053401580c3004e0054063800d00320824154825501d500360ab8035006600340ad4035802a055c1de8031029a030c0638143008a037c0d8403182ae0ef4061801500620a4c00c4031832e00ac0ab83bd036e019c04e402b82ae0ef400f80f4804b00c402f401f80e600560ab83bd033603cc06c8199002a067401b80ee802b0aac14983090c360052008c0a902c9001600f807300220014012826f01e900960028011003e0afc004829d02820094061839901e9009602d814d056203aa00fc01f0012032400881f101e6082404183650bd204d200fc0f3030a0044004805b046a0404067800300fd004600f80050022066c00480f302ca02ec11780890331007e002801103360024012806301e60404067819904ba007a012c14f0023001403982f5028500260048005002200940a1809d01ea07b410a80c30746037c0b180b503a60542012c01100120094039814e804b00940398198804b00940ee81ed006601cc10a8603030a02d40b240098012001407a802580e603ca008c01b001701cc0ce40098012006c0ce821d025100260028009013a066c1198150801307b40dc829d00e606640ee85e706be002408e825f001608f417f815502ca103c077400b82760b3430c8123030a002c0b24009811a0b6c0804005877a04ec021829d000a006c0f8801100120094015803503fe0e641b382bf06d20a941838100806b07c40a981830232074c18380a505a206fa015c3bd02760564032802b02a604640c28233026d00ae14e81ff07320d9415f82770332067c0b2402583e20ef407d81210056040c0ac8065028e00940b5402b83e20ef409d8307054a0eac2f4825d0109002600480118086001400d804f0166038c06b801100560174081816b01e606ec026402b84ba0a74101802b02ca01ac0b6402b80aa08bc01a401181f6041c0d6819903720132004c043000a006c027801105ea0022008c1f104de03ec090825d004a04240b580dd020500161de813b009e00ac021823501ca037c00281e1002600f401c826700220024137803a80230784096809107a60124045818b002100f614e80fb023203c40d681b903da0d3a01cc03900770174074812100fa05aa01cc29d03da177c1d283a9050600e40a9818f06b6062201cc02705d100260518147013204dc128813880030494098815d026600e408b820304a608b40f580750366074c10880fd000e070400085f3032a0dc407f837b0209001e10881d30406094c11681eb06be0d941b5837906f617a42f981c90512092c1148105046e001c004803b007a068417b82d5030e0e440de817704c20b2207ec22d01fa0cba09ac3bb01dd02be0a2814b030a02bc0b24003800604d20dbc0030471029600180a48367000c21641ad8006136a0d5c00308b506a6001845c834f000c29541a5800614820d1c0030a05)) (q (ReplayFast.packedGroup 4 0xe54132803e801f003c0774011800a01140058003001a0004008804d0086006c09e83650bd2080c0f780cd00e204d2008c235008a000c0068001002a07e412f8013018201bc05f80370066014c0084013802a07e412f80030026011400581d500c600e413d82c10096104a00ac1f7000601140e880170026005401c8175047e0c440da401780060034000805905550056001800d00b60002009c04500060034000801303a2078c02d818d0012064400b4013800607e412f8148801f017c001400b8006003401e8000800b01b4001c0050006009400e8128800b00240078055000a002c001804d02be0784009401180120fa403b82d705ce025c087809f00d1003e001800f00060052005c00b03b6075c02e400b800a002c00c80010346007c05380b70021007e004807b015e0ad40894019800a000c00c8008803b08540044019842a0672005c0f3000b00d403980030012085400d4003800a069400280030002002c17a80ac80170064101800900060004002825d034600a40398033001618440d3812f03a609ca002c00300020014089801f0006000400c8141000a00ec07b828f003a05c200fc0030002001402b40198006000405080050219000e17780cd046a002400c80710332000c0d1811f029e01bc019812d02560364080814b01a9) (ReplayFast.packedGroup 2 0xc0068001000a01c408940058076010c004801b000a002c0078003001a000402283ef03a604f4003835f06d606ba004c011007607840218003001a000411a80530082003c022801100760784004802d0006002c0e98211080a0bb410c808f00c205fc0be8181008e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11181 : (runProg 5 (evenMask 217) (s11181,get4 s11181 0) p11181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h88 h98 h102 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s11181 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2117,(R Z5757 u120 120),(R u1 Z3 1)⟩,⟨Z482,(R Z2642 u119 119),(R (R Z6892 u71 71) u99 99),Z482⟩,⟨(R u16 (R u8 Z779 8) 16),Z3167,(R (R Z7114 u71 71) u88 88),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u91 Z1388 91),Z3726,(R (R Z7378 u108 108) u111 111),(R u91 Z1388 91)⟩⟩,⟨⟨(R u1 Z40 1),Z2237,(R Z5847 u120 120),(R u1 Z40 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z2776,(R (R Z6975 u88 88) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z971 91),Z3270,(R (R Z7134 u71 71) u98 98),(R u91 Z971 91)⟩,⟨(R u27 Z1572 27),Z3794,(R (R (R Z7645 u88 88) u98 98) u108 108),(R u27 Z1572 27)⟩⟩,⟨⟨(R u65 Z117 65),Z2367,(R Z6713 u71 71),(R u65 Z117 65)⟩,⟨Z680,Z2864,(R Z7039 u71 71),Z680⟩,⟨Z1108,Z3413,(R Z7160 u71 71),Z1108⟩,⟨Z1734,Z4912,(R (R Z7669 u88 88) u108 108),Z1734⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R u57 Z2499 57),(R Z6767 u88 88),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z707,(R u121 Z2982 121),(R (R Z7083 u71 71) u88 88),Z707⟩,⟨Z1158,Z3633,(R (R Z7231 u88 88) u108 108),Z1158⟩,⟨(R u104 Z1863 104),Z5276,(R u104 Z1863 104),(R u104 Z1863 104)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),Z2135,Z5766,(R u1 Z9 1)⟩,⟨Z509,Z2660,(R Z6897 u71 71),Z509⟩,⟨(R u85 (R u65 Z868 65) 85),Z3192,(R (R Z7118 u71 71) u98 98),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1422 91),Z3745,(R (R Z7507 u88 88) u111 111),(R u91 Z1422 91)⟩⟩,⟨⟨(R u1 Z45 1),Z2244,(R Z5870 u120 120),(R u1 Z45 1)⟩,⟨Z640,(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z6979 u88 88),Z640⟩,⟨Z1005,Z3274,(R (R Z7141 u71 71) u99 99),Z1005⟩,⟨(R u91 Z1592 91),Z3813,(R (R Z7649 u88 88) u98 98),(R u91 Z1592 91)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z2380 u102 102) u109 109),(R Z6734 u71 71),(R Z190 u72 72)⟩,⟨(R u16 Z684 16),(R u57 Z2929 57),(R (R Z7044 u71 71) u99 99),(R u16 Z684 16)⟩,⟨Z1114,Z3441,(R (R (R Z7165 u71 71) u111 111) u119 119),Z1114⟩,⟨(R Z1786 u39 39),(R Z5017 u120 120),(R (R Z7673 u88 88) u111 111),(R Z1786 u39 39)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z2553,(R (R Z6822 u88 88) u108 108),(R u16 (R u8 Z355 8) 16)⟩,⟨(R Z719 u80 80),(R u121 (R u91 Z3038 91) 121),(R Z7089 u71 71),(R Z719 u80 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3641,(R (R Z7236 u88 88) u119 119),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u37 Z1888 37) u39 39),Z5379,(R (R u37 Z1888 37) u39 39),(R (R u37 Z1888 37) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2175,Z5776,(R u65 Z19 65)⟩,⟨(R u91 Z550 91),Z2664,(R Z6905 u88 88),(R u91 Z550 91)⟩,⟨Z908,Z3204,(R Z7125 u71 71),Z908⟩,⟨(R u91 Z1430 91),Z3750,(R (R Z7634 u88 88) u99 99),(R u91 Z1430 91)⟩⟩,⟨⟨(R u65 Z66 65),(R u37 Z2291 37),(R Z6103 u71 71),(R u65 Z66 65)⟩,⟨(R (R Z670 u69 69) u109 109),Z2813,(R (R Z6992 u98 98) u99 99),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1041 u88 88),Z3283,(R (R Z7152 u71 71) u108 108),(R Z1041 u88 88)⟩,⟨(R u16 Z1622 16),Z3823,(R (R Z7654 u88 88) u99 99),(R u16 Z1622 16)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z2407 u39 39),(R (R Z6739 u71 71) u99 99),(R u37 (R u1 Z201 1) 37)⟩,⟨Z689,(R u121 Z2940 121),(R Z7050 u71 71),Z689⟩,⟨(R u85 Z1128 85),Z3447,(R Z7169 u71 71),(R u85 Z1128 85)⟩,⟨Z1818,Z5064,(R (R Z7679 u88 88) u111 111),Z1818⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z2580,(R Z6826 u88 88),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u16 Z728 16),(R Z3101 u108 108),(R (R Z7093 u71 71) u119 119),(R u16 Z728 16)⟩,⟨Z1354,Z3647,(R Z7332 u88 88),Z1354⟩,⟨(R u37 Z1913 37),(R Z5713 u120 120),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z5811 u120 120),(R u65 Z26 65)⟩,⟨(R u91 Z558 91),Z2670,(R Z6947 u88 88),(R u91 Z558 91)⟩,⟨Z932,(R (R Z3262 u111 111) u119 119),(R (R (R Z7130 u71 71) u98 98) u108 108),Z932⟩,⟨Z1526,Z3756,(R Z7640 u88 88),Z1526⟩⟩,⟨⟨(R u1 Z101 1),Z2351,(R Z6469 u88 88),(R u1 Z101 1)⟩,⟨(R u16 Z674 16),(R Z2831 u39 39),(R (R Z7002 u99 99) u108 108),(R u16 Z674 16)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z3376,(R (R (R Z7156 u71 71) u108 108) u119 119),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3854,(R (R (R Z7658 u88 88) u99 99) u119 119),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z272,(R u16 Z2442 16),(R Z6744 u71 71),Z272⟩,⟨Z703,(R u121 Z2974 121),(R (R Z7058 u71 71) u98 98),Z703⟩,⟨Z1138,Z3603,(R Z7176 u88 88),Z1138⟩,⟨Z1827,(R Z5161 u120 120),(R Z7686 u88 88),Z1827⟩⟩,⟨⟨(R u65 Z437 65),(R Z2593 u98 98),(R Z6885 u71 71),(R u65 Z437 65)⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R u121 Z3132 121),(R (R (R Z7109 u71 71) u88 88) u99 99),(R (R (R Z772 u71 71) u80 80) u111 111)⟩,⟨(R u91 Z1379 91),Z3666,(R Z7337 u88 88),(R u91 Z1379 91)⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z5737,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2128,Z5761,(R u1 Z5 1)⟩,⟨Z484,(R (R Z2645 u99 99) u119 119),(R (R Z6894 u71 71) u108 108),Z484⟩,⟨(R u16 (R u8 Z795 8) 16),Z3173,(R (R Z7115 u71 71) u88 88),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u91 Z1390 91),Z3729,(R (R Z7502 u88 88) u98 98),(R u91 Z1390 91)⟩⟩,⟨⟨(R u1 Z42 1),Z2238,(R Z5849 u120 120),(R u1 Z42 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z2777,(R Z6976 u88 88),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z977 91),Z3271,(R (R (R Z7135 u71 71) u98 98) u119 119),(R u91 Z977 91)⟩,⟨(R u91 Z1586 91),Z3799,(R (R Z7646 u88 88) u98 98),(R u91 Z1586 91)⟩⟩,⟨⟨Z141,Z2371,(R Z6719 u88 88),Z141⟩,⟨Z681,Z2866,(R (R Z7041 u71 71) u88 88),Z681⟩,⟨Z1110,Z3415,(R (R Z7161 u71 71) u119 119),Z1110⟩,⟨Z1735,Z4946,(R (R Z7670 u88 88) u108 108),Z1735⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R u121 Z2516 121),(R Z6794 u88 88),(R (R Z298 u69 69) u102 102)⟩,⟨Z714,(R u57 (R u27 Z3014 27) 57),(R (R Z7085 u71 71) u98 98),Z714⟩,⟨(R (R (R Z1199 u71 71) u88 88) u119 119),Z3635,(R Z7232 u88 88),(R (R (R Z1199 u71 71) u88 88) u119 119)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),Z5373,(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R (R Z2165 u98 98) u108 108),Z5767,(R u1 Z10 1)⟩,⟨(R u91 Z541 91),Z2661,(R Z6898 u71 71),(R u91 Z541 91)⟩,⟨Z883,Z3198,(R (R Z7119 u71 71) u99 99),Z883⟩,⟨(R u91 Z1423 91),Z3746,(R Z7508 u88 88),(R u91 Z1423 91)⟩⟩,⟨⟨(R u65 Z62 65),Z2245,(R Z6029 u71 71),(R u65 Z62 65)⟩,⟨(R (R Z666 u69 69) u109 109),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z6980 u88 88) u119 119),(R (R Z666 u69 69) u109 109)⟩,⟨Z1018,Z3275,(R (R Z7142 u71 71) u99 99),Z1018⟩,⟨(R u91 Z1596 91),Z3814,(R (R (R Z7650 u88 88) u98 98) u119 119),(R u91 Z1596 91)⟩⟩,⟨⟨Z191,(R Z2403 u39 39),(R (R Z6736 u71 71) u88 88),Z191⟩,⟨(R u16 Z685 16),(R u121 Z2931 121),(R (R Z7046 u71 71) u108 108),(R u16 Z685 16)⟩,⟨Z1115,Z3443,(R (R Z7166 u71 71) u111 111),Z1115⟩,⟨(R Z1787 u39 39),(R Z5025 u120 120),(R Z7675 u88 88),(R Z1787 u39 39)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z2554,(R Z6823 u88 88),(R u16 (R u8 Z358 8) 16)⟩,⟨(R Z720 u80 80),(R u121 (R u91 Z3040 91) 121),(R (R Z7090 u71 71) u111 111),(R Z720 u80 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3642,(R Z7237 u88 88),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1910 37),(R Z5404 u120 120),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z2217 u99 99) u108 108) u111 111),(R Z5779 u120 120),(R u65 Z21 65)⟩,⟨(R u91 Z554 91),Z2665,Z6906,(R u91 Z554 91)⟩,⟨Z909,Z3219,(R (R Z7126 u71 71) u119 119),Z909⟩,⟨(R u85 Z1481 85),Z3752,(R (R Z7636 u88 88) u108 108),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z67 65),Z2299,(R (R Z6121 u71 71) u88 88),(R u65 Z67 65)⟩,⟨Z671,Z2817,(R (R Z6994 u98 98) u108 108),Z671⟩,⟨(R u85 Z1073 85),Z3284,(R (R (R Z7153 u71 71) u108 108) u111 111),(R u85 Z1073 85)⟩,⟨(R u16 Z1626 16),Z3824,(R (R (R Z7655 u88 88) u99 99) u111 111),(R u16 Z1626 16)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z2436,(R (R Z6741 u71 71) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z690,(R u121 Z2944 121),(R (R Z7051 u71 71) u119 119),Z690⟩,⟨(R u85 Z1129 85),Z3449,(R (R Z7170 u71 71) u119 119),(R u85 Z1129 85)⟩,⟨Z1820,Z5089,(R (R Z7681 u88 88) u111 111),Z1820⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z2582,(R (R Z6827 u88 88) u119 119),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u16 Z733 16),(R Z3102 u108 108),(R Z7094 u71 71),(R u16 Z733 16)⟩,⟨Z1356,Z3649,(R (R Z7333 u88 88) u98 98),Z1356⟩,⟨(R u37 Z1914 37),Z5731,(R u37 Z1914 37),(R u37 Z1914 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2231,(R Z5828 u120 120),(R u65 Z31 65)⟩,⟨(R u16 Z578 16),Z2688,(R Z6971 u88 88),(R u16 Z578 16)⟩,⟨Z933,(R (R Z3263 u111 111) u119 119),(R (R Z7131 u71 71) u98 98),Z933⟩,⟨Z1532,Z3757,(R (R Z7641 u88 88) u119 119),Z1532⟩⟩,⟨⟨(R u1 Z103 1),Z2353,(R Z6471 u88 88),(R u1 Z103 1)⟩,⟨(R u16 Z675 16),Z2860,(R Z7005 u99 99),(R u16 Z675 16)⟩,⟨Z1095,Z3380,(R (R Z7157 u71 71) u108 108),Z1095⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3866,(R (R Z7659 u88 88) u99 99),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u16 Z2445 16),(R Z6745 u71 71),(R (R Z294 u69 69) u72 72)⟩,⟨Z704,(R u121 Z2975 121),(R (R Z7061 u71 71) u108 108),Z704⟩,⟨Z1140,Z3613,(R Z7227 u88 88),Z1140⟩,⟨Z1832,Z5171,(R (R Z7687 u88 88) u119 119),Z1832⟩⟩,⟨⟨Z459,Z2600,(R Z6887 u71 71),Z459⟩,⟨(R (R (R Z774 u71 71) u80 80) u111 111),(R u121 Z3138 121),(R (R (R Z7111 u71 71) u88 88) u108 108),(R (R (R Z774 u71 71) u80 80) u111 111)⟩,⟨(R u91 Z1380 91),Z3668,(R Z7340 u88 88),(R u91 Z1380 91)⟩,⟨Z2086,(R Z5747 u120 120),Z2086,Z2086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2130,(R Z5764 u120 120),(R u1 Z6 1)⟩,⟨Z485,Z2658,(R Z6895 u71 71),Z485⟩,⟨(R u65 Z859 65),Z3176,(R (R (R Z7116 u71 71) u88 88) u119 119),(R u65 Z859 65)⟩,⟨(R u91 Z1393 91),Z3739,(R (R Z7503 u88 88) u99 99),(R u91 Z1393 91)⟩⟩,⟨⟨(R u1 Z43 1),Z2239,Z5851,(R u1 Z43 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z2778,(R (R Z6977 u88 88) u111 111),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z979 91),Z3272,(R (R (R Z7138 u71 71) u99 99) u108 108),(R u91 Z979 91)⟩,⟨(R u91 Z1590 91),Z3810,(R (R (R Z7647 u88 88) u98 98) u111 111),(R u91 Z1590 91)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z2376 u102 102) u109 109),(R Z6731 u71 71),(R Z188 u72 72)⟩,⟨(R u16 Z682 16),Z2868,(R Z7042 u71 71),(R u16 Z682 16)⟩,⟨Z1111,Z3417,(R (R Z7163 u71 71) u111 111),Z1111⟩,⟨Z1736,(R Z4948 u120 120),(R (R (R Z7671 u88 88) u108 108) u119 119),Z1736⟩⟩,⟨⟨(R u8 Z308 8),(R u121 Z2529 121),(R Z6818 u88 88),(R u8 Z308 8)⟩,⟨Z715,(R u57 (R u27 Z3015 27) 57),(R (R Z7086 u71 71) u99 99),Z715⟩,⟨Z1202,Z3637,(R (R Z7233 u88 88) u111 111),Z1202⟩,⟨(R u37 Z1875 37),Z5376,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R Z2169 u98 98) u108 108),(R Z5770 u120 120),(R u1 Z15 1)⟩,⟨(R u91 Z546 91),Z2662,(R (R Z6899 u71 71) u119 119),(R u91 Z546 91)⟩,⟨Z905,Z3200,(R (R Z7121 u71 71) u108 108),Z905⟩,⟨(R u91 Z1424 91),Z3747,(R Z7509 u88 88),(R u91 Z1424 91)⟩⟩,⟨⟨(R u65 Z63 65),(R u37 Z2278 37),(R Z6031 u71 71),(R u65 Z63 65)⟩,⟨(R (R Z668 u69 69) u109 109),(R (R Z2804 u102 102) u117 117),(R Z6981 u88 88),(R (R Z668 u69 69) u109 109)⟩,⟨Z1031,Z3281,(R (R (R Z7143 u71 71) u99 99) u119 119),Z1031⟩,⟨(R u91 Z1598 91),Z3816,(R (R Z7651 u88 88) u98 98),(R u91 Z1598 91)⟩⟩,⟨⟨(R Z192 u72 72),(R Z2404 u39 39),(R Z6737 u71 71),(R Z192 u72 72)⟩,⟨(R u16 Z686 16),(R u121 Z2932 121),(R Z7047 u71 71),(R u16 Z686 16)⟩,⟨(R u85 Z1126 85),Z3445,(R Z7167 u71 71),(R u85 Z1126 85)⟩,⟨(R Z1788 u39 39),(R Z5032 u120 120),(R (R Z7676 u88 88) u119 119),(R Z1788 u39 39)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z2557,(R (R Z6824 u88 88) u111 111),(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z723 u80 80),(R u121 (R u91 Z3041 91) 121),(R Z7091 u71 71),(R Z723 u80 80)⟩,⟨Z1324,Z3644,Z7242,Z1324⟩,⟨(R u37 Z1911 37),Z5405,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z2219 u108 108) u111 111),(R Z5783 u120 120),(R u65 Z22 65)⟩,⟨(R u91 Z555 91),Z2666,Z6911,(R u91 Z555 91)⟩,⟨Z930,(R (R Z3258 u111 111) u119 119),(R Z7127 u71 71),Z930⟩,⟨Z1496,Z3753,(R Z7637 u88 88),Z1496⟩⟩,⟨⟨(R u65 Z69 65),Z2329,(R Z6153 u71 71),(R u65 Z69 65)⟩,⟨(R u16 Z672 16),Z2821,(R Z6997 u98 98),(R u16 Z672 16)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z3326,(R (R Z7154 u71 71) u108 108),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R Z1656 u80 80) u88 88),Z3840,(R (R Z7656 u88 88) u99 99),(R (R Z1656 u80 80) u88 88)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u16 Z2439 16),(R Z6742 u71 71),(R u37 (R u1 Z212 1) 37)⟩,⟨Z691,(R u57 Z2947 57),(R (R Z7056 u71 71) u88 88),Z691⟩,⟨(R u85 Z1130 85),Z3489,(R Z7171 u71 71),(R u85 Z1130 85)⟩,⟨Z1821,Z5106,(R Z7682 u88 88),Z1821⟩⟩,⟨⟨(R u1 Z411 1),Z2585,(R Z6828 u88 88),(R u1 Z411 1)⟩,⟨Z739,(R Z3103 u108 108),(R (R Z7107 u71 71) u88 88),Z739⟩,⟨Z1358,Z3661,(R (R Z7334 u88 88) u99 99),Z1358⟩,⟨(R u37 Z1915 37),(R Z5734 u120 120),(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z2232,(R Z5832 u120 120),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u16 Z583 16),(R u37 Z2703 37),(R (R Z6972 u88 88) u98 98),(R u16 Z583 16)⟩,⟨Z935,Z3264,(R (R (R Z7132 u71 71) u98 98) u111 111),Z935⟩,⟨Z1533,Z3763,(R Z7642 u88 88),Z1533⟩⟩,⟨⟨(R u1 Z104 1),Z2354,(R Z6477 u88 88),(R u1 Z104 1)⟩,⟨Z677,Z2861,(R Z7018 u108 108),Z677⟩,⟨Z1106,Z3382,(R (R Z7158 u71 71) u111 111),Z1106⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3868,(R (R Z7667 u88 88) u108 108),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R u16 Z2448 16),(R (R Z6746 u71 71) u119 119),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z705,(R u121 Z2976 121),(R Z7064 u71 71),Z705⟩,⟨Z1141,Z3620,(R (R Z7228 u88 88) u98 98),Z1141⟩,⟨Z1833,Z5240,Z1833,Z1833⟩⟩,⟨⟨Z480,Z2606,(R (R Z6889 u71 71) u88 88),Z480⟩,⟨(R (R (R Z775 u71 71) u80 80) u111 111),(R u121 Z3144 121),(R (R Z7112 u71 71) u88 88),(R (R (R Z775 u71 71) u80 80) u111 111)⟩,⟨(R u91 Z1381 91),Z3670,(R (R Z7341 u88 88) u119 119),(R u91 Z1381 91)⟩,⟨(R u121 Z2093 121),(R Z5749 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2132,Z5765,(R u1 Z8 1)⟩,⟨Z507,Z2659,(R (R Z6896 u71 71) u111 111),Z507⟩,⟨(R u85 (R u65 Z862 65) 85),Z3178,(R (R Z7117 u71 71) u88 88),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1404 27),Z3742,(R (R Z7505 u88 88) u108 108),(R u27 Z1404 27)⟩⟩,⟨⟨(R u1 Z44 1),Z2243,(R Z5857 u120 120),(R u1 Z44 1)⟩,⟨Z618,(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z6978 u88 88),Z618⟩,⟨Z1002,Z3273,(R (R Z7139 u71 71) u99 99),Z1002⟩,⟨(R u91 Z1591 91),Z3811,(R (R Z7648 u88 88) u98 98),(R u91 Z1591 91)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z2379 u102 102) u109 109),(R Z6732 u71 71),(R Z189 u72 72)⟩,⟨(R u16 Z683 16),Z2872,(R (R Z7043 u71 71) u98 98),(R u16 Z683 16)⟩,⟨Z1113,Z3420,(R (R Z7164 u71 71) u111 111),Z1113⟩,⟨Z1737,Z5011,(R (R Z7672 u88 88) u108 108),Z1737⟩⟩,⟨⟨(R Z326 u39 39),Z2541,(R (R Z6819 u88 88) u98 98),(R Z326 u39 39)⟩,⟨Z717,(R u121 (R u91 Z3029 91) 121),(R (R Z7088 u71 71) u108 108),Z717⟩,⟨(R u8 Z1213 8),Z3639,(R Z7235 u88 88),(R u8 Z1213 8)⟩,⟨(R u37 Z1885 37),(R Z5378 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z2172,(R Z5775 u120 120),(R u1 Z16 1)⟩,⟨(R u91 Z548 91),Z2663,(R Z6900 u71 71),(R u91 Z548 91)⟩,⟨Z906,Z3201,(R (R Z7123 u71 71) u111 111),Z906⟩,⟨(R u91 Z1429 91),Z3749,(R (R Z7633 u88 88) u98 98),(R u91 Z1429 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u37 Z2285 37),(R Z6101 u71 71),(R u65 Z64 65)⟩,⟨(R (R Z669 u69 69) u109 109),Z2810,Z6986,(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1038 u88 88),Z3282,(R (R Z7144 u71 71) u99 99),(R Z1038 u88 88)⟩,⟨(R u16 Z1620 16),Z3817,(R (R (R Z7653 u88 88) u99 99) u108 108),(R u16 Z1620 16)⟩⟩,⟨⟨(R Z193 u72 72),(R Z2406 u39 39),(R (R Z6738 u71 71) u98 98),(R Z193 u72 72)⟩,⟨(R u16 Z687 16),(R u121 Z2933 121),(R (R Z7048 u71 71) u111 111),(R u16 Z687 16)⟩,⟨(R u85 Z1127 85),Z3446,(R (R Z7168 u71 71) u119 119),(R u85 Z1127 85)⟩,⟨(R Z1791 u39 39),(R Z5051 u120 120),(R Z7677 u88 88),(R Z1791 u39 39)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z2560,(R Z6825 u88 88),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u16 Z726 16),(R Z3099 u108 108),(R Z7092 u71 71),(R u16 Z726 16)⟩,⟨Z1350,Z3645,(R Z7308 u88 88),Z1350⟩,⟨(R u37 Z1912 37),(R Z5412 u120 120),(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2220 u99 99) u108 108),(R Z5785 u120 120),(R u65 Z25 65)⟩,⟨(R u91 Z557 91),Z2667,(R Z6920 u88 88),(R u91 Z557 91)⟩,⟨Z931,(R Z3259 u119 119),(R (R (R Z7128 u71 71) u98 98) u99 99),Z931⟩,⟨Z1500,Z3754,(R (R Z7638 u88 88) u111 111),Z1500⟩⟩,⟨⟨(R u1 Z92 1),Z2350,(R Z6155 u71 71),(R u1 Z92 1)⟩,⟨(R u16 Z673 16),(R Z2829 u39 39),(R Z6998 u98 98),(R u16 Z673 16)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z3375,(R (R Z7155 u71 71) u108 108),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z1658 u80 80) u88 88),Z3841,(R (R Z7657 u88 88) u99 99),(R (R Z1658 u80 80) u88 88)⟩⟩,⟨⟨Z247,Z2441,(R (R Z6743 u71 71) u111 111),Z247⟩,⟨Z702,(R u121 Z2973 121),(R Z7057 u71 71),Z702⟩,⟨(R u85 Z1131 85),Z3579,(R (R Z7172 u71 71) u119 119),(R u85 Z1131 85)⟩,⟨Z1826,Z5156,(R (R Z7685 u88 88) u119 119),Z1826⟩⟩,⟨⟨(R u65 Z434 65),(R Z2590 u98 98),(R Z6884 u71 71),(R u65 Z434 65)⟩,⟨(R (R Z771 u71 71) u80 80),(R u57 Z3106 57),(R (R (R Z7108 u71 71) u88 88) u98 98),(R (R Z771 u71 71) u80 80)⟩,⟨(R u27 Z1377 27),Z3663,(R (R Z7336 u88 88) u108 108),(R u27 Z1377 27)⟩,⟨(R u104 (R u103 Z2042 103) 104),Z5735,(R u104 (R u103 Z2042 103) 104),(R u104 (R u103 Z2042 103) 104)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2233,(R Z5834 u120 120),(R u1 Z39 1)⟩,⟨Z593,Z2771,(R (R Z6973 u88 88) u99 99),Z593⟩,⟨(R u91 Z967 91),Z3269,(R (R Z7133 u71 71) u98 98),(R u91 Z967 91)⟩,⟨Z1544,Z3793,(R (R (R Z7643 u88 88) u98 98) u99 99),Z1544⟩⟩,⟨⟨(R u65 Z116 65),Z2355,(R Z6479 u88 88),(R u65 Z116 65)⟩,⟨Z678,Z2863,(R Z7037 u71 71),Z678⟩,⟨Z1107,Z3412,(R Z7159 u71 71),Z1107⟩,⟨Z1733,Z4908,(R (R (R Z7668 u88 88) u108 108) u111 111),Z1733⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R u104 Z2475 104),(R Z6752 u88 88),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z706,(R u121 Z2979 121),(R Z7065 u71 71),Z706⟩,⟨Z1148,Z3632,(R (R Z7229 u88 88) u99 99),Z1148⟩,⟨Z1838,Z5269,Z1838,Z1838⟩⟩,⟨⟨Z481,(R (R Z2641 u99 99) u119 119),(R (R Z6891 u71 71) u98 98),Z481⟩,⟨(R u16 Z778 16),Z3158,(R (R (R Z7113 u71 71) u88 88) u111 111),(R u16 Z778 16)⟩,⟨(R u91 Z1385 91),Z3697,(R Z7342 u88 88),(R u91 Z1385 91)⟩,⟨(R u121 Z2106 121),Z5751,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11181 ok11181)
