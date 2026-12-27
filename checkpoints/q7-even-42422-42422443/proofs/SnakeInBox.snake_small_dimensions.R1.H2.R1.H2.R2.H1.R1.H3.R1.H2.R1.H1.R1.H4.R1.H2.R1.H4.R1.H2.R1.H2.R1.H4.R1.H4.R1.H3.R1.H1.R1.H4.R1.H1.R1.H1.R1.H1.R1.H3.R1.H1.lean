import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29606 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 88255274414894044227608580) (lf 1135030264486920288) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012103) (lf 90169349013516) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777123) (lf 8117450179329202356244) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95668115988618) (lf 3539321) (lf 95668115988618) (lf 95668115988618)) (node (lf 97318390243469) (lf 7822203199355556839452) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916741) (lf 130852622024736) (lf 14295916741) (lf 14295916741)) (node (lf 138554371768492) (lf 9445795905419894161444) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 88520954929301) (lf 954849991749959710) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465954029718) (lf 102265185058846) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832853147) (lf 140753058660456) (lf 14832853147) (lf 14832853147)) (node (lf 8523833403) (lf 9445777922907221852254) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550765582) (lf 954865384912748602) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953575583) (lf 138550545711156) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695200) (lf 8707800028486463782924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304224751841))) (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1144050654123114616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794187) (lf 1163278) (lf 1794187) (lf 1794187)) (node (lf 66527500755017) (lf 7674566195271317061658) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 878307490654584856) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221903) (lf 7822257242551085383708) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 1704016) (lf 1761367) (lf 1761367)) (node (lf 1007699) (lf 140752253354076) (lf 1007699) (lf 1007699))) (node (node (lf 120409073901723) (lf 900827139132686376) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526441) (lf 109962437656616) (lf 12953526441) (lf 12953526441)) (node (lf 105180088500219139439820828) (lf 8117234002149041668108) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 8389501021)) (node (node (lf 8191075032088930599054) (lf 963875882702389312) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115288670369) (lf 139650460008506) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890896033) (lf 8781343811501069385742) (lf 123709890896033) (lf 123709890896033)) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 8264852999531353325596) (lf 11745419399) (lf 11745419399)) (node (lf 5436465167) (lf 107762072190996) (lf 5436465167) (lf 5436465167)) (node (lf 136904835899561) (lf 7231862355198526914592) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108525670547) (lf 756690508633669660) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477609) (lf 9298059818845317169180) (lf 4362477609) (lf 4362477609)) (node (lf 14430150809) (lf 108864805060676) (lf 14430150809) (lf 14430150809)) (node (lf 8389566549) (lf 8781587024572645507120) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361947) (lf 1026915282369413164) (lf 6241361947) (lf 6241361947)) (node (lf 4362559541) (lf 9297996777246626889772) (lf 4362559541) (lf 4362559541)) (node (lf 1135028616763703452) (lf 6493974566855176880140) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 14093889002893577273406)) (node (node (lf 6509830173) (lf 1008916280780783688) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 125357748158536) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 8117360104038119899150) (lf 59930162520133) (lf 59930162520133)) (lf 3490073))) (node (node (node (lf 1155211) (lf 3342701) (lf 1155211) (lf 1155211)) (node (lf 128105521160357) (lf 92369446043676) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430150867) (lf 120956614574106) (lf 14430150867) (lf 14430150867)) (node (lf 1126030764565946594) (lf 8191345248612301635616) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10268893331) (lf 1026927927893983260) (lf 10268893331) (lf 10268893331)) (node (lf 134702322458773) (lf 125354795368476) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711753881) (lf 122059750096976) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710125199416) (lf 8560226107782356140102) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121506572230797) (lf 878304193998700596) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389042221) (lf 123156980039726) (lf 8389042221) (lf 8389042221)) (node (lf 1144037465621479638) (lf 8117360102938608271372) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70927023841377)) (node (node (lf 8265006124671624773784) (lf 1144030862913814612) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023060679) (lf 139653010145376) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132901) (lf 8781650056275731136526) (lf 130307766132901) (lf 130307766132901)) (lf 3359031)))) (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 15302418532) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 108861046964236) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 8560226080294565445652) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435940877) (lf 3359103) (lf 5435940877) (lf 5435940877)) (node (lf 96768634421388) (lf 95667980976156) (lf 96768634421388) (lf 96768634421388)) (node (lf 117112149942421) (lf 107763145932836) (lf 117112149942421) (lf 117112149942421)) (node (lf 13503516619794991923246) (lf 129754184122416) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805780629) (lf 10604339230) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 125354929586206) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 5903597691702104670220) (lf 14698569883) (lf 14698569883)) (lf 16980598971)) (node (node (lf 122606352326811) (lf 1008913531397734458) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325179) (lf 9298023806540972556346) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490653) (lf 8707854071681992327180) (lf 141302345490653) (lf 141302345490653)) (lf 1157564759124410592))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1144052856904466556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6241787981) (lf 114358739402766) (lf 6241787981) (lf 6241787981)) (node (lf 66527500738601) (lf 7674584209669826576410) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 945840594210685075) (lf 1008913529116033048) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1071961176731410598) (lf 9150422815860589019164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038163) (lf 1933420) (lf 14967038163) (lf 14967038163)) (node (lf 2007267) (lf 140752387571806) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 963877533915988008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 126455112319016) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715324264476) (lf 8781316788803793485836) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 141304224719085)) (node (node (lf 8191210140077751713934) (lf 1026926277485690944) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194036617376) (lf 117660629778496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17248821409) (lf 6493992582353198022670) (lf 17248821409) (lf 17248821409)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 9297870667660967264284) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 122055723565076) (lf 7449862223) (lf 7449862223)) (node (lf 1117020816129425576) (lf 122056528871456) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117110136316053) (lf 783712106397941788) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 9150539909450900865052) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711868617) (lf 127556503011396) (lf 16711868617) (lf 16711868617)) (node (lf 16980582645) (lf 8560181070686570725444) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214830093) (lf 1116999921515298860) (lf 2214830093) (lf 2214830093)) (node (lf 3959857197) (lf 9150485875051465343020) (lf 3959857197) (lf 3959857197)) (node (lf 53332690001951) (lf 8117288045344570212364) (lf 53332690001951) (lf 53332690001951)) (lf 141304358887615)) (node (node (lf 6510092321) (lf 13423370312) (lf 6510092321) (lf 6510092321)) (node (lf 97926681079912863791333380) (lf 139651399532616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 8781442890692871716878) (lf 57731139018789) (lf 57731139018789)) (lf 3277083))) (node (node (node (lf 3020136461) (lf 3309935) (lf 3020136461) (lf 3020136461)) (node (lf 1044936279962468516) (lf 6641602571436743295004) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430134419) (lf 130852219371546) (lf 14430134419) (lf 14430134419)) (node (lf 13429788191944845590604) (lf 8707908125872637149216) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14429642899) (lf 1116978478823964700) (lf 14429642899) (lf 14429642899)) (node (lf 1098979476296204436) (lf 126454307012636) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1117010369560772760) (lf 140751448047696) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16712114409) (lf 8560289158177139441734) (lf 16712114409) (lf 16712114409))) (node (node (lf 121506572181645) (lf 954862086377865268) (lf 121506572181645) (lf 121506572181645)) (node (lf 11658900736126092673052) (lf 8264979113515059462196) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1144036915530088606) (lf 7674728317161321299980) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023611969)) (node (node (lf 2617548835) (lf 14362894422) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 138553766936676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 134706081079461) (lf 8117261028144852451348) (lf 134706081079461) (lf 134706081079461)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 15436636262) (lf 125905692598437) (lf 125905692598437)) (node (lf 876621) (lf 127552744914956) (lf 876621) (lf 876621)) (node (lf 1071984270166999206) (lf 8707854076080038838292) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288604685) (lf 3277185) (lf 3288604685) (lf 3288604685)) (node (lf 1433647) (lf 6862999529118679597084) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 122056797306916) (lf 16443416773) (lf 16443416773)) (node (lf 140203773452463) (lf 127556503011396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 1135014319085289502) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 7379472340983537303592) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 8117206980551277395980) (lf 68725718605909) (lf 68725718605909)) (lf 16846250171)) (node (node (lf 122606352326799) (lf 1116999922454822970) (lf 122606352326799) (lf 122606352326799)) (node (lf 1581121) (lf 117660227125306) (lf 1581121) (lf 1581121)) (node (lf 15101321377) (lf 8781650055176219508748) (lf 15101321377) (lf 15101321377)) (lf 1157564758855778496))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (node (lf 6912548903) (lf 105563317338136) (lf 6912548903) (lf 6912548903)) (node (lf 7315497029) (lf 129751902421006) (lf 7315497029) (lf 7315497029)) (node (lf 13282128667113555558440) (lf 7674638252865355120666) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46732801155093) (lf 13087473688) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176664227982) (lf 9298023790048298139676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430036119) (lf 108863462883376) (lf 14430036119) (lf 14430036119)) (node (lf 1859795) (lf 8707746005082144538672) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 13087604776) (lf 18143888236557) (lf 18143888236557)) (node (lf 8254873627) (lf 6862999537914772619308) (lf 8254873627) (lf 8254873627)) (node (lf 121510733455517) (lf 6493947545257412608012) (lf 121510733455517) (lf 121510733455517)) (lf 1153060609606975724)) (node (node (lf 35736342749213) (lf 1135012668542779456) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933327044768) (lf 9298185939426093072448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504023779) (lf 96766553096206) (lf 15504023779) (lf 15504023779)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440740) (lf 6641584557038233780252) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12396644407632502292552) (lf 140747421515796) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1925227) (lf 8560081971703559094304) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309074) (lf 878304192388087836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105564995961004) (lf 9150548916650155622428) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711950549) (lf 114362497499206) (lf 16711950549) (lf 16711950549)) (node (lf 16980549861) (lf 8560280149878373056580) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237020685) (lf 878304193596047406) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389091373) (lf 123156845821996) (lf 8389091373) (lf 8389091373)) (node (lf 105784551419033653416149022) (lf 108861046964236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 140203773386943)) (node (node (lf 106113677910169) (lf 1008922874092453972) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026930679425286276) (lf 123159664394326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132963) (lf 8781532962685419290638) (lf 130307766132963) (lf 130307766132963)) (lf 3195173))) (node (node (node (lf 85771370446980) (lf 3506547) (lf 85771370446980) (lf 85771370446980)) (node (lf 3288703013) (lf 7822194192156302082076) (lf 3288703013) (lf 3288703013)) (node (lf 46734814781461) (lf 96767761055776) (lf 46734814781461) (lf 46734814781461)) (node (lf 110016824868412175078228012) (lf 114360215797796) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1253401) (lf 1144021518205829148) (lf 1253401) (lf 1253401)) (node (lf 516135) (lf 138548935098396) (lf 516135) (lf 516135)) (node (lf 6376104027) (lf 130856648556636) (lf 6376104027) (lf 6376104027)) (node (lf 141303956185273) (lf 8560289163674697580624) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990878240020267148) (lf 1026919680415924276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228341807) (lf 105565196386356) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051105) (lf 8707745985290935238668) (lf 53332690051105) (lf 53332690051105)) (lf 70926620958785)) (node (node (lf 124255955353763) (lf 1026943869671735392) (lf 124255955353763) (lf 124255955353763)) (node (lf 57729259987013) (lf 139653412798566) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041039229092) (lf 7231862348601457147924) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 16913031292) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385855844362) (lf 81373390077966) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1908841) (lf 9445732846229017837588) (lf 1908841) (lf 1908841))) (node (node (lf 1225023082331226124) (lf 878296495538143256) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 97318524477583) (lf 9297969746852769595420) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330671253) (lf 140748495257636) (lf 121510330671253) (lf 121510330671253)) (node (lf 139654017630382) (lf 129756331606096) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 87421711769747) (lf 837761898996252712) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 102265856147496) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 5682263784414951669772) (lf 53332555767837) (lf 53332555767837)) (lf 70926889607261)) (node (node (lf 122606218076303) (lf 900825487919087680) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788228421268019740704) (lf 9150611983537613340730) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15101305041) (lf 5903624714399380570126) (lf 15101305041) (lf 15101305041)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (node (lf 11342766215) (lf 139648178307096) (lf 11342766215) (lf 11342766215)) (node (lf 7315496973) (lf 87970862596116) (lf 7315496973) (lf 7315496973)) (node (lf 136904835915977) (lf 8191345245313766752282) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980840616371454885892) (lf 1143997877564981272) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719401) (lf 8412616103305648078876) (lf 3288719401) (lf 3288719401)) (node (lf 999917328870719638) (lf 127555160834096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131109) (lf 8117504237917893689392) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946378261) (lf 1144021519011135528) (lf 1946378261) (lf 1946378261)) (node (lf 16778772667) (lf 9297969755648862617644) (lf 16778772667) (lf 16778772667)) (node (lf 139103053717661) (lf 8117261023746805940236) (lf 139103053717661) (lf 139103053717661)) (lf 1153060609204256988)) (node (node (lf 4362346527) (lf 954873081494143048) (lf 4362346527) (lf 4362346527)) (node (lf 1614019) (lf 139650862661696) (lf 1614019) (lf 1614019)) (node (lf 15772442787) (lf 140747018862606) (lf 15772442787) (lf 15772442787)) (lf 3375385))) (node (node (node (lf 891803995751956615) (lf 3195245) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 128104447402149) (lf 7895963154052764991516) (lf 128104447402149) (lf 128104447402149)) (node (lf 1835217) (lf 96767358402586) (lf 1835217) (lf 1835217)) (node (lf 15906726115) (lf 8781532972581023940640) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237015) (lf 954870333855924252) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 9150593952646429409308) (lf 3557072917) (lf 3557072917)) (node (lf 16711852185) (lf 129755660517446) (lf 16711852185) (lf 16711852185)) (node (lf 16443547829) (lf 9445732872617296904260) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521223397517) (lf 1008901983371526190) (lf 88521223397517) (lf 88521223397517)) (node (lf 8389140533) (lf 136350985551916) (lf 8389140533) (lf 8389140533)) (node (lf 140202833862815) (lf 129751768203276) (lf 140202833862815) (lf 140202833862815)) (lf 1153061708313116862)) (node (node (lf 123708011454621) (lf 14228217940) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 125359358771296) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681061) (lf 8707800029585975410702) (lf 130307497681061) (lf 130307497681061)) (lf 3440943))) (node (node (node (lf 3154370575) (lf 3424633) (lf 3154370575) (lf 3154370575)) (node (lf 3020201997) (lf 9150359765465805717532) (lf 3020201997) (lf 3020201997)) (node (lf 12544308438262509879316) (lf 120957017227296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 138554371817700) (lf 8560172045895129923620) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10330428900450345598996) (lf 810734803673841694) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 9372080982320913285148) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 130856782774366) (lf 6376087579) (lf 6376087579)) (node (lf 2056315) (lf 8707863122861712195676) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165839) (lf 1144013270727770164) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341871) (lf 123157382692916) (lf 8523341871) (lf 8523341871)) (node (lf 70925010313297) (lf 9445624755439914237964) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002305)) (node (node (lf 55528894308389) (lf 15033983072) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 78074720927756) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041038983332) (lf 8560027921910960783380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 1144037459983581280) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027399365) (lf 1146892) (lf 14027399365) (lf 14027399365)) (node (lf 128108608643271) (lf 8191237155624174780436) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 783713206178758790) (lf 3187075) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304007577765) (lf 7895990175650529263644) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916693) (lf 140748226822176) (lf 14295916693) (lf 14295916693)) (node (lf 1957999) (lf 108863462883376) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 963857191004717086) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 9297996769550045495326) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 130857722298476) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 9445795937305731367006) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615255) (lf 954870335869190202) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114341567) (lf 139650057355316) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976316379168) (lf 8781587004781436207116) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 141304224751809))) (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 1144050657881211000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925259) (lf 96766553096206) (lf 1925259) (lf 1925259)) (node (lf 66527500754985) (lf 8117288053041151606810) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 900803497686532120) (lf 14161191059) (lf 14161191059)) (node (lf 131403384938639) (lf 8264979100320919928860) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540282755446358086) (lf 1802332) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 811091) (lf 127558247841886) (lf 811091) (lf 811091))) (node (node (lf 6862900449933387776138) (lf 954855489308098600) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526425) (lf 123156577386536) (lf 12953526425) (lf 12953526425)) (node (lf 105181121531399715726983196) (lf 8191020978444014092300) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 141304224768237)) (node (node (lf 8191210140627843104918) (lf 963877535526600768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 9298276008120105762874) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345474209) (lf 7231844330904412749838) (lf 141302345474209) (lf 141302345474209)) (lf 3195149))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 8412426952121298173980) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 108861583835156) (lf 6375989319) (lf 6375989319)) (node (lf 128108474212521) (lf 8560027928508030550048) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339658901) (lf 878294296783290396) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 9371846795140289593372) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101255881) (lf 114362363281476) (lf 15101255881) (lf 15101255881)) (node (lf 8389566517) (lf 8560280138883256778800) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888187405) (lf 1026927928967725100) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362559533) (lf 7379562415175108132908) (lf 4362559533) (lf 4362559533)) (node (lf 1135030266232471708) (lf 7231844329804901122060) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304358985967)) (node (node (lf 4362346521) (lf 1026930675532202056) (lf 4362346521) (lf 4362346521)) (node (lf 55531042054213) (lf 9298185943824139583560) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 8191147080333092323342) (lf 55531981545509) (lf 55531981545509)) (lf 3162395))) (node (node (node (lf 1171595) (lf 3162479) (lf 1171595) (lf 1171595)) (node (lf 128105521225897) (lf 9150341751067296202780) (lf 128105521225897) (lf 128105521225897)) (node (lf 14698586323) (lf 122056126218266) (lf 14698586323) (lf 14698586323)) (node (lf 1941613) (lf 8560280130087163756576) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 1035935127148740636) (lf 10671562903) (lf 10671562903)) (node (lf 101167217803412) (lf 9150611967044938924060) (lf 101167217803412) (lf 101167217803412)) (node (lf 1117015867253227720) (lf 127557308317776) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1693423836756607032) (lf 8781587036667273412678) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 88521223348365) (lf 878307492533633076) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389042205) (lf 139649654702126) (lf 8389042205) (lf 8389042205)) (node (lf 1008928926708973726) (lf 8560081960708442816524) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70927023841345)) (node (node (lf 1008911880453079196) (lf 1144030866671910996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007083520135) (lf 9298276029010826690656) (lf 127007083520135) (lf 127007083520135)) (node (lf 134705812644037) (lf 8707908115977032499214) (lf 134705812644037) (lf 134705812644037)) (lf 3408183)))) (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 1117018065000661092) (lf 125906229436579) (lf 125906229436579)) (node (lf 1044949476249747652) (lf 114358605185036) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407143526599) (lf 8781587009179482718228) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604687) (lf 3383707) (lf 3288604687) (lf 3288604687)) (node (lf 129754184655012) (lf 9150368772665060474908) (lf 129754184655012) (lf 129754184655012)) (node (lf 14832804037) (lf 108862657576996) (lf 14832804037) (lf 14832804037)) (node (lf 13503584176538449985582) (lf 130853695766576) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12416393365) (lf 13087522846) (lf 12416393365) (lf 12416393365)) (node (lf 8120639541) (lf 9298185920734395400222) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 78074720927756) (lf 16846119067) (lf 16846119067)) (lf 17114816747)) (node (node (lf 88521357582479) (lf 1026927929907249210) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819226783) (lf 109963645616186) (lf 12819226783) (lf 12819226783)) (node (lf 123710025212065) (lf 8781641047976964751372) (lf 123710025212065) (lf 123710025212065)) (lf 1157564759124410560))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 6198808653873847435288) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7315529805) (lf 120955809267726) (lf 7315529805) (lf 7315529805)) (node (lf 57731139051561) (lf 107762474844186) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1220629) (lf 1026904287253135384) (lf 1220629) (lf 1220629)) (node (lf 1071953480082833550) (lf 9297996768450533867548) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134471) (lf 1949806) (lf 14430134471) (lf 14430134471)) (node (lf 2007251) (lf 129757942218856) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 1008898684836642856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 136350717116456) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218715) (lf 9445399575458545303564) (lf 139103322218715) (lf 139103322218715)) (lf 141304224719069)) (node (node (lf 1318945) (lf 12886040640) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119024) (lf 123158187999296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345375905) (lf 7231862345302922264590) (lf 141302345375905) (lf 141302345375905)) (lf 3326221))) (node (node (node (lf 4764852231) (lf 3391845) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128485) (lf 9371657643955939688476) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731087) (lf 127553281785876) (lf 7449731087) (lf 7449731087)) (node (lf 1049465172316979368) (lf 127554087092256) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136348821) (lf 878297595318222876) (lf 117110136348821) (lf 117110136348821)) (node (lf 864788446912544936) (lf 9298113862040845713436) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430052505) (lf 129755526299716) (lf 14430052505) (lf 14430052505)) (node (lf 16712114405) (lf 8560226106682844512324) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521677) (lf 1135014320024813612) (lf 51129505521677) (lf 51129505521677)) (node (lf 3959857181) (lf 9371846803936382615596) (lf 3959857181) (lf 3959857181)) (node (lf 69825498701855) (lf 8191075021639542636556) (lf 69825498701855) (lf 69825498701855)) (lf 141304358756543)) (node (node (lf 88521357631641) (lf 1135017066589290568) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926681115943859833552900) (lf 125358553464916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 64328745918533) (lf 7674728318260832927758) (lf 64328745918533) (lf 64328745918533)) (lf 3326235))) (node (node (node (lf 81000834017453136196747268) (lf 3482023) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1044936280432255142) (lf 6862963500321660567580) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14698569875) (lf 140747824168986) (lf 14698569875) (lf 14698569875)) (node (lf 13429788191944845590572) (lf 9445804910420125663264) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546503) (lf 1116999920441557020) (lf 10671546503) (lf 10671546503)) (node (lf 134152566636692) (lf 9150620974244193681436) (lf 134152566636692) (lf 134152566636692)) (node (lf 1117015867253129368) (lf 122060555403356) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 136905641238713) (lf 8781650087062056714310) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 720662262378037388) (lf 963869285632622644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 102266661453876) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8117450174931155845132) (lf 1843297) (lf 1843297)) (lf 70926889590881)) (node (node (lf 6644080675) (lf 1117010368419266646) (lf 6644080675) (lf 6644080675)) (node (lf 1035945575395639430) (lf 139653278580836) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497435301) (lf 8117288049742616723476) (lf 130307497435301) (lf 130307497435301)) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 16644137080) (lf 99517145063557) (lf 99517145063557)) (node (lf 745551) (lf 129751768203276) (lf 745551) (lf 745551)) (node (lf 1044962122311188646) (lf 9445723839029763080212) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5436088333) (lf 3309953) (lf 5436088333) (lf 5436088333)) (node (lf 61027123601455) (lf 7084360458003596869660) (lf 61027123601455) (lf 61027123601455)) (node (lf 14295802005) (lf 127554355527716) (lf 14295802005) (lf 14295802005)) (node (lf 139654017663206) (lf 129755526299716) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 32437673631771) (lf 1144001176099864606) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 94569274638376) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294557) (lf 8559928838321111941132) (lf 51133398294557) (lf 51133398294557)) (lf 16846119099)) (node (node (lf 122608365609119) (lf 1135014320964337722) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362477601) (lf 123157785346106) (lf 4362477601) (lf 4362477601)) (node (lf 141302345490641) (lf 9445732841830971326476) (lf 141302345490641) (lf 141302345490641)) (lf 1157563659344150720))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (node (lf 6912598055) (lf 123155503644696) (lf 6912598055) (lf 6912598055)) (node (lf 5167947789) (lf 130851414065166) (lf 5167947789) (lf 5167947789)) (node (lf 136904835916005) (lf 8117450182627737239578) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801187861) (lf 1116976279800709144) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 7822320292945868685340) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 114361021104176) (lf 122609976631495) (lf 122609976631495)) (node (lf 137455329886418) (lf 8781532981377116962864) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 2214830107) (lf 1116999921246863400) (lf 2214830107) (lf 2214830107)) (node (lf 1414197357364863002) (lf 7084360466799689891884) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 139103322218709) (lf 7231817308207136849932) (lf 139103322218709) (lf 139103322218709)) (lf 1153060609606975708)) (node (node (lf 2214846489) (lf 1135014321366990912) (lf 2214846489) (lf 2214846489)) (node (lf 1153027619828400288) (lf 126456722931776) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772459235) (lf 107761669537806) (lf 15772459235) (lf 15772459235)) (lf 3227925))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786848227366) (lf 6862945485923151052828) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15034097864) (lf 87971265249306) (lf 15034097864) (lf 15034097864)) (node (lf 7449976939) (lf 8781442900588476366880) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 864776899690758172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105564995961000) (lf 9371909845535072895004) (lf 105564995961000) (lf 105564995961000)) (node (lf 15101239449) (lf 120959567364166) (lf 15101239449) (lf 15101239449)) (node (lf 16980549845) (lf 8707854102468317904964) (lf 16980549845) (lf 16980549845))) (node (node (lf 6241361941) (lf 878307492130979886) (lf 6241361941) (lf 6241361941)) (node (lf 8389091357) (lf 9371954890327439704108) (lf 8389091357) (lf 8389091357)) (node (lf 105785658228184424664121374) (lf 120955675049996) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1153061709118554334)) (node (node (lf 123708011454623) (lf 1008922877850550356) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 125358687682646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425541) (lf 7674737325460087685134) (lf 128108474425541) (lf 128108474425541)) (lf 3309861))) (node (node (node (lf 94567463469188) (lf 3252619) (lf 94567463469188) (lf 94567463469188)) (node (lf 59926672416805) (lf 8264916049926136627228) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995510293) (lf 107762877497376) (lf 51132995510293) (lf 51132995510293)) (node (lf 13429788191944442740780) (lf 129753378816036) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 18143619768341) (lf 756691608145297438) (lf 18143619768341) (lf 18143619768341)) (node (lf 1396149973103722518) (lf 139648446742556) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6241869851) (lf 140752253354076) (lf 6241869851) (lf 6241869851)) (node (lf 17249018041) (lf 8707863116264642429008) (lf 17249018041) (lf 17249018041))) (node (node (lf 990879889489035404) (lf 12080734260) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228341791) (lf 9298023803242437673012) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329681) (lf 9445615748240659480588) (lf 70925010329681) (lf 70925010329681)) (lf 14167680482238421270592)) (node (node (lf 1351717) (lf 1026943873429831776) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 138555109113976) (lf 57729796874311) (lf 57729796874311)) (node (lf 8707908163813707907236) (lf 7674584206371291693076) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 17046790270) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794243) (lf 84671925010446) (lf 1794243) (lf 1794243)) (node (lf 66527500755045) (lf 9445777882225291624468) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 837753102903230488) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 9371756723147742019612) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206549) (lf 1441840) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144045712696983726) (lf 130855843250256) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 102815008792731) (lf 864783496760524840) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 9297996775047603634216) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 5903624713299868942348) (lf 68725987057693) (lf 68725987057693)) (lf 70926889492573)) (node (node (lf 122606218043535) (lf 900827140743299136) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691323553) (lf 126456320278586) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821469) (lf 8117234003248553295886) (lf 17248821469) (lf 17248821469)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 6420178592157042720796) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 90169885884436) (lf 5436465223) (lf 5436465223)) (node (lf 136904835915945) (lf 8560280126788628873242) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840616371656237060) (lf 1144021517937393688) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477615) (lf 8486403079600620503068) (lf 4362477615) (lf 4362477615)) (node (lf 15101255893) (lf 129754184122416) (lf 15101255893) (lf 15101255893)) (node (lf 8121131093) (lf 8191291214212866113584) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069845) (lf 810742500255236140) (lf 51129237069845) (lf 51129237069845)) (node (lf 137451705688218) (lf 7084387488397454164012) (lf 137451705688218) (lf 137451705688218)) (node (lf 1135030266232520916) (lf 8191048000041778364428) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2089087)) (node (node (lf 6509830175) (lf 954873085252239432) (lf 6509830175) (lf 6509830175)) (node (lf 1630403) (lf 116561655005256) (lf 1630403) (lf 1630403)) (node (lf 8634112179769926238370) (lf 7231916388498450808846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408153))) (node (node (node (lf 106507) (lf 3244397) (lf 106507) (lf 106507)) (node (lf 128104984289447) (lf 8264898035527627112476) (lf 128104984289447) (lf 128104984289447)) (node (lf 15034097864) (lf 107762474844186) (lf 15034097864) (lf 15034097864)) (node (lf 16846266603) (lf 8560226086891635212320) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 963856091493089308) (lf 2080579607) (lf 2080579607)) (node (lf 11363716797751741415444) (lf 9298167905236374257692) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16711950537) (lf 130855172161606) (lf 16711950537) (lf 16711950537)) (node (lf 16443416757) (lf 9445777908613570691140) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506840682651) (lf 11678081070) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362444829) (lf 138550008840236) (lf 4362444829) (lf 4362444829)) (node (lf 140202699612375) (lf 7231916387398939181068) (lf 140202699612375) (lf 140202699612375)) (lf 1148555359906676926)) (node (node (lf 123708011454617) (lf 14228676692) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217821735768226848834) (lf 9298185957018279116896) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 125909316706469) (lf 8781587005880947834894) (lf 125909316706469) (lf 125909316706469)) (lf 3375413))) (node (node (node (lf 783713206178758790) (lf 3449251) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7315234853) (lf 9297933718055750565916) (lf 7315234853) (lf 7315234853)) (node (lf 12544308434414017740820) (lf 122056528871456) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 130307833233580) (lf 8117504231320823922724) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1261038683667218452) (lf 878304192522305566) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564839) (lf 7895981169550786134046) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 140752387571806) (lf 14967087323) (lf 14967087323)) (node (lf 8523849851) (lf 8781650099156684619868) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915351) (lf 1144021519816441908) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 9298167918430513791028) (lf 8523341855) (lf 8523341855)) (node (lf 53332555735073) (lf 8117504218126684389388) (lf 53332555735073) (lf 53332555735073)) (lf 141304358969569)) (node (node (lf 88253503491431971867082756) (lf 1117015862219309152) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 81373255860236) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 9445471637450629873684) (lf 1892455) (lf 1892455)) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 1144037463741677664) (lf 125905424130211) (lf 125905424130211)) (node (lf 128107132035269) (lf 96766418878476) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777095) (lf 8560172037099036901396) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214715405) (lf 3219847) (lf 2214715405) (lf 2214715405)) (node (lf 130304007577741) (lf 8264925057125391384604) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785989) (lf 1343524) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826438291503) (lf 114361021104176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805780631) (lf 1008893187278503966) (lf 10805780631) (lf 10805780631)) (node (lf 4362543157) (lf 109961766567966) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 140753327095916) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 9445795942803289505896) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357615247) (lf 963872584167505978) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325103) (lf 8265006138411358617658) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 8191345237617185357836) (lf 15101321437) (lf 15101321437)) (lf 141304224555201))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 1144052853146370172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128657491771530) (lf 107761669537806) (lf 128657491771530) (lf 128657491771530)) (node (lf 57731273269289) (lf 8560009910810986151962) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10403111059) (lf 963877532842246168) (lf 10403111059) (lf 10403111059)) (node (lf 131404458745999) (lf 8412553052910864777244) (lf 131404458745999) (lf 131404458745999)) (node (lf 1540282755446358038) (lf 1818718) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1666398940121808978) (lf 129757271130206) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 8043492070650799079562) (lf 954870334661230632) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 9298167911833444024360) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726917660) (lf 8559955859918876213260) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304224768221)) (node (node (lf 8191210140627843104910) (lf 1008911878976176192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197695649) (lf 8265042170506912530496) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821457) (lf 7674566188674247294990) (lf 17248821457) (lf 17248821457)) (lf 3244301))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 15503515783) (lf 86871887822876) (lf 15503515783) (lf 15503515783)) (node (lf 7449731143) (lf 114359142055956) (lf 7449731143) (lf 7449731143)) (node (lf 136904835670185) (lf 8707601881097975398432) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117108525703317) (lf 774704907143184412) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 8412670146501176623132) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950551) (lf 120959433146436) (lf 16711950551) (lf 16711950551)) (node (lf 7852564565) (lf 8781641067768174051376) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214830101) (lf 11543863340) (lf 2214830101) (lf 2214830101)) (node (lf 4362559517) (lf 9298023798844391161900) (lf 4362559517) (lf 4362559517)) (node (lf 1826911) (lf 7305631306099873546252) (lf 1826911) (lf 1826911)) (lf 141304358985951)) (node (node (lf 6509830169) (lf 1035937874786959432) (lf 6509830169) (lf 6509830169)) (node (lf 97926681115943860034904130) (lf 126457259802696) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 59930430971973) (lf 8560081961807954444302) (lf 59930430971973) (lf 59930430971973)) (lf 3195163))) (node (node (node (lf 1269899) (lf 3260783) (lf 1269899) (lf 1269899)) (node (lf 828759099802173604) (lf 9297915703657241051164) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14295916691) (lf 127553684439066) (lf 14295916691) (lf 14295916691)) (node (lf 68726792478821) (lf 8707854082677108604960) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10268893319) (lf 10470121500) (lf 10268893319) (lf 10268893319)) (node (lf 134152768102564) (lf 9298185919634883772444) (lf 134152768102564) (lf 134152768102564)) (node (lf 1008923978503880856) (lf 129756331606096) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1693419988130267192) (lf 9445669823322025230406) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 121506840682645) (lf 900818890849321012) (lf 121506840682645) (lf 121506840682645)) (node (lf 8388976669) (lf 7084387492795500675124) (lf 8388976669) (lf 8388976669)) (node (lf 1144037465621479582) (lf 8707655913298387664908) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70927023808609)) (node (node (lf 1008911880453079192) (lf 1035945571368353878) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1035945575462789314) (lf 126459138850916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108474179749) (lf 5903651739295679725588) (lf 128108474179749) (lf 128108474179749)) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 1135032459752079460) (lf 99517413531813) (lf 99517413531813)) (node (lf 647245) (lf 120955675049996) (lf 647245) (lf 647245)) (node (lf 131407143297191) (lf 8191345242015231868948) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088335) (lf 3441023) (lf 5436088335) (lf 5436088335)) (node (lf 129754184654988) (lf 9297942725255005323292) (lf 129754184654988) (lf 129754184654988)) (node (lf 16443482325) (lf 114360215797796) (lf 16443482325) (lf 16443482325)) (node (lf 13503584176538181550126) (lf 114362363281476) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12416458905) (lf 1116979578335592478) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 136350046027806) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 7231763265011608305676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816731)) (node (node (lf 122606352326807) (lf 12483387450) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325167) (lf 9298059835337991585850) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 9445723834631716569100) (lf 15101321425) (lf 15101321425)) (lf 9482770506747171569856))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 6346382606463792283672) (lf 1368103) (lf 1368103)) (node (lf 5436448781) (lf 122055320911886) (lf 5436448781) (lf 5436448781)) (node (lf 66527500509225) (lf 114359544709146) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29139004497941) (lf 1035911486507892760) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176731410574) (lf 9371783744745506291740) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038151) (lf 2097280) (lf 14967038151) (lf 14967038151)) (node (lf 2056419) (lf 7305793455477668479024) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 1008913530189774888) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 138549740404776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890977949) (lf 5903651734897633214476) (lf 123709890977949) (lf 123709890977949)) (lf 141304224653533)) (node (node (lf 18144022470681) (lf 13087801408) (lf 18144022470681) (lf 18144022470681)) (node (lf 1153027620231119008) (lf 9298167925027583557696) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005126304) (lf 8560027918612425900046) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457297))) (node (node (node (lf 4764917767) (lf 3359079) (lf 4764917767) (lf 4764917767)) (node (lf 89464347826477860678582308) (lf 6346436651858344083484) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1712209) (lf 129752305074196) (lf 1712209) (lf 1712209)) (node (lf 1117020816129196200) (lf 7231916398394055458848) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 6641530511650192507012) (lf 810733704162213916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864788446912544936) (lf 8265105201110486532124) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711868569) (lf 130855037943876) (lf 16711868569) (lf 16711868569)) (node (lf 16712114389) (lf 8707800059272789360708) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241394717) (lf 1144008872681259052) (lf 6241394717) (lf 6241394717)) (node (lf 8389091381) (lf 8265105209906579554348) (lf 8389091381) (lf 8389091381)) (node (lf 69825364418591) (lf 8560009903114404757516) (lf 69825364418591) (lf 69825364418591)) (lf 140204578824415)) (node (node (lf 106113677910173) (lf 1135017070347386952) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276696404162) (lf 138552693194836) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 59930162274341) (lf 8560172033800502018062) (lf 59930162274341) (lf 59930162274341)) (lf 3359007))) (node (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936280432255140) (lf 7084324429206577840156) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8043744303020015894674) (lf 90170691190816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13429720636300764741676) (lf 96768029491236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14429708439) (lf 1134992877333479452) (lf 14429708439) (lf 14429708439)) (node (lf 466983) (lf 9298194926834138529820) (lf 466983) (lf 466983)) (node (lf 1117015867118911640) (lf 127558113624156) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114361) (lf 8560280156475442823248) (lf 16712114361) (lf 16712114361))) (node (node (lf 990879889489084564) (lf 1008905281906409524) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592315) (lf 9297996781644673400884) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051153) (lf 8191237151226128269324) (lf 53332690051153) (lf 53332690051153)) (lf 70926889590849)) (node (node (lf 11208532131) (lf 1135024763170685014) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 9298276031209849946212) (lf 1646665) (lf 1646665)) (node (lf 134705543946405) (lf 8191075026037589147668) (lf 134705543946405) (lf 134705543946405)) (lf 3309885)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 16644595832) (lf 125906229469349) (lf 125906229469349)) (node (lf 876623) (lf 130851279847436) (lf 876623) (lf 876623)) (node (lf 1071984270166769830) (lf 8560289130689348747284) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 5436219405) (lf 878288798956634136) (lf 5436219405) (lf 5436219405)) (node (lf 61026184060943) (lf 7379508363183486566428) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443416725) (lf 129753378816036) (lf 16443416725) (lf 16443416725)) (node (lf 131407344877742) (lf 120960238452816) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 85232590831888008332066826) (lf 1144021518340046878) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639529) (lf 98967321215016) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605853) (lf 8707502790911056789516) (lf 68725718605853) (lf 68725718605853)) (lf 9372081034554964132026)) (node (node (lf 87421577519247) (lf 1144016569262653498) (lf 87421577519247) (lf 87421577519247)) (node (lf 8657575985) (lf 9298167921729048674362) (lf 8657575985) (lf 8657575985)) (node (lf 123710025113761) (lf 8707908114877520871436) (lf 123710025113761) (lf 123710025113761)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 3293533) (lf 4630618117) (lf 4630618117)) (node (lf 11342766243) (lf 125354526933016) (lf 11342766243) (lf 11342766243)) (node (lf 7315628109) (lf 140747018862606) (lf 7315628109) (lf 7315628109)) (node (lf 128108608659657) (lf 8560172040397571784730) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83417800140907063963435012) (lf 1134990678310223896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 7896107269240841109532) (lf 26941189365801) (lf 26941189365801)) (node (lf 118211661586583) (lf 120958090969136) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 7674737344151785357360) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521691) (lf 1135014319756378152) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001528610971) (lf 7379508371979579588652) (lf 138001528610971) (lf 138001528610971)) (node (lf 123709890928797) (lf 7305604284502109274124) (lf 123709890928797) (lf 123709890928797)) (lf 1153060609606910172)) (node (node (lf 35736342749209) (lf 1144019867797536832) (lf 35736342749209) (lf 35736342749209)) (node (lf 565315) (lf 136352327729216) (lf 565315) (lf 565315)) (node (lf 15772475619) (lf 114358739402766) (lf 15772475619) (lf 15772475619)) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786848227364) (lf 7084306414808068325404) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15034097864) (lf 90170288537626) (lf 15034097864) (lf 15034097864)) (node (lf 8255299691) (lf 8117450185926272122912) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230220957683957892) (lf 900827138327379996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995944616) (lf 8412724189696705167388) (lf 105564995944616) (lf 105564995944616)) (node (lf 16711852233) (lf 122059079008326) (lf 16711852233) (lf 16711852233)) (node (lf 16980549813) (lf 9445723865418042146884) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241361933) (lf 900815592314437678) (lf 6241361933) (lf 6241361933)) (node (lf 4362510381) (lf 125355869110316) (lf 4362510381) (lf 4362510381)) (node (lf 105785658228184424395685918) (lf 122055186694156) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153061709118554302)) (node (node (lf 106113677893785) (lf 1026937272601968724) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276495052932) (lf 9298185951520720978006) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474425509) (lf 9445624756539425865742) (lf 128108474425509) (lf 128108474425509)) (lf 3375401))) (node (node (node (lf 94568470126730) (lf 3375481) (lf 94568470126730) (lf 94568470126730)) (node (lf 3288702989) (lf 8412490002516081475612) (lf 3288702989) (lf 3288702989)) (node (lf 64327135043605) (lf 108862389141536) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127639781) (lf 8117450188125295378468) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 31338296188949) (lf 878294296917508126) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564857) (lf 9298275991627431346204) (lf 1564857) (lf 1564857)) (node (lf 6376087635) (lf 127558247841886) (lf 6376087635) (lf 6376087635)) (node (lf 16712016057) (lf 8781650092559614853200) (lf 16712016057) (lf 16712016057))) (node (node (lf 1302559) (lf 13087703092) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 109963242962996) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 7674737324360576057356) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002361)) (node (node (lf 29140078370853) (lf 15033171979) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 139654620758136) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003056068993060733092) (lf 8117306064141126238228) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 17047249022) (lf 125905692565637) (lf 125905692565637)) (node (lf 1925315) (lf 87970459942926) (lf 1925315) (lf 1925315)) (node (lf 57731273498697) (lf 87971265249306) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812111379) (lf 878304192119652376) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155279) (lf 7084387479601361141788) (lf 105015240155279) (lf 105015240155279)) (node (lf 134704470204565) (lf 1605700) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007733) (lf 140751448047696) (lf 1007733) (lf 1007733))) (node (node (lf 120407194837147) (lf 878307491728326696) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622745) (lf 8265006128515753967656) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 6493920523659648335884) (lf 68725718556701) (lf 68725718556701)) (lf 8658067565)) (node (node (lf 122608365592719) (lf 954868683447631936) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197744817) (lf 136351925076026) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101304993) (lf 8559955861018387841038) (lf 15101304993) (lf 15101304993)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3277151) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 7379409283991684235292) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 1212436) (lf 6376005711) (lf 6376005711)) (node (lf 128108608430249) (lf 8707854079378573721626) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190675) (lf 711654512359882780) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703017) (lf 109961632350236) (lf 3288703017) (lf 3288703017)) (node (lf 14430150857) (lf 130853695766576) (lf 14430150857) (lf 14430150857)) (node (lf 8121131061) (lf 8560226095687728234544) (lf 8121131061) (lf 8121131061))) (node (node (lf 1946378253) (lf 878304193461829676) (lf 1946378253) (lf 1946378253)) (node (lf 16778748058) (lf 7379535393577343860780) (lf 16778748058) (lf 16778748058)) (node (lf 1008927827197329564) (lf 8559982881516640485388) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023726687)) (node (node (lf 2214830105) (lf 963880280748900424) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 7305703364793423233038) (lf 1876069) (lf 1876069)) (lf 3424537))) (node (node (node (lf 122891) (lf 3260781) (lf 122891) (lf 122891)) (node (lf 101716705222821) (lf 8412471988117571960860) (lf 101716705222821) (lf 101716705222821)) (node (lf 5839167571) (lf 108861986488346) (lf 5839167571) (lf 5839167571)) (node (lf 16040943843) (lf 8707800039481580060704) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838675991) (lf 1008892087766876188) (lf 5838675991) (lf 5838675991)) (node (lf 101716973625493) (lf 9371954881531346681884) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101141145) (lf 140750776959046) (lf 15101141145) (lf 15101141145)) (node (lf 2039929) (lf 9445795923012080205892) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 13087653934) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389140525) (lf 139649520484396) (lf 8389140525) (lf 8389140525)) (node (lf 122610245099679) (lf 7305703363693911605260) (lf 122610245099679) (lf 122610245099679)) (lf 2105473)) (node (node (lf 864779649745649816) (lf 1135023663659057236) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 98530627489893313900199942) (lf 136354475212896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134706081112293) (lf 8560280120191559106574) (lf 134706081112293) (lf 134706081112293)) (lf 3391797))) (node (node (node (lf 86871016292486) (lf 3473785) (lf 86871016292486) (lf 86871016292486)) (node (lf 59926403915789) (lf 6862972507520915324956) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509764628) (lf 127554087092256) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 138554371817644) (lf 8560280132286187012132) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1261038684137005078) (lf 878307491057238046) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1564823) (lf 8264916051025648255006) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 129757942218856) (lf 14832853203) (lf 14832853203)) (node (lf 8389615707) (lf 9445732885811436437596) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882915343) (lf 878307492936286266) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575611) (lf 9371954894725486215220) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313249) (lf 8191291194421656813580) (lf 70925010313249) (lf 70925010313249)) (lf 141304358969537)) (node (node (lf 88255274378863047984037892) (lf 1117015865977405536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 84671790792716) (lf 14027399367) (lf 14027399367)) (node (lf 61029942616135) (lf 122055723565076) (lf 61029942616135) (lf 61029942616135)) (lf 3195205))))) (node (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (node (lf 99517413499043) (lf 15301959780) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012101) (lf 107761535320076) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777063) (lf 8117504222524730900500) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288457229) (lf 3416479) (lf 3288457229) (lf 3288457229)) (node (lf 130303739076749) (lf 8412499009715336232988) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 96768029491236) (lf 121510330785941) (lf 121510330785941)) (node (lf 13503584176538450182222) (lf 120958090969136) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 101715631349909) (lf 1035914785042776094) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639465) (lf 123155906297886) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 5682236762817187397644) (lf 14967070875) (lf 14967070875)) (lf 16980599003)) (node (node (lf 105014166282395) (lf 1008908580441292858) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325087) (lf 105565599039546) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212113) (lf 8560280119092047478796) (lf 123710025212113) (lf 123710025212113)) (lf 141303956119745))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1144052852273938499) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436448837) (lf 108861181181966) (lf 5436448837) (lf 5436448837)) (node (lf 66527500738633) (lf 8707583863400931000346) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161240211) (lf 1008889888743620632) (lf 14161240211) (lf 14161240211)) (node (lf 855780697969049742) (lf 102265050841116) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1540278906820018198) (lf 1900648) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2056437) (lf 130856782774366) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539944263818) (lf 963862688562855976) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416524441) (lf 125355600674856) (lf 12416524441) (lf 12416524441)) (node (lf 105181121517887267174711324) (lf 8707529812508821061644) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 139105067180253)) (node (node (lf 8191210140627843072142) (lf 1008913531800387648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197630113) (lf 109964048269376) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101206689) (lf 8560009904213916385294) (lf 15101206689) (lf 15101206689)) (lf 3260685))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 9150296715071022415900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302181903) (lf 120956211920916) (lf 5302181903) (lf 5302181903)) (node (lf 1117020816129425608) (lf 96767761055776) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 99516071190661) (lf 878296495806578716) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783081) (lf 116558702215196) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255833) (lf 122058944790596) (lf 15101255833) (lf 15101255833)) (node (lf 7852433461) (lf 8781713125362212110384) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521685) (lf 13087637548) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389140539) (lf 109962706092076) (lf 8389140539) (lf 8389140539)) (node (lf 69825498701911) (lf 7674566187574735667212) (lf 69825498701911) (lf 69825498701911)) (lf 141304358887647)) (node (node (lf 53330676293657) (lf 13422911560) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926090784102505085681668) (lf 136352864600136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930430971941) (lf 8707655914397899292686) (lf 59930430971941) (lf 59930430971941)) (lf 3244315))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957412) (lf 6420241642551826022428) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14698602707) (lf 129752707727386) (lf 14698602707) (lf 14698602707)) (node (lf 68726792429613) (lf 8781650066171335786528) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671546515) (lf 13087506460) (lf 10671546515) (lf 10671546515)) (node (lf 134152768102548) (lf 9371972895929856196636) (lf 134152768102548) (lf 134152768102548)) (node (lf 1117015867253227672) (lf 130855843250256) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1693423836756508728) (lf 8560280150977884684358) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 121506840682637) (lf 900827139937992756) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658630516849915559964) (lf 7379535397975390371892) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1144037465621446814) (lf 8781442889593360089100) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023808577)) (node (node (lf 1008911880453062808) (lf 14362435670) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 963880284776317062) (lf 136354743648356) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 134706081079493) (lf 7231817312605183361044) (lf 134706081079493) (lf 134706081079493)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 15436177510) (lf 95119098552453) (lf 95119098552453)) (node (lf 745549) (lf 122055186694156) (lf 745549) (lf 745549)) (node (lf 1071984270166999238) (lf 8560280123490093989908) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5436219407) (lf 3506559) (lf 5436219407) (lf 5436219407)) (node (lf 129753983254668) (lf 9371729701549977747484) (lf 129753983254668) (lf 129753983254668)) (node (lf 14832803989) (lf 120957285662756) (lf 14832803989) (lf 14832803989)) (node (lf 131407411994799) (lf 120959433146436) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 828750302635278484) (lf 1134993976845107230) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362543129) (lf 139648580960286) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 7305550241306580729868) (lf 1810525) (lf 1810525)) (lf 17114816699)) (node (node (lf 105014166282383) (lf 13087752250) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 116560715481146) (lf 17114325151) (lf 17114325151)) (node (lf 17248821471) (lf 8560289126291302236172) (lf 17248821471) (lf 17248821471)) (lf 1157564759124213952))) (node (node (node (lf 1089541) (lf 3195229) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 8264843990133075312664) (lf 3154452519) (lf 3154452519)) (node (lf 6241755205) (lf 127552879132686) (lf 6241755205) (lf 6241755205)) (node (lf 13282196222757368004680) (lf 120956614574106) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 46731190542357) (lf 10201686040) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 105563585773596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967038103) (lf 107763951239216) (lf 14967038103) (lf 14967038103)) (node (lf 2056403) (lf 7674728336952530599984) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236565) (lf 11275427880) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341787) (lf 139649252048936) (lf 4228341787) (lf 4228341787)) (node (lf 139103053766869) (lf 84671790792716) (lf 139103053766869) (lf 139103053766869)) (lf 139104664527069)) (node (node (lf 2214846493) (lf 1116999922857476160) (lf 2214846493) (lf 2214846493)) (node (lf 1153027620231053472) (lf 125357211287616) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6913040483) (lf 8707601871202370748430) (lf 6913040483) (lf 6913040483)) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3424615) (lf 10134610055) (lf 10134610055)) (node (lf 10920940892388331929636) (lf 6420223628153316507676) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6510223433) (lf 130851816718356) (lf 6510223433) (lf 6510223433)) (node (lf 1117020815994978472) (lf 7674638256163890004000) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7822122132367603810436) (lf 878300893853155356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318457409704) (lf 117658213859356) (lf 97318457409704) (lf 97318457409704)) (node (lf 15101239497) (lf 140750642741316) (lf 15101239497) (lf 15101239497)) (node (lf 16712114357) (lf 8191345268403510935620) (lf 16712114357) (lf 16712114357))) (node (node (lf 1946329101) (lf 1144021519279570988) (lf 1946329101) (lf 1946329101)) (node (lf 3959791645) (lf 9371909854331165917228) (lf 3959791645) (lf 3959791645)) (node (lf 105785658228184424664186958) (lf 96766418878476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 140204578824383)) (node (node (lf 123705863954589) (lf 1144024265844047944) (lf 123705863954589) (lf 123705863954589)) (node (lf 954873085387358340) (lf 139652204838996) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 107598678076773038304280644) (lf 8707745986390446866446) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440927))) (node (node (node (lf 774704907278172292) (lf 3391859) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1417261) (lf 7379472334386467536924) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1310752) (lf 1744981) (lf 1744981)) (node (lf 13429788191944845393964) (lf 108862657576996) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7895918115861830975622) (lf 1144000076588236828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466967) (lf 136349911810076) (lf 466967) (lf 466967)) (node (lf 1794139) (lf 129757136912476) (lf 1794139) (lf 1794139)) (node (lf 17249018089) (lf 8781641085360360095824) (lf 17249018089) (lf 17249018089))) (node (node (lf 990879889489084556) (lf 1008913530995081268) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523358271) (lf 8265006135112823734324) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329693) (lf 8560172032700990390284) (lf 70925010329693) (lf 70925010329693)) (lf 70926889394241)) (node (node (lf 15235063971) (lf 1144031962425442390) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 136354877866086) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041039229124) (lf 8560009907512451268628) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326269)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 16912572540) (lf 125905424130181) (lf 125905424130181)) (node (lf 876635) (lf 140746884644876) (lf 876635) (lf 876635)) (node (lf 1071983720075411622) (lf 8781650059574266019860) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436219425) (lf 878294296514854936) (lf 5436219425) (lf 5436219425)) (node (lf 91277957943850287122137102) (lf 8264952078723155656732) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 130852890460196) (lf 134705007206597) (lf 134705007206597)) (node (lf 139654017663150) (lf 122059750096976) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 85232590957988797898440714) (lf 810740301231980584) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639513) (lf 8264979106917989695528) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 8781289767206029213708) (lf 68725987057749) (lf 68725987057749)) (lf 2072701)) (node (node (lf 105014032031887) (lf 1144021520219095098) (lf 105014032031887) (lf 105014032031887)) (node (lf 8657575969) (lf 125356808634426) (lf 8657575969) (lf 8657575969)) (node (lf 141302345490593) (lf 9445795892225754628108) (lf 141302345490593) (lf 141302345490593)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 3342685) (lf 2483200005) (lf 2483200005)) (node (lf 11745435815) (lf 9298185917435860516888) (lf 11745435815) (lf 11745435815)) (node (lf 6241755149) (lf 84672327663636) (lf 6241755149) (lf 6241755149)) (node (lf 128108608659625) (lf 8781587012478017601562) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83418980732527781374738436) (lf 1135014318682636312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719405) (lf 8265042150715703230492) (lf 3288719405) (lf 3288719405)) (node (lf 122609976533143) (lf 122057602613296) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 8117459201921619902512) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944730714125) (lf 1144006673658003496) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752216218) (lf 98967589650476) (lf 12752216218) (lf 12752216218)) (node (lf 139103322218653) (lf 7674539165976971395084) (lf 139103322218653) (lf 139103322218653)) (lf 1139548161054703836)) (node (node (lf 53328528793625) (lf 1144021520621748288) (lf 53328528793625) (lf 53328528793625)) (node (lf 581699) (lf 138551351017536) (lf 581699) (lf 581699)) (node (lf 15504007331) (lf 129751902421006) (lf 15504007331) (lf 15504007331)) (lf 3326229))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 7822176177757792567324) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712328) (lf 1261594) (lf 1712328) (lf 1712328)) (node (lf 16040960235) (lf 8707745996286051516448) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309060) (lf 954848892238331932) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 123155772080156) (lf 1482805) (lf 1482805)) (node (lf 14295834777) (lf 127556637229126) (lf 14295834777) (lf 14295834777)) (node (lf 16443547861) (lf 8560289157077627813956) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521223397525) (lf 954858787842981934) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362510365) (lf 126455380754476) (lf 4362510365) (lf 4362510365)) (node (lf 140202833862875) (lf 127552744914956) (lf 140202833862875) (lf 140202833862875)) (lf 1153061709118423230)) (node (node (lf 123705863938201) (lf 1026937276360065108) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630279) (lf 139652339056726) (lf 1630279) (lf 1630279)) (node (lf 130307497681093) (lf 8560226076996030562318) (lf 130307497681093) (lf 130307497681093)) (lf 3457321))) (node (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 7315267629) (lf 94568469331996) (lf 7315267629) (lf 7315267629)) (node (lf 12544200348022960848916) (lf 114359947362336) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104127590573) (lf 8191237164420267802660) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261025489527685140) (lf 878297595452440606) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1515687) (lf 9372062967922403770396) (lf 1515687) (lf 1515687)) (node (lf 8255168603) (lf 129757271130206) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410180968632) (lf 9445777915210640457808) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 52229017165851) (lf 1135006071473012788) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228243487) (lf 9298059832039456702516) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329633) (lf 8560181039900245147660) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002337)) (node (node (lf 55528357437477) (lf 15033524320) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477237857281687620) (lf 139654889193596) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 9003074083391570215076) (lf 8191093040436098662420) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1135043458626453624) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925339) (lf 90169483231246) (lf 1925339) (lf 1925339)) (node (lf 57731273498665) (lf 7231844337501482516506) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10134659219) (lf 864774700667502616) (lf 10134659219) (lf 10134659219)) (node (lf 131404458762415) (lf 7379535384781250838556) (lf 131404458762415) (lf 131404458762415)) (node (lf 9003002017000365523092) (lf 1622086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958547) (lf 127558113624156) (lf 958547) (lf 958547))) (node (node (lf 102815008776339) (lf 900812293779554344) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 9371810772940340330536) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726983244) (lf 7674512144379207122956) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 8658067549)) (node (node (lf 7010483411371519295630) (lf 954870336271843392) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197744801) (lf 138550948364346) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345474257) (lf 8781316789903305113614) (lf 141302345474257) (lf 141302345474257)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 7895918118056491204636) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 96766955749396) (lf 7449747535) (lf 7449747535)) (node (lf 136904835899593) (lf 8781650062872800903194) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516339626131) (lf 878288799225069596) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362477613) (lf 9150485866255372320796) (lf 4362477613) (lf 4362477613)) (node (lf 16711868629) (lf 140749300564016) (lf 16711868629) (lf 16711868629)) (node (lf 8389566565) (lf 8707800048277673082928) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237069837) (lf 1008913530458210348) (lf 51129237069837) (lf 51129237069837)) (node (lf 137451705688218) (lf 102266124582956) (lf 137451705688218) (lf 137451705688218)) (node (lf 1135030266232520860) (lf 87970325725196) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 14093889002893577404478)) (node (node (lf 4362346525) (lf 1008916277022687304) (lf 4362346525) (lf 4362346525)) (node (lf 1859779) (lf 9371954905720602493000) (lf 1859779) (lf 1859779)) (node (lf 57731139264581) (lf 7674638246268285353998) (lf 57731139264581) (lf 57731139264581)) (lf 3473689))) (node (node (node (lf 221195) (lf 3309933) (lf 221195) (lf 221195)) (node (lf 128104984289445) (lf 8486258964412544385052) (lf 128104984289445) (lf 128104984289445)) (node (lf 6107603027) (lf 114359544709146) (lf 6107603027) (lf 6107603027)) (node (lf 16846282987) (lf 8781587015776552484896) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838725143) (lf 1008913529384468508) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025301) (lf 8486529180390187106332) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711950489) (lf 120960238452816) (lf 16711950489) (lf 16711950489)) (node (lf 1693423836756607080) (lf 8191291226307494019142) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 121506572230805) (lf 1135014320159031342) (lf 121506572230805) (lf 121506572230805)) (node (lf 3557138461) (lf 105564793733166) (lf 3557138461) (lf 3557138461)) (node (lf 140202699579551) (lf 7674638245168773726220) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841401)) (node (node (lf 1008894837821505688) (lf 1135023667417153620) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 98531217785703672605851654) (lf 138553498501216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 8781641049076476379150) (lf 130307766132933) (lf 130307766132933)) (lf 3473717))) (node (node (node (lf 95667109314694) (lf 3506553) (lf 95667109314694) (lf 95667109314694)) (node (lf 7315234829) (lf 7379481341585722294300) (lf 7315234829) (lf 7315234829)) (node (lf 14832804051) (lf 129753110380576) (lf 14832804051) (lf 14832804051)) (node (lf 1135037413930598572) (lf 8707863092075386617892) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1261038684137005076) (lf 900806796221415454) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1368215) (lf 9371720695450234617886) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 130857453863016) (lf 16846135515) (lf 16846135515)) (node (lf 8389615675) (lf 9445777921807710224476) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550798350) (lf 900822189384204346) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575599) (lf 125356405981236) (lf 12953575599) (lf 12953575599)) (node (lf 70925010214945) (lf 8560226075896518934540) (lf 70925010214945) (lf 70925010214945)) (lf 141304358772929)) (node (node (lf 88255274414894044026257412) (lf 1135030260728823904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035271) (lf 87970325725196) (lf 128107132035271) (lf 128107132035271)) (node (lf 13208364209916567371814) (lf 8117360107336654782484) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p29606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ec0698fa5115a241e4ea89b9116b07e43158c92915b22b40fc88ab141a02c428b8c46915b226c45588b51146145c3158e7c913702c461d433f867e12fc4f3433f91360cfc4ec489b863e25ca19fc325067e26841a08906867f0c944d5801100320cac26484c50c7224bc44d89c50162008418f80d305f20bdc17a806500c6009419f86ad0c263d7c0d4897f0ede22b43818a1692ff3eac48248ad8ede1da44f287091449226e44d802100220c7c19580d305f20bd4032806312fe06a445649e58ed20d044ca433f85ea019419f83411319271619588ae91370084008831f0656034c19282f500ca3f0c1a0889b120f0bd40328985067e1c3c38489ef0ec627b2456c8ad120e02c47d5497f8042004418f832b01a600944bf88ad13ca02c426484ad079e27147e0cc4b18820fc4621497f8042004418f832b01a60c9417a80651f860d047e0889b898a25fc44d8f8d0e120cfa4bfc0b112fd3f0617c82f5084201940318985067e1c3c2b085690b22067a4bfc2f500ca13242628fc1137e25fc3b4833f0e1e273a7e1c32b064a268444f84c9016226647e0c62518953cae1798f2b0f713efe3de887b0fe93ef636486f69f7733441f88ce29f730e0c3818fb79e9e1d5a4a6cc8101263052477c8ef129a0d3c4ca47d58faa32127dac31304a603f43eb886b0f7d3ece38186b29e9f10840328063004a008c00c80110ac63d3c0e8819e9f633e8c0d98bff1f5f022460e4fad871a1d627d5c06500c63064624817d186d3ea61c6875905360c027d3cc5f027e337a7d2c011004a0f444e889f112da26fc1e181f919113e8e031806118ee30a40428c0a9f431b447ce4f9f996632c41f78cae9f3b1c0c3994f9b9bca052c68c41359f36346c09a8d209f3704fc0988dea9f3301940308c37187204c45fd46398c721e6620484568c7318e43cc895a9f2f1e6c3e04f95991a0fbc64447998f32284a7c9c55f03513e4638786b28f331e647c849419942327449dc3ef193d1f563ea81f703ea25c23eac94103f224ea3ccc92f045e0acc30c8061004a006400887d5138e3e4c26f84d1098a22bc1e783e713ce0c4c65082ad01ba094c3eb87990f7e024c07e4f93938e27dc2278ca08fab186426d84e109aa13244fb88af13b2279c189845d01ba094c3ea87d70f3e1e6441287bf094a15dc07e4f918c7224bc4ad82b919353e3e030802300220a341124f8d914e22d43b7889e9f0f3a2413e8d4e9f07018c0308f831f0e02547c64f8780c601846118f818112301231ccf870d063e0431c4f8d811e2fe231cc92f142618e44e3806300c2009400c801108ae3e0c22789f709a213141e783e7055a022404a8c229f07018c0308c290c7f302c0438cb28c73186426d86390c7e138426489f7141e281c45789e704620c4c06e81c51e1203f4426888b0f713e067c38a13125e0acc34186191f02271c31c863f09c2283c50388af04620c4c7848253109a222c3ea4f818dd21bd4159861900320fb47c18633141e0fa47c04f8387da192c3028f829f171da44d54f8387da004401283d11f16114c7c14f8b940e0fb4008802507a213444ec83c319393e1e2108063004a00447c683ed1f16090c158837f071a0e2c50989ab143624243198f8707a2281c4fb84d1098a27644f38569078615346634f8d80c60aac0118011125e284c4e384db0c7e27dc5038f8713560b144a2822503ee32127c5c06305560acc30c801907da0fa45098a0f0dea1ba47c04f89911620927c3c76f0ed2285c50d838d1f0b1c0c3aa4f81925e08c41f6806300c2009400884571f0a0f3c4ec82ad1f020f644f384c5099a27dc4578313038a094c3eb87990f7e03fc05580b105ce25ca7c2c4bf09a2279c4fb83d9089e33427c1c06300c20ab47c08ca100c602246d9c3ef1b653e066688f7f8112309a156cc0b180e0fbc60442ab85560bec1564f7d8b3a04240b281e69ef707b412347b590ce1ed27bcc50102491ce60c3818306011cd639c86a70e693dde384833c9eeb1b4439b86ad0be117e636987368be708fc2db8610876717cc35485f8875f0ecc17a83ae9ee70bd417d826897e72ed45f9876317e93dc60b284990a793dbe0b3804100e13db63bf8f6b87061d5a7b4c32704d53d9e0b18f629ecb03147b1c061007a01c27b0c3a3073a0c027afc4ad07cd215640186310f2b1e5442a407380c20a1c01f80729ebb216c3ffc8730ffd3d6e190826b1eb30bec1d54f57807a05a403847d980820f4214bc29705e61f6443d87e487d30eec1f44f5580c201040394f5386420c9c0f24f51850201ca136c23b0c29099e13382f704d93d3e07180e10ac610840164f4d80c601fa7a5c2431e9316c43084f47864e3c7a7a2c06100e53d0e18c83ac9e83149479fc7a71e7b219c4194f3b876a10c42e6803b07913ce632b84249e6f00ec1da83c903fe3cd640187d3907e1f4a799c5030d653cc632b867a9e5f141c21241fd8076092c2e481fc9e5b0c8c1d848079106201a795c88b0fc13c861c787031e413ca6141867a8f87220c3e14f2790be20fc3d44f258b8e19b2423c849108d3c8e22e84a49e4315643bb87569e3f08ec1804f1d87123c6e387833a9e33081410b802c9e2f1a4478ac2430c2d3c4e5f7861f16553c4630e8bc69e1f08ec3084f0d84c6096c1804f0b80aa0faa784c5af0bfd3c1e101820f0059) (q (ReplayFast.packedGroup 6 0x1ee43cf8825062e0194031889f13ce1b9406e869f094a15142a688d383422422426c92f036e0dc40e981b5038e27643e0879b10fe1ee43cf8825062e133c25d8987113e1b9434f8a1b13ce2134484489f8c5a271a426c54d09490dc64d581b5038e1d9c50d41b5836e008400883710e0621342ce85850a6e14cc4d28f6d019e24240da88d3133a227c0d689ec836b008400880cf115e23944ec81b513db02bc3f0484d838e06dc1b8884d0b1a16442ac89ec936b1b4c399498592d226d4466484d8e061d5c1b5838f071a242449788af01b60c5c1bb895b140e08bc31486b913f51f8603280631b3237b40be8de48d47188c11886e510ea1e7c3f08825109a0bcc2ff86a3094a26141b9890293f70bcc37287e113cb222c43a4371836e27941b8859d0b3226944f6c909115e018c0308fb093cb071c4acca170eda26aa487c3151be9094e50682528faf21ac3eb437186e225141c18959115e0dc40db84230cfa263448781d903a623940328061121225b6089806917f9243e4d2890f121206cc63c871b18fd243e4b6890e936b02bc09a49a580ca018c2ac81a0932b01a45ff496d836631ba4acc0651e351f56056813486e322bc49781c7062a0e0c4b688ab036e0084008895906320eb40ec859103a61d5c4c6895b0d4e08bc1b882e7019e12ec4c38f2b0fa9261e06e80db120525b603182c5054e0bdc1d549599156263450b834d12e5229e35e86e48fab0c540d580fc836f27dc0e387651436071c4e188a7036e0194030870311561f543998171131a1b544728913869625ca482c0b30a32044c6f448b98fea21e643d8878914f272c0e347d58042004438187330da61b5406943778da21cca0dbc1c70842018c010801113da14f41bb816501a6279418c83ad07060e041bf81b7114e24144ac81b300f230720dbc7651172244c0db8c6e8e331d9450d4377838e1b744f684e7084214ec29e806500c21f540b58719039a27dc3b2837712890a5e03c829686ef01841bb828d0e5e27c44fd437785660e6c16288af125e286c4ad8909062e1c0c3aa822f06ee01e406d8683052d1c6673a89cb14061c640f247d5838e27b4210853d00ca01840b584210a7614f43ea873b0eca39d44e888a7039a24142b28fab016225b444dc6d513e11f5603284210a763ddc44d89870faa0d0c4d247d5884214ec501870307221f524c0c0fd12f33e5c43f489b80ca3ddc3b887d50d4e1c0c4da899513e20d244bc47d58faa1cbc4d5826f004600444f88221115e24bc4f880651eee37e44b98349113626023eac0651eee1cc436a86d104de008c00882210faa24641a489168fab09bc3ea49ed838e123c24689ec9ceb1d943b389a4915701944554df983ea25ca4f6c9ed13ed37d61298a218dca28363eb886b10f927b621080650ed6272c4f889ed025a14fc7bb8973069626324fdc061004600441448677044d27c618c82e693db239429c8a1693cb27dc4e5c77113551f763ee88769387285c3b589f6920f024c7d741a58702067a0d0c1a105fa069245ac8b502a204ec696413580ca018409a89068e330e3c38c49bf80ca01840b5490d93f6108418c83ad07060e045108565121a152c0db8e4893531b5439949658daa3e723fbc06500c205ba3cec79d0fed241e0328061120d04d609a8f9a920f04d46f448b580ca01846a48deb026e388a456cc65182204c463e47bd90f61ef2455c37d066d228e032806118ca304409f8cec8fb714cc39941c7838e284a38cc06500c603b47c94639815603e20e3c639038e0cfc4b945bf8d96271417b86f6867f1b3c18f86f6838f0cfc250892f0c72009401180210032004416b88b50dee1b2c36683d5044e071c26f84db01a60f9c48385bf115622b44e145bf83f227b444d88a2838f18e445a86f70d9a276431c892f067e22d437b86b50d961b24366802305ae004411385bf038e00941ea86a7140e108429d84a103f227b438c84e113961d844e783831f6d1c660fc830705ae008400880d3115e037405882db1bea1f6c2b7879f13c916fe210853b004a00441ea830705ae00844e889f113fe11740fc89ed137e138406988a701620b6c6fa8df91be21f6c38c85bf10d9071e4d481c706b227fa0e3c9a9004a00441ea83070ede259450681f9038e3e3427089cb13db18ac1e18e78838f037405881c705b626e407c49b1910e1eea4d4c4210a76009400883d505ae00844ce89a5135226c40fc85171cea0f0c4cc84e101a63e340588df490db1e7c43686a493cb209479149d59f121ee245ac33f116a135426d832b064a24bc18389d5115e0bd418389d901ba019422e86c7016203ec3dc87bb0f3e1e5c41288211e4611e41a0856f066e261a4eac99d134a227c22e86c70162037407d87b90f761e7c3cb882510423c8c2b7847893731f743dd48b5867e12844978639004a00641f389c71372006401283e705ee22d24e2c5b10c2522d616b80230022283c30985b1044e22d450349b98c4a0f6466b47dd910e1f724bfc2f905ea0194031819f0b2206a24bbc70f0ead25c63cf87e105e522b60588fc0867f18e4456833f0ded25ae445884c92cb27743b7899c915b24bc31c84210d961b2436686cf115a25a44b5897112ee1324262896512da14ec315851719d922b601186cf00221b2c11386cd0d9224bc31c84210042279c26484c5099a) (ReplayFast.packedGroup 6 0x22d629986d3034a239421180651eee1cd44c688a312251a8e1bf86a291470c8445182e5041a19ea459c3ad05fa043a451c6d10642085417247db8da61f6a44fc5d10d651eee1948fbc8d4708dc16382a68947190437b447f88fe1aca14bc2370561071e3578732826302b4098831b0daa0b9410a820d05ce108c210867b0e6a1cc424787030a7a128c0618165038e228c48688b2838f0cfc3228453052d04c60328f77015a108c210802500460084098889f06521b2437b864508a6071c4fb8973131a1a8c45a87ba838f0ca436486f70c761c0c0e3846d09521d5c40f88d3871a1a5245ac06105920a5c144489f815a228c1908a1309460e0c1d582c9113d228e4fb89cb1425227e0328f7712e626343ddc349128904c636981310a721ccc39a87030f7620962518a128f7702b421180610652135437b864108a619ec14b8289059227dc351cf8b14350a5e12f8f82838f0ca437b863b0c8216ec359413180ca3ddc4b9898d06962392056c1c7015a272c09840ad838e04c43b28297015a0c8c3518a1a8f2f1aec79186e50e33279441246a387060eb2098c13113ed0a5e098829713ed0ec636a82e8852f071c14b89ca86e3037c7914297815a075447280ad06e204c40e382971f72128a14bc8ab015a07440ea83710212226c09884210982132c29e845507620a5c7c143b180ca24ac491891711e6241448c429787360dc405681d502621084260853d0e6a132c14b81091136041408681c70dba227c1d886770c9e228a251c71913ed0ec639a84230046004416782210cf61b4439986ad0bea0c04121864c86e304c44e181c6852f009400884c109960f3a09ac7bb026904c605681c70262075c4df806503ae018c1b881a1098e137426980ab01860a5c35d86bd12d10a5e14b8011004a0f3c03283b11246247c49388f308ba037c2518797104e21dc79184a70dca0fc462d817718e5128e0328061104211e4287816e87630a5c4ec806500c205bc28789e708ba11e4410879710ee227c372437183ae0194030858502dd0a5e18a830b122d04c647288b5015a04c408481b4826322d405684c709ba134c0e3802100220dc41d886a301aa04c42518457052d207e3818752852f004401283cf00320f9c03180610b5a143c0d78297137a3e8c7d788cc852f004401283cf01be234c38187570ea60dac1c68683103e1e7c48f8999052e255240fc923133a255c14bc315058208bc14b479f81be019403186bb08ba11e440f879f104a129c47c897f1c3e0fbc71048d381be23bc35d845d08f2207c410879f0f2e209443b8f230a9a24dc4e7831513d9128e0ba86d5084216147ce8568826302b40e384d309ba131c0088025079e234c2c684a312121564477813113421d9c4f748ef93c21d9c4ce44a391e6246c2ac8767126d04c62a28019004a0f9c48485590262273c3b3899882630c5422e86bb00ca018431686e510ea21dc3cf8797104a2084251847b07de0ab462f813118ed234e032806311a51a8e03280630d450ec645a80ad098e137426981c700ca018c1d886a3826a143c2c281a10d460c540db890111fe1aec31686e510ee221c481845d104211e2351c06500c604d42c281a1036e23ca1d8c0ad06460dc4263842100ca22ac1d68383070215a41d88927123224dc47981130a9a318a1d8c021002202b426980d506461b5417283ad06fe0e041c182fb075e22ac01284dd079e131c00c83e7038e0ec42cc8941138d0ec618a84230e6a1ccc14186ad11de1a5c30b89d912b624244f38a0f0d761a1406f854d0d450dc645a80ad09a610842a089d9038e25640e380ad026a24bc26384dd07620dc435d8315144a273c4f7851d0c5a1174372847910ee261644388208763071c0568103021624bc26e838306020ec435d82b3045a227c48748b5815a22d4472497f81be05f479148f99b4a0fbc6d148cd9a8a350c1f78d46916b134c008802509ba0f3c263801907ce01940318061109a1eec2cc8585034222d409781371a1235146a18d4b1a8e05f446648b580ca213403187bb0b0a06842cc84d30022009426e83cf098e00641f38061116a34b469d8d071a6a34dc6998179119b0fbc47f48b5909a01940a18c52909b167403280610f821f86606813b17f91f060a8813718c11eee055806500c222d403280610f8106d603280611f3230dc5fd859d027e311a056c1b5015a286a3cdc97901f502b60e380ad06e31d7c50b40ad815a22ba0dbc1af0fc1069629b81d90fed02b60e3831706e206dc01080110f361eec50180ad0156033406780fb063212ec1d68381130d02b60db8371038e0c5c3cd87bb14060194031889b015a03ec06c80db1f32069445e40ad836e0dc40e383170f361eec50180ad12fe1f561c083ac8f83050c09781471a7102b618b80ad117a036c0d980fc815b02b447c80db035a03f23ddc1ab03b2074c07f80fd0156036c44d88bd015a23e23cdc1c7062e0dc40db802100221eec3e087970f36208443f884d08de1aec37287d503b2033c44d8c3d015e02c446647d588de00840088a03019e226c35d892f0faa25cc44f850f0162130c23c845d13cd1f5623789850faa2392426c371036e21344d289fb140714dc3fb49fb8042004406788d7113625a40568f98934b213449781c7036a06dc50d84bb099e26924f6c62d0dc926963e0879b10fe))) (q (q (ReplayFast.packedGroup 6 0x1f3241fc83f11251fb641f87ec9073219c44847e591061f92409c88310c5204644188388d4b21c4352441990221062407c80f0831203640984188fcb203420c42f38fca0bca3f1c7e305e53bae2188eea9f1b056403844a38652128a493c3b9124d16fe31985be9ef301947bc412780ca049a091c065024504a603281288257019409543eb87760faa1f2c3bb07c9020e03180829e170eec785412580ca0492236c3bd08d901d6030807480df018403743e787760f9a2ddc3bf0b750f361dc83cc87ab0ee41ea43d387720f4a1e8c3b907a101f6031807c80e301840384f5787723d5a49bc3b9126d04c63ae8130815b1d7405647d987721f627c5c865107b219c41e47e980b604dc04e87e900d53dbe30682469eaf011c24b85ed07a926962ce89a49c2f13fc70b4f4f87760fe449b407f80c616747be81090742077c4978051053201fa03dc063030a3de40f1801b014a0e6c1d0807b1e8f0a641804869907e21a2795c5d30bc61aca78dc3b909160f52345c73d0d153bee15086949df3010c112497380c225ca775c3c91dc73d743364edf80c23dba1e7c3b90916011c1e7459f8b3e116271fc7210a4908ae1308300844708ac00a82229c73018c02882a300fd388e18c8323019938860ca83009c2f13f435949fb93f6110c2228ef49a8f25643384d3586460c6406947f98ff2052469a47f99a8e04f471047e785e61fe43f349ed8f1e27b43c847c5910a1f126f2c02701a5364619083a89aeb13b43278f470c8d352e1dc83ce9a77018c28381991ae91e8e44287a2937f08441334987877a1092209c3b9008e0f42040cc9f0102104c2218447185925fe032897e906720cc43388008103352c6d18c9f088a110c1598e23025a165447c8987137e02040c28c0f027a318a040c12d00c6020403e82a5003637942d08d3b024604942858338930f04b403189871b223d9c0388e17001e04e403e81851c7d35d66ba81249a7738e46c281411a7538e609e81551c71261e0968063027a053c0aa8e3f1c2e3bec0c289869c47368c6a58c9f0826388c2218cf69c47110c7308e229cfb1c343ab4e798e4219ba73ac40908b539862d084589beb034c0b84d4b9bea104c64f8443056639d40968d4b029205344df8d849a9704b47308155137e352a73acdf50826368c64f8443056631ec1c98e751df211642d283af0e6a3c0c38f8bb69ceb368c64f8443082637d4711c27708b215ac2068cea9bf31d2415286969beb368c2cc8df49a73341c0874d2d870e0cea4dfc061137d26764ce81490266053469c499d933a05540a08d2c933b352409e8e228827368c2c68df4881b1054209840d0e4226726fac4591b4537b6356865f0c261a6a6f3c57d0a49213e43d884e9bcb078c0ef83230755374e23086b2933b26743374a178b1e285a437c86f0d49368e64f843b1941366600e82249aeb006c03e4d4580c23d5a69ac1331a6d34ce2908d09905e205a42cc859110a205a3d8c8850f61341e17e83a8944b0ee429d8497090a284a439c3ed08a91ece43987b2908b21e4422482990f620a24dec06102ce26f250dc32b0601285e3778788937b26f44bb490589f62412509c425141f197c32e86b29407018c04049fb93623b8c2248ede936310fc21e8eea904326c441045958b2a11624fbcd75010e374a4f7c7510ac927b6364873693cf1c2419c49e5877e1aca4f0c7c310ad276619183a8939f15bc29249cb8932033a4e1c70f067126fe03889bd80ea00fc14549ab8e220ce22c9c59308b11fae43387ea8f571fc43d549a5891614f2417c885105d26860318977001e01f24cec85d1e7a14924ccc6d30e6126361dc80410bca0f424c3c0a11ef125fe0508507024925de031897382ce01c24b4c6050d29215642a83c88dd71bac35947c990ce1f224adc66f12b3217c41a4957873e0e9418049559e4e19ba4a2c60507f60fa24a0c48f09cd24de0228499079d24be0c5818f060124ae21c803100d63c9c336485f907e217a493c04707a5248e20f8562923f0e244bb491b865209aa48cc0c3122f0c7417349138b3a14fa486c06500c6242617c82f5035124162c5853e92071fdc40b4901870e0cda47fc383075523e62d5845891e722f403c88c891df0a9c1218692919b11bc29d488993ca222245ac88510b122be2108f4f07061582451c88b1111213627c817d02291ff60ec83ae8fef22143fe47e9822a1f0c3d0479f8f561fc440243b19072220c40a41b791161fa20dac20d051106c61c582a6834b04fc6f341358476184a098c131015a06944d5813509a21b4c299884c826b02b409881a5135601940318025004200444ec81350a1e16742cc85850a6e06844728909036206d405580cf09be13742638a13079e271c3cf89e6836b019403181a1121227640308025003200440db80af016622bc4b9832709ba131c1d883cf07ce271c10a88cd140e04dc1e18e1e826b0194030813502e204d405681310846008400887f703ae034c39a831b0daa0b9410682150cf504d60568131034a26ac010801111ca06d409a80cf01aa137c36a884d94261d9c7ce8a1a836b23944518131109a06d2451c0210022042406741a580ca008400881a511ca22d47bb898d11de228c0ed80cf1136244a451c73508460084008813501aa1b5445148ef80ca018c2ce85850342242408981af1c39) (ReplayFast.packedGroup 6 0x6a488cc0531e99445e36a89189a5b02c407c47cd823634b20c0c08901fa06043e687b8a22b1bbc2d484e6a227195c33e51118e061d5a4e7c4f1139d443e27d8424a21b385c393853aa1a3011c868510b8ada1142884c7470d31441e1c7875aa20b15e4228510388da40fa869c59b21a5219e01f8866a203248c2b0838f0ea9427e84f8f10a1ff0494094854121fb0e1c4f350fb8322079203fc16500fd01ee0ad807aa1ef167487b50f9883e19ea87bc3a70dde1cb43c950f5883e14f2879c04f1ec105a601e816900dd43c624e8faaa1db010414285df21d943be0b3904aa1db01bc1ea85390d0143ae2808128a1d3043408283008833106479e851ea1cf055c0c48f10a07f1a0433d8705207d43962ef89faa1c70a0c16a50e18bbe3cc286fc19100f9437639685a30a7e436e20f8678a1b30e9c0f350d78cb6196424b84850d6543561d382d4a1a71cb429d48278bd6209a868c5eb1e35433e4f3812aa067195c1508e39206619ea866c5910ac5432e0c8888aa19306442b242cb91160a8449783a104ba0b2a509c3bb1425431e28381a6a0f741ec21250c58cae1a5a4bfc19912fd42d636c90b4901b027c18046898d122032846c2730ca642f484650c39e8e43060cd807ca17f16c435950bd90be203285dc50508490f2e01d85cd079542e625883e6a16f00f40ae8070a16b086c17250b38e8e1a4a848c493212142b621790ad078d42c60b08070a15f10bc239900d215b20cc7f750ab8e3615f42944eeb8b8a3baa854c431078d429e408882ca14b14fc29e86d30e0a1aca851c40110f542861dd84011ebd41ce04e9072a13f0e1c094500d8072403284ec2851e89426e2858509212d42661dc806113570664283807d1406109400d829d135604aa84bc5d70bce1aca84acf3d0831424e245909187f2352a847c04110cd42362e69086a117161429d50898f5601aa843c6530cd9421636885f0a10711243f24f4780fa3d1c7a65043a08601aa3dbc7b7106d420615182a5060141fe0cd819d06013d1e1c58f469fdf15c47f7507d82be0284094507b935604a283cc4b308d941de6a583d10ba63fc283ac20b005941ce0bb811589f20452838c59b0a7541be027805106013d46023850b0a12176c1ea4e21888a3d42411c1971c411a9641186a4904f0a0c11144a588ba129423c8985104d41b609589c38712270a835c4931a9541a600e8226a0cf042c0818300a0cb010c172506387763ce2830c0570601417e254846c89371cbc24d8540a0bb195c797c0651e5d40b681686b2a0b717ac7945059846e0aa282bc56f0a3d41562ef87d8a0a7182415450518c0a192a827c287209b00fc037504b850a01d23f4c17d0fd1412624780d0a08f168c29f5045888a17f41ed50438f3e0f22820c65b207f1964359503d8db60b9281dc67d084a1c5c2778526a073088411285e905cd40de70b86b30cb61092448c0630cae17844485035877210927f4c4451fd140ce4e28694a06312ac23649698cae25a2817c4ab205b028c236502b804e089277cc5eb0825035e77c82e681a3035c00980d09123224480e5029821a079a80dc5e90bb2406a813c7270d6540960c28082a04719d421250218a121aca80fc88b054238e40c7818b125e3c341d082d2a03b19e44c3c72f0e4e385c4c386b29f6f06147db501b9c2e14fc29e872708fd40661c289e6a02f04dc7ec4f298cae3ca2806c42f201940561f8900ea0271ca435950118e5a19e2807c5c90791403623983c6a0170a147aa50098dde16a43c95007808e17ac1ea50058b52400e3c987910e061d6a387c3890e1e1d6a44fc5dd113d40063ba87329fff06140b84ffd925e01f4501804f053a0c027fdc07d009e0c027fcc49307a93fde38b85269feb16f433d4ff38cb619647f8c48109221aca7f7c4f10a413fa62e483f11fd13fb640387fa9fd712c40774fe9879217f43fd880707bd3f9e2f0867a9fcb177c33d4fe3807e0a04037446588ca02a27f0c7470ac13f7e04e813b02293f763898d2c9fb7039c075802c9fb3027408a4fd7830e04a4489c9e712253f560b380749fa700f40374fd18dae127a7e7c4350e3619ca7e6c60507c93f2e36b85f09f9300dc10080b90b7a11bc1ea4fc789820f9a7e2c4ad07c93f0e007807c8a2b10d428a4fc1808201c27dcc40107d122460f788909f6f055c7884fb18e26280c14e83389f5f07b40164fab89121aca7d2c3a705a53e8e0a8803100d53e6e02283d4910b055c44245db8bb617b43594f9988e60f2a319c6cb0c6616c42f84515916a203c28a866e8d1321a4344400d8f8613cc08a800d0fc93e4e2798117813a045a7a8c5fd07bd3c46050812493f7011424c83d493630a847a6492b87f624da449c101020e0c02448c5d50c0216ea445c2a11405221e0298082910b028406748838c0e091a43dc60507d121c6029807c90ab0ed442a486f80b624aa3f4c0310fd121ae2d28458909b017c426486780c23d421e3c3b5078d0f2e1da83ca878b0ed41e243c9876a0f2208bc05f022d0f6e1db83da87bf0edc1ef48498c363c4208ac05f02290f761db83dc80d7016c03547f193f610ec4d842f390f60bca3f7c7f10fdd1f2e3f887ca8f6f1fc43db480f910a203a3e8c8850fa120ae424882a90472124411480b9092202a3d6c86b0f59218e443886e9097221c42547cd9116)) (q (ReplayFast.packedGroup 6 0x1124345523187e20f22917c5fd0e7a2fc28d2c3a105a941de13f91a49667101c83b400d80be00321adc35b16651fa627c87e8a2af10ac8ab522d887e44127f4c03b1fd123b609688eca23b0c6488e5015807640527f3c2831fcd3e6601c8f98a3db0e048f643df888e0f7a8e7c375239d0f2e21883ca914f0c2c453505f8a06417a7d1c4371f453b8e2188ee3079148ae0208d4a89471b2c25140d781ae088a914c50122dd489e1f88e20a44b0dfc157455189e215428a5c56f2295488e2d3917ca4431b642f74f5f87763d7a469c8d30d25487e0c3839b03c548762c5853ca43713fc84b508b89f6422a90cc427087e405490bc90308a142be0a390aea42b0e2c15452138bfa2152908c16d1f81483e2248688a41b02f4016452b8a561092905c4ad08023f32904c0532145481e02990a093cb0ef44f2520587fa115a0cbc1610a0201840388013002e3de40cb907aa0e704bc8395203850e19fa4bfc15d12fd4806029847ca3ff10148fec5e5082547ee2de83cc9ff301147fc50e78a0e439a8fcc5df232d47de280815b13493f762788526824304847ee51f58082122c6a551f3895a13928f8c40308ad420e27890829dd70ed477551ef87e638828f6c1d120d138fe2b69157105a38fa8f5c0a102453ebe1dd80571f5d47a62578562a3cf0194030899c86e315241b840c98db6032448b41d78186075a8f2c6b90c521b8618a86e0a39b0dd48e651e381ba03f2477c42300c623bc15551e181da06a28e8c5a708b11af635e91d0a3bf0c648eec6d505c9476e061816aa2f71af48bd51d99842022465051d78df61d028eac3850d2d474e3648f9ca3a322e48bd4fbf9f7e03da4e5c0110042272a8e7c7010e810ba618d86d9042a0ba28e6c7010a961d028e5c3ff10f50c7e18f82e6a3930c7c36782e493ff108c4eec2830cf9274636d80cb13e123b647689ff0a3a27420ebc06500c205ac0eb89dd02e1471e21c806a93bb030c210831d05ce445c36d853a91db23b428c851b13b923b646b851711d934e619181d51a713e2e3468f8b0a9d47161ca871f0ee535c613a8d70a38712c43068300a3831acc50783bf221d45461dd9150a37f014c43883e702ea12842a849a1832226828dec31d05c546a604b8e568d0f014c40e91a910d2105c34351bb809638828dccd090a4946de1509118a36b09e40354d99801e36628d9c01d0be60fa28d8c5b10c1d46be0528183024946b618d82e2a35717a42ec86b2a353207440a88691022154c2a781750942020c1f582910bf61a328d3c1cf10e14696390865312a9468e21f8427201a240c88251a1811a30c28cfc657221e39f4212519d8bc20a1c79844558b1a11528cdc14d0ae238fe27884351c7d46662198035078d465e203848b0799465614e829921d2464e49781e4a32316648be518f8e2e19a28c6c3c7231720cc28f518980fa0794027805112ad461e87481e4a30b200c42f8668a307169422d51818bc21a028bfc18510e145f61fe84549a5b0644438447d87760fe47af447789f6434a177c47d0d3e11da07fc3091a5903de07f82ef01ed45ee18586e2a0c30154830506581a20284367831f20ca033a8bcc38f025545de02083d49bcb010c6f28228a2eb288412651738702068c17c83aca2e318a4487516f877610928b6c05307cd41a619183ac90971b9442588769d57003c83448b3864622ca3eec7dd05b53a260948125070e0ce26f1c04301a6373e01382269b9b02744264daf8d761b8a6d6c559071e1d626d5cdcd1b5636b42e28dae9b9b37342e485cd1bc537366e785c71b990bce18b80db05e539ce2ed8a6d808e0f521adc35b06be0d3c5b2435786ae2ccc534834114d92cce1ab834506962cca59dc28322252cc613f8eaa86af29ac598835716752d1613a827f1d112d065a8844f168d2ce66ac82791ce519ce3398b4516720d045a046738ce62cec1a68b328ce70d1c1ac8b308cd7005403840e181ca038401644118cd610443395129a2be330a7c0c24b164d3cd621885c507ea0f2275fc79f00d534366b4808f1a19080679a82009bb3174470b463fa2523e0431f4d818c160faa68acdd91aca34540478d809bb3376475f80891b8d376604a80871bb145ae612808f195d45a68b48d7f084e35ba8b4c433085a3b2a8b3c48d1c2d457e1fa83f319812e361b1834b17193e060478f809b97021c6e5515da2be45728b2c62315d1458e02a83e8960b010c066411397162af40898b0496ff2fa45cb834d16fd458631a89c4901b010c40680cea2bf457c595862b17cd457e3168627164d45765908bc10c522f1a8adc013001e03ba8acc4b907c213b28abc653087e1f928aac5bd07a5454e0ba84a10aa945460298f5e87bf012c1ef514f8e121f328a6cf3d0a5126ae0cc89ab003e01f287ec12921fa04928a5c73d0aa545260098070a28f0c9c13449558872255403551458b4e116a8a1c5070312158a7c9cf9301720d3429351418e42149a7efc4f31fbd44fe4198526906f1fbc41b513d8f9620da89dc7a100d544e61e388330a4144de0c2807c9faf3f5c09251358b321152899c2430c2144c62838126a25f00b411e83008e0b1c143838424a1230114848512d86f21cfa895c61b1e1144a65fc8c23012a30a2893c00f003a08a2892c2a52247063c501512182ce14f288fc37d067544760ec83aca237) (ReplayFast.packedGroup 6 0x9fc208806b0a364bde65a9247a48e04f462c52f5a42a0204956c09318e149de18c8300a42b0254040520f8dea13aa846c05f09f2483a829c05307d23f3e88c8243242902060408ca093df3f3c7c6497788924932344c58b09f627ba332c6910c91020696b83b5084e300c04083ed07ea0fbc8298665001e3f3c86f8cb9196232ec62c8cb71f72482488c805f087a13e42fd8cbd05221a22332cf8d12ee316465c8cb1197632d402f8053241234b488c83e924b632f433282910bf61a263298688a0a74ab41f783ed084e414c0078017007e00f47e790df0cca49dc97b8cd519b631748468c8aa4ef4ab433290df07de0fb421383b500c6340c633927719b2313467b805f09f23ee4304860310e244641f385fb125e05d40c582910956043437a86890ca24bd4677856d1d873b0c89e8fdea5eb16740b39167084a14bc8ac5053a55a0fbc1f68f8d12ee414c97a805325ef21c488c83e9031e090c15452f5884e0ed46698cdb18ba194c95a9300a0a74ab41f7927719b2014c43891191f72063c82952ad87ea0fbc9568c9ea57b256420852ada412329a860d00d10663b0a7e7c00f226d3b1603e801b019a0c640ee4ec389e611cc09d85209d6f0b7406849bd90b21142040d2d71806020464d42739d863adc2fe8ec481033f3c04082731951199621f843d24b234b467c4273a55a109c1da8f8d12ee4af46968c9e810332a42138081001e00fc86f8ca5137a1992040c273087a02046968ca484e725dc6548e39224a109c13990c125f23292860cca912ee09cc2a28d2d25e93f3e6548fcf21824ab601f8cab255a3212860c43b084e0ed47c6897721824af66528ca32216205465592b518ad43060c8859121be490c024805105520e341bf856703ca128408483dd101222d43fb92bd201a328a7e7c9bd195210ec21392fb04e6003c01f90df194a1996651910b102e1fdc79d8c8484e738e48928427076a3e341398ca30ada442c40b88150fee403462b8c3d1ff643a4926816325ee1992139d2ff194a38e489281910b2243046518c8521d23cec2e6827303ca200c4ab885f1f9e32b297fce39224a328c65281910b22437c86090e903ca077c00e822b25fe4bf44ab81630b7a08846568c3d04de40347ae8fcea603215c73c52ffa1be00748608591032244940f292fd0456089a97ece39224a0c647fd52fb937a38e48928ca907ae109c97a92f99946442c40b87f7201a329c61e8ffb21d217140b183c525ef11bc79d80d105ba321297ac3c10816328c6528e39224a06442c890c121d207944ab8cad0af22ef2979c24b194d4bc613b872108214bae02992eaa5df226c11346eb860208ac3758648a5db1c840a08524a5d712b40c885910ace0fac3488082a21710f48854f858ef23e12974c28d1b31485e90b900ca5cf032417386d50a854b961bf83aaa5c7477406852d7a5ae3282970c65321054b7e31a83eaa5bb194c22287e4a5b74b5c60552d987061d62967c483259d4706392872b23814b5e9628c9aa29b40342398147229a200296ac71106794b4e29d84bf0f114b4630683eaa59f028c82f52cd8dde1922965c1750aa54b260f785baa58f12a47f052c5812e31ba95ac05f25694b0e2b68c7aa583014c25683eaa57f18141f552bd989e311c13b87212577194c3374665882e1fdc41783c50cca147a95cc56b08a14ade4368874a56b13cc8ab52ad8ca64ab2959c80310be1042958c3810751390e2e685c51c854abe2e6929ea55b00ec2e682731dc54aae5068250a553137426b853aa54f171450452a5841a46b23e3c7c70f6602d2951c03b201d4a862fe8bc4a503039c940529f8ca63b8a94ec43d0aea114294dc38505514a660138220a52f067494ac2a5110d39e613b8e78a48b0664922812aa5270f0c2934fd9825e3f6293dd27b18f91fbe3f78860a11b017c27c83b521194a46416919a84570964115528f814a04aa946c09719614a2e2808540a513181c7bd467190be19c24add19b0e42256a943c14708e63fba942c501024d493602f924ca47f141c91f5283812e31fa90ac871242a4462940c387023e068a93fcfbb24fb0fd41f78cd6a4f7025c65c51678a7e459c2a1527999420fd4653527799ca0fd467e507d8a0241f293ac29d14060e041685075843e41d2815c013205549ce16e8222a4e309e4738526f82e648fc0b7526d886600d409f926924d73cfc03550c1809e4302934c4f3027e1492933c41f0cf93ff67fe82ff24cb01447a3526380a621c40c58f46a4c3061409352558506495292fc155029e37aa7bcc13d029e30da489c1850a02056c7bc81270036244c92ec29d031e020a92dc4f309e2318a92cc43f0876336a92bc56d0af233ea92ad25505320a747fd83a104c60b5292acf4d14060b3c027818f1e1939ae21d843d19a91566806879f1f45066e2ac855f09cd040e027819b095e027c08180ee9ccf39ac2b98e669bdf398c0a88deea4a733ac8a88cd2a4a319e420f853aa49f10fc228524d89f21f920cac07d032a3d1a925c9e7025149260cc807ca48f056c0c28f79248b006c03e50218a164082921c191140549060288f4ca47f0284095523d86fa279a91dc6d905c948e635386ad0be93fee4978ffa81d70a8432b8efb13621a5c16782d1140603ac1c783211e3d48de0768300a46b0c643ea5233859e0b4419082688d17)))) (q (q (q (ReplayFast.packedGroup 6 0x4494352ce391ff517061e0840b0b81172e6dc901f082b1054655451384ba24ba20ac513082a172c12f8fa509ed172e20a827f0b960e9c16880670cc60a3a2e5c07b006a4abc64c4415882a144e13f8653006a3bac65344798a1a109220acdb9053a13dc1d3918708f2105227bc07b195913d603189aa88f31bc48024415874e16a48ca42cb994e0fc464f4137a606329203dd1d1194204dc93c82cb09ee01ec09b8db9006a10cc67f91871dd63cd467c841508f101ee09b8db9006a10cc1da8653087e3bac2898ced230e167403f8cf500f6312c89d8c64859709f41378db9059604dc6dc843f230e13d22e0c66307820ecc98e8bc089ef36e41509243223239ac09b84f5806a10cc6538ca51e6a11e6481932a859732ac71c82cb190904de9888db908f234ec23c81371b7213d49048caa89eb0fbc80f8cda88f304dc1f6875d006a1a0c23c827f20c911e63298db9086609fc23c930309ea215c74d44799b720fbc13f83ed08f24c5492944f587de0ed440989770d160a4488c8cd31226317223cc6531b7200d42ce8e290fe2437a09bc479026e36e427a8d3b04be36e401a84330ae610f422888170fee0f242de8cab054226c4007801d05a64bf411344f59b72461c6f98479806a41dc01a827f253e17042e586530866016c1da8e7b08921c7498792bb10ae216c27b87e50ffe13d485486a508f13a9e18a91749d371c7495d4e7b9b7200d413f8653230e33ac714c07f266137ce80f8ea68fe3490c028829d21d23fec1d090fa826f04dc38d827f25661fc269dd01f1d351fc66dc813704fe34ec80f8c96826f04dc80f8db8826f37cc13f8e29265e36e401a84330fe2325c79d88050ffe1eac40c806b19f24cac777859d00fe01ec70581371c6d38a66dc8191111632aa6f9d32f1b7200d421983b50d06194c99987f104fe4a7c2e68c911be64cac64788150b3a01ec4bb8c549be739ec2ce807f00f637cc89d8e28a66736e48c3d0df032216449218051053a461c1d08ffaa65f36e4904827f265e32aa289c71b006a10cc02d83b50ca64aec4aa885710b61f943ff8513215134ee38d80350866016c1da8653253e4aec2e6895510ae217c096813f21062074648922d1a7638a2998d30f18914cbe01a929f265b1734642532b8ae611423cfc4331f461e7c7cc53298b9a19b298ac03520ed4c0e2249302a60f1c6c95d50658ca633a498a871d261e4c1c2ce8955188a317c0968109091e419205dc8010f6a02ea993c08918654c960448c1ea0cb41942764db99b720fb48a291d8a6431b6448b531fa622329a98bc1930ac54c0e38d86530866016c1da856f09e2420c20c885707864c8a750d2b510ad36e698b9303006a10cc13f8db9194e17141e48089100a1eac035931f02aa3a747308ea0a63f00d42198ca70b8a4c826dcc27f260600d421993250b8a0f24401885f263e36e2992d317185d4c8e3298668a6430f24401885f263f1c74208531d8b9a1714649531b804e005406a5319829e0554709451f882e147a971c10902ca123c971886ca62f4c448ec531599be41dc673524b8026492a989c653261d4c462049144a56717349598f3aa61f1c740a78954a61b444434b505188024142985c28f059d4c260a7806aa60f1c7409e8954a60b205c45a92baa38741841f391c307d14c0e47c91d8a50b4a140f34ebf84fe171401a84331d7d4c068308f5ea50b038c0f14ebf9d7e0f228b1c605250a458c9268f0ca5ff022461052fba04204aa97cc5ab08b54bde3779002a5eb279c4e1878e9d7f055475f507782aa41da942c60510f619348b180570de20c04926c29f0e921a62923c6ef0c9911fe246847e9bcf1c6c6f352318dde193a90acc4f08e633c23a5c74b0f2144ee09b89772275481e1c8812d03b9466621980350b8a48c28adc5a90f1d450637785a90f2142360ad92849dc711cc278914090db1674247854283c304242ce81650a8607848ef80d090871bd4196408181023282221c44324991bf60488c768cab0efc0f7802c89ef195427b87e48a2b18a457044af8486185222fc50102550f6e257915a8103020421983b507b60fb41fa83ef242a32c465d8cb900a60fa47af92090bf632dc65e86530a2a4ab21edc081242a4bd465d83db04fe117c65e865300a610cc01a83b51dd632e49038fb9196e17ec28ac87122320614148908d18b1117e9048cb904fe00d479a87ff103220143d5880310be17142198eeb082a4be21edd21501024bd465d8cb125f632e41ed8cbd04fe194c21d8433006a016c1da8ee30b96170422f919910061fec40287ff10be4b743d588190cde13bc03584510e2e146c096856b0a7e32d222fc653087606ac02d846f0a2a01ac4aa87a10f461c5c96e881708be144437e8451196a21b42b588430a86056c38e8c5912ee160228ac46f00b6145440b84510a324bda28ac12d116a14543378cb50e2e16742a143db84fe449471c8ffb21d210ec2198035248e466479d83c908de321c2de83daa48f20143ff87ab103201ac228812d248e15ac0ef81e7196a06441d2925687b7449471c8ffb05f208ac37a90e9087610cc01a92ff00d61e843d18807102e11442b584e709420f741ed80490bf6437c9668cb70ae632fa97fd24702aa32d297dd215196210ec04092f5197610cc01a85c51e6a200c40287ff10be1eac40c92f988a2) (ReplayFast.packedGroup 6 0x1a4c39490bea6a7163c3fe5269886e49a29a8c23f0b6e184a54ec1db20d20ebc1bf82ce85b70c2405882da86b72bcc577876515ad0d5e1ab835b153a2a441a18a92953b0d541a48a9c952f4d4454b40e581c6039403e535186920d7c5514e0f8cb216ea232c4bf09aa0f9a073c0e7023203042324def9e9a0e2c03e4143828637bc6a64143a6a2361c0a18e0ea6a3051c0a58d248aaf155c212524b8e5a444a074c46901d202a290fc1610a0216744b9853f243e492a9a7c05307d141260b2810920914d36141825f0bc2088a9a2c4010c0a19329a0c657221d2636203898ca60b177c1fd83d0a547177c33c529d8682263a922c6770bed48661ac834716d547f6249922aa36b0fbc99941ff806e07fa82ac40720a9466e4468829094d43b615086570d29434e283924495632ac41a68a9ca183033c18e80d4a07f40fc3978680a08b177481b4795800a1e5280accc707ea33d27f7c14d23693f6621c827f1d353c8e1fd91fc92ff25fc29f4dd98b6a18424bfc4bb0a81216e36c86b28f2b024c60444459ec2400a002cc6f000a18bc6a287951eaa09bc6508839092648ac1f68ca3088a43b23cac62f000a328401e909d0f2a32a241cc03d213a32a23cac445076e434c3ca47af82ba3f8a3cac42b0f2a15ec2288817102a20bc95a919b194a25fc62b47959a8a328a317c62f19411c662ee8dd88c5f024c60145f384da46c42f982248aff0114249840707a511de2f58ff8816b20e440d404d88664a8a002cc6f268a3284983847710b632143d78c3d00760fbc2138ca70bfa3fa42e4901524320714002804d10061fec400857f0aea07043ca88070f6a18bc82280b5016e45ec38c8f2290b730f49838ca1268a11dc6428fd910b63fbc9838ca1268a11dc7ec8c8510b6111464e8ca31eaa09bc876485b90b60fb41f991f51991216e2158c9d194e3f042e3827b02c2421c62b885b10be02743d9881d0a2207149274fd987de4d3223bd3071fb211dc3d7c7af1eaa327223bcc3d19420fbc2138fd9260e11dc2bd90af218232a46528c57050a492490bc00f1e8911de23b8ca29fdf0fb42158c9d1f823d5491587d9025a05b4137846f0b7a4264843885d1e7a328c7f78ca49fb34c1c65084771fb24d4c215865302da32747aa909904de328c4ad8ca4a1db10ac2bd8721260a11427eccc3d07de10ac2229217194511de65093071fb211da869c3ef19393f661f7934e88ef4c1c6508477084e10ac7ec4477987a4c1c9a884771fb332a48768c9c88ef4d44983847700ea1ebe1428ca888ef00e49a89307268a0f5c0b08477102e1ec43fb83c90b7a321462b809d0a220b6434193411952071414286810a6e2de223bd30702c204b49a8934519421114228929d0afe07140dd8c8500720b6405d846f08ee027428887af0f863f642778ca921a632b223bcc6718d611dc63153539f8232729a8d307268a4d349a7d34719394d369a5827b19094d2e9578c84a42f15ec90b534988de48aa9a3c48b080e48aa9a2c867260d02ee05d83c6a5cf0c749734f1b808e3c6a2c2c585095244022f2c5e5232d4c1e65092519cd6300a8c7c5bd231d48b6214922c90b310ac9168859260d486e245859b0e5a434c92884fd243541ce39686808aa705dc83984f90aa51fbe0a282d904f61c743f7534185d61b649a05343865209a29a0d1c905d60b8c18d86490d520bdc30b533f812631fa99ec4070bbe0f3291fc199247d422609b8cac90c342244305307886a4c1a4bbc71b26451fbe4bb87ef0821093618a824ca36b1c842944e21827a2df601991b490830b645be47cb8f962102003c0071c414cde2e393368a2300dc0a282d9016907fe16c81fe878b14441e2429d80c60a7489752af80764aba2a9c7c51076154a909c5c924254a8e213842f1af5080695185c9040138460a78e10838f1aac0e3533b8b3a2f826f4c13d02aa37a299cd23b23ba1a0299bc27d0ca621ba99ac6ef20d12f1e0958170890f121c05180ce96432f1c5e286231641431e8638128a66734ec654533180963fa2997c25d04ae0c0298ac58d08b14c3e39685a324a14c0e13c8c84a53f0bdc94f4e5d8112021472e4e1182aa384297ec089010a396a8ecd1d9194d4be60428c7ca3b330848ec931122e94a7e17a82b0a513195c33c527d880247ca816d25719d615cc67947398e72049220ac0890829126e24d85410e4e40b290ec4fb02ca487293cc433006a49ae0aa926b24a71c7c4e751f38b2247ca2c3c58708b1465620f85409bc310fc6f05175810a31ba89dd0f9220543ee16782d506fe3d848345065860236e41698e2987061a5a6dcc29b053e0c0269dc433006a34ec7148db9194d401602783811cf536e63cc8db89f77166422c4f358812460a775c40908a939ee93b82269c5317141e488050f5609fc7144e6b812631ba714c14900d536e66dc8ca09be713742a14db9812634ee03d8c6e9357014494449778e3a0e5c1b4481381c6043a2e5c089186913de6148415810a31da03dcdb909ee446420a83ed00f6204c93e8fbb25f2172a409d3111b7213dc88c841500f6198c0338813074e0b4c12f83a7051e0b42409cce907de337227bc4f7082a0fb48a292788b9734041f88cdc89ef36e414e82a109ee0e9c2d486ef230e400a2e0c6a705d510568e885cb1b721054150911909ee3e942e0825d0fe3)) (q (ReplayFast.packedGroup 6 0x22fe18e91bd018602f406391df239248ec45580c9117e08d44a18b268c3f2bac30f8a62955b2a8c5548765155929d6863812293172b94552835114e9250e11f8ad2917f0bec00f841b083a15040948f13058e0b2433c8f631e8e04240cf88bf1316250c1a788e0917f0ee430c8dab133a22fc03c88ca9e272c9c121841d0cf23c4a7c3c62912613c4e7b1930a91570c741be88ab26ea0b92593cb271e262f9a788c31d077641848df451b8a3a146c4e94ad3848a46fa525d27f199129069998cc8926b02346bf48ab86fa22ac18e8a4b20d22b4c520812113ce270c1808935003e48742c78789099a158250bcc11141b4bf461749df849a1adc50649499dda361c77391b51da118ae30f862b178924d650b88ab063a0df419c830114960ea45698a41066e047c35382e7018e3ebc116932f0e221ab44e189e7241e46fc123869726920c741d4932f056641a43ae81f301921a5c30793351e2225244ef8935143e1aec1268a0d941a1b7a4a4cf87129223aa7c3c6b70dbe21f43eb824d126125261b289489e231e24997821b09ba193a50bc31d06fa0ce418086a705ce292c1d4932f0e221ab44e189e715a62904834920f11560b14120829901ae46fc0d383b90cfa285c2f74ad3a6ea2462520c31d06fa0ce419b86a714820b9a566c27f0e4229ea525c10926ed2906788841b1f0d28fe51f8a41159a153456e4a418a9615245694a3f948228fc2a38a4aa6f3014403e511f8e12447a9bbc31d06fa0b9c9bac6a706713abe6b0808f1a21372e01890769a1b3abc68680951b953abe6ad8eaf011236ea9adc05101054d2630c860e9ae309dc6b853178e42054c2398acaa59f29cc53d851714e14a0626583e9097149f618e810ea43b0df490781d1034e4a04028802d0086043a907c1ed0601483683a923aa37f031c9064235847208d285dd10b0a420fb49a450ab807e01c2850c4352155422e32f84249e7313c48df4e938e36273a747c473227139a61fe84549c87123c90e4e4191a64442715c43307912f5632b8e39054243b48b08a030d2e3c8433c4bc3a1d2483a5d6c20d169908d611a802c96f71c2c3a942af846e0aba585c0631e7128de29b87349073323c676824b19691efe2d2917c8133351404c88390e42328a3d6c40508ad02663d680990f3200f484e886720d6332c66485c71911127624e91768f5b026401e8071025a3d1485b8d45213a41ac747826f1c5613cc74984350822217479e85250ad611620d9cb7b06822eb20d0c6b10d5a143204ccf6710ce00f484e8799013206841e083b30f7e2fa20d0c3c11c86390473440998f3200f484e886707820ecc3df90b71ece02ac7b6908b1786068404c8b0a834306ec0d98bdb09ba28da04cc2b300ce1164226858d09b6130c26e81a117da2f5451b8077062e037407d87ad0131422e3cc803d213a219c98e8c950b9233f27b6c3ed08ad16e67b6845888f31a9c35685f683e300ac0f886b10d5a16e423c4e5786822e7a593ce57164e186c5944e578c52188c5f24e4585f60bd413482d29c83390472285c91cad1efe6a2803d213a422a3d6c7ad0f7d39062e285c71c81422e4358734a0f7152c724463b8c7604d22dbc23f0b6e07c27c3c33706720284285907a9cdb0bec17a826496db12b40848591259e1004850927d1f8a13ac24a86030dea1acc8308505262d2d9634b86930486184a3e5cfdf0f9615425a9c40308a92d3e246908a96670ee485d8b32854b0a940414b4d8636477257fc31b0601237631a8f4886bf23741a4836106be2aaa46ec8dd15220d945b648dd86a20d3c54c48db86c20d445b248bd91b622f42a488dc95fb3e1c7364afb95f62d3457e854d16a52bee5a78afb0a8e2bfa5a7c5490a962d3a9acc34306ba0d545b64bf3a6b62fcc9ac8bb8a06f0ee42eb90369d8710bc76150298b5240a29adc73b26b525de21a8976935709644d54443876e110a9b9c42b210d4aee21592ba8dfb025437e52ad812a4ab20f0c48f03c1442e214910aa5630734958522980ca48a2890c58b2241383e2ec8e0ea13f028484f42db8d8e0b6a344c1930d113ee60298fb8a3030a0c8c04f99885e3e6271fc4291c7d41ee032907a8303036c0c04f8b88923e2a343c4490d0d429620f90a4a6e31c2c2124dad9b5a3eb45014569898e15a2442c0450212124c442512189f644829b7cb6300f22c3a814c3a520514b761db92dca2a30ff48a8515b874e456a822c28b1ea917462e89044a6db0f244198524a60b01049824e0f83de182c707416382c63f8a8b1c40122c53f4e0b18fd2a06726c40299032a1e726c471c90f2a6d705647e045f18d6217c29b4c2870cf54d9e2398528a6cb1a4c4698e7ca6c70fb48c1506b808a41aa9b0c3ff08a54c8e25d83e4878b17143298431076a22d43fb880f078a4c8a7a0c1511e823e8a9afc73b0a9d1e7e2e2879ea6bb4d645f9535b97e64d6c9acc76726b14d6e3af8bb6a6b31db45fb5357858e0c84972480b901621fa7a9c9091ea541ae201906aa50f10bc9435047880645126ecc50102be14f2347c68f048637627bec72d208d21b67be81652092477c43652d38b7a45da7d2c2a11f494a6e2d88ff0a383003c02b8f4907a13f86028929b140539e63298589886a39e2254c58909f63f843a384a923824b4a9aac47d001e424a85fc5030a0a107c3a391130cf6) (ReplayFast.packedGroup 6 0x252469e814117a5044e325811324ee0a7612b8faf059e292c10d83d282273f8c089932f059e086c4938a408227044c69e4225863a0b94112849b053a192c26684df05ad192e12f864f0c9a086c5cb42d791560c7417280c9123243d42a18fe304be44d4173907d05ae138c37791ed20d21cc417d838306fe1ab427f90fb20ca1584501826f0436192c30b87eb0ff2241c69347eb8e2e0e4451f83690fd6217451e8ad7089e26546be8ef31fb23bd251eca3d161a2ada5cdd16d142d0a7648c8225063a44d41738937115602f406382e5035e2e6c52583bb1fc6285c88c805305392e6e83e8fe3115a2af25cbcb99059d126e18e82e7044a02f448c82e501920a0c24d90f90a7a131c881449b8bb2385c80d84c7093515f65668edb0436193a112c225172e41a41bf831d05ca2e6c2be864f04360b3a4efcbcb06a22aa453e89df14a52f2e5268a6714f2277e11789de959b1cd45668af10e3e1c747694acd8e6a3b5476e8acd1ae515f64558919044a41a418e82e707060dfc5cb8bcb16aa47b417284cd09be28fc2b3857d05060b3a2bec7350af92f4e5598ac10a2e2ada2becceb1c9233ec38f857d15b52f2e18e89191fc60b925cdc31d12320b947f18b9a917f22fc71281411cc52e6e18e8b9720d20bec45582e7123247b48f582e5035e032468090fb04de086c4938c651d3e2e6c38f8e9124da355a5cdc57d1c952e5e83488ab063a0b9c48c82e5035e032410a825f14da3f8c5aa8e9115c22af4595c3c3158d089618e82e5073a4cbc7b0822514ff0a64920422591560c7417380bd1232067c59582e5018e3d847d781af01923f8c112821b058a249c9189183149629fc51e8a0d00f2344a112cfaf03da0b3c1128b99048248341dc88d508ae491c5254b2b863a0b947b0839d05ce02f448c88ab0c492ba671a81411da122fe0a681331c7518967f18ae8835f22ac064831d0c3222fc0d786cf067e138426f82e712320e741d38f610f06150c05e932f1fc62cac3128ae9933a499453a4625957a239c53089430c4a2ba2595d1e711c929be5608a9f06a229ba594c2e711361b643404b2196562c84310862d16512c4e577916514c1067e1c0819e94170e0c93b43e183a249f20d7cb1307c206bc45f831d059e081c10d8219140e45745938b97048a28248df8b9b14162f160ea810e973707440874a0b835e0f8450588bf16260b3c10d8ae1063a2c9c1038219140e45745cb8245141246fc17d8be7113622ac0649131024e132c280810f09ba0e9c5e58bd316122f645f485490a321dac77e4b97917e186493b8f6107020e6c1f188b316af02f432a91bf0776184a1f1c3e300b3280c02c4b1394160f8445582c517322c9c36c89191626188c5cd8b57069e2ba2589ca6116320d3c5894a0b87c2282c5cc8b270db224645cb4b9986fe090c93b4b9794160b144558b5915de0d3c5ce4b2b96422fbc3128b2a94170f844b68a0b059d067e53a819e96ab0e041cd91eb1339282e1f081af117e186418e82070436281c5058ae322ba2c9c5aa8943237e0f8c30986150cba41925aac1af11562e6444d835317d925b618e81d50186043a1f0c8bf04ae0f847b091ec87c322fc18e83e1021e030c7f188ab042a0b240d791eb16aa2c245cb896d15c126568be8ce887c322fc12b8994835f22fc1f08257035e26561cd8afe84db042417341af87c20b2445582c7117e095c2de80c9063a043c0618fe314da09b44ca84dd09962bfc1fe911907020e0c8f58567035e291451f8ad7161b06ec72441af8ff2241c5ff81c1035e2c1a4cac8491e3e0e044ca8627168e2e2c1a78abc932b2d645778b0d035e2652575c697083e40c4507426d863a0b1c30c8d1910923c7c13681350706197434b484990922bac5e24d1989ba23b622c840a87c3346447685bd117e34a410382c5164e36241f091bf12860f8c93b80590702280a6c4cf8714290f861f0927c9a530f8445f8d29008649f2694c8bf0b7a08940f683e121f5117e0b9845f02d5349e69f808d1a1534662de915c8fc3349c3f08d1902823482693c14f1bd12f9e45f831d040e08645939277048a250c479802c95a7294c5328351149923ce17386ab01510f8645f85bd164e0e6c93b8243059e0a0c10c826f03a245741f680c914da07547f183a703b623b430c831d08b204245f382e711364b9c35586a70d521d543078faf07c202a48a188f3147e0d6c76c8f031dfa4c5c70c48f391e62b4c9998155029e3802569c8591b1217146b5485982a634a468f88591a4d23ce98c8d2b1b1a365c98b8d7291db16f445f861901920c74008802300c210840eb8ad3044a29b4141915d164e23cc173889b0d4e15048f381db07360e9c22c88ed24ee2f9c3aa8825263236325f3c60d081523ce0eb8423084222fc30c80c9063a0b8408491e70a7a15043c290690e620bec35690650c2122fe18e923b23922f9c59380c923be22fc8de80c30842150418e923b1f36281c0318619058e0b2499c8dab1e260424032806323ce067c4794f138c323dca5f3c0c923be22fc8de80c30842150418e923b140e108c17286a9239218645f282c71e3e38a47874be581862b4c08491e695a723a431488c0917f22fc5694bc197822f943108be695d7189c5f74ad3863a186413491bd063a0b9435491c9247618645938613077645741f185b7237d))) (q (q (ReplayFast.packedGroup 6 0x28fc2b38ea284830b1c12f80830d69016628d82250c9a044c0d780c900b2085412f8f9b1a32014c35a4059803a146c08484a50dba02f40638225115609046cc80590702067c0288e7a80b3146c112864d03ae044c0d780591416014412286490d6b47646ab4059858a007c00c84cb09ba28fc2b38cf5080219244a180588483146c084831d216a1ad412090fa8d6b0c7485a82ce8afb230c46c857d0d762e64753823111c517fe5268a71049a299a2bec8cb1186093446c44a58a3608940eb811309ba132c08484e1094a282c2be92768bab213c2ff457d95b22b4457b85470702291c2b38b0c894b075c45582250226138455488eb11d2032456484cb15a2137456c8109017a02ac17d81ed20d246fc3ae8051033e291c06f83710a9220ac44791cf15ee1de457a86c10a2e129228dc22503ae06bc15988ab063a46f4173889b03e61ad4367810f073643a4997822d0a3615f42e1caf514f20d44554457d9d4e2b4a28dc1f305660b145778a6107a62a2224dc8d711d2230412688c8844b08940ea80c302d6219c8de4225844a25b4326422580ca044c45580c9063a089405e80c323d604a48f681d10702067c20d85090a16132c26e849b08b2146c7b08f0d00a2250c90692cc8a37102c7cd8e732475126e029851b07d5089618e8225021d0f861f092fd12690f866d392fd1a99089618e82e70db21b3c35391bd03ae044c1f688ab0192076c1cd81d103aa0e9c846932f2262049c3ab85c309963d441378a3f06b63bf46c98e190ab23b620ebc113035e22ac18e812d0936075c3f5857d044a46f417383e10baa050c36c839b265e170a112c7eb025a22ac8f5907d03a208922bec49b025a15f23f5c49b025a15f40eb81af115a076c0848625825a4b9c3f045d589ba4b9a2e1d1eb024640ac8de457d9fc614f603780c7237913de20d853c83af0c742be84f70db20b9c91d85d50416126c0eb812d0192170c70b82cf06fe49dc12091bf13ca14f42a087251539170e18e857d09ee1b64173923b017a126c09688ab063a0b3c1bf9277021218922bec49b025a044c45580c904be2d348de84dd018e150c0378b551e1913de08984f709c2192227bcb97093704b424d81db0afa13dc08492e68afb3f8c08491bc89ef22ac0d7811307da0b1424d81db073607441d384f704de04b4846812723d644c420f8e7d237a1164501864d0d2e0a0c8ec857d02a634446c58d851b1a1cf49b7457d9a422164695449b825a126c2be864d0b862672326cfe30c973d8c8de45c3893604b408980c91be515f609680c92516089618e810f025a22ac18e80bd1ec62d541129276893704b4455831d0daa477444d8283017a126c83e81290a161cda24dc12d063a47747f1820709360a0c10d889b0daa075c064899d0a7a43d420d87071c2e1cc42dd851b92863d8224dc4dd0225075e08984dd00ca018421080c9025a14f44ce810900ca01843f041138226075c472811303ae10840328061035e032418e849b084214f40328061133a13de08487e08937076c8f388ad0a82477426f864a87a708bc753424d845e093418a86bb14410bbe48384f6853b2fe4605808d17fd08f613f8e5d1b6d08968f581d124ca067a089c1af1156032411286b50daa1b3c36c8113237a02ac061823d0a1e41f42a181db1a8a0a745778abd158e2b8457883c305de261443b86df0eba1d7c834838315e50b5e5388aa106a22b2a14ec54303b622b432782c9053a0d941a98b3e853b2d6c1a78b9e847b044c8de8109047a044c8de80c3017a031c11286d90d9e1b5435381af1156032414e839d0f1235d416b88bf23d629d491f90f3220d0b5e11286d90d9e032445581af0daa044c8de80c7018608f414e839d1aea3d8422d83d3157a292c788823f08b62af4525934f141a3d8c608429da0d20a74164864f1ec641a41c18b5506b6340214ec3d30d0201bc14e423d844a1b640648113237a031c1e980c30d9e1b54455823d0c9e0b24786868100de0e7414ecb55159a262c5958a6e847b044c8de80c31ec6044c0d782250db203248de80c707a6332408981af1926076c11286d9019246f406383d3018602f436786d50d6a22ac14e837f20d249dc8c1823d053209047888a75237e292c45688d4853b076c06488ab035e02f4061829d16aa267493b924114e90a7626381db053a41a43ae877f23060b5c55a8ac3157e2ae45598ac108ba1bec36f85c3256d0b5e5cd927e853b0e0c1ce8d0115e20a745958ae0853b2b0c3af8abe8227089418e82e10936089436a86cf0db20b8418e88ab178a3f8c325864d0192249c35386ab035e043c1cd81d1074e4cbc089902b01520a0c8988757053a146c16b8ed11ade0544702451b9c22365216bc07b1b0e4c5c692429d86b6312c3f5857c82270c7406488ab035e089436a86cf0db20b84326864b021e07441cd9277265e0e9c5e28fe3124e1a9c091811305ae0a7416286810a360d6c3fc8e908a372ba4608807b1c210a760f6845b1fc60b3c10c82831f5e00b414e894911aa146c4e642d788b61d5414d82cf04320a0c16b4113863a22ac11286d905c21b3c5e280c9035e043c0e88123073649dc997845b001e09046cc828302251fe670d87eb9e0a4c5c77f464d863a2f14973849b83b6043a112c31d05ce042411242d79fc6282c9978faf053a0b3c10d89271482) (ReplayFast.packedGroup 6 0x18645058b131f1e06d49748654836b1844575861282f718645058215162627142d88aeb0c21044e02c811302f6050c12687f9002a49dc1c0849b141606d40db82b486672ffc37e92ad1c9d0ad6501863e836f116c2658f350d6906d602c8113115a226a0bdc1db0f0a0eba089c143049a1fe400a92770702282c45580c9063a0ad485a817b036e044c5528a4315ce2b145718ad50a961b0429e4113836e05ec0a1824d0ff2005493b8381141622ac064836b036a2ab4199880b02262b621b5c6b90d8a2b220dac059141605ec0db81b50f120eba0dac0c911560164505927706d60e0400a8143049a1fe415a817b09360c7485a81b5073e042465f91bd041a0ae4530433395f2216456d853d15e906de0bd831d028609343fc801524ee0e0450580590d9e0b9c1e988ac836b2a0451d8a7d151e2a345438a850d8a152c3b091d70a7a2234545882906e21334541417b863a0ad485a8143049a1fe400a927707020dac24d8a0b00b222ac06481db075e1d743c38af102f62a0451d8a8f15162a1c36281b5149e1b8443a88a323ae15342638a8282f70c7485a8ae106d62bc435f8aef154e2914579817b036a29820bdc6ff045e0c543708875036e228c4b891d702f60cca15ac143049a1fe400a8059056a16f4447868115e229dc3338b451ac9223e455849b002a050c12687f9111e0adc457453d8eca14f245ecaf106a22a9a457c015028609343fc8a76915b04241d742b5828609343fc801511560c744c586d905ce042418e923b042a00540a1824d0ff249dc1c08a0b00b20ebc15a878707a71bbc26686b4856b01641d781f3019222ac00a8143049a1fe416b849b0d82223c15a8af514ca0f4c53d42b58eba277c53b8351056a294a447ca7d151a0d4453346c18d761b0457a48899146473a3fcc1d523b509364b6824c87a70ad41e9424d849a35143fc47eb862a36ba126c24d1136445c7b1424d802a126c50580590fd60ebc0ea80c9158e0ebc0ea81db063a04248de82e703e600fc36786d900de08341268a8d11122a12126c88f11122bd45328ae50c520932447c3e114b62b64126c2b90499222628b8cf310171dac3b08af68fd7255c4058143018e1fac038485995b629242a58af8835f2a8c0d78ada9093291c03c8a8a90170c744ab810e8ff342ac8de47eb818605b20a1d277070222ac0a1841f12da049a325cb311b2a09dc6b146078c0e192c045808f1cb5192e6eb80971b4d050e4b681428c0f39446e2808d1d790fde40583f68a7b1b7c44491ce87c32b6456a862914b5050e24d88ab24ee0e0409381230036020c18e91eb05ce1b6436786a90192029c28591bd1ce61404009889b1416016434b86790286076c038824188b218fa0a1c3af0f12137426385a507ce185c323813300e2345468683e11b3a4c5c6ee4015a4ee0e0424d8a0b00b222ac18e812d0c0e076c1d78787002a47ac091812705ce131c009801b083e140435486d909ba1a5c1f386170c8e01c40a1813390922f0200ac60703b604b409980610a7a1074325806f001e0054120464b8192181c02c81db075e1e14096853d232a04cc3f5864a8a7b0c7402c860703b60ebc3c281330ff214f485a86790b3621623fcc60703b604cc3fc853d825a413429e47f980b2181c0ed83af0b361fe43f5c31d216a016430381db075e1e1c10684dd0fd51fe6331828a8c9b42d433e4607825a49dc1c088ab0c0e19348f587f90267223c099813d1a7d223e69788778292387242cc859029a050471348599cca04cc71e482b905639540998e32905705340a08e1e8ff304b47b1864c8fd7457432788be8c9b181c93e45ff8bfe3abc6bd4607a4ee0e0424d80591156042409691bd215604b497386250246006c81285b88bff17fc043814f1bfd17fe0a78d9a8b7316e465a8c0d010e30aa2dcc15502a62fea2becc61027a303228dcc2b011e337a252c155028234c224dc37f24ed0b9603e82a684830c748df810e844b07440ebc381034502f618e80bd11e506be1a88a7282271d7c56e4059863a016417282411ec20e74353851b019248ec7cd91df2392044c26e84cb0f1206bc0eb875b03ee16e420541f780ae4b420ebc51b063a016417286a904820e747b081af23be472408984dd0f121d1c26588af03ae032491d8f9b03ee3c4447641f7803a11641f5840a83af08fc788860e835f090402c91df2392044c26e878909960c741728f61073a1a9c91d851b044a19340eb81af0566032478692cd0c0e1d6c4578943083a2384475857d118619e40fb828f118d090628d8059239208940eb811323da1374265810920d20e0c1ad8a3f0ace33ea11ecaf10ebe2bca0cfc76b15e101660f9822503ae044c0d782b30192129426e845900b20eec1dc857d04be102a02cc23d23da146c08488ab017a08940cf806300b246fc0f68f60847b016428d81090226132c26e84a50dba0b840f980bd044a19340eb81af0566032418e82410afa1fac204823d093646fc906820703da17fc5058a3f0ace355413f913b1d4908f61628b990c9241d42f08063118a08f414e47eb80b2032415981af03ae08940f984a502261934120857d099613743f5851b017a031c11281d7035e0c741bf912f117a22bc67a47eb81920acc0d781d7044a07cc25281130c9a146c02c82410afa132c26e86dd093646fc0f68a0b0d6b)) (q (ReplayFast.packedGroup 6 0x3dec11f8220844b195c349414381c6089205ec143017a356213bcb4504ee353a483c34d14d123b64f28e17161521de2108b0a80ff01fc62f88771cc223b2479c4ff0e0a150203fc07f0126314a03fc07f11db0554630407f91d230dc0448095183601fc62c48eb97ba2f7c3b68baa8e331c647be478d8eb61e3238cc71921b923a60558f7891c7092c90948e19e56465a24bc4fd09fe3cac1e68497083e385c30185bb003a0fa246bc60b2591235670b8485141e40d20d3c2f905ea069a29ec6bb0a8e14f2465c0e3071e3c7a464ce17090e409c2a0442189fa10842e848c58a1246aa461c3190642089a460c7230e52279245fc8011e7a200c42f81530e42149c20b8668917b13c438d9056915f39b46c848ad8daa0b9a455c09d09e611cc80687fb10021f0c3da8f3d1f25223e382899890b30bec17a826a909310bc33e867b0e2e16f49b646e384661a1478446a18d7245c234fc0c323791a761c081a6894f129c43a86e30d3a1a7c8cd873e894f228c7c4873f0d42129a20cc4f108921062423ce0f205e1aca418c473076a148441688310fca1ffc3288ff51f3121162838124905310d438d92bd1d25202e23791fa8ab7119c2ad850c8ff31df43aa46ff864208dc13246fd824e3012362c50308491b066f782a88d7f100c77c46b59bde068a33fc0570c1a0fa232ac4291a66114229ac4530c0a4c8a298c5350a6214e4512464b87e234ea315c42f1d1d189622c8457054244645ea461f854226ac12f89b114060b4c007801d200917fe7a6804f059e49d499745c394c20b0455745b992f245ea2c1c775222116063c287da8ac30c9437b4549870639f207fc2db137203fa28ec5050ac1138e29a85ac899b1de41d5431f8d9e0c7a08dc11b1201126e35c86e481f7037407d442381ba117405884a713aa03ea1f1cb7b103e19f21f0c72125750f4e23792d286e31d1c4f6436b8806116a18ac1d300f90bbe7aa898d05150ba64a2800f07f63f3432f8d4b07a2118479542b58ab639f214ec6950ea909b65778a610c5a2af20cfcad7033e2bba126c71513c908e61dc867d0bed08d6177829c84272b1c56b851715e107be3868f32836f020431f41b5812a305a0d7ca4b24fe44a20bdc0971ad1050e13b8afc8193032465a4127a55a1bf4659411398f2021461540c998f2024460640c78842106c01640bd84ea2bf2037c17d1d8501666908e07012a37fa00ac31d019222ac02c801505f60ea40ed81d103aa031c11b823b26b6044c08491bd05ce0ba412c820d04261b3c0378143131602f459492cf0c9606bc16b85c30a2e186c57640bd80b20c7400a82fb0752076c0e881d5018e08dc9ad811302120ba48de820d042601bc0a180c90a86049c05e81b5036e19fc0bd41b78846107411a41b5918a231c11a417b968a358413b8c12824f22ac02c831d002a0bec1d481db03a207540638109237a0b9c36786ab04b2032411d8239024e44c47a8928109c60fac8e8840a828703242a185b88227005418e805905f6050c1d440c7863a016400a82fb0752050c18e8059002a0bec1d48113063a016400a82fb0752076c06383ab0eba07440d588ab02f606d40f78b9517462c0c58d85190fd621d443f8f89108e0dc40db858283df22ac5ce80c711562c6418e8059002a0bec1d481db11562e4c4558059063a005417d83ab075206ac0e8851d16021d743f5887510fe3e2442383710b0622ac0dbc44f1716132c5c841b5818e0d4c18e8059002a0bec1d5875d0752076c11681b517c62c940848315063a46f417381f30db22f6c31492ab23c906d6063817b00b20c7400a82fb075204244558059063a005417d83a903a207540ed80c90a8646f40da90ab0c4906d628c81230026006c03e807108b217fa0bdc0c9179a031c45580c906a62e3a063c31d00b2005417d83a903aa0324563831d00b2005417d83a903aa076c0da871702f6031c1d5875d03a206ac3608ad7036e2bbc28b86df10fe211c2c1844f148a2af42a484cb159d06de38b86c10eba06ac28b8aef0dbe21142c041b582f6031c18e8059002a0bec1d481d503a2076c1d588ab01922bc43bc8ac715de2a9c5228ad715e61aec2a5853c82f70c7402c801505f6044c1d440c7863a016400a82fb0752031c089c6cf04d9031e063831d00b2005417d83a903aa07440ed80c902f62e649ad81130287042444d411387c2150c1b581b714c1031e18e8059002a0bec1d486d904d9005602c88ab01920c74505849b002a050c05e824d0ff2044c30c80c70d9e472419f878309c206d485a88bd14ed06d630c826b056a06d42da81ef01ae19e414642b595c218ac53040c78226016415a80c6836f18a45728a8714862b1428b8079036d0dae5648af5151621245318517036f0ae46e0417b82f6187c571417b82f6297430d8a5e82f7188c3148ade818f044c0a1824d0ff202f400a849b01920c7406386d902f648ea063c015028609343fc811322ba2c4c30c92770702126c02c831d018e0b9c3548613110e13748be863e818f031c505805909ba1e2445640c78192126c93b8015028602f412687f902261b5418e91dd113601640bd82b522ba2c4c30c8381141606dc08481b5075e07bc39680c717ca281a063c0c707c62d5a15ac6191ed106de064849b002a050c05e824d0ff2044c36a831d23ba226c02c817b018e) (ReplayFast.packedGroup 6 0x3d3403e8def024206940b9835707520be451d88c5034506960908185031606940b883570f060e944a28b1294a717845278a4d140e114c0218217007e003c2ec86771e9a40cc86a82d5226605140b987831625293e0898a07042e17ac33b8c25010e021465790d518e5044e089843704da0fb400b802f002219d433b85bd1c56200479e8a4f02a211cc81d4a4f808630f2089c4530086311c22985eb198a281c13683ed08a6085c01786770b7a10cc71588050f56053c0358275149e044c86a8cb4949f16f4017826d07da38ac22987fb0f8619d400b8011001e01f4212817509de405c4628e2e949b114c2f08ced008617846258a4d0bd6178438b85bd147633240a88473148e13c467a4a4d88a6010c01f85eb0bc21c5c2de8d871a4a35bc2398153148e13c451d8d8e9493012c91348c58e0e2312522c43d2655290e70985731c1928966788c2b136232d23e0c63f223221c4121892f03a60cb20d2c7c1034a3802503c453140d277e217914c9373130c1f5426d807e085c0218453137228944ef826d140f005c00886d10e0a1cca136c5970f0209b2410c12d0fc2142487e426d82e609b40a2c821029205340a28d2093bf28940218a0713be290c1f88a451885290e02185eb1881277e22b89df08a600fc2f587170b7a33846058cc3149a337a503ca0708ae277c5244a0793be28944dc8453042e17ac22b8a071486337a503c217007e003c33b8a07059e3d3431f4a43964213445dd8473198528f64a189c50d25277e51289b90086085c017800f0bb217ac2f086770da216f451e89df149d281e2ec85e12266090c50389c493bf15ac38b89df011202546128a43195d277e21483f51c5620043ff8f3d1032493c4ef8c4902a24d9a4efc43d13be022404a8c4f187e26c460c4a4f947a10a451289b90ad6010c01f802f0bd61c5c6078bfb180e13c423983f52319290e16782a105aa44cc3c28561164128f6229803f181a28944dc856b08a6085c01785eb0b7a10b46758cc5087a0fd471587ff1032024c995924f18f233cc044809519e230ac7d28cb4944b26e42b58453008600fc2f585e10cee1c5c2de8a25147a293c6768cc9189633d421e89de947b289401f800f0bc228f2512c017002219d451289b90ad6114c021803f0bd6178438b85bd1486293e6c38d251ade363c278842f08e6462c7cc4a4388ae293a4efc4f1086e016c0a88830937317844dc89df1485293e7768e091d963bc4526c15108e613c45234a4388b6338a4efc9b908a6010c01f800f0bd6178433b89df147b3044049808918fa437c61749df889a45a45a08ced182233246258cf500b601a4278856d087a20c24dcc043042e00fc01785eb0cea19dc38b8a3d149a26e451d8a0722be2d045218c07198e024c044809513be31cc6128caf1f4a333a521c42914862fec607847309e215b48c64a4380d2022404a8a4309e215b44244a43996e30b415082ce9373293451e844d042e003c2f585e10cee1b4452181af07ea3d7c663856d16a226e45918a3f057a0b546574a43947a113410f8217007e17642f086770da22d0452191b1164228fc5d3835516e9290e521913322320b3c31f4a4d947a114c10f8217007e17642f585e10cee1b445268a4f181a33141fa8a43011244cc88c8c2a94872c8451f8a42949f457c8d88cd3254233c2526c2a50bb2178433a8693140e250c3094a4b811230aa503c0110cea281c8b78707235528f651e845308b6337a51eca3d08b629260218c44947b114c0218017002217ac33a86d1147a127c2318424948f10bc89f8f98947b116c51e4a4396ea2d1c1aa8ba6947b00fc00785eb0bc21c5c2de8a3d08e63e644008f3d14862eea522c0170022290438291aa948711cc21781af1ebe302c67081511fb9290600784ab07cd28fe3c18560947b17ac6614a3b802e004433a8a25884a1c1428191aa93bf15cc5de49d988fe417a362c275193511b623691aa88a71b4433a8011002e176470b8424854b114c381821f0086085c01f80170022003c2ec86750cee1b448d589d90d8a109428489df1cfa152446982fb071e0e341529161059a0ff431f4a0d810e32ba4efc72d0ef22832362c703008600fc00989de88a71b14381821f042e17642f086750cee1b4422991aa8d8b19d400b80110e061b148d54a2185aa18fa229c703008600fc009845313bf207c883870f0e5a1de497d8a2088a7010c01f80170022281c22989df0e5a1d243bc89e7084a1424510c17106ad28360b88f1d06ad277e381800f13be3dac1c7838d054a0b3431f4453802e004422984250eee39f4505c2fb0c26234a503c011001e0f9c233906293bf444400b801113b307bc21245b58c2618542da87510d2d27561878fbf073126e6591862d17b9149e21a922b0fb211bc2de92bd0a4d26ae29c89b484a30c5c07b8629015609440f982e29043497c68d81531a911e6e38487368dcb0c5c3cd847a8c6b18d48d8447b8d761b9222ec3130d7218a437240fb88ba03ec410847a8dff0b1c37f499d837601e46d249998a7217e24cac32105920eaa4c5c1d513b1261619082c9075125e618c83a891730dfc16283a885e30bb41788399117247924b6d06107d525263668560914f41bc04140f9914e25e407c4101820200524a2c2430601250e34982430d2d24d69a88613077e00b2493c301265e))))) (q (q (q (ReplayFast.packedGroup 6 0x25040b742539386243a116ca19152e24c412982470dde08b43c482b3048e1bbc30c8562921f043c0b680e3251d08b6123877f0f321bbc1d3861905660efc1dd8a1f142a1adc487822d0462185c5084a1f883a005c00f89b1143e1a5a34ec0e30d39158e1df83bb142a1adc487822f0462158c4ae496186b20d1c4b04aab838603747da42539432091c54b82d3126218643ae82b3077e0eec555878b1e2e26b450a8a11061a1adc370823104a52aae50c82470dde2a5a554c86b048d248643583b9077606bc4904aa590d6102a54bca19048e21ac1dc83bb035e102c4e44a87863e1e4a52fc3bf0772297a542c67d0bdd161627e858491e3107c88048cb82a623c2126c38304990c9e19388ca917b10d445e44cd8706133252ec4351d25236e1ae88da947f0e449ae47f980621fe249ec5911279126e313849a88f70c5c23d4a37839a48d2502c785146d28063648a3e93cb0e0c7c242478e2e091a4c0c1071d89256e2788e3e8303024c0c045858d5e161205dc0390175080601d8200929f10bc89c48f1886a3b8a468c43512b5233e21b8f40910710d47f747f984fe4c4a3b0c4351bcd18ee1df83bb0c75091e1ec8a1d12c6091c1c183ad07b228744b1831912ea0d34366c9c3131d158e78b8a10837b06f461c43659e8a2802123c76f135a1d841ec841b048e13440ec854103b200a400b81db019e01c420d81d3024a1f8418f88f1119e3c741a688d0848f1d841ec824707060df412689970d9e0d344bd4247848e1d8419283aa84db0ee41de86cd093d091e6568017048e28140b3909d0ac5091e1ec8a1d07361d84192826d0ff21d643538561127a3c341808365129e0c94656841b0056005c00f83bb058a0a3c12385bf1106089a4a7c41d0056007c1dd867d0cf20b142df8246927b106c0c691e884db1d8420e83bb127a0b1434a85bf0cf21d841dd841d127a0b1434a85bf00560b24192841b002e0a3c11386cf05ce09b44a7493d8ec20c941b2c93d06c9253e2b18cac927b107433e8761195a106c52e86cf11070b9c13685638e3e1c74677436587361d8419283d9083600a48e4893d13860d940ea81cd0256253c36684bf0ac2158c44192d8929f106c00b8029129d0d961ec8761239224f44e18364929f034c29d8170927b253c1b0897a8ec332b45438761130200a420d81d9024a2a144738f1d06a6263a1b2c365118e0d4c49e436586ca0d44468476183a62602132c20d04c91c562d3863e87b332b439d83d91509093620e841b06fa09321ecc73b195a258c3b083d909a21c521ecccad0ec213444ed8a07077625d426284db09be27a44e488b107860c242df83d914211d8650c876113f10f661ec84228e2b107420d80170052137c36789e50e2a0df488e8a9692c726b43b7ca19195a1dbc55284d112c6281c553c3c3154d258e65683bf077a1b2c4b18f91068e263a553c4db13912a9665683910ed92a8e50384a3078728241e189da9543276c059897495172a2c4d64a9d8d9229923b7ca190ede27e254bc0cf063d2a3e1df83b924412976015801714ba08a2546c9f90ee22852545ca1d0ed227e2544c35912e92a1e3b68cac8bef1b642fb4a85942a28743af8a1881f3242c4588a1513b625d406d830b016203e2441c41b0056007c014856301de3ea41808f0d11052a0e3b28a149503263c1a6897494fb1e6411a4a79883a29de1bf8e2894eb0ee46654a1f858a3d1411a415f82ba057c1d687d506fa49ba502c01700e128067a6823489a7005c01480cd09a60352425c45909b6115a176c3af195a005c03889730ffa1cd4176476b9ae2356c13f8eb08ccf28243338a18862b362450442ed85da0c54502875f14010c563b2876b14510bb650f8a230ec227f212ac01f0629093e12a82ed049d173e42585ce89370c5c24d4a738c7e11641d780170052076c3fe80cd14e31f844734a6f85ee3d62533c3210755293e5278a1494cb1c0c4f240fb861202c407d4a6387720eec75985fd1d59297e36585f49243102c4904a5d89460882529ca151422293e31189308edb286450a876d1359293600f82c51e9926064c089f89477106c01481cb178d281e1dc8c9c930328643b58a1492c728743b18a188ad3106c2b48564919308ec30b48c5802e42741d7484392c60d344be4821883a17849b441fb801607ea3a7d0e910851b7e2a284b88d7703744c046758d761b7a2d5c139085e00e4455421980c614148454207840e0864016446d95620d041ac8aaa88a7122c1fc83cc854b019428090628227044c744426d8a76032c29f421f8212123c0b288c883071d3c8624113814e46aa026c183251d00fe33b85eb08a609b41f68113140e1c8c1528043042e00fc009871714760b5410f846d0ad616a40a281730b86356c68e8d611a8201348a6421f904228ec33b867508a6281c10f8043007e00448b784590b5605cc1ab88c51eed208651d85e10bd609b45038723054a004c20585a508db1e4441084d5099211b251dca07002e004433a8785084a20862de86770cea17ac229826d07da044c5038723043e010c01f8017005e004400984ef08b228ec8d588c5104205c47bb8a4d009a0f244008f3d1aa6212481d84731a3e15b46914a4d9ad235b46b5856d034b2a5c5394113949a281c229821f0086085c01f80170022003c2f586750cee044c527842514a6) (q (ReplayFast.packedGroup 6 0xd4c47342479432091c0888239045a046c18c83a911f2106c00f89d1256207644ed807d0a7618744fc42ab802e0cdc7c6828c82370444116841d003e17dc11c8a1912ea0d8c1a688e705560ae44c7811b12b90aae088893082370df44e1811b00fa0b944a182aa8ccf076c7964645845a0ee41dd83ed08ae3e7a321c035208517de1168c9a8bab04441168361164232e22bac37d06710cee0bf8cb28527107400b8025003e00a41dd8943126a1a4a11cc931058226b2088c22d022208dc50c823905260dfc00f897506c60d34473898f02360b92119c13504650a4e11c890f1431099600f866684730a4c0888237045a0c6c132823885870efc1dc85f6847310741df82c3042a1b6411c4293845a286420e833b0cf20a4c2ba8111048e1e2c1c6867d077a41643a185d48c830efc1de885a8bab227c4df433b867615d450c824706520c6c3c589c30c810cee252833b022208dc116828b0ba919064b088428bab005c7a2853e8aeb0cec37f81108a7f14fc68a433b883a0cec108867d002e3d14252822d1a2a020453a433b943215d420e8679094a04441168237067600ac00b8f450452345418d853e8aeb0c8420e8679094a044411b822d0d4614fe1dc801f00fa02044978eb123523b32252caa914310cee106890e864f31fc6778cf7199642bc62642f3942a08ce508861b1411044650c8111143a044420e86970c760bcc149832704e619e41ec875d045a0ee437d895d1422282411986850d9a16bc7598ec7111a17142ea4327883a0f6434b8787143a257422c801f1e9a08b450889f90d0a1f72179c11107b2107434b863b0f160bcc50c8a1d0eba257437d8a1104661a14366888d109e28548958a0885e728640888789045a0bcc126837d0db22a02179c3210b520ea2149c6410d950446088838307120e3c00f8f4d045a09cc149895312be0d1c4a84293852601e46d84293922223f41a388fa84db38c47608dbf1d7605f414a88f68223107450c824704da1dfc3be81110d2a1d1c11d83bf0776184c31e817f08b2007c7a6895d185201e4485876f00f2242c11d83bf0776184c31e832709d505fe4fc844f1391044650c824704da1dfc088870f0526257422c801f1e9a08b400b89f902fe0bcc04680790112242c6a786451c8d0bce00b8dc30ada15d46e08c1d12e618fa0bfc01f1e9a025c15b8095011e30740bf89468527116400f8f4d045a25744fc82950fb9044650c824704da1dfc3be874512ba18ec22c8321003e3d341168a1513f21f744a08111011e01e4044890b045a106c00b83a92562062403888e70a7e1294757411193f208b419084591422250422789c90466007c7a6841d08360efc1dc8017077a0eec0888dbd1b7617f46e286430cf228246e385cd1b520964375863f00e24ac48f441118a8a007c7a68097056e02541498c1d128e05fc19d8189022105fe00f8f4d131e342c1a68f67254a25d2088c90b183a106c0148111024a05fc0ea87cf05e622c24a0c01f1e9a0a566da82951d091f7600b87dd1d82376c045808700f2397c6c1864512151f761dc8017089e1f746e48dd1012e025460e8d1700e225cc0ac8f671bbe36842d58d9e8fbb005c047808d00f20224729890b1ace19160e680708c770efc1dd88c884db09cc1368a19048e08b44358c711966007c7a682bb811a308a139c95d057626b2136ca19048e16a4116801f1e9a286412388f91d0a10741dd87930c761a5465882470f2618ec50888f9045a107432286cb0cf209b42fe8a63254e3b1a136c017077637140448d6312e63d9c139826d13b6145c4fc46458772005c322863f22d63d147b383ef254a259c1ac899a85ff0be417f430b86161f748bd476f877a0eec07684b88edb106c014812b256204a217fc2ff04d51d5600b898b00e11b36342912c8d831b040e181c5134d1b0645081c91151199e36082aa8c433d346f790588c3b145c28d43d9848e0f64514429d87760b2a116c3bb077e08b414e8619026a286450882470c4228543658a090c3a199a365c41d077e0ee452f86cb04222a12310ca19048e0eec1df822d053a186409a8a110c42199e4e4836187720eec552429d94320a7436682c306c208b416482470cce26b2366c22d06c2097c20e829d0cf2007c366875505920b1c7a68799046a0e9c1238b3912951d563aa8361053a1db432389ad0dde1dba3b6c6cd045a0d8420e829d0cf219143b68cad0f2621ac2d48c7f1826024c67247558d9a08b41b0825b077e007c1dd863b0c2e18f43b689b108ae32b480482348d9b286411680171e8a0b244d6822d06c2005c7a282c9048e199e1a386ef0d9a1e2a1b0c41d053a19e467e822d06c20a7450c8a0907723a4416489ad263a08345444361853a107433c8cfd0587199c4a3429d845a10741df83b907760b0c3ae876f048e0f644d98a2905920b1c1c1867d053a04d42f786950d4e1d5214ec41d0772097c31b847905390b0e50c8cad083a0b0c4a0867d128e2a3c1b0897485872864656822d002e007c131856305863d3453e8f45059242d4487ca8913590b0e116841d058619f4487494190d608b41dc8017003e084416482c30766297c3c98f4d213a16a450b490f802e08b41618f45058e0ee412f86410ac611e43c5879314fa0e342c782a10eb5158e1d3900882d7007c11a8f4d00fa0a640ca923702d6) (ReplayFast.packedGroup 6 0x76c0fc83ae83b702c40c0856b08b2076c0fcca4d0469076e0888181037b230414640cf8222005406741818162044400a81810156351485b810f1eca447c0de80cf819e28720dec56b08b222c44c781c501ee31dc63c87b90af215b44444181822203e4087c01513b5033e3bc80ce8163044400a80b11ece276c07cc6d300b102c60ec89f903b211640e68015083602c439d856513b603e46568765121628542a584d502fe338207cc01f00fa11641d3863e8163005408880b113a21b5453289e2816304440e681d50356005407c875d0ef21e0c4bd80b10b72288a07cc111002a033e4ed8a1d0e0626aa058c9e3122a22ec369805901b60c2431c405987720ef429c849e802b044407c81bd00b21b5444d8a65002a445c0588f67039a106c2b289f908b22874458890b0626152c1bd8c0f03023382058c01500b2044436a8a650632477c0de841b0162219c9588565121627e450e81bb20f502c600f80590222005488b8319037a27e422c88b1046a071403e8def066628dc3c1816a802b044402c889b037a11bc00b802900e2033c00a810101ca116411a4059802e11bc01480b101aa06f427b807101f2044400f88e7154227e422c81c10a3207e46908e0700b237ac0448a430742430c6cd40b181f2044400b825303b61d743bc878303f225d450e8a15060e02c43f588b111020c8c0ea826d1e8a22e44ae822f06f21f9c06c810e84db044405888b103aa0c8c0b98725102602c445881d5005215d422f41db995a094c0de8017003e25d44fc845903b622c40e280b1188a30e413681cd17f601f40448c1884db311461c857912e6311a129c11101f202ac12981f9877e0ee43ae878312ea2854363830b03e607d40fc826d1411094e00b802908de034c0edc1d5064647b41d683830ad20e0c1bf82fb003e01f40de83bf077625744858a79143a27e422c81bb0c2e094c733899c837b11bc088841b002e00a43c281bd03b214dc50282af118a05bc69a815e837b11bc0888017005206f444d8293019e0bf400a41bd802e01c4237802901aa076c00b802901aa106c0de81d3024a167453841bd802e00a406a88e711622a840de41db82221e140ed88b283eb25d40fa8946855f04443c281d90a6e28144628172849f0b6c3ef87d7049d0a4e44d8785002e00a488e8f4303b6033a136c6d12489091e1df83bd14a60c5411686d11f6508b61df83bb0526183a07cc111083a0efc00b801f077603e43ae8931064208b453c824705920b1c4d88f450d2e1a5478f9111026a18f422b893d0469091e53c8a66845b04444f2863b055e091c4ae826d0eba08b415786dd0222279400b82b71e8a0bb44ca82871cd90ade00f82911e9a0444190875d083a0efc01282b7128e2eb44ca828d06fa261c3b68a72856f0adc74542af8c7604444f282c7055e2572116c111045a0b1c4ae863b13ca0abe655826d943a094e3428a10848f0dfc82c422d82220c8400b801f25ca0eac1d78f4d142a1eec4258e6d0c7e25cc410873481f308b407c89308237046c2a588f481f3044465687850f061de420e8321048e03e411d863b0c7a29e434b83a9003e0a9c03e90df03a21dbc27540f9995a091c190861902221e1422c878308de005c12981ab073e09b431f80711e8a1d549588bad01f109b600f807d21be07443b7911484a704446568779083a1a4c123826d04a50aae460828a84db007c3104253822232b43bc8247064218643c284590f0611bc20d8017077a0eec11a80711e8a4ac44c28bad115e159417e837d03e6084425c84e71a7202ac1298a1d142a263c29e89e884a727cc4fe896f0d720c2a123c1110f0a116400b801f074e0b24123422d822232b43c28459002e007c11683a7073a24c44c28247858e0d92116c111195a1e0c3bc822d074a0e7c49083bb077e0a4c3078cad048e0bcc50e8a151422282433a887512d61b8c4ae82af046e3fea128c8c10221091e08883bf07721b4446085ee845b0eec1df81110ef20a4c307878307720ef411682f30da217bc2fa8723235508b6088878508b2007c3038def07520c84490411b8a8a151c3b78928822312940888963048e08b408d87930dde0d8419d411b894a04444b183b90776046c3c586ef09b606bc4e4411b848e08b4252811112c616a437e8253216e02ac08d858f0b36094420e801f1e3a0af465d86790556190417c82f705ea1d0c0d1826500fa09b415dc2bb18e10af64b1875d196a1c844d988b71326070c1b689d484a704444b1858f0b3616a4123822d077219146578c71196a32dc8578c3e84a312940888963048e046c116841b002e0c7412884df0b52166c3c586fd00e2030c129425192c6106c1dc83bb0f261bbc27084d9035e05fc4e09071139a26ec28b8eb8849b086c161411182360c64123822d077e0ef412682bd143219144e483610dde16a43c481110db242d47c8894706a2263a088c111023609341168319057a23e412389310c8a27241b086190eba28641dd86ef142a1adc370887f1f2e21f43eb85a90f120e7c0d583bf003e28243248f171e9a257431f822f0eaa094445842bd91fe0f62126c11b0632091c088822d077e0eec1d783a905f6093453c86d90d9e185c32485d4855710743268678848f04444988a190236044411c8319045a107415e82b9128e257485a837f075219e4155898f048e))) (q (q (ReplayFast.packedGroup 6 0x1e4088801f12ea1ddc05e841d077e0ef435986d106aa251c1a0898f20321a5c31d801680f302f4088870925390166088801f0eee08b430c80bd143a0dbc188875d002a0efc1de83bb0daa1acc37c8709131e1b9c43a888111461e7439f802b0d063c54139402b87320d140e188e7222e22c200bc02b002e089c088801505a60aaa014c239175a0312012c3110eba1b9a00fc11b003e04441df83bd195a1cac0b5401f802a044400b802900e23d1407c86d5222e01645d68a650d82043c656801f04a21e6c0bd80251176278c49c830f05820e644ea87f5015621e418f8daf1445009600f80f902221b54532801700523d14038810f195a09443cd817b049a445c00a86c1175a0094454892d131227cc160807905e21a82012c111002e00a47a2807101f21b540878cad003e094439b86f914ca1e6c0bd824d222e00543608bad00b2060418780f7004a260c4eb892508ba01e20c0c89d112e0b0418683990fe6228c8e691cf112a15142a3876f114903de088801700523d1403880f90daa043c656801f04a21cdc37c8a650f3605ec88b80150d822eb418780251b5e03dc160807913aa06044c840f7821e32b408880f9002e00a47a28bad12661bbc4904079861e0ef41dd82c1073227543fa87f301561ef445188ad063e478c8e782f90dbe27aa00fc10f022203e436a8a65002e00a40389117002a1b047a28bad00b2269c00f88a1133e24744db897d062601e444688790f7a36bc07b89af030302ac18f40f9802a03e44d640b18e061b2480040798e020dd439d91cd0e8202c447e401f802a269c0888017005201c400f8709229e406403e88fd12a606ec03c8c1d02b20cf207cc0f912de06041a089888303046c656825102220054384818113d903e608880f90eba1da43b88a1d23a6285207cc111195a094407c87030e6e06dc94e8181802a0e2497a417f846e099207cccad04a203e40888709253a25d207cccad002a27b2014c015135a00a408d8cad002a094408889ed0e12263c0bf80290566046c656801504a204444f6870901f207240bd8791068a0d040c088e681f30444159811b195a00543c889a7131205ec07c834112de0c7c055834511be445c4ea88a881f300544d381110d8206fc46f9117068225ba014c0f90052116400a81bd03ca04244e18a3a837b007c11740298222299436a811b195a005412887030bf2005c01480d503c6076a07cc11102fe116453286d5023632b412887030bf21dd400b801f00520e3c07c875b136206f406a81c103b7051447341c1803e0444381838f0eb626c400a841b00524a1487e81a8837b1dbc11a81cb09cd03e6088845914ca1b5408d8cad04a21c0c2fc81bd038203e40b741c1802e00a40e581891be906f600b802901aa239c0a281890fc1046e00a811115162a7408d417f817a043c6568111118205fa0dbc1110daa25d20c0c975222e0c7c45880ab13a905fe146810f195a0444460817f0daa1e6c4a38343131d05fe4a3835512e905ee1b7836d132d01660658058804b0dbc43a888111461e743a0839905820092087c015021e046e54689ac821f1d7400a81110d923e7454540c5857e251a05ec015135902c62a2876f1346151c4db4025823624e200ac017003e02c403880bd002a37bc1208015002e02c403880bd004a007c6f78714804b02c420d801507060e0417a82fb05fa02f400b807102220ef41dd83af0f0a06f446084590aca14fc25c8277118e2bec49f81c11c91005605e8017016201c400a8111083600a40128785075e0eac0e98255063205fc09280c50c7e23642d087e0804b02f400b80b100e204441dc8025075e230422c86fd024e0ccc0db817a804b00544ed8025021e044405e80b102fe0eac46080bd075623e400b80b100e20ee4040876b051a251a087c0bd016205fc1d588f9021d05fe00b80291c45009605e8017016201c412083b9077a0444369849f08b2044405e841d077e00945038987010105ae39286b2821f02f400b80b100e218fa062c6d30772005c1de80290cce14cc066849e817b044405e878508b20e9c00b80b100e207e408880bd0f0a02c400a80c511be274c49f86d3077e0ef41a786b30e122622062c0bd074e005c058807111ce070469f8069128d02f605e8cad02d6031454189f8818b05ac05e84590222043c3698a650162106c1df83bd0052135425f86b30a3a1c2409480c513d205fc2a38ce0818b005c22c80b100e2237c0bf80c482d7044408786d3019f299450e40c5981604f462f40bd940e02c400a8111083a0ee41de89db0a661b4c24f84cf09a627248ef829d1fce1cd2058c1110836005c01480b1019e02f429b8a05055e2314062816f223a41a406985810e12133c93784570b5a03e60cc8234817b02f44fc40cf817a04443c289f8818b107420d83bf004a0df41c0898724dd02f606780c5030202c4088841b021e14e40b780f90f0621ac129926f070202f41d1856b02d502f608880b1021e060429c816f01f209b4391841b04a649bc1c081db005621ac4e880c5002e0ea41908221017a22640e2833284db04440878539030202c40b780f9118217e2129c1110162043c0c0853902de03e4435801f0e121f34117c07d0469057e38487cd121503e63698059083632b40af8765064a2852062c111002a276c06280f883b702c40c0856b08b2) (ReplayFast.packedGroup 6 0x308430f8ca1037a415461e8421191e31547ca85ab1911108601b81bd09460bcc277862118b631841f7815308e640344a788010ada3cf42108c628c43328c64e83ef0b55187e650861d9936177604a8c0287c3195c650808d18de187430f80611ece0a1484e81f9209643bc7989113005e128c09681590b7a177438b83e1193a0fbc1e4862118c631244558cea8c43200479e87fb0f8609046308dcd188d187e6508089180518766508617811e326a1a7c5011fad08b60a983950e3e273c41b834e82ff08b40bf42bd80c60a848768e39224a43144e2839f0579183e0a08d368c0f0bac36d872f0a8118062a4869684db224413645ff85e613fc1cf85d90bd223b223ac4751f3505ee0c2817a88eb0adc878447188e211d4431435187760d422fcd2390ba917de28681f108d600b22f7c9b5200d17560d0850d0d5617d22e8c24b1801170605180a10a1916fe38187770e6516e603280a1005916863bb911083f71ec43e881fa8b131a5446982a68b03121c73e457d8cf2060615b81810e650bb6032909b05250ad62be8ce28547018c15b89a9136a1ccc35486c90b02216409a86950d260a8c15a91111ed20bb42734581844e4d44593457d9966092c646456983e2155e016854b88d602a22a3c2711ce1121e17d89c511a50c560b28109008e126424389cb062a39ca29fc155188d04fe03f813f0af914f609f807e8a57196c23f44818902352a290c72520e1147e4ec91aa8a3b1d346f645199df2133c80345139c72222c2898fa48a2f3fc43a6851c89ef13cc97644eb8026373a1dfc65b077d07862478dd903c10f6e2d490d8820b04140c683da89cb140487e853300260f521cec5970739096e12d826303b50e761ce874a89c30e9c2d492f689b3177c98790d72021134e250935e894b05647f144a38852109c662449f8c0219742dd437187760e9c1b8449d9912171c665448d832211e62d48e39224a43a48c4445f8af631ba0fdc03702a609c416c81fb04e20b647e4445d99e2407c61541e19c86078448492e2884b16ac62c442180c2195c17984ef0776140c44f8ff70cf110761f6844d07ae47f40d7441b9d6e20321f0c3bb06c21ccc30090b287b330840408c9c87871c8428f8588877f141414943bd8142270c97d43bb8a0a197c149426d845a09b21dcc5c10ea50e7e32b9010873312e427243899832001461f438187260e5c65f437d80c20aba1bdc72f169d0de6390804124560f4423785bd1a8e220a1b7c27b07c10db67958369a2ee12747d54365986200146814361856e0d42117c285045d0d467998292869f09c416c871f06d10cf61fa900e867709f413243338c3e08d2103c2b70a19005600a82068433005410c431d802a408a18ac01511e50c3600a888e861700542954307802a3f6a070c01501c10c1600a920c85e7005458542f1802a4172176c0150aad0b6e00a9340858700542e842bf802a41d215ec015233d0ade00a8704855f005488742ab802a3cba14ec0151e310a4e00a842484ef0054783402d802a00b2119c2a1046509ce87c90fc84db00545858421051243e2132c42b1e49097e390827b25650956278865484a730740478c7084a3058405390fe849f0bac8e4869f091a13b2126c7b70171091e2398520848b1c4c19e424189e215b4292423f8076238a11cc4f10ada18aa119c2830bfd08c6278856d129d06f600a8657161601849a081bd0842180433c90111c820892117d217136108b68768601037907e614290e083eb1f64267917683b741fc453417f82fe46020e0c281054217fa0dfc48b22ed06f600a865700c621dc80e41b78e4210ac337840d13790606355850c823713b408d84ea82ff195c9a682a10506097c34b82cd0e061de44d4417b82ae47aa0b5c23b0c6e27120afc6db13e1046e36b8dd2822304ec455410f94de489207cc015047e091401640f7802a39f49b8875681bf2efc96c8ba4819f45744e28b20818b00c4474806a817b100c8c140ab8872421a03cc0891b7900ae06a84d7019900a611b8694804b0be4683401fa34231fa00bcce107de335200ac015135a0444012801f142a00a400b8cad0ece033a014c619077e0eec3688233048d007e0128619140e007c26d829d1391009600b8cad002a04444d68029142a1d9c50e80250da22992012c015135a044400f8017195a00a450a8767143a3c844858703004a25d41828a070056276c1e189c9098627a406f87970a8a247c94e402b802e007c3ed81108053281c00f84d1154e044400f84df1162005c26889db0d9200944ba8015077e0ee41de84a3047224c412786b303e607d433b8478804b005c5038cad003e005408883bb0daa29944d68a1d0ece285426884df098a136c45889e913920f0c55185bf1262284411882391555005e088801f0f02005c05586d501f200a405e807906221d7407b836f004a0e6401580c481f317ec1df83b90c32293c17982150be900963fa8879017a009403c4029815602f40888015005103de00f81110eee2872055c01f02221ddc50e8111003e02ac00a8239056610743bb80170bf61a4c0bf8272815702ac07b8974818b03144c740f7817a0dbc03c831102221d744c780c50d7a0e62062c1bf0372057c47340ab817a0d044ba4079803e04443c08a14802f007c0888781002e285202cc6d50d65005e508805912ea)) (q (ReplayFast.packedGroup 6 0x3540368e0f014a060c2f49021014e01b406a8183014a0194089827384ba418414e411380da035405281130506061e16a82cf074207340ea829b20c23fac1804183814a0a0c34090f904460134053c29f030e41b4862404da65e279c02640a58506004c01380a5014e088411491ab04ba4cbc6dc81828227035403686570506383c13985e92042044c8d7812913860cd44a18301265e469202ac06d0506383c050815700aa09cc14f81870bd20ef48624345850617a410a89f105a909ce1398680859b0a7c166430f87224d6433940d5a36e08d202ac0a100860a0c10080d5019a00ac26083e7003a01549978220859b43141c182cc847348dc83083e68403028403282e105ba408484f90fd20c20afc34041038b92187a036cca10c9208e4030806d05b6418c27e820102060b0c1cf4201990a08e4100806c85bf01048494201857601848318ca719360b7c10083f5193908066a2820085bf13f427f806105bd0bc625e83ea85bf010484b8fc10a620f5208ac09d02721f0c08a42bb80c2418c16d8657050a444c92589870c164d92129c713067101b60368c84821731bc0468c268207195c302936480db192426984b904720184831806d0a060eec17884d300a64a5c2ad8e3910e215748b68d810d6648041f6826719460c3c24a810306021bb416f810b09ce0cb49a980d083e3023c610406d80da134c25c41218576025c129406d84720184090806d008215a40f8406d84720484335920909a601b441c830f25e61b02187c201195e109461f406d8242482411c806120c617e432b857d0242482411c806120c617e402985f721f201b433d8053047201848318121241217e486d82b70a1a119c1f585fb0bee118c52083ed0cd61ca417590f900da134c13381f90c8249ec0728025068a28ac52a830f0d990d16321882a8243482443884d30472018483189ef216e04747e08121107249ec1258caf187e32dc63886c1215d048611c806120c621c408e89ef2412099c09085bb205a0ebc2d68b1714b60d1458e45bb80c2418c438811d00ea38e441189ef00a637bc32b85bb0de619e4367879312f21b1a367c871023a175430590210db21b1a366ca57145629442118a588bab014c2ea456980a601848318f670fe238e417c85688d9705340a98c388bab26e49a745bb80c2418c2ea86570cee1ca42dd46c7962a29841b18b2c8d8332bc1fa8cb88d7b064c3a885668cf740a43f8466b80c23d9c01e81f180a638e4438864103e20c1a2adc605044a0fac386855a8c57054c14445bba042182c33585ba8bab047443844d384720184831865705660a1433d92670da20adc399862b20963d147aa800f0baa3d14017800f1eaa04b403086570c5619ec83192670da21c5c2778683204205642d884d3144a023463c44d387d20fb432b86b70d7a21244168cc7102210f426946bd8852149435bc57b2585175628685d508ce4afa120c42904811ad646986668d63408483146a1a222431234fc3070c8111d623a8678847308e4650468593b21aca11ccc03011230846018649236e08e233ac0951971134e11284d307d5153e250854e8ccf428c02a90611e1a1bd49a2464d812a32c2324c1f9193d19167bf8c088c8700ec21385c910a9190635a807c8c3f10bc30f463b8b6e0faa0d3c1a70fa918e60a6803b05b24a1c239824c8c6f07e403c46219cde09e46a845f78cae45bc2fc86790e4617dc286846703ed187e7cc8833048d18767768ef724f23bc230bc473148d08be4e2869880f301e44fb8eb480f301e4687808f1ab901e604a807883f332840fc8c6f012e326c0fc8c6f0126185c1178c028c2f07e465085f598de0234610448d84f20cca0fcc1f91941117614f839b05a107e622e81f9091a08cc11c45479c7244947fd84791ffe40a2246d2ff08bb07e415ec07318050ad64818a44851311cc01c894e83f3117415e81f907ae06bc1448ca119363d9c642820184e230f464e8ca705b20802144c1f907ae102c0d782670512187415a8b1124e2151c6af42018496109c100445d9942117415e8f670c39117665085f508ba0af40fc8edf0082326c642843b187a329c65183f3049610a40fd8817220a442c656848d194917d615e861e8ba3174460842bd88ba38e40fc83d721da432c44582bd0c2606140d082f288bb328422e84b98c2e308222ecca108ba3d9c251445d83f20f5c22e840b0c42018414290ef1e62444c91c86d10e6617d41d390d50d620b447e8829b04d2451c17c83290c5612e4274462b8cae42fc1494621994207e41eb845d035e300c0449303183e30648ec8c25029e0cca251d2ff1805117665092ff2016300a210d239090e1d5c51e43338b9210cc32142ab88521c7c8dc910483f307e403985e105560ccc09342ab83f201cc15592550c3d0f8604a8c068473025464d41f9847207e411782ab87c230820fcd30704720f84341901f055607e48258f6721de05646148db308ba306c612834f8b563062155c239203e0f8430c91d917f108e611c92d6824f049c96d423984723d9c30f423987c2195c21084a313de056415580711f82004c017834f185245ac6d98c190c42370411c8dc28c43146c616823982a608e2285cc3f012a2fea251c6570c7e10840c28289224a01f400d84a313ce19f2251c12b0a161424144889f0d0243e4867442187c2) (ReplayFast.packedGroup 6 0x49c0f380cd063e060c5f9863f22321a442ea40cd8cae01b4026812703ba047c0f38eab019a08e426d87c08473033430683e70472131419642cd809a18fc00a804d0a8e049a14ecb8716e20d345db4277839a0152139c1850c7d08a633f823884171e3c3c98749143506d603181b504ed048e03182b70cae45bc0368e0f0416279c02c812325d60602091c7290d6616a4233846309cd01660c2926102461424383805909d5085e074802c830f061c5c68b6706a62dda105c11f252908064e191d5066d06d62a582f28307060c1a48d0083671a445f9418795822a7c1a68a9481ff1fc431f40ef80a618fa066c3eb09860fa2065d02d1941030e65f81b51d39030605f81b3172902fe05f8359069a2e1205fcb69068e2dba00ac657009a005408f80fe816302c44a182e50d2d02c626685bf03c9027e02982f1269d0056026801500ab21c431f401580da0134066865700aa0b8416e80cb018600540b781cf0d4a027c0fb84e7054e0cfc86287430162436c423409fa46e47842af8942802b01b416e9061019602fc170804300ca04747d7801510461a0415388470e06431202ac05502120134036809f018212fc0fb81868183015402680c1032218fa06cc2a70d2d0306066809f018201b40268055039a073c0ab83370cae383c0fc868301de0bfc01481a922360c0c486805304ee1a0406c879104023a1467483951d2a2eac2b78e968403080425e820b175228c45dc8bb517562e1c06e83750eca129a105c19b166e0d0459f42019682066c5d3844f1755066e1aa834316d5036634880d908c20faa077c06d0086089c19681ed125e18fa04fc06d009a03bc066805502ae010c32b80d31bc6379404f80a3005209bc17b832904020a9c0d4819b218908060e681cf1a5a08048ac84e684030cdc32b804d00da383c349818d2222082c742821719d22dfc1ca8200842f35fc30e8eca841707bc5bf8201040b486472b8b8084032ed430d8bb283df19d4608418d8f261d0c809418792363aac23240cd8cae033408f804d01ff4a5431f40ef8cae383c80384750cf2122406c88ef0d2d033602680cd00da0b7402a863f0cae01b4077809f06024204306869481df018c0218faf125e03ba014c2ff005209aa066c0ff05ea0bec036804d0199047e1c7838b0d2d0336021826b1d56089c013931b019a00ac7e340ff80da013402180ff0452009c0f680cd1126049a07fc05500da195c0218109160a034400d8027013e089c07f81e70976133c1f340ff932a0e944ab80299e3e00a206cc6d31f6502b62368a9315320d1c5484055824e01360368283009a02b402a82cd07220a72056c04d00da0a0c0758345050612e43404055809a01b406a8283061e042416e906100aa145410a80ad01b20b3a056c1cd05a90156036804d05ba4184141830f00aa383c10080a50a2a239415f40a59f4e183c6bd404d81aa01b4141845d00da035414180ff009a02b40b88065014a09cc0c340ad80da0a0c07580ad03de279c10583570d460e9c7d090c4815b0a0c07580ad13ce082c1ab932f0d460e9c0c686a0815b0a0c32b89ff24ce047c2ae80ad0fc1047e4e18337023e250c13991a50e7107be1419267040a07bc3f0420b8506279c1bb83a706ad081614192670aba0cdc0f7c0a50249013607f806d01aa0a0c075868121f2013411189e702e24cbc1ab83a70d464314269911081ff01b406a828300aa010c18785310a2a042406980ff04ba4cbc139906113fe11940708feb0e461c0c0e7882519d103fe021822105aa0b3c00e83a1039a0362056c0a50251015632b806d0506015406a85150bd202b40b8804301fe02fc065820b042a246416e82cd20c20c1406389ff108e1c8c381833f12860c047f584b1039e139a07fc06d01aa0a0c22e806d00aa02b40b8804301aa0a0c18780ff074207340ea90611fd636e449340ff80da0a0c02a80ad02e20c3c021851501aa46dc16a825704e6224c4ff80d301c21c8c09883bc81c3120c8d540d99fd636e2056c0d500da02b406c829f07360cd486289c301fd0366056806d0a2a17a48db828301c20154036833701b202b43f085150bd2035470780ff074e15a49979357096e063486281ef219903fe036828306ad0366056806d0a2a17a48db828301b2038610a89f1144102b603680430a2a03542ad820b05060854166830f05ba418401691b701c20e9c05683bc81c301b428a80d50ab60a0c10a82d481b301b406a828308ba015406a85150ab61f8403681ab0506416c0f98337092a0d5c2b48205042e4cbc9ab80d9218a44447b589ff0d5e03847e8835f05ae29a407f8a2c8ad30a0c2ae8377807e0ddc15b8023044115761af8a7b120e29aa24ac06d01aa46dc1d3855d092a4cba2aec2831441156e036828308ba14c6021830f019a00ac33f88928a2b3ca403644d3896e063486644b98daa27c4456825d144112561d385a9250910965f08bdd0ece2eaa1dec5cb182d0e4614f90c50e9225921a4ca610a2a2bba187c0430036009c04f932f04420b741808db91edd03be0218faf06024184258906701dd060e98c8d2b02a63632026c183066a0132089c30f0ce6236c5b983491711029e03280a100863ebc10090670199015603680d500aa029c089833585060bd416688ad053b08543404113868a0136141868121f2226c02682d4814f)))) (q (q (q (ReplayFast.packedGroup 6 0x102c4e34119923e0e1434c402781c2009a07fcbc902321092015c06d002a07e401580ff0287195c1798581147904663b48ba68057005402c806d018217ac20581190cee00ac14f82d0805701b410a867713ce00ac01341238cae28f208cc06d00e608cc02c86771441040614d82ce80b3195c02c8678818f1644864405980da17a42ec8059018e018c32b835081ff01cc03c40c780da00540fc80c72225033617d838306fe08ba063c287050601e202cc06d22260a0c32b8059137e19e202cd289018e01b400a911305060a1c02c81f90cae17642f585e9043a102c03c80630bfe0bcc51e8cd70e1a4084286846b0efa2c8407c80ce818f4a24036911305060a1c093801500da17ac2059113043a082402c8283050e07e432b8a3d0e8646ac07f846b019a335c03c80c70ef6014406740ff802a07e4077c2f300f103360368059002a195c51e87432356444c10e821b04120a0c14381f909fa118c2358079018e013c028820b01a60332051c0a3207103a600a863681c70e5414e40e19d0609d46a840d98e1a1acc233846309d103567728d7901123752068cee51af2025465f40598cae016433c40cd83ca079c08e8170819735dc7738ee924f23b22061c1ef1dc103061f68ef9035d0166036807303f2005402c865700f2018c058c48701ee28f202ccb3b00d900968ec8d76802b01b400a80252416195c30288d3044a17844b48e0f222216842c187790cca0634130822b096a25b2012c0150cae01b42f091810c0a48242c4825920a1005600a802505b601647c140ad91860ebc34483aa80b3005401282db004201b47078f29167617a43938684804b016400a806d1c1e195c061806d002a016401286570182480c0934059804a005415d80d4804b01b400a86571c1e00943978727130e385c05686b2804b00542ce80b100da3ca40128f31050e383c13b9166804b01b40588f29004a0bd4798828701fd009603680b11e620054794839f054a195c2ce80cb041a0bfc1078203209200947a981a900b2470c0f291111cfa4aa2065c0150162195c065872f0cf1032e2ce806d1c1e385c83180110046087c11382e7122e24340f240c39f06261a058c0150162030603685e91c1e385c7c19062816301b42f48e0f0cae2cec39389871c2e46ac056c47f004240c2053cbdd01c62f7a052c039006a2fea02cc85905fe09ac78f82370d3501565f08bdf0ec62eaa026d06121720c0200ac06d00e60052015c19b174d009e5a18b3506822cf2012c06300a6155c1794015809a009402a801504ee05ca00ac04d004a015432b8a771316009c00a806d008600a402c802b0442008c0524059804e444a02ac025009a01640b880a702320152053c04d00da00540538f8301de0afa053c015009a01647c1806d1c1e195c2f4802502e2408418e8027014d0166012806d002a17a40268e0f015a0b7402c80ff02dd02b6026806d004a00542f48e0f015a01640b7863f1f06014c03e81cb014902b6013804d0cae029e0538112814b01b402186570bd2383c18e8361056e170407080d2804f009403680150bd20134707805902de09dc32b806d1c1e00542f48059040200940b8816f0cee087410d8209009a18fc7c180531a5a469c179802d01821704386878f0195009632b806d002a17a40268e0f004a009c7c180a513e200a453b80ad016200fc500831d06c20ddc02c82b704423ebc3bc87852356007434b846308ce0b940a184e6816301b40128027002a17a405289f10cae013401480ad24ce029c09487e10ab902b60099298814b01340138f8300da195c00a85e91c1e029417380ad063a0d8402c81812052049a056c027002a0294990831f009a18fc093911903ce16a406181b30ba902960268657014a029e31f812700a601f40c28200814b00941ab402b85ba195c53b83a902021fc483085e92226133406680b0804f01b401382dd009a03fc0934027804a013403680430cae02940148221004e007498d802b1f8e2c12014c859064200a2052c06d002a0094052865704020d5a052c5e91c1e408484f80a6804b195c03680150bd2013470782090436087433b8059040202943f08f8320c602b401280ef0059009632b846b01d202a48d581f705f20bf4012870d0fe20362052c06d1c1e00542f48657009a048c0688a6f1f06418c1a880a50c02014c1bf82a6814b048c03680150bd203442b0804d14de086c33b8e0f0cae0164100812720c60d44300854906fe0b940e980c306b602948168bdf16f20d345c940d1809a03bc026801500da084410d81270cae04240f381dd01a2133c08f823882470134093867b0c7d038e3af8be080b30194358401581c6013402c8859059a3d6c17f806d002a195c014831b0c7e049c029807d13ce06140b881b506ad038e026805910b20b347ad80150cae00a418d863f024e014c03e818502e21f8410080ac80b3013402a8059009a049c32b80e3021a06c202cc04d024e016413b8059009a049c0c18a01024618fa0c1c059009a0054166865700aa049c08f81d307560c940c1819f04e61f820d8c11f060208a426581f680b3013400a82cd024e01640b8928900aa195c08f8189030a4444066c94303621a5a02cc04d024e195c0f381dd023e033479089430d2e23bc02682cd024e01b42c88e0f20320a9c8318059030103360268015059a) (ReplayFast.packedGroup 6 0x1bc3ae801102fe4cea034cc9b00de1d74008817f00de01a464e803b084e028c0f9810f0ae61cf45f080af1806412c1428132815f15cc5f084272606060c49d8a451792205c26e84db099e130c3d18a3917ea2f3c5eb806b015e03743724183a2fe469c0688af2826b1a1c2fd85d480d300440348183190e1d74600904b050a0f8c09a418380d20af20bfc7591f5a448a034cc9d00d232120b7c3e316b901a664d810f0e7a01bc3ae801105064954034816f16b901a601a842d021e15cc39e806f0eba0044653806907ea291440b87f7079216f4340881f17c22bcc5e491a7081505be96c8fad05a104fe0a88fa31e7e0352088c0951829043e0088caa81c30044745406f82223384088806f027e038439e82950eba00441ca816f1f5a043c5dc416f96c64b645af413f822204fa0a1c03b05b2027423880b8822307c4070c06f1935035e5f092d9175501be08890ef20963d9c142812d02b2035c6618ce1002201bc2248db500ba337c62284f10ade00fa037ceef01c2376c71b806f1c15035e088875d00220a141f1904b1ece43bc07480d7194a1d74008828507c6412c0968f6721de03a42b981430ae630cc21e828500ba053e6788c4f09e200fa06bc0d7198e33340a1c73d17c22d740ec82d5177246b41aa8b82826b15cc64b873d17c204ce5ae81d9177204c41ae8bf6822304cc6058133022204d4607801101d230540a1873d0ae61d745fd859d05b22f841dc8b78826b04cc0748c008267044407492ff026632346708db50eba03a409f873d026a050e2ce81e0826b10cc622827900220b640a787e9026a1d64387838f211a38b209ace2d02b6140409a413f8022339a09ac607153504ce97f8cc282632d7416a81311771028e1fa82b50145048e019827924d504460918c0b0246338466f8123198603a40888c8c8247048c601413186aa2d345c1412381d2022460f8c25185a30ac088c27924f10406008802100aa134426d8d4a81ff1d7c5ad40e980e603a207ccbe1160e15345e840ef884a03bc3b8876917e903be2128bb90eca2ed2075c4ab07c903a62518ca081c33bbc2b78ef481af15e42b98ece80db2d8415c8b2280cb08f4577402b84a60cdc032829280431d643a982f50d4e1bda00ac58f258d00460368011004200540fc919d02fe00aa06ac42f048d0346033813e819f06f413640cd829e14fa065c4fd04a1030e01c8110818310d427b40ad89fe1482051c427067901e6281907880b3074434e403f885e20c2014c435117d009e1fd8496804b0c24211402183f20054008806d233a008a008c01500da195c02c8011004a009c3bc8021008e17ac349847726a200a49774021802a00440fc8059004e1de432b8a3d140200940104027802a195c01281f900da009c9b4802b98121934650402780da01cc32b8015002207e402c867700da17ac012802b042a00fc6fc89e70182102c013403f802a07e401280788057195c00a801100da07e402c803f0cee17ac01287230816335c03c806301461dd451e402580da01cc0368283002a016400887290cae00943bc83a300561a4c8629351058e035a015c011004a005402c8779024500960368283004a0a84168402583f20054011c64519a10046036807300b201b40089007031a07e400a806d0022416c03c4011802a07e402c8011004a018c16d814300da00ac1198a010cae008620580d119ad0046012802b00da032c16d80110046008479480ac80430b6c01080590e4e01b42ec851e8147033c59091ab05ee07b405180f8804b01b40fc801500b2009403180d5019a030a06ac01503f20164012814300da030e01582331402195c20580c301a300a48ae402583f200540128078819b195c2ec85e906a1009606581f9002a01640158a0100da03042058025019a457409982c704ae04d428e86a90e65033632b85d90bd2271c1a840cb83f2005403c806d050600ac0fc801500b2195c20580250196034453b82c72619032e015801500b2033488880cb02d60b1c34c40cb802a07e402c802b00da0094205828314020404067402b80da01cc065805900da00ac070806304320b6c2f7402b819607e400a805900560b6c031813101a900ae07481f9002a102c03c80c3002a016401580cb01d6060c8ae40eb8d92086439940e9819601b4141801501d20a8487682d5047616d412e81da81d300540fc80d5002a01b40158283081607e4060802501a201643dd80cb01d2164411a40e9826603fc34882d081a3088c19f915c819701b4039806d0196434403680cb200e416c0fc801500b226d438380ee819707e400a805902de00ac036865701963ca40708063061603443dd80c10816216488880fe81c300ac0368f2901d1032e0fc801500b205bc015806d0cae03ac070826f041e0344065807905460bca070c0eb03f2005402c816f00da034407087bb0182102c42c8b49168644443b38b4a81d701b414180eb002a05bc205802b03f201643dd8025030704cc09a81818d521ab4399416f805601b432b9369030205bc01581f9002a01640368657200e060c0c6c06305e60adc29785ee83074da403c4181805607e400a81810816457466b418182de07e400a80590cae3ef436482f90656034409880e905e60adc2058733061613f4297839882df438c036402b802a01b432b85d90bd617a401583510182)) (q (ReplayFast.packedGroup 6 0x48e4658833201904060a9861681fb119c2348128819748a432e850100c23d5c50988d5019502b61fd90931482122c05688e081b70254609406d8202328403680d99dbe4b12036c10105de04046508ca5258a10f47e08f55025a328c2b684f101b232b42d48fc102b206ac591806d05822eac1bf81cd03aa0cdc5838a331726036c189837301fa1ee4653824912e1046e3ec811b22ed03664df80d90fb2046e23783ed0ca9044697883d3078503ee07d902c8203177465040ffa216342412040fb80c60fe402383d11a9617b402a40f98d5617c202ac05322da4d3c23284bb098216c402a811a81c7171c7c040d984ce26fc536402988e600a480640d780623122059c48511aa283c46b40a79dae171c73b405980b22eba049c3f92232114c7a5934e80cb082434f4055856e12ec3c4870b01b20a4a012c43702450086034875d00220194010881f004a015404980d70c7e1cf40d490e50e5e14dc299850b15e6401c5e780b305d62e0a02ac069004a00443ae8021103e019402a402580ca008405380e30eba01a401080a7012601940f7873d0022207c28c8267165e00945fa86230c5218b45f88beb17920fe48d840258e7a1d74012818d07ae46c491740e380d2024c07f40a780221d74010881f00ca15cc03480a700823d547e0867707aa1f6426a80ef075e073425e80f8814f00442b981770e7a019406b409383ea19dc7aa402180d2067c01040558ae62f8439e905501ad0086032857300d21d7400880550e7a05dc01080411f821ff404985ad09c647d484991770c6a31bc1c0928d176617f493d40938eba01a47e087fd008201cc0088edf1ece04045f987590e1e0bd417180e3040a2edc38f8e868043049c00881770b3a00440bb80690eba1464010826701264b645fb8b2f0e3e20e2049c63f0eba00440bf8bf28043008407d8bf680ab0194008805518de025c65e40558ae60194034875d002203fc03080411f8201543fe809301c22fca02ac75d02ee015439d81cd014e03e44a484c91a9503fe00880d7822232f2049c4d109b648aa032c57300d21d740088065012604d406b8be10e7a04c206bd1f90b59024e032857300d21d7400881830e7a05dc2d685190126207c393853715e603fc8ef8b830696035a07fc0110eba207c5dc839718dd024e034875d0a320044049875925b205ba049c0690eba16b428c8bf701f628fc07f8285046a00146378093029d03fe03480110d0219f407f8f550cb608d4002862121260fe452090968307019403480110263402c4a640ff8eba03fa032c57300d21d74008810f0e7a01942ef813517c2069c09890e50e5e14dc2998af309ca401c7bb82eb17420d2c5c14131834e00443ae8069026a177c28c933d080e15fc0cd849109a226d43278fe505d61c241648b8317420d045dc4065821e1cf42b9801102ee1674087873d00221d742b9817700ca207c03481810a3204c40ec91df15e62e0c1a5923d174104c639e875d03062fd41e080110cc62ee4188813117d606b45f891331e1e0b4a0d6c6b90b5e186c2e741318e7a19dc09841838f76280416a8677031901963ae801100ca4b641f180210506060a032cbf700d21d7428c80fb17e60e840ec806506c62e0c91d903d1f360b8a07dc3c1067e137c26884c5170628e45e78bd70d8603ea0bbc75d17c24b6440f8176804b008419f84df09a213145c18a39179e00945eb41a980d2177c3ae801103024cf420384bb09a2191c327916d1191069e034819fa546066e7f9933c831b134426d83cc83071d740088bf30eb205be7d68e4480ab1d7402a40ff96b203fc0b7405580aa05de01088ea82d34c9c60a413596f6207c951406980d2329206ec06901ba338206bc575174101a665080d7012e01a463740e196f61d4c386829281af01a43ae801101ae31bc070873d075e0e045dc87590e1e2dec40f83e305ea19e485a818281af035c21e857300d21d74008813501ba0a144338169213a01d4007816102ee31bc655873d000a310c2a98c5c82ef44644388641053245cc17c80ed1e160b548b6863d04d1053e5dc82c52232302206ec0dd180504d606b80690eba00440c6828502d20f8c09a873d18de0e5c0a78bb902ee05e44598a39035a2bcc0b08c1a831b01a411a4183872e0a720a7cb0f034e2ee206bc0dd0ae601a43ae80110b5a035c0a78c6f031a32f20a7c5730eba31bc0c6857313ea10f460a8285213a01d401e812d029d035e2b9875d03063934759873d0702035a0c1c5730eba060c666818d8e7a2f8406b8759071e06e458341838eba39646a1873d050a0f8c5f04135990204ce0468c3281bb01a473540b580a61cf421e8573102a02bc3438811052217ec443915307d5028e0498c1c80d301a4652406f850a00fa034cca1021e1cf4008857300d201bc2ce80a2815f014c2b984490e7a207440a868710d220442fd868b07d6105c2a7406f80d21d74008806f0eb21c3c96c881f05ea02546018f6700e60b8c07140a38eba0e5406b406f993a01a4087806f0e7a15cc2138be1014606ac04a80af1ece01cc05a83ef1792137426d84cf0986102c51c8bf5179e2f5c30c83170d7611ea05accd3188608b464540af8ae60ab460691c5016a442a051c44900a6175409a8f4d0bf6114414883ed0d1a21c41f3886502ea128441e855480d301a408785730e7a) (ReplayFast.packedGroup 6 0x15e21589fb00ae174c2f1885f1c2e207495c8f7080af27ec0b285d30bc6385c02b4083a1260fe42298a410bce40da038c3fb269e180c3048063004e40d48b6892b1e46014c931925d0742098c33082b712fe1674127874e80af12644fd918f0a81011684983f908a6167452085d70bce122c8869096801b003464d4031808e39cc2ed84bd07a1007621e8126801b143c2268c9d001a011403180311eaa0104805826f00e204b464f80e7000a31bc22f8cab0542222c4d88e390036007407c921101fa32940ce83bb0106076c12d82d306460c6406980570ba6127a041c41d1ff2271488480830e42066a041cc6709e6020a07ec50f0a8a047a07cd099194a11340028cab00c6222c0208071023a0a4c3288f5504de402c4688ca881cf327c21d804100e204b47aa826f2016423c031850f26d6039c44590cb203e07340e7925b194a06340de8ca90ada32b439081350555039e9b5804100e204b47aa826f201632ac8c381d68063011464f803124a2407c15090cb1c72300c07380f90a26495a07cc50f0542280c0c280d1203e11340088ca9194e1c8413f83f30335039e2268011051e48ca041c43b19fa039c6824031993e01142268031000a2532018cc9f008a020c60183b7006232ac8c3850f01a2016c654895b194900c660191870a1e034407c8cab0062321207cc2831df2401c23b84d7099e05c41ed81df03ce40b4480815f034900c6652856d08522df401287a70f4632b462b8f3d102e49a401887170ac6329a073c3f30555020e64f83b7008a143c60180c7010609fc05f80cd01cd02fe0c28fb71f6205ea041cca9008a031c0c280bf05063be42f5900708ee135c26781e502be209c89382c7010502fe05f856d194902fe65284f1260606146428025110a32b407c8c3d074e16a438788cf017e46f40f240f989e2321461e8025119e32b438b915a81cf1c840738cf9189e13c42b688ce81cf016c4ad80d781ae41da022cc2109461134022801100c2143c0468c6f01ce15ac2bc856d195a0dc465240e7889a011400884a3211e039c0468c6f1ece32a4390804100e204b47aa826f18ae321461e84f3026a06e2073d36b0be901162518045193e0edc847900b195232ac62b81cb1909030662b92b5018101162518429089a4dac637845f008a04cc046900b211e3d5485b8c310712307c137865303720fb41bc4045a6d6042a018c3f3249d003664e803101ce327401891b7193a00c4022800d07f206ca022cc9d008a00c207ac73d1f150116006894d001a424407a9201008903d6226862f17fe372c61c4045801a011400686b70a1e42440b9814500a60f5c88c8def00560fe49a7916d03a603f425f84c1097605ac56c8a2f156e067c56a4045a67e304a006d263195645fc4388175074234b492d84290a1e10fc84887e102e20114654865301ea1c84006852481eb143c814902c801b20b40068c56808b143c88c81a122320fe4086934f03ce12ec0e940318062011465585f502861134008850f26d63d5414080f8808b00c4226823503b200646018155011230c4616827f0e4215b427880f50482233c1f688351832217c022849322aa104200cc1b700310766226801102d100c621480310082402c7aa807104de04b40ec801f0ca6077460e87210af60de41f6819a83bb023463741d98d064dac00c81d7887e32942b6925b0852046c2de8ca926e6217442f8f3d103a42ea0eac03304fa218419d40318d0611348488235180602240188019185900c60448c19006241dc61880891832113411a856d09e20fe477c8c1f05b2009413c83bd119e0e9c2d48717150e2de2073c3f901cd070e1d881c28343014c031916d07d60fec899868f03420a4a0e9d33d1e960f320b5c5e702d500ae19c87110055015e244836c8033006402b41d187f2120202bc3f908fa47047e2404d9ee60a5a00cc3fb08fa12b42c880570032064c5e1804c83973a841b740c78a0e434c4e180c682d7410417640e7a69e014c0318041211e48ac03885b701ce21c208fc2a1111626c4908804f0346075c1c7811f05a61a6432f865d02d60da20e1c43d0ada15420dece391f4a4d0c3c9418d856e26647ba91768033164423e84ad001e00644918b32827704ec0c641b98e42054c13d819a836f0fe433f8591095a3f1435e860b21d2145c8f941438c0a0ba435a40f980c20fe43ec922b01f21b5c7e5814307f248ac3ec80611f8a0eec94d4119a41604620dac3ed036706cc8b641278ada21c40ba8fdf0f961f24250881b024e45b20d9c053096212b4320416d850a427403a803d02d9046630290a30cce458c00d829f0232234c34c841f22f106c6390842f0b9a0f2c0d88803082e19c20d8c42f227e0f2a0d7c56d04a9039e073802c82df10f40b741ad85d6472417183190d4e1e320d4c3f1047d069e1f791a2833f189c1fb849a833710ac0db840d082e46e4228418d82fa3f7c89e8240830710c48c28f9882ff0f9c8d98216802b005450741778ada13c41f7828882df11046f0414f87e240347f691ba81e714440e180f282870684509413587da149a098c871205224ba097c3f920a501b60368c9a825300c498440c1905a030207ac72102aa03fa079c09d025e173416c81ff0a220d9c0f481eb01ea03cc198832f02861f8a081c1470205049e1f6910a80db3284036808f07b1))) (q (q (ReplayFast.packedGroup 6 0x340638663009e3f544b98167224200541378905001e00bc2378717014a32ac8548f5d2575031e0118c9b009e02ee8778ca8809f041c64d4023809e008c64d800d018e02ec65184a519523d9c65284f1190a17343908101187902ee6518ca901763d9c62b80b707ea329c39080cd1956407c6528721184204ec61e40bb81ba02ec06840dd82c6097c64240d1986e048c63140c7809e031c0ac818922922112063c023001a013c6518ca9018e03441f783f51956329c9058c9e81a30fd43908ca701a202dc0668c5681a30fbc39083b51fa609bc95d8b6d10ae4ad462e40cd8ca6109c1da84f3256a215c41692930cd1031e7b38c57017716ac61e40b78282054c61b4083869e306a038cc0300f601c2027cc030046003464d807b1951008e64d800d0046020c84e800f078201cc142844d0022013c22680691959013e1d390d505a208dc027929f056209a41c69140809f16a41d3925d21d2013c8c940838046326c0068ca3213a003c04180a587da0fbc7af8c9e8107427400790df209605640398f67050a113400881050106029463485ab189d029665691a31879022662e85ab1885020e1d390d505a24a7c11b830104d21bbc1ce40239806003464d802301060fbc97f917f193d008e0068c9b0046300c651808301124bfa04dc0dd077902261f7844d002232ac92d83ed089a004464f926322324d3c8b6844f05ea0a442fd84a1009e32b407a8ca48047300c64d9187149603440068c9b0106461c1f783f507da16440118171011232b42bc8ad6811316441d3902903c6064c980864480471134044802316da30ba041c44d0022109c041809b014a05bc05b8c0d182a303c2b684f10c562fec0ab84f10ada04241ed8c17245a1cf440b881d102a20bc41f8811259603f205bca4b089a00440b78155011230b42b684f1021606bc07f862b077a11bc38b8c190b52055c10940a58136020c8bf80bf014a02dc6068c0f17f630240a98176816f328c05f80cd089a004405b8cf9242a08c205bd17f016e02ec0858cac8177335462481a719f502de0c283a70b5207940868ffc8137020c2268011084e439c0c48507014a031c0b492ff181a2fec806815308e6468c4008c170f6a0e9c2cb81e501e202ec05b82d901363004095828305aa0b4411b838521d1020e0418c0282171c7c07f408399464bfc08383c1089a020c049c0dd1959020e62b85a9089a00441e085ab187a3294041856d0126102c5de4107980602248c38c20813f004439685a31efa150c1228def1e9a06b41548243030e1c6404f840a81fb1c7c92992070ee502be057837c81f31cb4839859b0cfa499c29d85b30a5502e631e82d480f34274009828500ea44641be80b901f240fc340853900f102e634792c08127014c0088092815b02b443640af86f6161482040ad891e014c931925d02ca041c17b841a814702bc522401582ce241489086d309f601841578015061902860298061007a028c0ca8053007a057405090c10b7216dc04f40a380a621c432080ed0c760c1a041c3a709c216a408480828127498c92e804e8107063c0f2404f85ee0be42d486f3088900360068c9a808b12cc85240278b3a059c438818b00a637bc88c80611f7210043048603128a04c487491670dea0c34276402182d605fa006cc9d001a11340138ca3004201840208edf18de01140089347037e16f40468d45211e42c461089b1111638e402789c5195230f464287ef195a12a492681a2808b3b7c226804500af327c0028caa808b3b7c2fa4021801a009c651802124a21134008810b09450086013844d094600846378795129900860068027008a328c2518c9f1806008407e8ca921a2461c65291f7085a30f4653921b07e632b45229303010500862268ca9230e13646528021195901166558ca30946461c0228c9f1806015c8fb80fd0ca610ac6428f1b0b7a09fc7bc866d10de215c61b84431891015e8fb865300ad011665184a3230e496464f8c03008a17946424045a3ee0112041c8170f46031202bc0930106015a049c42b18ca01fc0ea40838856020a02bc42b18c6015c67a404584fa00cc329804500fe255438b871d0ac631aa022c65308560114041c4430f423882022c27d0066016c329842b1c4204f402287a10f4a255462492dd0f661c5c38e809d05b213bc67d80b90b462332038c0891861015e09e81d4808b24dc1f68056804f009c00682df1945009e0068027236e113411a8c2119460224226801107f24244849848b08a64d542ce91f7079e2fec007802f1482303c5fe8c0107ce0fa404e84b10c66456416c813901e21f1c4264027801a328c0138071008a024c03180828127028c6014045808a01c66018f4f24a20fe41e791f71ef201c40498c19186630bc6189337183d01c603880ad183230cc61887f91869047613f8128804f11340068ca300ee009c11a8089008a304a013c077089a003465182350112009c8fb8c1126aa303c60a86531e9e2fec5fe809d07f20f3c600827b027209944f0884c804f4d546078c151e9e2fec1fd8f23004e3004849848b015a26942ce8a410a76305c12788e10e0615cc39e8840821726c40078e39203e122c2ce83d5138a3bec20f865f0cba14ec84286d10a261cc207ec31510d903e60298063058612cc96f916c81cf168c1d380531a5a498c92e86f12005) (ReplayFast.packedGroup 6 0x1464e8005001a02546018005001a036465180090ada007465280090af20014006809718de064400c847919590026002800d01b2328c0098005001a005c22680090cc6368c159842b05de329c1f98451102e20bc45a811080330014006809718de437c0289243032200243318f5505660a2c154838d0b2215942b385030059005e0098005001a025c6378fc102b204b47aa826f01b200246698c5d0e4213cc09a819a8027001400682b3089a004c00b863f000a0034159802100120014006844d011e146c7aa8fc1185a09bc09684f10e4204d407f40178026001400682b300320482009c02f1806014c438806300823d540118013002e032c76f8065004d005e0298f551f8204b4009887100c6005c7b389ef031603ec651826f0082496c018811b03a200aa018c40d001100be002800d012e34b463740279eae018c05991768047001400682b30012198c2268023004d00b62828030805702a4104802c804f014c030804124020fe46a583d1212201b48b6934f08ca124425d80551e963d240bf80e1110e0bdc4f787d501dd008e4c68013801200140068663001500266548005001a11340088009012e023c637801300e600ac0138023194632ac61080411ece00140068c85194e30f41f9824b03f6202440b91ef2216012486f8ca480570014006801301b23272013c01320aa008a004c009193d008676f81208013002400ec00503e20032004c005001a00840048ccb003a3b7c941401d8012001400692830012009c67b802119de3d9c4f78c4d003a319a013c005001a0024696928280130084011844d0022010498280088047001464e4021800a003406d8021089a0044002800d056604ba010c00507c20032005c2b3208900261fc916d09564244029806300420f42002c005011e0024226800505660f041ec4009800a023c610801300460014005809718de327c1f782b3089a0f044d08973001e351403480088047005c0118013000a27bc0f84023802e004c03980051ece023c01383ef1946020c0098f67000a01cc01383ef194600ac159844d0022002c92c802280570fbc2138c3d201a1ffc40c910b0186318a011cf670b22064486f924326f20124154838d0ace12841ee88090fee008c65140278016334c62e8c8b1886022405b84f300760b64239809d089e093406a401f80fa003c4c0400b815a002c00bd2c50009002e002808f184200142268011002e004c0058d45078225cc652800f0566109c88c905305220fb405182b30013059c82780091959005e6518017000a023c61082b3089a0044029887102ea414c7e783ed07d6128465281c32215005e00282b3002e007c0904023a01a30f200fc005089a004402984ad07d60acc7e74017800a34b40f840138bba0012005c06109f60a4c32c83bf02ce162c7be804511e100264f78167013d001664d800d002e0014004801318de0234610925110ce3514637844d003e00444d8800f1e8a09bc6428427195230f449d82d90b9a3cec79b8c571006200400587d30fda1ed4079401f889a015a004c017000a0024009c50124a205848588013024a43ac1c3802a8013003464d8017000a31bc0468009236e3082004d25110ce32140468c2124a221c44808009195209ec0da92af1955002688c829900a621c44338d45050a01e403a864105f2039407682e322da3c2c46e907322e6044c05c8727135614dc7de84e6800b328c0118027002e326c0068005001242dc2268011003e31bc2bd808d18321c844ef83f507de010c6134009889a001400889b11116017c71c8c6f0036003c1f7814d005e06641e0832719ee208c0ae90c11fc611bc64a803b2159001604985f50d6e11340048721216e31bc655843f000a30f423989df11060fb44168811193e3ce46524009889a00f465486b70d9631bc1428073187a32ac21f8ca5190a13c431c8009007d00f603b803d009e427403f409389ea17d203fc36519b101c62e6861e80bf46dc64f404f80a649243d780a08087046461740279946008c00b8c9b001a05b42fa8027236e32a464f83ef005f097c0e08c84804f0ed4637857b195603046544023a4a2005e64d800d004600bc00b921f122601c4489850102b63df422683c10135005e0118c9b008625cc0078fd504de059c7f1802f001a005c1f683f507de32940138c57009e32ac653887b193d013e27c805f087a109c1da932d0ca642f49b940278176326a00bc00d1936008c0178043002e35140b38fe321de329462b800d195230840be8c851e761fec08a8c3c802f25cc0078fd504de059c7f190ef1362013c1fa83ef002e024c03f8c65004e317203fd0ef00be32a427c807e812733fc0138cda80ff25cc00789b11faa09bc0b38fe3084e0ed4329915710ae3a6c9b980a519324c740738c8a802f0f042269015004e005a027cca9269632aa021c02f0046326c0068c0300860fd403d8ca9089a024a021c07f089a010c99980e9009d010e03d844d018e321465480ad0086315a056c44d021d010e92a8283089a004403f84270782010c2ce80f9194a30f465684f90ae61cf45228817016a1e8c3e2840b018a045c1a180de80874954141801102ca010c05685f308162aec65385fd193d031e03f807b091a32a4049c093194d01fe09e807e81270f0487b8092814b09ec994404fa3b21234992402f8046)) (q (ReplayFast.packedGroup 6 0x4c74049402f8036194c21a800d004e007403388670132112c02a805d005e37dc0bc80311be20ed484192908063100c8c180531bf500be00d8653086a009c00e8055006215c401784031eaa09bc1bc402f801a009c03388670036112c02e802f191100c6006802700ce219c648400d803a009c00d8055007e0034020840316a648ac1e88fc1230611bc2de812d00e200f4754400d801a007400d8031006e00e42c6917d199610bc66c933119f900e6018803f001a33da01bc031007e003400e840908aa33da018c03f003a00c42048455198e0074013806708aa00fc04c80388063016401f801d004e019c04c80550076171c0188037007300246fe403781323b643f78e02806300ec013801d00ce02642c6917d006e310400e802700ce0264022801b0062310a01bc01d08aa0fb42c6917d0076016400d844b00aa01740a3803700ca0f1423988090072292466e40658076171c02c80550fde333a01dc059007e009c00e806710ce026400d806508aa0fb4664801d004e019c04c801b00763cec03b88031c36217c028407780aa051c23980391a01019632980651c2a3c0476b871b0305016601f800d004e0074033886700aa01dc2d285931e6a0ecc0328bd9037607240448059161100fe02a8571003a009c00d803f08063d541378071086a194c1bc4071801a32a201fc05502f2003400e802700ce026400d844b00ba00fc2788c4d188210d432985cd076a00ec40787e510761fec01483c926c6314201fc0550ae213c40068027003a019c433814700e216948c18f3507da0ecc144803f199101c603d8055028e15c4278800d1a0a01c4667407b80aa051c0bc84f1001a006c2258029107620bc9438761199501a66608cc9245e333a008cc43189648bc628400d80d200740138067002201540d58077050a219c006807f059e0c847b9807a80ff4a7c1bf807b90d60eb2034c799003900f601e90a080cf028402a405f87da42bc67c4057a35a0b8c18c82d480ab31bc02a8027003a488c7b385a7002232ac1b58c9d193e053c61e405598de4c7c00e405380a620440144053905a215c4bb880b1179009e0138c02805f13c421783b50ca64254465402b8b2a0072014c4f12295008e2018022804f02140458c6e8047011c240805280431854917401b802232aa00bd3110039005613e85c700aa01aa008c01d23e2008c00a92230022027a00ac017011a005c01380150046025c00b8e6900360084042802918fd008600b8021004d006e1fe91cb0c0a3f34333801b001e03ac4698a0f26c2015c37484c70c8e1b640694021802e025c01180a30cc600841fe8c7918f6460c641827f24f1008e011801100fe0254011807b0053005c03480268047005c0118a0d004601ec00b8029005e00ac2d380671cc2021c02f845b19720fb475f402f805e005a014c017004f021401340238052474401180168147021400b402980f6005c046933300520fc497c407b80f61e6404fc01700ce01dc31f80170046025e20a8016811f17446024017802e022e8e8801c81132f640e28a3480db01cc32b801100c20a4c2fc867900da21ac0e340698022012c2cc801110d64814034407b8f32004200bc01d180631bc00a808b0132326a00ac01500fe005400891d100f600540088089009221ac902840918e601a400b40898112005203dc07b002a01fe047801080f7005404b801500f602240088c3900fe21ac902879900d101ee03d8015012f004404ac5a7009501ee00a801100f6023e2c6804a80f70054008807b012a023c8c88028812b01ec00a801107ae02240428087009221ac204806918e101ee00a801100f60224047c04907da0ff466a8c75215e334a044c0110b32012a03dc0150022195c1eb8049009621ac204859900d2025403082930162013c33c818116ca184c17d80f6807310c404783c680434ccc1f69134802f022c6574015993a32a400a8087002a025c00b8021196201ec014c08518e900860148c3f0f3232e48cc88050f560082014c07b22e9005e0448016802b30f404f801d002a163477588731946329c2e28028802b027c6018039002a31ba01cc0390143022c64d409f987a007401c809d013e022c8e88c6e813f32dc65a809f23a231c204fcf6d215d02767dd801c8073007404b8c0308b216347dd845908ae0fb401c8c4319a63354857809a807330f47dd845908ae0fb443380610072026e2d38c6e807300e4223845908620ed402e87990b4a4c741e487fb1002201c79e83df0bf6013c14986510fca328c23984f1028e428467d4097a40a0072049cc6d191e32640a3847301250256602808b17fd024e7cc808f90664282046c08518e50226011841480d3195c044806880bf017c65a408983022d94505911081074b54122829280f3195c0308079052501fe0458c3e80f314b4025406d840e0a4a034c65713ba108433c4065a63a029a02fc0871819015e1ff853480ab3c9c05540538bb6104a028c5cd12ed013e20f9364809b1894008404b88b20042024c457002101160258c4280870384917403f893a2f6201ec95912ed00c62178fe8805f021c00b402d8a52103c291402b810e32ea013c08718e1008e002807b0031008621c811c800b001474c401d800a328200cc0051d19005e0028cb280270014614400d85aa0134168400984f611cc0a981b0800b) (ReplayFast.packedGroup 6 0x9c0078009000600040028c6f0122002464d4005802a06140ab801f0fe100060048c9b001e00fc007800b0a7a001c654800119560024002828d00363294001809d002644943f88e39066e0be40068cad0e6a00444148055190a16f4939400d91f20072000c00f001610dc04e801300b6000464e8059003201aa005c09d1945000e04e801d001200140058c9d0006411c06440038006003c009801b001a30f40a88fa30f4e3cf452e8ca4801b002c64e801d017a32b2001c01d00163274001800e801702740078013003a006c003800b19ee33bc62684f10ab204fc1f6856b08b5002e00b800b013a003200bc0170041002e0108c3d001e004c00e801b02a23e8c3d38f3d194a29740054021987a0274007801319461e7c653400d801200140644003800e002400140018026328c00680210e42194c21b90770cde000442b40218036035a00cc42f076a006c00487a90f42217c9708e79196d0036835801c8007003465d4001886a000400192e0801b0244006401582f644dc0c28fe080270024362400f800a300a004c00f003a00248c88ca2801f327c0048ca3003a0014601800719521e642cc8ca706d6192c64e4009803a00146018007195200243d68c9d1eda34ea004c0071952007401380051806003c00491b7193e329c3258012801f009c0028c03029614f40a88c6f017e30f2004c005180600246428033000e32a413e8cab0872007400a91c7194e1ea43d6885f193a0144005cf35195900260038ca91956194c0028c030872016c00e802700c600240058c9d0046011c4358b5308060dac15b8cad194a36b46a5856b0e361cf4513846f0831002e00e8027000a300c0038ca91a760fb4165918322a24222004c01d000a300c0038ca923fe3cd473a8c9d195a163409b8d3a800f00140458c6f18060274651814b000a009c003800f1806008464e8035003a29fc22b83ed08b215ac0058cab00363294141800909e2212432c87990b4a0ff4308801880430094003400f811631bc64d80050122300a005c00f0039002601380090e1a196c0054009803600e40134007811631bc003800518020024003802d003a29fc22b8459001e325c2c687990b4a0ff46488dad192632640108c8a804b1afc00e401ba62a0072003c01d0f32007400380268033013c64f4007800e004e8f88c9c800f07cc002801318224c5400c8c9b001e099c0478271182a001c6048005001e3054607806324461efc63783af0702305c0708044800f17242fe83f10c62214c42887d1100e001c0fe40198026001498a8c0f1822018c22c804d14fe115c60a83fd0b4a302430a8043182d004e00991d10031004e8e88012803331bc13c814908ae0fb4199931519e9004e637814904f2116422b8fbb07da328c19985a524f23402008ccad004a3292007c799004e0bcc0318657240a012c71c886b0b1a166405880370cf1002e03182928013024464d4005800a007464d8011004e018404c8867001211648258285213a010465185870b3e058402b800f0106002c8b9807c801300246544011801232a400e80270f32004c341803b14fe219c04c91d108b20a1422b931518de1694902923307da36b425780111949004e01d801d0f32327400e845710ce026401380090026013464a8c4d19fa11642c6809b005e33da009c01d189e474498a805f18dd00368238c6e801300748f880051936027400e88670132328c64e8c85001230f2005c0750a6e044a002c09d0016328c654800518de00741c98721056621ac39a803c800b009c005801d1ece0014823914513de32741f68409190a42ac0968053194600ac92d8ca70b8a1c8430b8c3c801700140398c84800b0034005801b1f760012005c0270016003400d82b323ea327489a80808017002c00d82b3002607cc1d9826701c6329a009c0190812004a00cc00d00520064202801c8053006c159879901010036651801b001a32a2005c01b03e6002a006c01b03e60acc00690451939003600e886b056607cc00d801d001a31bc1c987210782173439a83af17621e641d9400d803a328c7b3801b03e60acc8228c9d006200a400640318566006c0f9828b00ea3d14007807d039e116200dc1f30062007473080271a8a00742cf819718ae30f409c82b318de0ebc00d80cf00f2099c2e1401b804e351400e859f032e32b461e8c571956006c0578ca4806300743cc803b193a00c4651842f240a327c65581a9194d00c600e803b193a009c179804b009213bc651856b07da18ac61e90b70b1a00c202cc035193901561908aff0225014e6338cef0b563132027ccad245e329a00ccfbb0031011639e8b1e8083412c84e81cf1f8500fe0488c6e807b0ebc5db403ba3e2007201cd1070eb60e345014011802242bc034403790d60604309804e806310240364029801200a2017c4f10ae2040a006c00d186100b60068c1e8053003460c4027801a3082009c00d0025006e39e84490aee154a006c09d1946007401380670132219c0068c3b005e0034013801d00ce219c00d844b00aa051c018840320162d4c91591831cfe11bc740857102f21c7c01490a7005900c6017800d004e0074033801b0896015402e8867262a32240a3886719223254278857100dd00be0068027003a019c433809900aa06ac287802f0b262d4c3cc8c3b1912))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29606 : (runProg 6 (evenMask 217) (s29606,get4 s29606 0) p29606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h85 h94 h102 h103 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5977 u4 4) u21 21) u68 68) u85 85)
  have u89 := (R (R (R (R Z5978 u4 4) u21 21) u68 68) u85 85)
  have u59 := (R (R (R (R Z5979 u4 4) u21 21) u68 68) u85 85)
  have u123 := (R (R (R (R Z5980 u4 4) u21 21) u68 68) u85 85)
  have good : Claims4 f s29606 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,Z4668,Z909,Z909⟩,⟨(R u108 Z1852 108),(R (R Z6717 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2621,Z7251,Z2621,Z2621⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3864,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1133,Z5106,Z1133,Z1133⟩,⟨(R u108 Z2145 108),(R (R Z6791 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7565,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z592,Z4218,Z592,Z592⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5254 u56 56) u120 120),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2311 101),(R (R Z6880 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3118 57),Z7845,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z749,Z4478,Z749,Z749⟩,⟨(R u91 Z1585 91),(R (R Z5648 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2458 u44 44),Z7013,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z4726,Z930,Z930⟩,⟨(R u101 Z1902 101),(R (R (R (R Z6735 u4 4) u21 21) u68 68) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2655,Z7299,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1184,Z5129,Z1184,Z1184⟩,⟨Z2170,(R (R (R (R Z6810 u4 4) u21 21) u68 68) u85 85),Z2170,Z2170⟩,⟨(R u57 Z2924 57),(R (R Z7622 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z660,Z4276,Z660,Z660⟩,⟨(R u91 Z1425 91),(R (R Z5378 u56 56) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2351,Z6911,Z2351,Z2351⟩,(R u30 Z3178 30)⟩,⟨⟨Z772,Z4522,Z772,Z772⟩,⟨Z1649,(R (R Z5704 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2476,Z7066,Z2476,Z2476⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z979 91),Z5066,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1962 37),(R (R Z6754 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2688,Z7401,Z2688,Z2688⟩⟩,⟨⟨Z492,Z4126,Z492,Z492⟩,⟨(R u8 Z1218 8),Z5155,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2253 108),(R (R Z6839 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2952 57),Z7665,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4346,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1501 30),Z5452,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2380 u102 102),Z6934,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u8 Z792 8),Z4564,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1712,(R (R Z5775 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2547,Z7112,Z2547,Z2547⟩,Z3437⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3817,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1030,(R (R Z5084 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u121 Z2093 121),(R (R Z6773 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2748 u85 85),Z7474,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z541 91),Z4168,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1353,(R (R Z5179 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u108 Z2269 108),(R (R Z6858 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3074 u59 59),Z7772,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z706,Z4424,Z706,Z706⟩,⟨(R u30 Z1518 30),(R (R Z5568 u56 56) u120 120),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2429 u103 103),Z6976,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3267⟩,⟨⟨Z826,Z4618,Z826,Z826⟩,⟨Z1799,(R (R Z5849 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2580,Z7165,Z2580,Z2580⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z916,(R (R Z4680 u56 56) u120 120),Z916,Z916⟩,⟨(R u108 Z1861 108),(R (R Z6722 u4 4) u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2630,Z7268,Z2630,Z2630⟩⟩,⟨⟨(R u8 Z357 8),Z3880,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R Z5111 u56 56) u120 120),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2152,(R (R Z6796 u4 4) u68 68),Z2152,Z2152⟩,⟨(R Z2829 u56 56),(R (R Z7575 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4238 u56 56) u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1397 27),(R (R Z5299 u56 56) u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),Z6886,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z754,Z4488,Z754,Z754⟩,⟨(R u91 Z1592 91),Z5661,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2464,Z7024,Z2464,Z2464⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z4732,Z934,Z934⟩,⟨(R u37 Z1907 37),(R (R Z6740 u4 4) u68 68),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2662,Z7312,Z2662,Z2662⟩⟩,⟨⟨(R Z455 u89 89),Z4096,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1196 u85 85),Z5135,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2197 108),(R (R (R (R Z6815 u4 4) u21 21) u68 68) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2932 121),(R (R Z7626 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,Z4284,Z669,Z669⟩,⟨(R u91 Z1429 91),(R (R Z5408 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2355,Z6915,Z2355,Z2355⟩,Z3195⟩,⟨⟨Z776,Z4530,Z776,Z776⟩,⟨(R Z1653 u94 94),(R (R Z5728 u56 56) u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u108 Z2480 108),Z7083,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z996,Z5071,Z996,Z996⟩,⟨(R u37 Z1972 37),(R (R Z6759 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2695 u120 120),(R (R Z7418 u21 21) u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z501,Z4134,Z501,Z501⟩,⟨Z1238,Z5162,Z1238,Z1238⟩,⟨(R u108 Z2257 108),(R (R Z6844 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2973 121),Z7737,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4360,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1505 30),Z5470,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2389,Z6940,Z2389,Z2389⟩,Z3246⟩,⟨⟨(R u8 Z797 8),(R (R Z4576 u56 56) u120 120),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1735,(R (R Z5785 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2557,Z7116,Z2557,Z2557⟩,Z3446⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3824,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1039 u68 68),Z5089,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u121 Z2106 121),(R (R Z6777 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2774 u56 56),Z7483,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4178,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1357 u89 89),(R (R Z5183 u56 56) u120 120),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2273 108),(R (R Z6862 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3092 108),Z7787,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z715,Z4434,Z715,Z715⟩,⟨(R u30 Z1526 30),Z5591,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R Z2434 u103 103),Z6993,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3274⟩,⟨⟨(R u1 Z833 1),(R (R Z4636 u56 56) u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1814 u103 103),(R (R Z5858 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2585,Z7182,Z2585,Z2585⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R Z4696 u56 56) u120 120),Z922,Z922⟩,⟨(R u37 Z1876 37),(R (R Z6727 u4 4) u68 68),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2642 u123 123),Z7280,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u8 Z367 8),Z3890,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1148,Z5115,Z1148,Z1148⟩,⟨(R u108 Z2157 108),(R (R Z6801 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2850,(R (R Z7593 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z618,Z4248,Z618,Z618⟩,⟨(R u27 Z1401 27),Z5317,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2335,Z6895,Z2335,Z2335⟩,(R u121 Z3149 121)⟩,⟨⟨Z759,Z4504,Z759,Z759⟩,⟨Z1606,(R (R Z5683 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u108 Z2468 108),Z7029,(R u108 Z2468 108),(R u108 Z2468 108)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z945 27),(R (R Z5008 u56 56) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1911 37),(R (R Z6745 u4 4) u68 68),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2670 u56 56),Z7335,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z475,(R (R Z4108 u56 56) u120 120),Z475,Z475⟩,⟨(R Z1200 u85 85),Z5146,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2205 108),(R (R Z6820 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2942 121),Z7649,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z673,(R (R Z4300 u56 56) u120 120),Z673,Z673⟩,⟨(R u30 Z1457 30),Z5431,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2362,Z6920,Z2362,Z2362⟩,(R Z3206 u94 94)⟩,⟨⟨Z780,Z4546,Z780,Z780⟩,⟨Z1657,Z5741,Z1657,Z1657⟩,⟨(R u121 Z2516 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1013 u4 4),Z5075,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R Z2032 u56 56),(R (R Z6763 u4 4) u68 68),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2700,Z7430,Z2700,Z2700⟩⟩,⟨⟨Z508,Z4144,Z508,Z508⟩,⟨(R (R Z1251 u72 72) u120 120),Z5169,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2261 108),(R (R Z6848 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2977 121),Z7755,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z689,Z4376,Z689,Z689⟩,⟨(R u30 Z1509 30),(R (R Z5490 u56 56) u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2404,(R (R Z6962 u21 21) u85 85),Z2404,Z2404⟩,Z3257⟩,⟨⟨Z809,Z4594,Z809,Z809⟩,⟨(R Z1761 u102 102),(R (R Z5819 u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2568,Z7135,Z2568,Z2568⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z3840,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u30 Z1106 30),Z5093,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2126,(R (R Z6781 u4 4) u68 68),Z2126,Z2126⟩,⟨Z2778,(R (R Z7493 u21 21) u85 85),Z2778,Z2778⟩⟩,⟨⟨Z565,Z4188,Z565,Z565⟩,⟨(R u27 Z1371 27),(R (R Z5188 u56 56) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2278 37),(R (R Z6872 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3096,Z7808,Z3096,Z3096⟩⟩,⟨⟨(R Z722 u94 94),Z4446,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1564 27),(R (R Z5604 u56 56) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2439,Z6998,Z2439,Z2439⟩,Z3283⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4650,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1821,(R (R Z5865 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2589,Z7205,Z2589,Z2589⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R (R Z4716 u56 56) u120 120),Z926,Z926⟩,⟨(R u37 Z1888 37),(R (R Z6731 u4 4) u68 68),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2647,Z7286,Z2647,Z2647⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z4064,(R u8 (R Z376 u4 4) 8),(R u8 (R Z376 u4 4) 8)⟩,⟨Z1180,Z5125,Z1180,Z1180⟩,⟨Z2161,(R (R Z6805 u4 4) u68 68),Z2161,Z2161⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7609 u21 21) u85 85),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z645,Z4266,Z645,Z645⟩,⟨(R u91 Z1421 91),(R (R Z5359 u56 56) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,Z6901,Z2342,Z2342⟩,Z3161⟩,⟨⟨Z765,Z4514,Z765,Z765⟩,⟨Z1631,Z5695,Z1631,Z1631⟩,⟨(R u108 Z2472 108),Z7038,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z970 91),(R (R Z5053 u56 56) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1915 37),(R (R Z6749 u4 4) u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2681,Z7383,Z2681,Z2681⟩⟩,⟨⟨Z484,Z4118,Z484,Z484⟩,⟨(R u8 Z1207 8),Z5151,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2222 u123 123),(R (R Z6825 u4 4) u68 68),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2948 57),Z7661,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u30 Z677 30),Z4312,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z5441,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨Z2374,Z6926,Z2374,Z2374⟩,(R Z3210 u94 94)⟩,⟨⟨(R u8 Z785 8),Z4554,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5749 u56 56) u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2532 121),(R (R Z7106 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3432⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3811,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1019,Z5080,Z1019,Z1019⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z6767 u4 4) u68 68),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u101 Z2732 101),Z7451,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨(R u30 Z1324 30),Z5175,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2265 108),(R (R Z6853 u4 4) u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2981 121),Z7762,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z699,Z4394,Z699,Z699⟩,⟨(R u30 Z1513 30),(R (R Z5503 u56 56) u120 120),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2418,(R (R Z6968 u21 21) u85 85),Z2418,Z2418⟩,(R Z3262 u123 123)⟩,⟨⟨Z819,(R (R Z4606 u56 56) u120 120),Z819,Z819⟩,⟨Z1773,(R (R Z5839 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2574,Z7149,Z2574,Z2574⟩,Z3539⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3860,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u30 Z1112 30),Z5099,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2140 u44 44),(R (R Z6787 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7527,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z588 u44 44),Z4202,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),Z5192,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),(R (R Z6876 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3105,Z7834,Z3105,Z3105⟩⟩,⟨⟨Z733,Z4466,Z733,Z733⟩,⟨(R u27 Z1571 27),(R (R Z5634 u56 56) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2449,Z7008,Z2449,Z2449⟩,Z3294⟩,⟨⟨Z898,(R (R Z4660 u56 56) u120 120),Z898,Z898⟩,⟨(R u108 Z1846 108),(R (R Z6713 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2593,Z7211,Z2593,Z2593⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,Z4670,Z910,Z910⟩,⟨(R u108 Z1855 108),(R (R (R (R Z6718 u4 4) u21 21) u68 68) u85 85),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2623,Z7252,Z2623,Z2623⟩⟩,⟨⟨(R Z352 u103 103),Z3866,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1134,Z5107,Z1134,Z1134⟩,⟨(R u108 Z2147 108),(R (R Z6792 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2806,(R (R Z7569 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u108 Z595 108),Z4222,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1394,Z5256,Z1394,Z1394⟩,⟨(R u101 Z2313 101),(R (R Z6881 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),Z7847,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z751,Z4480,Z751,Z751⟩,⟨(R u91 Z1586 91),(R (R Z5649 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2461 u44 44),Z7014,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z4728,Z931,Z931⟩,⟨(R u101 Z1903 101),(R (R Z6736 u4 4) u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2656,Z7301,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z441 65),Z4082,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1193,Z5131,Z1193,Z1193⟩,⟨(R (R Z2191 u44 44) u59 59),(R (R (R (R Z6812 u4 4) u21 21) u68 68) u85 85),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R u57 Z2926 57),(R (R Z7623 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z665,Z4278,Z665,Z665⟩,⟨(R u91 Z1426 91),(R (R Z5399 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2352,Z6912,Z2352,Z2352⟩,Z3186⟩,⟨⟨Z773,Z4524,Z773,Z773⟩,⟨Z1650,Z5705,Z1650,Z1650⟩,⟨Z2477,Z7072,Z2477,Z2477⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z5067,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),(R (R Z6755 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2689,Z7407,Z2689,Z2689⟩⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,⟨Z1228,Z5156,Z1228,Z1228⟩,⟨(R u108 Z2254 108),(R (R Z6840 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2953 57),Z7674,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z682,Z4348,Z682,Z682⟩,⟨(R u30 Z1502 30),Z5454,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2381 u102 102),Z6936,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3239⟩,⟨⟨(R u8 Z794 8),Z4566,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1726,Z5777,Z1726,Z1726⟩,⟨Z2551,Z7113,Z2551,Z2551⟩,Z3441⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3818,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1033,Z5085,Z1033,Z1033⟩,⟨(R u121 Z2096 121),(R (R Z6774 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2753,Z7475,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z544 91),Z4172,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1354 u89 89) u94 94),Z5180,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u108 Z2270 108),(R (R Z6859 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7774,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z708,Z4428,Z708,Z708⟩,⟨(R u30 Z1519 30),(R (R Z5583 u56 56) u120 120),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2430 u103 103),Z6978,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3268⟩,⟨⟨(R Z827 u72 72),Z4620,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1801,Z5850,Z1801,Z1801⟩,⟨Z2581,Z7167,Z2581,Z2581⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z918,Z4684,Z918,Z918⟩,⟨(R Z1867 u68 68),(R (R Z6723 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2632,Z7270,Z2632,Z2632⟩⟩,⟨⟨(R u8 Z361 8),Z3881,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5112,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2154 108),(R (R Z6797 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2830 u56 56),(R (R Z7576 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4240 u56 56) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1398 27),Z5301,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),(R (R Z6888 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z755,Z4492,Z755,Z755⟩,⟨(R u91 Z1596 91),(R (R Z5668 u56 56) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2465,Z7025,Z2465,Z2465⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z4905,Z935,Z935⟩,⟨(R u37 Z1908 37),(R (R Z6742 u4 4) u68 68),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2663,(R (R Z7322 u21 21) u85 85),Z2663,Z2663⟩⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,⟨(R Z1197 u85 85),Z5136,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2198 108),(R (R (R (R Z6816 u4 4) u21 21) u68 68) u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2933 121),(R (R Z7627 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z4286,Z670,Z670⟩,⟨(R u91 Z1430 91),(R (R Z5412 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2358,Z6916,Z2358,Z2358⟩,Z3196⟩,⟨⟨Z777,(R (R Z4538 u56 56) u120 120),Z777,Z777⟩,⟨(R Z1654 u94 94),(R (R Z5734 u56 56) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2481,Z7085,Z2481,Z2481⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3776,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1002,Z5072,Z1002,Z1002⟩,⟨(R u37 Z1974 37),(R (R Z6760 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2696 u120 120),(R (R Z7419 u21 21) u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z504,Z4136,Z504,Z504⟩,⟨(R Z1248 u72 72),Z5163,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2258 108),(R (R Z6845 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2974 121),Z7744,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z686,Z4364,Z686,Z686⟩,⟨(R u30 Z1506 30),Z5472,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2392,Z6941,Z2392,Z2392⟩,Z3247⟩,⟨⟨Z804,Z4582,Z804,Z804⟩,⟨Z1737,(R (R Z5803 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2558,Z7129,Z2558,Z2558⟩,Z3449⟩⟩,⟨⟨⟨Z272,Z3830,Z272,Z272⟩,⟨(R Z1040 u68 68),Z5090,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u121 Z2109 121),(R (R Z6778 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2775 u56 56),Z7488,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4180,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1358 u89 89) u94 94),Z5184,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u108 Z2274 108),(R (R Z6869 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3093,Z7789,Z3093,Z3093⟩⟩,⟨⟨(R Z718 u94 94),Z4438,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1553,(R (R Z5594 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2435,Z6995,Z2435,Z2435⟩,Z3276⟩,⟨⟨(R u1 Z840 1),Z4640,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1817 u103 103),(R (R Z5859 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2586,Z7196,Z2586,Z2586⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R (R Z4710 u56 56) u120 120),Z923,Z923⟩,⟨(R u37 Z1879 37),(R (R Z6728 u4 4) u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2644 u123 123),Z7282,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u8 Z368 8),Z3891,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1157,Z5116,Z1157,Z1157⟩,⟨(R u108 Z2158 108),(R (R Z6802 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7594 u21 21) u85 85),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z621,Z4250,Z621,Z621⟩,⟨(R u27 Z1402 27),(R (R Z5323 u56 56) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2336,Z6897,Z2336,Z2336⟩,(R u121 Z3150 121)⟩,⟨⟨Z760,Z4508,Z760,Z760⟩,⟨(R u30 Z1620 30),(R (R Z5689 u56 56) u120 120),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2469,Z7030,Z2469,Z2469⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z954 27),(R (R Z5038 u56 56) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1912 37),(R (R Z6746 u4 4) u68 68),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2675,Z7356,Z2675,Z2675⟩⟩,⟨⟨Z478,Z4110,Z478,Z478⟩,⟨Z1201,Z5148,Z1201,Z1201⟩,⟨Z2207,(R (R Z6821 u4 4) u68 68),Z2207,Z2207⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7650,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u30 Z674 30),Z4304,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R (R Z1473 u21 21) u25 25),Z5432,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2367,Z6922,Z2367,Z2367⟩,(R Z3207 u94 94)⟩,⟨⟨(R u8 Z782 8),Z4548,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1658 u94 94),(R (R Z5743 u56 56) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2519 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1014 u4 4),Z5076,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z6764 u4 4) u68 68),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u37 Z2703 37),Z7432,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z509,Z4146,Z509,Z509⟩,⟨(R (R Z1252 u72 72) u120 120),Z5171,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2262 108),(R (R Z6850 u4 4) u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2978 121),Z7756,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4380,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1510 30),Z5493,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2406,(R (R Z6965 u21 21) u85 85),Z2406,Z2406⟩,(R Z3258 u123 123)⟩,⟨⟨Z813,Z4596,Z813,Z813⟩,⟨Z1762,(R (R Z5824 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2570,Z7137,Z2570,Z2570⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z3854,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1108,Z5095,Z1108,Z1108⟩,⟨Z2135,(R (R Z6783 u4 4) u68 68),Z2135,Z2135⟩,⟨(R Z2779 u56 56),(R (R Z7498 u21 21) u85 85),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z566,Z4190,Z566,Z566⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z5189 u56 56) u120 120),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2285 37),(R (R Z6873 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3097 108),Z7809,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4454 u56 56) u120 120),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1565 27),Z5606,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2443,Z7000,Z2443,Z2443⟩,(R Z3288 u56 56)⟩,⟨⟨Z883,Z4652,Z883,Z883⟩,⟨Z1824,(R (R Z5869 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2590,Z7207,Z2590,Z2590⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R (R Z4718 u56 56) u120 120),Z927,Z927⟩,⟨(R u101 Z1898 101),(R (R Z6732 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2649,Z7289,Z2649,Z2649⟩⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,⟨Z1181,Z5126,Z1181,Z1181⟩,⟨Z2162,(R (R (R (R Z6806 u4 4) u21 21) u68 68) u85 85),Z2162,Z2162⟩,⟨(R Z2858 u103 103),(R (R Z7610 u21 21) u85 85),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z647,Z4270,Z647,Z647⟩,⟨(R u91 Z1422 91),Z5361,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,Z6902,Z2345,Z2345⟩,Z3172⟩,⟨⟨Z768,Z4516,Z768,Z768⟩,⟨Z1640,(R (R Z5698 u56 56) u120 120),Z1640,Z1640⟩,⟨(R u108 Z2473 108),Z7047,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z971 91),Z5059,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R (R Z6750 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2682,Z7384,Z2682,Z2682⟩⟩,⟨⟨Z485,Z4120,Z485,Z485⟩,⟨(R u8 Z1209 8),Z5152,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2250 108),(R (R Z6826 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2949 57),Z7662,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z678,Z4318,Z678,Z678⟩,⟨(R (R Z1496 u89 89) u94 94),Z5443,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R Z2376 u102 102),Z6927,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3211⟩,⟨⟨(R u8 Z786 8),Z4556,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5757 u56 56) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2537,Z7108,Z2537,Z2537⟩,Z3433⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3813,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1022,Z5081,Z1022,Z1022⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z6769 u4 4) u68 68),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u101 Z2734 101),Z7464,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z518 27),Z4158,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1331 u25 25),Z5176,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2266 108),(R (R Z6854 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2982 121),Z7765,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z701,(R (R Z4406 u56 56) u120 120),Z701,Z701⟩,⟨(R u30 Z1514 30),(R (R Z5504 u56 56) u120 120),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2420,Z6972,Z2420,Z2420⟩,(R Z3263 u123 123)⟩,⟨⟨Z822,(R (R Z4608 u56 56) u120 120),Z822,Z822⟩,⟨Z1786,Z5841,Z1786,Z1786⟩,⟨Z2577,Z7150,Z2577,Z2577⟩,Z3563⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3861,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u30 Z1113 30),Z5100,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2141 u44 44),(R (R Z6788 u4 4) u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7540,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4208,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1387 91),Z5214,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),(R (R Z6877 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3106 57),Z7835,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z737,Z4468,Z737,Z737⟩,⟨(R u27 Z1572 27),Z5636,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2450,Z7010,Z2450,Z2450⟩,Z3296⟩,⟨⟨Z904,Z4662,Z904,Z904⟩,⟨Z1847,(R (R Z6714 u4 4) u68 68),Z1847,Z1847⟩,⟨Z2594,Z7214,Z2594,Z2594⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,Z4672,Z913,Z913⟩,⟨Z1856,(R (R Z6719 u4 4) u68 68),Z1856,Z1856⟩,⟨Z2626,Z7253,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z355 8),Z3868,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1137,Z5108,Z1137,Z1137⟩,⟨Z2148,(R (R (R (R Z6793 u4 4) u21 21) u68 68) u85 85),Z2148,Z2148⟩,⟨Z2824,(R (R Z7570 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u108 Z598 108),Z4226,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1395 27),(R (R Z5273 u56 56) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),(R (R Z6882 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),Z7850,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z752,Z4482,Z752,Z752⟩,⟨(R u91 Z1590 91),Z5656,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2462 108),Z7022,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z4730,Z932,Z932⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6738 u4 4) u68 68),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2657,Z7303,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1194,Z5132,Z1194,Z1194⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R (R (R Z6813 u4 4) u21 21) u68 68) u85 85),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7624 u21 21) u85 85),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z666,Z4280,Z666,Z666⟩,⟨(R u91 Z1427 91),Z5401,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2353,Z6913,Z2353,Z2353⟩,Z3187⟩,⟨⟨Z774,Z4526,Z774,Z774⟩,⟨Z1651,Z5710,Z1651,Z1651⟩,⟨(R u108 Z2478 108),Z7074,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z982 91),(R (R Z5069 u56 56) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1970 37),(R (R Z6756 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2693,Z7408,Z2693,Z2693⟩⟩,⟨⟨Z498,Z4130,Z498,Z498⟩,⟨Z1229,Z5159,Z1229,Z1229⟩,⟨(R u108 Z2255 108),(R (R Z6842 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2954 57),Z7676,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4354 u56 56) u120 120),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1503 30),Z5462,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2382,Z6937,Z2382,Z2382⟩,Z3240⟩,⟨⟨(R u8 Z795 8),Z4570,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1733,(R (R Z5779 u56 56) u120 120),Z1733,Z1733⟩,⟨Z2553,Z7114,Z2553,Z2553⟩,Z3443⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3822,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1036 u68 68),Z5086,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u121 Z2100 121),(R (R Z6775 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2758,Z7476,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4174 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1355 u89 89) u94 94),Z5181,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u108 Z2271 108),(R (R Z6860 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3076 u44 44) u59 59),Z7775,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z710,Z4430,Z710,Z710⟩,⟨(R u30 Z1520 30),Z5587,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2432 u103 103),Z6979,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3270⟩,⟨⟨(R Z828 u72 72),Z4630,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1812 u103 103),(R (R Z5853 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2583,Z7173,Z2583,Z2583⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z920,Z4686,Z920,Z920⟩,⟨(R u37 Z1873 37),(R (R Z6725 u4 4) u68 68),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2639,Z7278,Z2639,Z2639⟩⟩,⟨⟨(R u8 Z362 8),Z3883,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5113,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u108 Z2155 108),(R (R Z6798 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2831 u56 56),(R (R Z7589 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u108 Z610 108),Z4242,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1399 27),(R (R Z5307 u56 56) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,Z6891,Z2325,Z2325⟩,(R u121 Z3143 121)⟩,⟨⟨Z757,(R (R Z4498 u56 56) u120 120),Z757,Z757⟩,⟨(R u91 Z1597 91),Z5670,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2466 108),Z7026,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z4906,Z936,Z936⟩,⟨(R u37 Z1909 37),(R (R Z6743 u4 4) u68 68),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2667,(R (R Z7324 u21 21) u85 85),Z2667,Z2667⟩⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,⟨(R Z1198 u85 85),Z5137,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2201 108),(R (R (R (R Z6817 u4 4) u21 21) u68 68) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2939 121),Z7643,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z671,Z4288,Z671,Z671⟩,⟨Z1446,(R (R Z5413 u56 56) u120 120),Z1446,Z1446⟩,⟨Z2359,Z6917,Z2359,Z2359⟩,Z3198⟩,⟨⟨Z778,(R (R Z4540 u56 56) u120 120),Z778,Z778⟩,⟨(R Z1655 u94 94),Z5736,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2485,Z7091,Z2485,Z2485⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3784,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1011,Z5073,Z1011,Z1011⟩,⟨Z2011,(R (R Z6761 u4 4) u68 68),Z2011,Z2011⟩,⟨(R Z2698 u120 120),Z7424,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,⟨(R Z1249 u120 120),Z5165,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2259 108),(R (R Z6846 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2975 121),Z7745,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4366,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1507 30),Z5481,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2401,Z6942,Z2401,Z2401⟩,Z3251⟩,⟨⟨Z806,Z4584,Z806,Z806⟩,⟨(R Z1759 u102 102),(R (R Z5812 u56 56) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2560,Z7133,Z2560,Z2560⟩,Z3460⟩⟩,⟨⟨⟨Z290,Z3833,Z290,Z290⟩,⟨(R Z1041 u68 68),Z5091,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2112,(R (R Z6779 u4 4) u68 68),Z2112,Z2112⟩,⟨(R Z2776 u56 56),(R (R Z7489 u21 21) u85 85),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4182,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1364 27),Z5185,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2275 108),(R (R Z6870 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3094 108),Z7804,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z720 u94 94),Z4442,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1554 27),Z5596,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2437,Z6996,Z2437,Z2437⟩,Z3277⟩,⟨⟨(R u65 Z859 65),Z4642,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1818,Z5860,Z1818,Z1818⟩,⟨Z2587,Z7197,Z2587,Z2587⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R (R Z4712 u56 56) u120 120),Z924,Z924⟩,⟨(R u37 Z1880 37),(R (R Z6729 u4 4) u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2645 u123 123),Z7283,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u8 Z369 8),Z4056,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1158,Z5117,Z1158,Z1158⟩,⟨(R u108 Z2159 108),(R (R Z6803 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7606 u21 21) u85 85),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z640,Z4252,Z640,Z640⟩,⟨(R u27 Z1403 27),(R (R Z5348 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2339,Z6898,Z2339,Z2339⟩,Z3155⟩,⟨⟨Z761,Z4510,Z761,Z761⟩,⟨(R u30 Z1621 30),Z5691,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2470,Z7031,Z2470,Z2470⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z964 91),(R (R Z5043 u56 56) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1913 37),(R (R Z6747 u4 4) u68 68),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2676,Z7358,Z2676,Z2676⟩⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,⟨Z1202,Z5149,Z1202,Z1202⟩,⟨Z2211,(R (R Z6823 u4 4) u68 68),Z2211,Z2211⟩,⟨Z2946,Z7652,Z2946,Z2946⟩⟩,⟨⟨Z675,Z4308,Z675,Z675⟩,⟨Z1489,Z5433,Z1489,Z1489⟩,⟨Z2368,Z6923,Z2368,Z2368⟩,(R Z3208 u94 94)⟩,⟨⟨Z783,Z4550,Z783,Z783⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5747 u56 56) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2525 121),(R (R Z7099 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1015 u4 4),Z5077,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z6765 u4 4) u68 68),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u37 Z2714 37),Z7447,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z510,Z4152,Z510,Z510⟩,⟨(R (R Z1253 u72 72) u120 120),Z5172,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2263 108),(R (R Z6851 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2979 121),Z7758,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4382,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1511 30),(R (R Z5495 u56 56) u120 120),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2407,(R (R Z6966 u21 21) u85 85),Z2407,Z2407⟩,(R Z3259 u123 123)⟩,⟨⟨Z815,Z4598,Z815,Z815⟩,⟨(R Z1763 u102 102),Z5826,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2571,Z7144,Z2571,Z2571⟩,Z3508⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z3858,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u30 Z1109 30),Z5096,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2137,(R (R Z6784 u4 4) u68 68),Z2137,Z2137⟩,⟨Z2784,Z7525,Z2784,Z2784⟩⟩,⟨⟨Z577,Z4192,Z577,Z577⟩,⟨(R u91 Z1379 91),Z5190,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2287 37),(R (R Z6874 u4 4) u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u108 Z3098 108),Z7810,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z724,(R (R Z4456 u56 56) u120 120),Z724,Z724⟩,⟨(R u27 Z1566 27),(R (R Z5613 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2444,Z7001,Z2444,Z2444⟩,Z3291⟩,⟨⟨Z894,(R (R Z4657 u56 56) u120 120),Z894,Z894⟩,⟨Z1830,(R (R Z5870 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2591,Z7209,Z2591,Z2591⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R (R Z4720 u56 56) u120 120),Z928,Z928⟩,⟨(R u101 Z1899 101),(R (R Z6733 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2650,(R (R Z7294 u21 21) u85 85),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1182,Z5127,Z1182,Z1182⟩,⟨Z2163,(R (R (R (R Z6808 u4 4) u21 21) u68 68) u85 85),Z2163,Z2163⟩,⟨(R u57 Z2915 57),(R (R Z7611 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z648,Z4272,Z648,Z648⟩,⟨(R u91 Z1423 91),Z5366,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,Z6905,Z2348,Z2348⟩,(R u30 Z3173 30)⟩,⟨⟨Z770,Z4518,Z770,Z770⟩,⟨Z1641,(R (R Z5702 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u108 Z2474 108),Z7049,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z973 91),Z5063,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z6751 u4 4) u21 21) u68 68) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2683,Z7385,Z2683,Z2683⟩⟩,⟨⟨Z488,Z4122,Z488,Z488⟩,⟨(R u8 Z1213 8),(R (R Z5153 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2251 108),(R (R Z6827 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2950 57),Z7663,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4324,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z5444,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨(R Z2377 u102 102),Z6928,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3219⟩,⟨⟨(R u8 Z788 8),Z4558,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5770 u56 56) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2541,Z7109,Z2541,Z2541⟩,Z3434⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3814,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1026,Z5082,Z1026,Z1026⟩,⟨(R u57 Z2067 57),(R (R Z6770 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2738 101),Z7465,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z522 27),Z4162,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1347,Z5177,Z1347,Z1347⟩,⟨(R u108 Z2267 108),(R (R Z6855 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3052,Z7767,Z3052,Z3052⟩⟩,⟨⟨Z702,(R (R Z4408 u56 56) u120 120),Z702,Z702⟩,⟨(R u30 Z1515 30),(R (R Z5505 u56 56) u120 120),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2421,Z6973,Z2421,Z2421⟩,Z3264⟩,⟨⟨(R Z824 u72 72),Z4614,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1787,(R (R Z5847 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2578,Z7159,Z2578,Z2578⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3862,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1114,Z5103,Z1114,Z1114⟩,⟨(R Z2143 u44 44),(R (R Z6789 u4 4) u68 68),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7553,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4212,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1388 91),Z5215,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),(R (R Z6878 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3111 57),Z7836,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z739,Z4472,Z739,Z739⟩,⟨(R u91 Z1580 91),Z5637,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2451,Z7011,Z2451,Z2451⟩,Z3297⟩,⟨⟨Z906,Z4664,Z906,Z906⟩,⟨(R u108 Z1849 108),(R (R Z6715 u4 4) u68 68),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2600,(R (R Z7222 u21 21) u85 85),Z2600,Z2600⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z914,(R (R Z4678 u56 56) u120 120),Z914,Z914⟩,⟨(R u108 Z1858 108),(R (R Z6721 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2627,Z7266,Z2627,Z2627⟩⟩,⟨⟨(R u8 Z356 8),Z3875,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1140,Z5109,Z1140,Z1140⟩,⟨Z2150,(R (R Z6794 u4 4) u68 68),Z2150,Z2150⟩,⟨(R Z2827 u56 56),(R (R Z7572 u21 21) u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z603,Z4234,Z603,Z603⟩,⟨(R u27 Z1396 27),(R (R Z5294 u56 56) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z6885,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z753,Z4486,Z753,Z753⟩,⟨(R u91 Z1591 91),(R (R Z5659 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2463,Z7023,Z2463,Z2463⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z4731,Z933,Z933⟩,⟨(R u37 Z1906 37),(R (R Z6739 u4 4) u68 68),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2661,Z7304,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z450 65),Z4094,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1195 u85 85),(R (R Z5134 u56 56) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R (R (R Z6814 u4 4) u21 21) u68 68) u85 85),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2931 121),(R (R Z7625 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z668,Z4282,Z668,Z668⟩,⟨(R u91 Z1428 91),(R (R Z5404 u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2354,Z6914,Z2354,Z2354⟩,Z3192⟩,⟨⟨Z775,Z4528,Z775,Z775⟩,⟨Z1652,(R (R Z5713 u56 56) u120 120),Z1652,Z1652⟩,⟨(R u108 Z2479 108),Z7078,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,Z5070,Z985,Z985⟩,⟨(R u37 Z1971 37),(R (R Z6758 u4 4) u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2694 u120 120),(R (R Z7411 u21 21) u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z499,Z4132,Z499,Z499⟩,⟨Z1232,(R (R Z5161 u56 56) u120 120),Z1232,Z1232⟩,⟨(R u108 Z2256 108),(R (R Z6843 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2956 57),Z7685,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z684,(R (R Z4356 u56 56) u120 120),Z684,Z684⟩,⟨(R u30 Z1504 30),(R (R Z5469 u56 56) u120 120),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2388,Z6938,Z2388,Z2388⟩,Z3245⟩,⟨⟨Z796,(R (R Z4574 u56 56) u120 120),Z796,Z796⟩,⟨Z1734,(R (R Z5783 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2554,Z7115,Z2554,Z2554⟩,Z3445⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R Z1038 u68 68),Z5088,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u121 Z2102 121),(R (R Z6776 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2771,Z7481,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4176 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1356 u89 89) u94 94),Z5182,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u108 Z2272 108),(R (R Z6861 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3077 u44 44) u59 59),Z7783,(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨Z712,Z4432,Z712,Z712⟩,⟨(R u30 Z1521 30),Z5588,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2433 u103 103),Z6980,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3271⟩,⟨⟨(R Z829 u72 72),(R (R Z4634 u56 56) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1813 u103 103),(R (R Z5857 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2584,Z7178,Z2584,Z2584⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R (R Z4694 u56 56) u120 120),Z921,Z921⟩,⟨(R u37 Z1875 37),(R (R Z6726 u4 4) u68 68),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2641 u123 123),Z7279,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u8 Z363 8),Z3885,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5114,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u108 Z2156 108),(R (R Z6800 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2845,(R (R Z7591 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨(R Z612 u68 68),Z4246,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1400 27),(R (R Z5309 u56 56) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,Z6892,Z2329,Z2329⟩,(R u121 Z3144 121)⟩,⟨⟨Z758,(R (R Z4500 u56 56) u120 120),Z758,Z758⟩,⟨(R u91 Z1598 91),(R (R Z5676 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2467 108),Z7027,(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z35,Z3743,Z35,Z35⟩,⟨(R u27 Z941 27),Z4914,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1910 37),(R (R Z6744 u4 4) u68 68),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2668 u56 56),(R (R Z7326 u21 21) u85 85),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z472,(R (R Z4106 u56 56) u120 120),Z472,Z472⟩,⟨Z1199,(R (R Z5144 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u108 Z2203 108),(R (R Z6819 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2940 121),Z7644,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z672,(R (R Z4298 u56 56) u120 120),Z672,Z672⟩,⟨(R u30 Z1450 30),(R (R Z5414 u56 56) u120 120),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2361,(R (R Z6919 u21 21) u85 85),Z2361,Z2361⟩,Z3201⟩,⟨⟨(R u8 Z779 8),Z4544,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1656 u94 94),(R (R Z5739 u56 56) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2490 57),Z7092,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3787,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1012 u4 4),Z5074,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u8 Z2029 8),(R (R Z6762 u4 4) u68 68),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2699 u120 120),Z7426,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z507,Z4140,Z507,Z507⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5168 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2260 108),(R (R Z6847 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2976 121),Z7754,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4368,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1508 30),Z5487,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2403,(R (R Z6959 u21 21) u85 85),Z2403,Z2403⟩,Z3252⟩,⟨⟨Z807,Z4586,Z807,Z807⟩,⟨(R Z1760 u102 102),(R (R Z5813 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2562,Z7134,Z2562,Z2562⟩,Z3463⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3835,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1095,Z5092,Z1095,Z1095⟩,⟨Z2117,(R (R (R (R Z6780 u4 4) u21 21) u68 68) u85 85),Z2117,Z2117⟩,⟨(R Z2777 u56 56),(R (R Z7492 u21 21) u85 85),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z560,Z4186,Z560,Z560⟩,⟨(R u27 Z1365 27),(R (R Z5187 u56 56) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2276,(R (R Z6871 u4 4) u68 68),Z2276,Z2276⟩,⟨(R u108 Z3095 108),Z7806,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R Z721 u94 94),Z4444,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1560 27),Z5601,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2438,Z6997,Z2438,Z2438⟩,Z3280⟩,⟨⟨(R u65 Z866 65),Z4646,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1819,(R (R Z5863 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2588,Z7198,Z2588,Z2588⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,(R (R Z4714 u56 56) u120 120),Z925,Z925⟩,⟨(R u37 Z1885 37),(R (R Z6730 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2646 u123 123),Z7285,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u8 Z373 8),Z4060,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1173,Z5120,Z1173,Z1173⟩,⟨Z2160,(R (R Z6804 u4 4) u68 68),Z2160,Z2160⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7607 u21 21) u85 85),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z643,Z4262,Z643,Z643⟩,⟨(R u27 Z1404 27),Z5356,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,Z6899,Z2341,Z2341⟩,Z3158⟩,⟨⟨Z764,Z4512,Z764,Z764⟩,⟨(R u30 Z1622 30),(R (R Z5694 u56 56) u120 120),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2471,Z7035,Z2471,Z2471⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3749,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z967 91),Z5045,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1914 37),(R (R Z6748 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2677,Z7375,Z2677,Z2677⟩⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,⟨(R u8 Z1204 8),Z5150,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2214,(R (R Z6824 u4 4) u68 68),Z2214,Z2214⟩,⟨(R u57 Z2947 57),Z7654,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z676,Z4310,Z676,Z676⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R Z5439 u56 56) u120 120),(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨Z2371,Z6924,Z2371,Z2371⟩,(R Z3209 u94 94)⟩,⟨⟨Z784,Z4552,Z784,Z784⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5748 u56 56) u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2529 121),(R (R Z7104 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,Z5079,Z1016,Z1016⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z6766 u4 4) u21 21) u68 68) u85 85),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u101 Z2729 101),Z7450,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z511,Z4154,Z511,Z511⟩,⟨Z1307,(R (R Z5174 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u108 Z2264 108),(R (R Z6852 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2980 121),Z7759,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z698,Z4386,Z698,Z698⟩,⟨(R u30 Z1512 30),(R (R Z5499 u56 56) u120 120),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2411,(R (R Z6967 u21 21) u85 85),Z2411,Z2411⟩,(R Z3260 u123 123)⟩,⟨⟨Z816,Z4600,Z816,Z816⟩,⟨Z1765,(R (R Z5834 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2573,Z7148,Z2573,Z2573⟩,Z3512⟩⟩,⟨⟨⟨Z300,Z3859,Z300,Z300⟩,⟨(R u30 Z1110 30),(R (R Z5098 u56 56) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2139 u44 44),(R (R Z6785 u4 4) u68 68),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2797,Z7526,Z2797,Z2797⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4200,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1380 91),Z5191,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2290 37),(R (R Z6875 u4 4) u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3100 u123 123),Z7814,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z728,Z4462,Z728,Z728⟩,⟨(R u27 Z1570 27),Z5615,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2445,Z7005,Z2445,Z2445⟩,Z3293⟩,⟨⟨Z896,(R (R Z4658 u56 56) u120 120),Z896,Z896⟩,⟨(R (R Z1842 u4 4) u44 44),(R (R Z5871 u56 56) u120 120),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2592,Z7210,Z2592,Z2592⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z4724,Z929,Z929⟩,⟨(R u101 Z1901 101),(R (R Z6734 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2651,Z7297,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1183,Z5128,Z1183,Z1183⟩,⟨Z2168,(R (R (R (R Z6809 u4 4) u21 21) u68 68) u85 85),Z2168,Z2168⟩,⟨(R u57 Z2917 57),(R (R Z7619 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z656,Z4274,Z656,Z656⟩,⟨(R u91 Z1424 91),Z5372,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2350,Z6909,Z2350,Z2350⟩,(R u30 Z3174 30)⟩,⟨⟨Z771,Z4520,Z771,Z771⟩,⟨Z1642,(R (R Z5703 u56 56) u120 120),Z1642,Z1642⟩,⟨Z2475,Z7051,Z2475,Z2475⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z5065,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1961 37),(R (R Z6752 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2687,Z7390,Z2687,Z2687⟩⟩,⟨⟨Z491,Z4124,Z491,Z491⟩,⟨(R u8 Z1215 8),Z5154,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2252 108),(R (R Z6828 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2951 57),Z7664,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z680,Z4344,Z680,Z680⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z5450 u56 56) u120 120),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2379 u102 102),(R (R Z6933 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3233 u59 59)⟩,⟨⟨(R u8 Z791 8),Z4562,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5773,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2544,Z7110,Z2544,Z2544⟩,Z3436⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1028,Z5083,Z1028,Z1028⟩,⟨(R u57 Z2070 57),(R (R Z6771 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u101 Z2740 101),Z7466,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z531 27),Z4164,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1349,Z5178,Z1349,Z1349⟩,⟨(R u108 Z2268 108),(R (R Z6857 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R (R Z3073 u44 44) u59 59),Z7771,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z704,Z4416,Z704,Z704⟩,⟨(R u30 Z1517 30),(R (R Z5538 u56 56) u120 120),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2427,Z6974,Z2427,Z2427⟩,Z3265⟩,⟨⟨(R Z825 u72 72),Z4616,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1788,(R (R Z5848 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2579,Z7161,Z2579,Z2579⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3863,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u30 Z1115 30),Z5105,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u108 Z2144 108),(R (R Z6790 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2804 u102 102),Z7558,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4214,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1390 91),Z5221,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),(R (R Z6879 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3112 57),Z7839,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z748,Z4474,Z748,Z748⟩,⟨(R u91 Z1584 91),(R (R Z5639 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2455,Z7012,Z2455,Z2455⟩,Z3300⟩,⟨⟨Z908,Z4666,Z908,Z908⟩,⟨Z1850,(R (R Z6716 u4 4) u68 68),Z1850,Z1850⟩,⟨(R Z2616 u59 59),Z7232,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29606 ok29606)
