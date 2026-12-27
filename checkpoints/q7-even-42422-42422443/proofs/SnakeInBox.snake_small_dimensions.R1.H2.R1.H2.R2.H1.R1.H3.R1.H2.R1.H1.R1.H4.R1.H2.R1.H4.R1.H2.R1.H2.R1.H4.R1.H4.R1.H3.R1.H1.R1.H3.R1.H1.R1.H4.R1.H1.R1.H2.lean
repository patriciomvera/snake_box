import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s17226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486529190285791756334) (lf 57349) (lf 57349)) (node (lf 12684992677) (lf 693635715065659412) (lf 12684992677) (lf 12684992677)) (lf 139103322218709) (lf 3342685)) (node (node (lf 1155211) (lf 1466382) (lf 1155211) (lf 1155211)) (node (lf 12416524441) (lf 87969520877600) (lf 12416524441) (lf 12416524441)) (lf 66527500509225) (lf 116553870237724)) (node (node (lf 720660063086346376) (lf 738665111585325064) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 990900778263347270) (lf 1581121) (lf 1581121)) (lf 113643749955258445950812216) (lf 954870335869190202)) (node (node (lf 123705863954585) (lf 76972793987084) (lf 123705863954585) (lf 123705863954585)) (lf 1827023) (lf 3326223) (lf 8412471985918548705304))) (node (node (node (lf 1335431) (lf 8265096218100487585864) (lf 1335431) (lf 1335431)) (node (lf 105564794618024) (lf 999880487445659668) (lf 105564794618024) (lf 105564794618024)) (lf 9371954918371161194702) (lf 3285391)) (node (node (lf 149535728975884) (lf 103366105989162) (lf 149535728975884) (lf 149535728975884)) (node (lf 35738222026797) (lf 12616957994) (lf 35738222026797) (lf 35738222026797)) (lf 13503584176538450182222) (lf 878300893987373086)) (node (node (lf 33537319477275) (lf 9127854088) (lf 33537319477275) (lf 33537319477275)) (lf 98531217821735768226848834) (lf 17114816731) (lf 1116999922857476160)) (node (node (lf 88253503491431971867082756) (lf 10334978062) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 134154714497172) (lf 3178789) (lf 864793387331960860))) (node (node (node (lf 10000343173) (lf 9150593983432754987092) (lf 10000343173) (lf 10000343173)) (node (lf 6936804533563976614036) (lf 122056126218266) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123710025212065) (lf 3539327)) (node (node (lf 83418980840616371454885892) (lf 12013387880) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115557187765) (lf 12617351228) (lf 106115557187765) (lf 106115557187765)) (lf 2056371) (lf 1026913083346157608)) (node (node (lf 51131384569877) (lf 666609719254876172) (lf 51131384569877) (lf 51131384569877)) (lf 745551) (lf 139104597278908) (lf 1144030866671910996)) (node (node (lf 15503515811) (lf 999889283538255886) (lf 15503515811) (lf 15503515811)) (lf 66526963769429) (lf 3424567) (lf 8412580081105698816040))) (node (node (node (lf 4899151881) (lf 9372081021903331885156) (lf 4899151881) (lf 4899151881)) (node (lf 2023591) (lf 87968178323488) (lf 2023591) (lf 2023591)) (lf 16376438948) (lf 1116999920173121560)) (node (node (lf 10671546503) (lf 81372987424776) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 1048664) (lf 4362592287) (lf 4362592287)) (lf 16712114357) (lf 1135001673426501676)) (node (node (lf 855771900802187414) (lf 76971719868428) (lf 855771900802187414) (lf 855771900802187414)) (lf 1925339) (lf 70926889590849) (lf 1135032463510175844)) (node (node (lf 32438613270563) (lf 1048590) (lf 32438613270563) (lf 32438613270563)) (lf 14967070931) (lf 3260743) (lf 9372080988917983051816)))) (node (node (node (node (lf 548871) (lf 9371981913024715604014) (lf 548871) (lf 548871)) (node (lf 103365704188044) (lf 90169885884436) (lf 103365704188044) (lf 103365704188044)) (lf 1135030266232520908) (lf 3318163)) (node (node (lf 81000834017453136196747268) (lf 12013371406) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33539064422427) (lf 108862657576996) (lf 33539064422427) (lf 33539064422427)) (lf 7449976939) (lf 123158389325852)) (node (node (lf 828750302635262088) (lf 74773770354696) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96718788228421268288241696) (lf 122053173428312) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136905708437688) (lf 1135009370007896122)) (node (node (lf 123156108132504) (lf 8191345237617185357836) (lf 123156108132504) (lf 123156108132504)) (lf 1843405) (lf 3227925) (lf 9150593950447406153752))) (node (node (node (lf 1597579) (lf 8412679177889687191624) (lf 1597579) (lf 1597579)) (node (lf 1532083) (lf 720660608680460314) (lf 1532083) (lf 1532083)) (lf 9371954918370892693662) (lf 3424627)) (node (node (lf 10403094675) (lf 12013371434) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504349) (lf 14898937898) (lf 33539064504349) (lf 33539064504349)) (lf 111830139851395718072385586) (lf 954870333990141982)) (node (node (lf 51129237069845) (lf 74774173384712) (lf 51129237069845) (lf 51129237069845)) (lf 118210990497927) (lf 70926889607277) (lf 1144021520621748288)) (node (node (lf 125906229436579) (lf 738678302235164686) (lf 125906229436579) (lf 125906229436579)) (lf 52232775721031) (lf 3424553) (lf 1117019159478976540))) (node (node (node (lf 11074183301) (lf 9371954913417183887446) (lf 11074183301) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 10335813658) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15504023779) (lf 125353654517827)) (node (node (lf 117110136316053) (lf 5903588682303826657288) (lf 117110136316053) (lf 117110136316053)) (node (lf 139100906021037) (lf 13288276038) (lf 139100906021037) (lf 139100906021037)) (lf 9224480056518695862450) (lf 878297596391964716)) (node (node (lf 1302559) (lf 693631314334793740) (lf 1302559) (lf 1302559)) (lf 876635) (lf 115457138711704186634616894) (lf 1117015862219309152)) (node (node (lf 57727112224777) (lf 7248101390) (lf 57727112224777) (lf 57727112224777)) (lf 66526426767385) (lf 3522875) (lf 8486403086197690269736))) (node (node (node (lf 110511187370117) (lf 98415418376200) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825639465) (lf 846764698124124192) (lf 3825639465) (lf 3825639465)) (lf 135255434215590) (lf 92368305192988)) (node (node (lf 48930482233365) (lf 84671522357256) (lf 48930482233365) (lf 48930482233365)) (node (lf 8523341883) (lf 14764851292) (lf 8523341883) (lf 8523341883)) (lf 16443547861) (lf 837765197531136046)) (node (node (lf 999903581552459926) (lf 108861046964236) (lf 999903581552459926) (lf 999903581552459926)) (lf 6241755149) (lf 3162371) (lf 1135033563021803622)) (node (node (lf 90068884532266470469812234) (lf 7248478222) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 16846119067) (lf 3195211) (lf 8264952087519248678956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150611980239078457396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12752117926) (lf 9932832788) (lf 12752117926) (lf 12752117926)) (lf 69825498701915) (lf 3309929)) (node (node (lf 2080497671) (lf 16577151002) (lf 2080497671) (lf 2080497671)) (node (lf 138001394393243) (lf 11006705700) (lf 138001394393243) (lf 138001394393243)) (lf 68726792429613) (lf 136348770959388)) (node (node (lf 85232590957989897477251082) (lf 846751503716155400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12953559225) (lf 8389615707) (lf 954870336271843392)) (node (node (lf 2885984291) (lf 990868892426141708) (lf 2885984291) (lf 2885984291)) (lf 14430150867) (lf 3424537) (lf 1116985074618007580))) (node (node (node (lf 7158066364012550996100) (lf 9371954905720602493000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538661720085) (lf 10335109146) (lf 33538661720085) (lf 33538661720085)) (lf 70925010329693) (lf 3449251)) (node (node (lf 29138736029715) (lf 2023528) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738221977629) (lf 7248478250) (lf 35738221977629) (lf 35738221977629)) (lf 2007251) (lf 1134993976845107230)) (node (node (lf 18143888187405) (lf 846753699786244108) (lf 18143888187405) (lf 18143888187405)) (lf 57730333745223) (lf 70926889361469) (lf 1135017070347386952)) (node (node (lf 6641602578041397330052) (lf 891800691847462926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1108003719927611542) (lf 3260715) (lf 9150359772062875484200))) (node (node (node (lf 2617368583) (lf 9150621011627589025888) (lf 2617368583) (lf 2617368583)) (node (lf 1564857) (lf 84670985994266) (lf 1564857) (lf 1564857)) (lf 1876069) (lf 756688309610414104)) (node (node (lf 954862087049461892) (lf 630578720528236552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139100905971885) (lf 13288439878) (lf 139100905971885) (lf 139100905971885)) (lf 8121131061) (lf 864785695783780396)) (node (node (lf 17044242358287) (lf 6936696424625011425292) (lf 17044242358287) (lf 17044242358287)) (lf 1794253) (lf 140204243140798) (lf 1135030259721961539)) (node (node (lf 92919941079177) (lf 103361475477518) (lf 92919941079177) (lf 92919941079177)) (lf 103972048137830297584074776) (lf 3375425) (lf 9150593959243499175976))) (node (node (node (lf 900812293645844612) (lf 846775145632071692) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8120705081) (lf 122056528871456) (lf 8120705081) (lf 8120705081)) (lf 57731273498697) (lf 107214061027356)) (node (node (lf 84628054144109948558278664) (lf 6051252706886319079432) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953575583) (lf 14899069022) (lf 12953575583) (lf 12953575583)) (lf 1040503) (lf 878304193998700596)) (node (node (lf 35736342749209) (lf 9396092940) (lf 35736342749209) (lf 35736342749209)) (lf 14832738445) (lf 3211529) (lf 1135043458626453624)) (node (node (lf 59926403964965) (lf 120954869743630) (lf 59926403964965) (lf 59926403964965)) (lf 68725987057693) (lf 3342667) (lf 8412724198492798189612)))) (node (node (node (node (lf 1335429) (lf 8486511185782886891584) (lf 1335429) (lf 1335429)) (node (lf 1581231) (lf 9932996628) (lf 1581231) (lf 1581231)) (lf 105785658228184424395685918) (lf 3309933)) (node (node (lf 1006739465) (lf 12013830180) (lf 1006739465) (lf 1006739465)) (node (lf 1126003273486450842) (lf 990882084149723172) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13429788191944845393964) (lf 138551552344092)) (node (node (lf 981886983751221386) (lf 122054918258696) (lf 981886983751221386) (lf 981886983751221386)) (lf 1630403) (lf 16980599019) (lf 1026926277485690944)) (node (node (lf 29140078370853) (lf 990873288056143886) (lf 29140078370853) (lf 29140078370853)) (lf 51133264076821) (lf 3277083) (lf 864785690750451740))) (node (node (node (lf 1409392645) (lf 9298276015816687157320) (lf 1409392645) (lf 1409392645)) (node (lf 101716973625493) (lf 8117414153830718210074) (lf 101716973625493) (lf 101716973625493)) (lf 53332555800609) (lf 3416479)) (node (node (lf 46732801187861) (lf 1466496) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311901) (lf 12617187388) (lf 68723839311901) (lf 68723839311901)) (lf 2023635) (lf 878296496611885096)) (node (node (lf 51129505521677) (lf 76973061816332) (lf 51129505521677) (lf 51129505521677)) (lf 13490512009) (lf 139104664395965) (lf 1026937272601968724)) (node (node (lf 8412526040113556504708) (lf 87969520418830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 53332287348809) (lf 3391797) (lf 8412499016312405999656))) (node (node (node (lf 13355786375) (lf 9372081019704308629600) (lf 13355786375) (lf 13355786375)) (node (lf 1466535) (lf 738678307067035680) (lf 1466535) (lf 1466535)) (lf 13134604255219359170596) (lf 900803497686532120)) (node (node (lf 10671562903) (lf 720650709317566472) (lf 10671562903) (lf 10671562903)) (node (lf 1135012671898730668) (lf 14898937944) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 7852433461) (lf 1026927928967725100)) (node (node (lf 122606352326811) (lf 720652913441243148) (lf 122606352326811) (lf 122606352326811)) (lf 1925327) (lf 70927023808609) (lf 1035953267949748324)) (node (node (lf 101716168319113) (lf 14898937870) (lf 101716168319113) (lf 101716168319113)) (lf 6241869851) (lf 3547567) (lf 9298185926231953539112))) (node (node (node (lf 106507) (lf 76973800620044) (lf 106507) (lf 106507)) (node (lf 12416622745) (lf 10738466848) (lf 12416622745) (lf 12416622745)) (lf 57731273269289) (lf 107214866432028)) (node (node (lf 88520954912905) (lf 720650713075810312) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325179) (lf 1048680) (lf 17114325179) (lf 17114325179)) (lf 2023655) (lf 1116999922052169780)) (node (node (lf 4362346525) (lf 891789697939456012) (lf 4362346525) (lf 4362346525)) (lf 7449862223) (lf 3260685) (lf 1144052853146370172)) (node (node (lf 33538124849165) (lf 7382859790) (lf 33538124849165) (lf 33538124849165)) (lf 105181121531399715726983196) (lf 3195229) (lf 9371972904725949218860))))) (node (node (node (node (node (lf 155653) (lf 9150611976940543574062) (lf 155653) (lf 155653)) (node (lf 11611185293) (lf 87970862596116) (lf 11611185293) (lf 11611185293)) (lf 9298167940976811344076) (lf 3211615)) (node (node (lf 1269899) (lf 974862) (lf 1269899) (lf 1269899)) (node (lf 16711622825) (lf 11006197796) (lf 16711622825) (lf 16711622825)) (lf 13282128667113555558440) (lf 116561319460892)) (node (node (lf 828750302635278484) (lf 738665112927502344) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 70922862567457) (lf 999920069864292440) (lf 70922862567457) (lf 70922862567457)) (lf 113643491687329514818043960) (lf 1026922978950807610)) (node (node (lf 123708011454623) (lf 76973062422540) (lf 123708011454623) (lf 123708011454623)) (lf 14966972615) (lf 3457297) (lf 8412526029114077249560))) (node (node (node (lf 1597575) (lf 8412670170690432434248) (lf 1597575) (lf 1597575)) (node (lf 434227) (lf 990873290472652820) (lf 434227) (lf 434227)) (lf 8265145767599913156766) (lf 3309935)) (node (node (lf 149535728975880) (lf 2023466) (lf 149535728975880) (lf 149535728975880)) (node (lf 35738222026781) (lf 13288128554) (lf 35738222026781) (lf 35738222026781)) (lf 13503516619794991923246) (lf 837756401438113822)) (node (node (lf 51129505521691) (lf 990866690986934280) (lf 51129505521691) (lf 51129505521691)) (lf 98530627489893313900199942) (lf 17114816699) (lf 1135012668542779456)) (node (node (lf 88255274378863047984037892) (lf 84668301131790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1098999269653364884) (lf 3227941) (lf 1117009263874179100))) (node (node (node (lf 11074084997) (lf 9298167936022699835476) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424759972) (lf 10335617050) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101321377) (lf 3211649)) (node (node (lf 83418980840616371656237060) (lf 12013535336) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106115557187757) (lf 12617367612) (lf 106115557187757) (lf 106115557187757)) (lf 1859795) (lf 1135014319756378152)) (node (node (lf 51131384569869) (lf 5903651734897633214476) (lf 51131384569869) (lf 51131384569869)) (lf 876623) (lf 2089087) (lf 1026938372113596502)) (node (node (lf 15503581351) (lf 90167201529870) (lf 15503581351) (lf 15503581351)) (lf 66526426865689) (lf 3359035) (lf 9150449844055423057960))) (node (node (node (lf 4899282953) (lf 720650715156185096) (lf 4899282953) (lf 4899282953)) (node (lf 2023575) (lf 103364830920736) (lf 2023575) (lf 2023575)) (lf 1892455) (lf 1135014318682636312)) (node (node (lf 14429708439) (lf 666607517547266056) (lf 14429708439) (lf 14429708439)) (node (lf 8523358271) (lf 122060555403356) (lf 8523358271) (lf 8523358271)) (lf 16980549861) (lf 1135014320024813612)) (node (node (lf 999887088878043286) (lf 990868890009813004) (lf 999887088878043286) (lf 999887088878043286)) (lf 1794187) (lf 70926889394241) (lf 1144039659006836836)) (node (node (lf 90067113590792198824411146) (lf 120952453791758) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16846151899) (lf 3293511) (lf 8412499018511429255212)))) (node (node (node (node (lf 286739) (lf 7084387492795500675124) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 9932455956) (lf 1433647) (lf 1433647)) (lf 1135028616763703500) (lf 3514795)) (node (node (lf 112159649513604) (lf 12013699092) (lf 112159649513604) (lf 112159649513604)) (node (lf 94905178124558541550665770) (lf 11006574628) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7315742763) (lf 125353654517788)) (node (node (lf 32437673631771) (lf 74774038790152) (lf 32437673631771) (lf 32437673631771)) (node (lf 11806492703664705568800) (lf 8590819416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 136905708437688) (lf 1135014320964337722)) (node (node (lf 123158188531870) (lf 990868890815528972) (lf 123158188531870) (lf 123158188531870)) (lf 1843401) (lf 3277077) (lf 900806791724777500))) (node (node (node (lf 1335443) (lf 8486466154184659615816) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 8117288053041151606810) (lf 1466531) (lf 1466531)) (lf 9371950412022486253726) (lf 3252619)) (node (node (lf 10403111059) (lf 1466456) (lf 10403111059) (lf 10403111059)) (node (lf 33539064438813) (lf 852010) (lf 33539064438813) (lf 33539064438813)) (lf 2023669) (lf 1026907585788018718)) (node (node (lf 33537051025421) (lf 74775381344264) (lf 33537051025421) (lf 33537051025421)) (lf 7896134315035445444742) (lf 70926889558109) (lf 1026930675532202056)) (node (node (lf 125906229469349) (lf 87963749056526) (lf 125906229469349) (lf 125906229469349)) (lf 122609976533143) (lf 3162411) (lf 9150593953745941037086))) (node (node (node (lf 1006706695) (lf 9371972927815693402198) (lf 1006706695) (lf 1006706695)) (node (lf 466967) (lf 990876586591584282) (lf 466967) (lf 466967)) (lf 15772459235) (lf 83572212072472)) (node (node (lf 810731505810817156) (lf 6051162634893771505672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115557138605) (lf 120959567364166) (lf 106115557138605) (lf 106115557138605)) (lf 2007157) (lf 810742500255236140)) (node (node (lf 18144022454287) (lf 8117261023746805940236) (lf 18144022454287) (lf 18144022454287)) (lf 99740291233317385855844362) (lf 140204511772894) (lf 1117015860944044099)) (node (node (lf 10920724715757726105608) (lf 8590278670) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 103972048137830297584173128) (lf 3277117) (lf 9150485872852442087464))) (node (node (node (lf 110512261243017) (lf 98415418540040) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639541) (lf 108862389141536) (lf 8120639541) (lf 8120639541)) (lf 1108012517094375590) (lf 94567328481308)) (node (node (lf 48929945329673) (lf 693629115311538184) (lf 48929945329673) (lf 48929945329673)) (node (lf 8523341871) (lf 14764998748) (lf 8523341871) (lf 8523341871)) (lf 16443547829) (lf 864786795295408174)) (node (node (lf 1318945) (lf 9395961868) (lf 1318945) (lf 1318945)) (lf 7315496973) (lf 3227907) (lf 1144040762276560998)) (node (node (lf 1417261) (lf 7382695950) (lf 1417261) (lf 1417261)) (lf 1810525) (lf 3244363) (lf 7084387488397454164012)))) (node (node (node (node (lf 1106053) (lf 9371972909123995729972) (lf 1106053) (lf 1106053)) (node (lf 12953444525) (lf 120956211920916) (lf 12953444525) (lf 12953444525)) (lf 105785658228184424664186958) (lf 3178861)) (node (node (lf 3154370575) (lf 98417028988960) (lf 3154370575) (lf 3154370575)) (node (lf 855787295844221082) (lf 11006738468) (lf 855787295844221082) (lf 855787295844221082)) (lf 13429788191944845590604) (lf 136352529055772)) (node (node (lf 85232590957988797898440714) (lf 108860778528776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12953559201) (lf 8389615675) (lf 963877535526600768)) (node (node (lf 11208532131) (lf 693635708220506126) (lf 11208532131) (lf 11208532131)) (lf 14698586323) (lf 3162395) (lf 783720896249823260))) (node (node (node (lf 872488965) (lf 8486529204579442917448) (lf 872488965) (lf 872488965)) (node (lf 93091568025198314593337380) (lf 84668301262874) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 70925010329689) (lf 3187075)) (node (node (lf 29139004497941) (lf 1466476) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723839311925) (lf 7382695978) (lf 68723839311925) (lf 68723839311925)) (lf 2007219) (lf 1135014319085289502)) (node (node (lf 33537319477269) (lf 9395355660) (lf 33537319477269) (lf 33537319477269)) (lf 48933166964745) (lf 68726792364093) (lf 963886881576763476)) (node (node (lf 8412526040113757855906) (lf 87966836064270) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1108007568553853078) (lf 3309867) (lf 7084333443002902364200))) (node (node (node (lf 4764852231) (lf 9298194964217533874272) (lf 4764852231) (lf 4764852231)) (node (lf 1515687) (lf 738678302637850656) (lf 1515687) (lf 1515687)) (lf 59930430972003) (lf 774702708119928856)) (node (node (lf 954862087250813060) (lf 8117197971152999383048) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864795044787683500) (lf 13288456262) (lf 864795044787683500) (lf 864795044787683500)) (lf 8389566549) (lf 878307491996762156)) (node (node (lf 52228882915343) (lf 87970325725196) (lf 52228882915343) (lf 52228882915343)) (lf 1679499) (lf 70927023841401) (lf 1135030264486920288)) (node (node (lf 11342766217) (lf 13288128526) (lf 11342766217) (lf 11342766217)) (lf 103972048137830297449857048) (lf 3408193) (lf 9298167911833444024360))) (node (node (node (lf 900812294652502150) (lf 12013633548) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3825541145) (lf 10738270240) (lf 3825541145) (lf 3825541145)) (lf 57731273498665) (lf 98960543219740)) (node (node (lf 84628054252200188107194376) (lf 720650709988802568) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114341567) (lf 14899216478) (lf 17114341567) (lf 17114341567)) (lf 974935) (lf 878307492533633076)) (node (node (lf 4362346527) (lf 9396125708) (lf 4362346527) (lf 4362346527)) (lf 6375989319) (lf 3293449) (lf 1144050654123114616)) (node (node (lf 33538124898317) (lf 122052770775054) (lf 33538124898317) (lf 33538124898317)) (lf 68725718556701) (lf 3227993) (lf 8486529189186280128556)))) (node (node (node (node (lf 1597573) (lf 9298185939426093072448) (lf 1597573) (lf 1597573)) (node (lf 1417385) (lf 9933013012) (lf 1417385) (lf 1417385)) (lf 123710025162911) (lf 3342701)) (node (node (lf 2214715405) (lf 16577232932) (lf 2214715405) (lf 2214715405)) (node (lf 1126004372998078618) (lf 999889283538681892) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 110016824868412175078228012) (lf 139647305891868)) (node (node (lf 8043618172539877081226) (lf 9127657480) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1728707) (lf 16980599003) (lf 1026927930309902400)) (node (node (lf 55528357437477) (lf 81371108376590) (lf 55528357437477) (lf 55528357437477)) (lf 134705007206549) (lf 3293467) (lf 1116987273641295900))) (node (node (node (lf 2483134469) (lf 9372062992111659581512) (lf 2483134469) (lf 2483134469)) (node (lf 103915996881045) (lf 108861986488346) (lf 103915996881045) (lf 103915996881045)) (lf 70925010313249) (lf 3359103)) (node (node (lf 83417800140907063963435012) (lf 108863664521286) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661785629) (lf 120958896275516) (lf 33538661785629) (lf 33538661785629)) (lf 2023603) (lf 837761898996252712)) (node (node (lf 51131384602653) (lf 5903624713299868942348) (lf 51131384602653) (lf 51131384602653)) (lf 13490503816) (lf 139105000128732) (lf 1117009268907638868)) (node (node (lf 8412526040113757855876) (lf 90162772344846) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 66526963769431) (lf 3424565) (lf 8412526037910170271784))) (node (node (node (lf 13356032135) (lf 9150621013826612281444) (lf 13356032135) (lf 13356032135)) (node (lf 1466519) (lf 846764694902751264) (lf 1466519) (lf 1466519)) (lf 16376439010) (lf 954870333587488792)) (node (node (lf 14429659287) (lf 9126920200) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671898681516) (lf 852056) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16980582645) (lf 1035935128222482476)) (node (node (lf 122606352326807) (lf 90169349013516) (lf 122606352326807) (lf 122606352326807)) (lf 1695883) (lf 70927023808577) (lf 1117018061242564708)) (node (node (lf 12416524425) (lf 851982) (lf 12416524425) (lf 12416524425)) (lf 6376087579) (lf 3162439) (lf 9371972902526925963304))) (node (node (node (lf 122891) (lf 98415686778892) (lf 122891) (lf 122891)) (node (lf 16711622837) (lf 990879885126467616) (lf 16711622837) (lf 16711622837)) (lf 66527500738633) (lf 105562444922908)) (node (node (lf 101715631349909) (lf 720650714417987592) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819226783) (lf 901228) (lf 12819226783) (lf 12819226783)) (lf 2023639) (lf 1135014320561684532)) (node (node (lf 4362346521) (lf 8117459182130410602508) (lf 4362346521) (lf 4362346521)) (lf 6375989263) (lf 3293453) (lf 1144052856904466556)) (node (node (lf 59927477723173) (lf 8590819342) (lf 59927477723173) (lf 59927477723173)) (lf 105181121531399715726917660) (lf 3244381) (lf 8412580084404233699374))))) (node (node (node (node (node (lf 548869) (lf 9371972905825460846638) (lf 548869) (lf 548869)) (node (lf 12684992653) (lf 720657310145576980) (lf 12684992653) (lf 12684992653)) (lf 1008927827197329612) (lf 3244383)) (node (node (lf 1155085) (lf 2023438) (lf 1155085) (lf 1155085)) (node (lf 16711622809) (lf 90165859401764) (lf 16711622809) (lf 16711622809)) (lf 13282196222757367775272) (lf 117660831105052)) (node (node (lf 828746454143238280) (lf 9127149576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806208975238779568160) (lf 120954869743704) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16712122612) (lf 1116994971498381370)) (node (node (lf 123708011454617) (lf 76973196640268) (lf 123708011454617) (lf 123708011454617)) (lf 1695945) (lf 3178773) (lf 8412670144302153367576))) (node (node (node (lf 1204363) (lf 9150539933640156676168) (lf 1204363) (lf 1204363)) (node (lf 483379) (lf 6936696432321592819738) (lf 483379) (lf 483379)) (lf 9371954918371161194654) (lf 3342703)) (node (node (lf 1812111379) (lf 108863664209962) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311931) (lf 720938) (lf 68723839311931) (lf 68723839311931)) (lf 13503584176538449985582) (lf 864777999202385950)) (node (node (lf 15944730714125) (lf 999873890375893000) (lf 15944730714125) (lf 15944730714125)) (lf 98531217785703672605851654) (lf 16846250171) (lf 1135014321366990912)) (node (node (lf 88255274414894044026257412) (lf 990876586591076366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 134155184283796) (lf 3326245) (lf 1035953265466703900))) (node (node (node (lf 10000375941) (lf 8486529211176512684116) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 10335649818) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101304993) (lf 3277185)) (node (node (lf 117108257235091) (lf 12013535340) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399665325) (lf 12617515068) (lf 103916399665325) (lf 103916399665325)) (lf 1859763) (lf 1144021519011135528)) (node (node (lf 85837127663781805736280084) (lf 6051225687487578062860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 745539) (lf 70927023726687) (lf 1117010368419266646)) (node (node (lf 8486285992611741450374) (lf 344078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 66526963769417) (lf 3391803) (lf 9371810772940340330536))) (node (node (node (lf 79791760605869319544422404) (lf 12013600776) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9076653869361316282518) (lf 846764696781946912) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 61029942616135) (lf 86870746972188)) (node (node (lf 14429642887) (lf 666607518621007880) (lf 14429642887) (lf 14429642887)) (node (lf 4228341807) (lf 14764802140) (lf 4228341807) (lf 4228341807)) (lf 16980549845) (lf 1144008872681259052)) (node (node (lf 999903581619609754) (lf 103363488743436) (lf 999903581619609754) (lf 999903581619609754)) (lf 8634058124478226382986) (lf 70926620958785) (lf 1144039662764933220)) (node (node (lf 90068884478223274941366282) (lf 122052099637262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14967070875) (lf 3342663) (lf 6862999537914772619308)))) (node (node (node (node (lf 548883) (lf 8412670159695316156468) (lf 548883) (lf 548883)) (node (lf 25841409253391) (lf 103364025614356) (lf 25841409253391) (lf 25841409253391)) (lf 1135030266232471756) (lf 3457381)) (node (node (lf 918828891447050372) (lf 16577101844) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124558541550665754) (lf 120957285662756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449960491) (lf 125357412614172)) (node (node (lf 85231410240267290920763402) (lf 74775380967432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575613) (lf 999920072146010204) (lf 12953575613) (lf 12953575613)) (lf 16712122552) (lf 1144021520219095098)) (node (node (lf 1008911880453079192) (lf 990868891083964428) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 123159128408264) (lf 3326229) (lf 1026913080728420380))) (node (node (node (lf 1597587) (lf 8486511190180933402696) (lf 1597587) (lf 1597587)) (node (lf 1466515) (lf 720660611364814874) (lf 1466515) (lf 1466515)) (lf 1843297) (lf 3408249)) (node (node (lf 7748434236364146507923) (lf 2023512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 884778) (lf 68723570860061) (lf 68723570860061)) (lf 2056437) (lf 1116979578335592478)) (node (node (lf 51129237069837) (lf 738667307118739468) (lf 51129237069837) (lf 51129237069837)) (lf 8486430125394151096454) (lf 70926889492573) (lf 1117002671837872200)) (node (node (lf 125906229502117) (lf 846764694902669326) (lf 125906229502117) (lf 125906229502117)) (lf 1108007568553951430) (lf 3195179) (lf 8264916056523206393896))) (node (node (node (lf 4764803079) (lf 9150612004428334268512) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123072213014) (lf 84669643816986) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15504007331) (lf 107212584484888)) (node (node (lf 954846693886673028) (lf 630578717441228808) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139101174472885) (lf 122059079008326) (lf 139101174472885) (lf 139101174472885)) (lf 8389599349) (lf 878300894926897196)) (node (node (lf 52229017165851) (lf 6051252709085342334988) (lf 52229017165851) (lf 52229017165851)) (lf 1695949) (lf 140204511772862) (lf 1117015865977405536)) (node (node (lf 10920940896786378440740) (lf 12616957966) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 103971162662587912732344344) (lf 3326269) (lf 8412670153098246389800))) (node (node (node (lf 756688309476966532) (lf 806234502648332300) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362543145) (lf 10738139168) (lf 4362543145) (lf 4362543145)) (lf 135255433986214) (lf 107213926793244)) (node (node (lf 48930482233353) (lf 8117261021547782684680) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575611) (lf 14899019870) (lf 12953575611) (lf 12953575611)) (lf 16443416757) (lf 1026916381881040942)) (node (node (lf 18144022470681) (lf 120955675049996) (lf 18144022470681) (lf 18144022470681)) (lf 1810637) (lf 3318163) (lf 1135043454868357240)) (node (node (lf 33538124898341) (lf 8590655502) (lf 33538124898341) (lf 33538124898341)) (lf 68725987057749) (lf 3260747) (lf 8412580083304722071596)))) (node (node (node (node (lf 1138821) (lf 8486403099391829803072) (lf 1138821) (lf 1138821)) (node (lf 1433773) (lf 122055723565076) (lf 1433773) (lf 1433773)) (lf 105784551419033653416149022) (lf 3195245)) (node (node (lf 5301854223) (lf 135800424333344) (lf 5301854223) (lf 5301854223)) (node (lf 1126004373065261234) (lf 11006754852) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 13429788191944845590572) (lf 138547794247708)) (node (node (lf 981871590588432522) (lf 9127526408) (lf 981871590588432522) (lf 981871590588432522)) (lf 12953526433) (lf 8523833403) (lf 1008911878976176192)) (node (node (lf 15235063971) (lf 9932275726) (lf 15235063971) (lf 15235063971)) (lf 14430134419) (lf 3195163) (lf 810742494416699420))) (node (node (node (lf 1409359877) (lf 9150611991234194735176) (lf 1409359877) (lf 1409359877)) (node (lf 93091568025198314593337364) (lf 103364428267546) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332690018337) (lf 3219847)) (node (node (lf 46731190542357) (lf 1466478) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738221912093) (lf 8590655530) (lf 35738221912093) (lf 35738221912093)) (lf 2056439) (lf 1144001176099864606)) (node (node (lf 51129505521685) (lf 76971719639052) (lf 51129505521685) (lf 51129505521685)) (lf 57729259986953) (lf 114852675792889672658288700) (lf 1008922874092453972)) (node (node (lf 8412490009117514285188) (lf 999887084514967566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 66526426882133) (lf 3326251) (lf 7379481348182792060968))) (node (node (node (lf 10134560903) (lf 9298276029010826690656) (lf 10134560903) (lf 10134560903)) (node (lf 1515671) (lf 90170691190816) (lf 1515671) (lf 1515671)) (lf 64328745951333) (lf 837753102903230488)) (node (node (lf 1237015) (lf 630578721601978376) (lf 1237015) (lf 1237015)) (node (lf 9298023808194401697964) (lf 13288603718) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8389566517) (lf 1008900883859898412)) (node (node (lf 88521357615255) (lf 720652912099065868) (lf 88521357615255) (lf 88521357615255)) (lf 1695939) (lf 70927023841377) (lf 1144037459983581280)) (node (node (lf 12416524453) (lf 720910) (lf 12416524453) (lf 12416524453)) (lf 1794139) (lf 3440961) (lf 8486529186987256873000))) (node (node (node (lf 900812294652502148) (lf 16577036300) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12953526453) (lf 10738303008) (lf 12953526453) (lf 12953526453)) (lf 66527500755017) (lf 107214463729692)) (node (node (lf 84122774184073) (lf 6936696422425988169736) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325103) (lf 884840) (lf 12819325103) (lf 12819325103)) (lf 2040055) (lf 1026919680415924276)) (node (node (lf 2214830105) (lf 9396142092) (lf 2214830105) (lf 2214830105)) (lf 7449731143) (lf 3178765) (lf 1144050653250650179)) (node (node (lf 59927477723179) (lf 122054381387790) (lf 59927477723179) (lf 59927477723179)) (lf 105181121531399715726983244) (lf 3277145) (lf 9150611975841031946284)))) (node (node (node (node (lf 1138823) (lf 9150620994035402981440) (lf 1138823) (lf 1138823)) (node (lf 1581229) (lf 9933160468) (lf 1581229) (lf 1581229)) (lf 140202833862815) (lf 3162479)) (node (node (lf 2214715401) (lf 98417297391652) (lf 2214715401) (lf 2214715401)) (node (lf 1548349) (lf 90167201955876) (lf 1548349) (lf 1548349)) (lf 13429788191944442740780) (lf 139651063988252)) (node (node (lf 18143888236565) (lf 9127690248) (lf 18143888236565) (lf 18143888236565)) (lf 1859779) (lf 16980598971) (lf 1035935129564659776)) (node (node (lf 55528894308389) (lf 81371242594318) (lf 55528894308389) (lf 55528894308389)) (lf 134155184283858) (lf 3326235) (lf 837768490630152220))) (node (node (node (lf 2483200005) (lf 8265105231896812109908) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460773) (lf 10335485978) (lf 134702859460773) (lf 134702859460773)) (lf 70925010280481) (lf 3383707)) (node (node (lf 83418980732527781374738436) (lf 135804584968280) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 95507501207548606221221916) (lf 122058407919676) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 2056419) (lf 878307491728326696)) (node (node (lf 33537050976269) (lf 81373255860236) (lf 33537050976269) (lf 33537050976269)) (lf 745549) (lf 139105000128700) (lf 1135023663659057236)) (node (node (lf 3154452519) (lf 11006148622) (lf 3154452519) (lf 3154452519)) (lf 53332287348761) (lf 3473717) (lf 8412553059507934543912))) (node (node (node (lf 1122313) (lf 9298276031209849946212) (lf 1122313) (lf 1122313)) (node (lf 1564823) (lf 10737762336) (lf 1564823) (lf 1564823)) (lf 134155788370084) (lf 963877532842246168)) (node (node (lf 10671546515) (lf 74772696383496) (lf 10671546515) (lf 10671546515)) (node (lf 4362592315) (lf 884824) (lf 4362592315) (lf 4362592315)) (lf 16712114405) (lf 1116987274916986924)) (node (node (lf 122608365609119) (lf 738667310608580620) (lf 122608365609119) (lf 122608365609119)) (lf 1794243) (lf 70927023611969) (lf 1117018065000661092)) (node (node (lf 828755251310133384) (lf 884750) (lf 828755251310133384) (lf 828755251310133384)) (lf 14967087323) (lf 3211591) (lf 9150620980841263448104))) (node (node (node (lf 221195) (lf 98415686811660) (lf 221195) (lf 221195)) (node (lf 12953526425) (lf 999887084515426336) (lf 12953526425) (lf 12953526425)) (lf 66527500738601) (lf 107215269134364)) (node (node (lf 101715094446217) (lf 738665108498317320) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325167) (lf 1048684) (lf 17114325167) (lf 17114325167)) (lf 70926621024345) (lf 1144021519816441908)) (node (node (lf 6510092321) (lf 990868890010189836) (lf 6510092321) (lf 6510092321)) (lf 7449731087) (lf 3326221) (lf 711652306021744664)) (node (node (lf 59926403915789) (lf 84672327663636) (lf 59926403915789) (lf 59926403915789)) (lf 105181121517887267174711324) (lf 3277149) (lf 8486367060699206123566))))) (node (node (node (node (node (lf 155655) (lf 9150620984139798331438) (lf 155655) (lf 155655)) (node (lf 103915460010125) (lf 8117288049742616723476) (lf 103915460010125) (lf 103915460010125)) (lf 1135030266232520916) (lf 3277151)) (node (node (lf 3020136461) (lf 12013338638) (lf 3020136461) (lf 3020136461)) (node (lf 1531963) (lf 103365099356196) (lf 1531963) (lf 1531963)) (lf 13282196222757233557544) (lf 123154631229468)) (node (node (lf 828750302635278472) (lf 74772696612872) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11806492703664705601592) (lf 122053039210584) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 136905708437688) (lf 1116999922454822970)) (node (node (lf 105563922088088) (lf 76974404599820) (lf 105563922088088) (lf 105563922088088)) (lf 1679561) (lf 3195157) (lf 9298113859841822457880))) (node (node (node (lf 1335435) (lf 8265105225299742343240) (lf 1335435) (lf 1335435)) (node (lf 1482931) (lf 87971265249306) (lf 1482931) (lf 1482931)) (lf 9371954918371161129118) (lf 3482023)) (node (node (lf 10134659219) (lf 12013338666) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504365) (lf 14764703786) (lf 33539064504365) (lf 33539064504365)) (lf 13503584176538181550126) (lf 878307491057238046)) (node (node (lf 33537051025429) (lf 74774039166984) (lf 33537051025429) (lf 33537051025429)) (lf 127008023060679) (lf 2072701) (lf 1144019867797536832)) (node (node (lf 99517145063587) (lf 84669374873614) (lf 99517145063587) (lf 99517145063587)) (lf 1761367) (lf 3375401) (lf 1117018059967332380))) (node (node (node (lf 11074117765) (lf 9150611997831264501844) (lf 11074117765) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 10335666202) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6913040483) (lf 9328680988)) (node (node (lf 117108257235077) (lf 5682227753418909384712) (lf 117108257235077) (lf 117108257235077)) (node (lf 139100906021045) (lf 999902477678215228) (lf 139100906021045) (lf 139100906021045)) (lf 1728691) (lf 783720902490964012)) (node (node (lf 85837127663781805736280076) (lf 84671790792716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 876611) (lf 115457138711704186634747966) (lf 1026943869671735392)) (node (node (lf 1384489) (lf 5905924110) (lf 1384489) (lf 1384489)) (lf 66526963769369) (lf 3506491) (lf 8412616109902717845544))) (node (node (node (lf 110511187370119) (lf 16577003528) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362543157) (lf 8117414157129253093408) (lf 4362543157) (lf 4362543157)) (lf 135255434215622) (lf 107212987154460)) (node (node (lf 1253401) (lf 5903651732698609958920) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 14764834908) (lf 4228341791) (lf 4228341791)) (lf 16980549813) (lf 1144021519279570988)) (node (node (lf 999903581619609750) (lf 846753701665669132) (lf 999903581619609750) (lf 999903581619609750)) (lf 7315628109) (lf 14167680482238421467232) (lf 1117019164512288870)) (node (node (lf 90068884532267570048622602) (lf 6980042766) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14698569883) (lf 3162443) (lf 7084360466799689891884)))) (node (node (node (node (lf 548899) (lf 8412724202890844700724) (lf 548899) (lf 548899)) (node (lf 61026049810447) (lf 108861583835156) (lf 61026049810447) (lf 61026049810447)) (lf 1826911) (lf 3211625)) (node (node (lf 112161729912970) (lf 12013748250) (lf 112161729912970) (lf 112161729912970)) (node (lf 105016045559963) (lf 122056797306916) (lf 105016045559963) (lf 105016045559963)) (lf 16779141346) (lf 126456924258332)) (node (node (lf 85232590831888008332066826) (lf 103363220307976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953575585) (lf 8523849851) (lf 900827140743299136)) (node (node (lf 123158188531864) (lf 990868891218182156) (lf 123158188531864) (lf 123158188531864)) (lf 6107619411) (lf 3375385) (lf 1035920280117379100))) (node (node (node (lf 1597603) (lf 9150593976835685220424) (lf 1597603) (lf 1597603)) (node (lf 1482805) (lf 90170288537626) (lf 1482805) (lf 1482805)) (lf 53332690051161) (lf 3424633)) (node (node (lf 1220629) (lf 1466472) (lf 1220629) (lf 1220629)) (node (lf 35738221977645) (lf 122052099637290) (lf 35738221977645) (lf 35738221977645)) (lf 2007267) (lf 1116999920575774750)) (node (node (lf 51131384569883) (lf 76968632631308) (lf 51131384569883) (lf 51131384569883)) (lf 1646665) (lf 70926889492541) (lf 1135017065582231619)) (node (node (lf 125906229436549) (lf 10737680398) (lf 125906229436549) (lf 125906229436549)) (lf 1108007568553951382) (lf 3244331) (lf 8412490009113151242280))) (node (node (node (lf 1543626759) (lf 9298185957018279116896) (lf 1543626759) (lf 1543626759)) (node (lf 1515699) (lf 84669778034714) (lf 1515699) (lf 1515699)) (lf 15772442787) (lf 711652313336627224)) (node (node (lf 954862087250813074) (lf 76974940848136) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 139101174472877) (lf 13288407110) (lf 139101174472877) (lf 139101174472877)) (lf 8121131093) (lf 837764098019508268)) (node (node (lf 52229017165839) (lf 720652909012058124) (lf 52229017165839) (lf 52229017165839)) (lf 1679555) (lf 1148555360443547838) (lf 1135030260728823904)) (node (node (lf 11342766245) (lf 103359999082510) (lf 11342766245) (lf 11342766245)) (lf 103972048137830297584173080) (lf 3350935) (lf 8412724196293774934056))) (node (node (node (lf 900803497552822404) (lf 98415686270988) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362543129) (lf 120957017227296) (lf 4362543129) (lf 4362543129)) (lf 66527500755045) (lf 95666840125468)) (node (node (lf 84626873552489231146975240) (lf 693629116385280008) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953575599) (lf 14899052638) (lf 12953575599) (lf 12953575599)) (lf 991351) (lf 1116988374428614702)) (node (node (lf 2214846493) (lf 122055186694156) (lf 2214846493) (lf 2214846493)) (lf 1679501) (lf 3383707) (lf 1135043453861691459)) (node (node (lf 24741897609229) (lf 120953527566350) (lf 24741897609229) (lf 24741897609229)) (lf 53332555767837) (lf 3293515) (lf 9150485875051465343020)))) (node (node (node (node (lf 1204357) (lf 8412724209487914467392) (lf 1204357) (lf 1204357)) (node (lf 1433769) (lf 9932963860) (lf 1433769) (lf 1433769)) (lf 105785658228184424664121374) (lf 3260781)) (node (node (lf 81605370723245044522893318) (lf 98417296883748) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9224227824150620029082) (lf 11006902308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13429720636300764741676) (lf 138546787147804)) (node (node (lf 981886983952621706) (lf 120955406614536) (lf 981886983952621706) (lf 981886983952621706)) (lf 581699) (lf 17114833147) (lf 1008913531800387648)) (node (node (lf 1351717) (lf 81369766199310) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 3244315) (lf 837764092583575580))) (node (node (node (lf 2483101701) (lf 9150620998433449492552) (lf 2483101701) (lf 2483101701)) (node (lf 103916265447573) (lf 846761398247063578) (lf 103916265447573) (lf 103916265447573)) (lf 70925010313305) (lf 3391869)) (node (node (lf 46732801155093) (lf 2023534) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311917) (lf 108864268189756) (lf 68723839311917) (lf 68723839311917)) (lf 2023651) (lf 1144021518340046878)) (node (node (lf 33537319477261) (lf 990868890009583628) (lf 33537319477261) (lf 33537319477261)) (lf 57730333745161) (lf 139105067049149) (lf 1008922877850550356)) (node (node (lf 8412526037914533249156) (lf 87968178241550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 48934106603545) (lf 3375413) (lf 8264925063722461151272))) (node (node (node (lf 11208302727) (lf 9372063005305799114848) (lf 11208302727) (lf 11208302727)) (node (lf 1564851) (lf 738678305724858400) (lf 1564851) (lf 1564851)) (lf 59930430971941) (lf 878307490654584856)) (node (node (lf 10268893331) (lf 630578721870413832) (lf 10268893331) (lf 10268893331)) (node (lf 1135012671898730676) (lf 14764703832) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 7852564533) (lf 1026915282369413164)) (node (node (lf 105014166282395) (lf 8117288045344570212364) (lf 105014166282395) (lf 105014166282395)) (lf 1794255) (lf 70927023841345) (lf 1144037463741677664)) (node (node (lf 11342749833) (lf 14764703758) (lf 11342749833) (lf 11342749833)) (lf 6376104027) (lf 3473729) (lf 9150611973642008690728))) (node (node (node (lf 1138699) (lf 76971719942156) (lf 1138699) (lf 1138699)) (node (lf 12416622761) (lf 10738319392) (lf 12416622761) (lf 12416622761)) (lf 66527500754985) (lf 102263909990428)) (node (node (lf 88520954929289) (lf 87970057289736) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325087) (lf 901224) (lf 12819325087) (lf 12819325087)) (lf 2089207) (lf 1026927929504596020)) (node (node (lf 35736342732825) (lf 9396289548) (lf 35736342732825) (lf 35736342732825)) (lf 5302181903) (lf 3244301) (lf 1144050657881211000)) (node (node (lf 59926403964941) (lf 8590786574) (lf 59926403964941) (lf 59926403964941)) (lf 105180088500219139439820828) (lf 3178845) (lf 9298185928430976794668)))) (node (node (node (node (lf 1204359) (lf 7896161336625625464904) (lf 1204359) (lf 1204359)) (node (lf 1581225) (lf 990873288056700948) (lf 1581225) (lf 1581225)) (lf 140202699579551) (lf 3211631)) (node (node (lf 2214699017) (lf 98417297424420) (lf 2214699017) (lf 2214699017)) (node (lf 35738222026805) (lf 90167336173604) (lf 35738222026805) (lf 35738222026805)) (lf 69826438291503) (lf 774706006654812190)) (node (node (lf 18143888236557) (lf 9127706632) (lf 18143888236557) (lf 18143888236557)) (lf 1630279) (lf 17114816747) (lf 1116998270033264704)) (node (node (lf 55528894341157) (lf 720660604922314766) (lf 55528894341157) (lf 55528894341157)) (lf 120960574963860) (lf 3490077) (lf 864790088797028380))) (node (node (node (lf 9463472261) (lf 9150548947436481200212) (lf 9463472261) (lf 9463472261)) (node (lf 134702859460757) (lf 120956614574106) (lf 134702859460757) (lf 134702859460757)) (lf 15101321437) (lf 3441023)) (node (node (lf 83418980840616371656237074) (lf 12013371496) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 95509714830349899516968988) (lf 12617318460) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056403) (lf 900812293779554344)) (node (node (lf 51129237020685) (lf 666609716570521612) (lf 51129237020685) (lf 51129237020685)) (lf 876621) (lf 139104999932092) (lf 1135023667417153620)) (node (node (lf 15503532199) (lf 90165859352590) (lf 15503532199) (lf 15503532199)) (lf 66526426882121) (lf 3359031) (lf 8265006128515753967656))) (node (node (node (lf 2751668233) (lf 9372063007504822370404) (lf 2751668233) (lf 2751668233)) (node (lf 1368215) (lf 87966836146208) (lf 1368215) (lf 1368215)) (lf 15369781412) (lf 1026904287253135384)) (node (node (lf 14429642899) (lf 5903624711100845686792) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 901208) (lf 4362592303) (lf 4362592303)) (lf 16712114389) (lf 1116999921515298860)) (node (node (lf 122608365592731) (lf 9395585036) (lf 122608365592731) (lf 122608365592731)) (lf 1925315) (lf 70926889590881) (lf 1135032459752079460)) (node (node (lf 32438747504683) (lf 901134) (lf 32438747504683) (lf 32438747504683)) (lf 14832853147) (lf 3227975) (lf 9298275998224501112872))) (node (node (node (lf 352267) (lf 417806) (lf 352267) (lf 352267)) (node (lf 16711688377) (lf 87968312918048) (lf 16711688377) (lf 16711688377)) (lf 57731139051561) (lf 116557561364508)) (node (node (lf 101715631349897) (lf 90169080578056) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325151) (lf 1048686) (lf 17114325151) (lf 17114325151)) (lf 113643749955258445950943288) (lf 878307492936286266)) (node (node (lf 106113677910169) (lf 999876089399148556) (lf 106113677910169) (lf 106113677910169)) (lf 1695943) (lf 3211535) (lf 8264898033328603856920)) (node (node (lf 59927477723149) (lf 693635712381304852) (lf 59927477723149) (lf 59927477723149)) (lf 105181121531399715324264476) (lf 3293533) (lf 9150593962542034059310))))))
set_option maxRecDepth 524288 in
private def p17226 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x152a14dc22905350a6611482988a9b13dc2a6411581060452047c081011d141627a85048aa313dc2a840ad845a02b2122c227048911ae27c846a88cf13e42334b1389ae2c4a58ac4f9162911a627c846886570c64195408d81020232045c08101152c4627d8b10875b13ec1d643af89f60eba1d9c4fb076512ee25d8b248c7b0b8431e46078c42181a5b8c079024a02945b880889773099407d823901952ede0ed81d302ae05541324bb581fe076c0364bb387520d2c19185e90c6a1772311c34d06ae1012304c6090c452ec603c848b03ee1db25d7c54509492eb618a8ba8975701240da4ba980aa015c1324ba781020dc40454ba589121292533c08106e200fc045407589fa20ba039c073002601d20ddc53307f506ce0dd8019036528e62d9859a8b2b18d42ca49a5934a047c09c8a38934b299c0968a2493332aec2968ac4932726640978141132526664cc812713492e160418b84962f08a458b4ba38e2e1ca42ac872097430f7420247e18a6612623efc7df0fa615643f0429784520bdc14b4b3989ea2ce24f8c52f0a6627c214ac22905290ec627d83b0973f036417d8160968f00840da458781022d1a2b8c5710c6a161a5cec42109f6038c1d845898c5616225bec3dd16f92dbe27d8b6e973710dc4214b9986da11141c64b97805a0d925cac51d05292e4e18e84c8972310c41fd4b8f81f201ba2e5c6210b9515f62e7857c8bf318d42fc4b8d87ba109a5c5c4e50a792e2609d83fa970f020c0548540970b02a41f2811497070d441a68b8189f613dc2104b2584b2131423445998c421662503c457151523f610082208f8b2c7424c46198c12186424c477980e201bc14081028edb0dac01c8b25011110a63048618884b10a41ab84248e4f0d641b084228e13037c1d745bf89ee0be42df454f89ee153a149c08304520a4a382c7090ac21c12391c76d0ef21c8c2a987268ef3156c2b08778841b08343e2471f8e3e281c47e874896ff12fc25683a08d63095412881688d5b1a9435885610d592df622084088be317c41a5429385ee0a4a284c4f50a112dee367810b0d3d1f4627a87d08a1b13d42864b798cca024c33746158c6a1852595c2851655035e04182f101c60582014c029004e005400e835b01b6035a146c22502160a3235ac22505191a8e041825504a2058231ec2dd05c61a8c47686b48c7718f431d4b77887e058a38fca070e3d142e27a850a96eb0f6c0a9810e96e7176c3094b71821e164c2ba4b6f87220ec25b6c015004a063c16680ca8b7718c42dd4b6b816e08d22e1c63d0b852d8e5b186e496cf2d9c33d81730cc92da609689fc96cf05bc0bc86a496cb020c1638b4c96c71b442ad86dc837f06fc2354b5d940624f408f89fc967f13d45954b2786b60d4c1c6494b89c614ea38ac715167d169e1268b270b4d1d5627382468e2b1c543aa48ed85f22d7211ac2230469234e27b85170a95231e041808111da234c09488c691db04fc09288ec921702bc04180811216020c0408131023a04d44a54b61844e0b3413a84e704892d7e041841d02c52d760418b5b8452148c14d47558e4e15943aa4b598baa18be318862e8493089c12447158ab2156c38a42ed810608a41764b57844e09d41224b558546042c5124a2b859a0b4436885650da9281e503874f0ac21c52503c55f0aca1c8a4a1c6d50abe1b820b2c0d905e205820b1c16304ba0592485c90b027e04a44a1495789c6116c25e853a883f0bfc20f490b810602044ab8a07024a28aa176c2ed0525107e04180e3083d141e27a84e104f6141a2dcc6390b7116fe291854e8adf15bc2df824c8b53175431885a888db070c2364591860a164431885d4920713dc17e8550883f107c0b44773845213dc29184c88d971b2c0cd81990de91b2e36b819d0d95090e1138242848f089c123476d8eda1dcc2ab871e8517089414548fd8ac61db246bc5170a99233646588fd11ae07c446648fd919607f40f7890a9197020446588fd03ee240a5a9c28116a3036c08241c5832607122c5c6210b152d3e1c883a08a830f7c08a44b582ae055408c8229052a12d41324241844e090229fc541095a14fa5a6c2290a3a0a625a5c4fb01b60e441d74b3784520a4a3e2c2df0616093459385d088c313d459b445f89f2070422684688213117c25784608203042412a81008f871f143df85590f852d26274845a968b0414308c0811689041e083815d04c915b62b68610968f0dc45a2c04501151f4613f850c8eff1f4427a877f16721f42196c31906590a0e27a82830a192cfe3b987490aba1c7a307cb3f04ba15421d2c4870c2a18d4307439f873e12c41d24b43895a12fc1ce4b418406023259fc4f7075e12fc2a54b3d837e11b2285c2830a15035e06c80d708460d8c0184b3b81920e8259cc2850a192cde142850a966b070c2248468966713742824b1b81022c6a0f2c07f03c916ae31985aa96630fec597c5790bfb18842fe45b38ada16ca596c0f9019516b631a85ac9657136c28445db8c66176a594c021003201c2593c63d0b7d2c962bd856d0c32125a591c1d700e12c6617f851716312c8607b82648b2718cc2c94b1f8b2a18d42bf4b1d8c3218242bd4b1b86de02322d1c62b0b452c6627b841d0a9d2c5e17c8523052d2c560df84689627099c111819f055e08ca588c0db075d2c3e133829f060d) (q (ReplayFast.packedGroup 6 0x1e8a614c83b15ea30a448e8c39866e2b7261bc9dd071a0dbc61ac09912e530a610d81d718462a4c4b98c29186707bc5564c2993ba075c549883b065e30ac5738af5043630a4611897306d22bec02c806f008228645878aad0af616cc5e4483b9856309c53a8c33123a20ec5738afd15ea03e40358c35143120ee57d8afd15ea309c53a821f031e061c1c5844305762bbc56e82830a8a13f441d4c3595ba0e7c141839909fa2092619c9dd043602644b98c2f86de023a2b8c0650ae202ea615cc2714ea087c10d8b7112e630ac617891d186302644ee4c2f888a2bf457a8c2d00d62ce456e8b9909fa0e04417843315dd30b6222818e98572bd41978b9906fe30a6568833115b9309e10d8c27123a02744ee4c27984625cc612c09b13b9308e01f8b1a8b370c4c0c74345868a00341a381550512166c2d981e882ab0a240978112815702ac0aa8114984309dc1204c1f847606c260ec1d1032606c260bc53309121f120e5c27300be072a5edc32708d92f5e13c80c90209202e0c986448b83020c1f48291101501f603e848b03ea0a241a585c10b3216cc089800b17f12e5e02683248ef310fc1c6424b867201bc19580db0ef103ce073818e81e303cc12580f08a0309ac280493986de2f5a497c0db0761202e5cb81188fd72f6c03647e7888a1012191c37706451e6629c845a8aa31004272853a8577107415ac2ff0aa1031e4de89dd08ae276a062c0c7018a00c2155c2b505760aac4054797925e07d449c47958f2e1f943ca829f0f311f963cb82a305521f9a3cbc7970fca0ac43f5449d8192305a24ac333159d0cfe24a833f0939306e22b8970983308c44ca48298752115c4144c1789da091a60ac05306ee025a583cb0702a627a25f7c4d117dd304e02480ca9823115c44c440d825a0f640874407880e0d442064c0f86de022a2e7c1190b9e045220bc545082d3036102808e9817005c04547c586d61f140444c0982ba056c0e94c0787520c8e0298322980b0f940ac842287ef0e641fb4bc186720e3218ac575011103ee07d8315031d029e07c8041061e0c4c18a8bcd1752029c5e04b7596ea0452601c36f0c21300607e823701952fe624581e896b3141c0d845a98aa2152c12884ad0a11146e2d4830a8a33146428d836491eb0dc420248358a2e14ea269c4d10a050ace269826f05662daa419c2fd11ad1f2e25584b907411f2602f817b11e91f1e41987cb0f9211bc3e34833906a11f423b8832906b20dc239883485c30b84184c56104e214045ac83088a9f145c2a74b9187ae2e42393c31717f1120e241856d0bc51526023854886b30d64393842105fe15325f6cbed0c55173e17b85ce97ff0f7c2024bfd869617f41fa4bcb82b218aa2bbc3e51795004603c81ef03220224008857697d70fdc1eb8bea97f705640c545a58b4a186a5fcc637091217a25fbc19103452fd621485c097e7122c2b545e98bbe17a25f8c52d08760ffa5f7c26b09fd148e29182f90a992fb617b81188b1b16342f84beb8bfa0d2a2cbc5df0b2d2fa607183b297cf0de42b54be584f209125f1c58d0c010e561ca83b097c302a408c440387ba100a0d4c1a900612f7e0a683db021d2f7624681e48c6f0dd431b4bdb804206da5ecc489092d2f5e01f808a97ab010c0384bd38b1615e2310c1530c412f461d483209057119441541a7810602a406581a700612f3e06584ed01990c861ba846506412f3606580cd09da090a5e5c1590229187605281250c392f260f78b3a978f16b459d4bc58bbe17ea5e1c3a906452cee2468191167509ee13d8508975700ac0da40d397560912067c0d3002e033a5e0c1d300d92efe2cc834a964303fc59043f787ae0fda5dec43709fa21025ddc4151773181c2f04bad808e080c58d4b9581ba03840184b7582ae046414a85cf097e12b41d0840a96e30dc404743f7885e0fda58fcb1f012d2d062f685fa8c7f2ea403644a989e212a431f4b3b841e0792320c193006117262e48640961f04fc01c80888edb03dc0e9464580922ee231cc3d9014a044a31bc465064918d619284a30c6718242f146318086075c036462b81520452314c30f1759076e05480cc83a7074c0ed8264896b020c25a410781b2041a313c0790ed9188601c8b708c3b01f45ba460f89da2cea305c4f70c1d15260408b4083c701fc0f141e980fe07a20f3c07f03cd1406277850089ff13bc27f450389de140a278c4f10a91151e2788546821b01f4086411380fa044a088c07d02210c8618b8320864b0c5c192410f80fa043a119c2230465025e03d809686470c5c19145d985ba2c3a044c0790111173e1148b948b9317642e444a98c6212a2126c631049917362e785cc8b6b173c2da45a58b9e16922cec5cf0b3916362e7858c8b03173c2c045e78c6a179a2cfc60b0b3d1836313860c8b07189c2c145f58c7218da2e2c6390b8917ce31086448bdf18842fa40118c5600422f6c62b0be5177e31585de8ad718cc2b545698c6615a22f5c6330c3912a631484a8869717b41a545e98bd60d2a2f3c5e9069517062f7834a8ad7179c1a5424d8b820932008c56b002115a62b48010967b020c0b14b2b89ea2caa0dfc4f9037d1c261ca870891af13dc46b446d89f211b22a0c0830a812cce27a8b32966b13e459a4b2589f22cf208bc083022d046604181188237020c08d454b89ee) (ReplayFast.packedGroup 6 0x27b401980890af217f41fd852d160d06160a98099124905564e38153155d02560f781f3012a08ec4e78153158d02564df8153153502461b183530fcd01de17a8b3680530244041807713fe268c01487ef04f20784525813f048a110c0c28b7914a219ec481869b0ab6155c3488b3f0d290246041807713fe00a43f7827906a600541ad80d9030204141c6824500d604fc24e8a4a80ef00a43f78077132e0494122818100ee265c3f7812501ce08bc01c80a5017616242fd858b0af216142c989c7005209140f08443030a278c4f689e507b20da431c8b0f1722055414381eb0a4e0b644e7407780521fbc13c80e7045e01dc048825d020a1d542218445030210ac323866502a602545578a2116062c2401c80a507b20da4246858d01751d5601487ef06a600541ad8754812300a43f7827906a600541ad8091020a20740c08755848a0e343aa842a903b00a413c8091020a1fbc1138015003a07842158665048a054c22188bd03a615a61c58070885704940968a1e83c30d8c1a9844508122d840c54091805203dc3f78091024a0264471409181b200a407b87ef0cca09140a9809908862492014c7ef04f2039c117836300ee0d6c08180db01b220744178837105a281401c80a5024a02ec32386650b0a162c3ff80910af210ac014856911da29ec33b836903c22c3a41bc22f01ce1fbc13c810301b2207441789970072029409280bb0b1615e421889e8905f297c4e3882d823e052c332481d8106268c40cc09b1451205604d89c6805310fc01447ff8ffe26cc0a689e48fff054c0a58a7c8eab01ac24e42458d0e0054122473d810628cc1b183530812139c1688a4d14a214240fb867f94561b72218c1f707e30dac04442458ffe0d4c013835b04f20e34218806b093a0e7c56b83ed09ce1d5412282d112ae06d21f6c3ed07de0fc439e43ed8cfe0fb434a449d86c60d4c0138279080a1024276849d0742091426182d10f3206d2218c7ff06c60d4c13c810500520364218818b0f6e2d8420447ff86c60d4c0418279019203e420287b70fde1ffc4758907025a19fc1f6850d1256249c34a869103ee28ac29f47ff8106026401989a3138e04b433f89e907da07dc24587c48fdf02044b5443181021fbc4bf8431130d1fbe3f7809913ca10c44f647ef924a10c449547bf81022614494809913d51ede040892312fa02644f147b586320c6c49740e581ca0ca45b747b396720a0c03947b185062ce403644c98a7213223bfc3dd070210fc2134207808e081c046432588860e32120c27904810796246819103de128c19281e4894f016403844a587322b7215ec0530c6d05c60868171057911262a28afc87cf2ab44b981f31581080e054862b07ce1504056cbcf073a0332033c9dd008b011410a80ad0712019c252891c808b02b41c4804500ce247457d8af5107630e42248203043a2774252c099011e25ca224c37d13b9080e11081eb15f62bd44ee804b0132080c4b98c3f175a15fc5498bc71559080e04c809312e61ed45d6877e815b0114033891d15f62bf457a883b015a1294568833506ea11943d185e30c1215b42538221089212140e48a9304061eca253c20b08da129c40a855d105912960228067094a2472056c04500ce247457d8afd15ea02b42a28aef07020e341b68ae715ba1f4419b84fd086e20ba009c013168d02b625280ad15a112961bf8c36865b008422f832c815b2bec57a833506ea11943d185e30c1202b2022cafd15ea1ec4022444995f62bd456884650f46178c30483750f5612842ac855b0f7e206423e84670892205a022c38b00ce247441d84a5042a01143d9cc3112e5011657a8bad008a1dfe0e48a92894b019c48e89dd186a2bec57a89dd06fa0e2c033891d15fa20ec5d68a93039201140f5821d155a123459d820f0b5a1ecc3db861f0aba1292022cb1b0efe011450c47a386ea2e5a3bfcafd15ba03ac3bf843716e22b9a056caad091a1282033cafb00ce085410c8c2312e602b43d189dc815b2bd457e80ad0f6313f456e40ad90762ab4033821515ba01cc611897315ea2bec0568b390f6220dc3f7846d03de01645ea8a928f63308c4b98af506622b441bf805900e20cb40218b35152607bc3fa847f0f611e8e1be820b15ea02b457e832f07160ce456e8ad108da13f402986370bc617943048581094e30543d1809b02922ce40c68a7480cf2bec4ee8c3d00cd1e8e40e855d10a1019e4ee883b15f62bd405687a312e6019c039833915a2014c19786370bc618241be84a30f57123455647a386fa2eb46118aad152607ac107848d1676189625183258b6a1892056c46308ca2b44034c37f067201641964067984a27746158af515fa2b7427e8b3901ce2bec4ee837d01f203dc3d18ae706da111461d83850672019c0348ad108ca014c19285e10bca17bc2c08c410e921d343ff885107a2024c233845f07521eac261803115de05640564c4195fa2b742198aef07ba31040a4842316de1012620cad100a62bec1be8c3f812e30f61078aac987711144178b9908660e045774c2595ea0cbc61d8ae715ba30941988a7515a20dfc5cc4c3b93ba1e8c615c09b14e930a622484668f470fac57e8af501f203fc50c8add0a1a1e8a41dc21b184e29d457a8afd18562b9c41d8c291872247461180f912e6286456e82830f470e7c09f84fd0732))) (q (q (ReplayFast.packedGroup 6 0x78c1a4800b022500a60c68081010601844a4893512c221dc43c802900a219ac32580910d2a02544b382cb0cf605ec028818d0cd60204030887910ee258449a8083129200a432580910d2a02544b382cb0cf60b1433b82dd0342141c348409581060a74144821b0cee19a44768245166e0a4c139869b0cf60bd433285570cde052c0a8820c812301440c68081010601844a4896116ca025433b828912cd0146040808300c225240148015004a02440788051059a2d844b380cd024204bc4aa827512f9014607880910102020c030894900520144090818f12a901460c6808100c2259c16886d50da201444c340f1812205540c180910102020c0308949005200540128127025e24fc078897c83072d940c68081010601844a4896705a21b3c085869f1632261c2838b6282ab0244040808300c225240148015004a0b345b08967019a04bc200897c812302040418061129202440aa8121025e07320aac1550a0e02440c68081010601844a489350052259c0c18955029606b43918b5f0d5906b616581750ca5060e040806112ce02440c68083129206b412282cb03062dea0d6c08100c2259c0aa85070122020c4a4872311da0b640d6870502160aec35641ad842a0204030893512c20a1c3754155810201844c340918102020c030894906c60d4c204897d025204bc0aa893f12ce13b411b8061010206344c3850901221c7a0c6c081010601844a4836306a606b449f81df031a04a411f840912f906360ef8061010225844c181f112ba06b4014801d0c62234434a864b0922017c345818d0cd1077e030808112c2260c0f8895d005200745b2826f0cee192c0ef866f042e18c4334805f11a109be0d68b6100c2020449f8083129200a408e8955031e08fe0408061035a24fc0418949023a04a40e6c955088a25f20d6c08100c225844c181f503e2257411d89668357302403641a1899a0c22048c2cb059a02420c6c27709d606ac1234185832e06b40c2871880a3158c2b286e10dba139c13d404f809e0144126418584da146c0e640f18802033204ac2d10cd502464a186dc80c32754014809900c202440fb81ef124e00a400e86311539024600e89070c622a140fe8ab080c32a9404c8091012a0184480803b01e215ec218892681e316cc5e487be80c3018404882010cd5025600a8029003a01b40e3822f0c622a2c0c8803b034216842d58bc915bd018655c8029003a01840f981f9138e2a1404c8631120d018604a80290106005400e806101360264078821b00da241c47c8289047e0bb45b28293166e0a640c68251095a110c284892b030a1ab211fc099120e0854374820f0f7d03c607886cf05122a92078c08305262cdc34f82f501261b1a030c0950052271c144806104361b3c47682ed16ca1b94368843b0dc1018600a801d00da237404f89b300c2017c03186590caa0bb4149838b0319018635d865105da0a4c030818d07161afa04ac083147902460418a3d012204b456b40918106024408f809b134502461b183530122020c170842b059a102416082cb07da08fc5148a5f012a07bc367810b087e2cf434f4091810e08fc04182e1085608dc04884ed06c60d4c078873d0812047c1688a810a1219fa078c23f01060b841f680af005210b44d98a29087e2cf43ff864f0d4a09bc04c863d0b2203c2216c2e101062ddc5b3442b87da28dc08f8a6487db04ac09b8a2885c300a46168091047e111413ac0150052009413a836306a610245b68bcd09da08740138015043e06d429e84bd08b5091616082ec847f02442768029010608fc122831316ad09160418c2d047d02460148083002a00940668091047f08fc08f8125140908fe4ff8131145105561f6874f07e61cd204aca650476295a014c083010202544d189491032020404180951292268c01480f902a902563f7824505c2025401480c9025a08fc07c80910f6d08fe0418163047e29ea122c2e1012a0364041824502c210b417f82f10d2a1a6c33d8557150109160c0824485c3025406c80290192020c0b5816302c20bec11f82e1102a025404180d902d60584178802905f60bfc0648163047e0b8408f867b0d36026c21586950877155c4f642e18102258449a897d024619bc143c20f130908fe1b1835303c310fc2024095805203241b1835301020784170809512c224d40a586650242048c4b3897d0476102c4ae82d1130607c434f409585c202540f08287005209e4417811f105a19943ff843f13c627b421586950a62273c11f823b0a1226fc34881ef0ac210ea215c02916ca19dc14489cf04760b4421589be85c302540f08287005203241b183530102255452f82e1025604b45328a7b047610fc2058a570ffe0b440f7869e85c3025452f808112aa0784143802904f219943ff843f14f62a0421686950a6214ac532823f0476142452b869103de0b8421dc66b059619ea216ca5f010225542168028850f00a4064836306a60204202828712aa297c53d812d0d0e0fb4216cb650cee0a24532823b05a2295c215c1ef0cd50a1e1b18353080a0204143893512fa052c0918664850f0d8c1a98405023e20b434389e3087627b20f0c083134602044a48819012b00a4041808101f202544d1894902ab026447540958fde00a4064809101f21edc1ec8369025a0914332842d0886055404a818511ba) (ReplayFast.packedGroup 6 0x76e13584d283a70da458740db81b62dba0e6c4fb0e11072e24681e881a7034c0d9415180b20ce40a841bd81b2059a0d6c3df081106861eb8414831b14942474185808203e40ed40f1808603c20c1c157061e062a0bec37f06722e620bdc3dd088210120bac049183d05be1ef840a80ab0154037876d00e1015602b80551642074c0394165886a0ea41b9841482c301045c7415581f218c20a8c043164503be1bf832a81af00fc02c837f049503562d185ae81630c6c5c940a189be141204ac31707ae0dcc2b5407787ca2f2a036c07b00a60cc4393406b87220eb2031c3d717cd018619a863680bf0e04192405b85d2145414585c90a8d013e18c805b0c8100961b98bc2803b135c11a401589a208ca008c011043e1c64027802500c6004400e821b0102009c00a81b9129a009c00a86d703720542012c011004a018c02f806103de272404d8a6080c3018c008805f184e061202fc081005307f40f8895e803b007410f8718803b0074012c21b0dad0076345804f003a00a40408087030a25340eb823b0202232449d80eb0cbd007610d86d7004a0074027c1790d15009615b82a10ebe2d94381401d8102254453481f714b5004603186c1012a028438c826d003a1aac31e8173002200943af804f053a0b1418287030d161744289810b0b861ad2027c09501421c64012875f02e6013c38188ed00ee1d8c3768557012626e2027c17301060a9402f8a24804b05cc041806105a21c0c5aa868a8023018c04a80a10e32007435581730c7a1b041368081004e005437a81b70022082414e83050baa174c2dd85f5009e01ac11a84d109aa0092035c6f50e3205cc035806d0ebe158459c875a80db2cac345875b0172242c2b2873908021d1a035c70301061a2c0858a2c80bf042c345404f853a23b416487630ebe1a2c26a850f0aae08d429a83eb12150076031809501421c64041806b003a1c0c47682f70ec6058417180d9002100760408063012a009c00a80a10e3201ac0db8209053a1bd435186c104da020c16e801101b2058408182ff015e1d8c00e85d90ab6155c012c75b16561d7a00ec5d50b7608d4268850d0eb500460408095004e00540db8209053a1bd411186c101421c641368649003a009432f806d02f6017c464830511e2218c47d88d911e60dac2ea804f0022032c46f4011807602cc058801080d72cf420786c104da020c01480d5053a0b44162875f0e061a2c16e8179060a174431d806b0ec62d7c20f82ff0e8e1d0c0b083bd01b2197a06ac6a3167a0d8c1a9808301020a4c38180d501b2040c064868b02f20a8c4a881e1134903563608083002a007432f806d02f6017c3e488e7051223ca050c6c10106009c00a80a1032e06dc16582450e06084c11286ed037a0b9407786ab01ae0bc40b0874301aa0364279865f04e6169c0e540ef848a1c0c0498183010626ac4d68289133d028604180810412084c16582c3061a1bb437a87030d1606f417280a10d56024c0b7810b133d028613482230106035c0b0874301aa0364279856f0cbe163c02f8175016603ba04ac083004e00540da80a102fa02540b286aa812b1b5c0418081012a05544a6892d0296251204ac6d7012a06140c1c16f0d1505f636b80a10e3208840be81830d5605cc0c281fd03de29820c2c081129e07c44ac418381062e7a0bec6d7002a009c0da8719010200740aa894d125a05f404e87470ad2232a0aac1510136270c0fb89ba82a329640fb8a5281e3075c0da40a389b6141203bc08300ed024628986b480d7155c28784f080c7018c38c821d043e1b5c04080a102fe0864189868b0d561bb404380930f2e24c2031c353004e00541ad806b00c61d1c1c68215042e1b5c36081b501422ce43ad815501220eec1e087430e72036c5ed8b6f0eb20ce423b8bd70d962a42031c06b00c6085410b80a18dae197c0408027002a007436081b500da017c466406380d6020400a801d0d16085436b8087042e0e2c59c86c10e5601c43ad848100c62352035c0a30dda0b7c0b5821b0dae0a0c3ad827102aa024418585d50bae16ec2c1806b0cbe0f1c1e4874707161caa035c2830eb609c41a9835b050202843a3838d0776060c03587430dea2d440a882af015e08d2050c16b03021aac3458093010e0282051c6ed05be0c040b58081004e0054360822104da03c40148adf0dea06dc104829d060a17542eb85bb0c5e160c051865f16721d6c2688501046a15940c687468147005400e80e700be01b4051820f120d03c636081bd04da0b7c0b5808101e2082414e83050baa16ec31781850dea06843ad85051672136c26f865f0ebe0acc39c41a1844618bc2dd86c104da13bc268824d046a03540c68b270e8e15941dd83c117de1d0c39c847716de0c9c3ac418d8d82005400e844507161cac038868b00c6231a0c2c26d0a0e0b443ad875f031a13342b0838b09fe120439540f18d820c040b58027002a08040db80f10eb60634222838b0a7e1cac3af84810ac206120c6cb270e8e0eec1e083c70e861ce432f80db16de09e406483390209060e0c1875b09c2142a0c1c3bb07820f1c3a187390cbe03240358b5282ab15842ad85650ebe1d8c3a3844311a5054626584d10a161d6a078c027002a141c14181b6812b021c34540918102261c55a81f71615018604182c9169901462d5859303ce)) (q (ReplayFast.packedGroup 6 0xe261ba872686a3147c1b2434d8ada15ca172c33305c90c8e198882a85fb0f7447a42c5862e0b1217dc077146909f60c4818b04fa0412159c51d0535061e07c818681e30e240784225827e2cc40e941c3857a05fe31980ff88ca12241ba84a281ef0f642178153053103c610b80f700860e1c0388b2905660c8c07f8215043203c40d884eb08b612dc1c98ba881ef04240e1846d07720e1c10b832301fe03dc07c836d06de019c0bf82250656085459c84f107322a341d78ae4844b0db41b7844c82ff019c084846d06da0e7c1c3817f15b611a4545417f86da0e1c1cf846d0212019c112836f06a20d341c883b1096212fc123817e844b2a342348ae482ff019c084853b05fa109c17d817f02b2085416d829b044a2b145438965086e07f427742fd85fa15321dcc36d064603e41cf80f7070e070c1d983bf00ce04241e283b907320e4659c839088d3115c234449d9836256a1dccacb151a2b941dc8ae2878b285c50a8a0f14120ee6198882887230e441dc881f078a20fa1dcc3b9077620921dfc3870f660efa234c8230f9a11e4422444d80ce25ac5088ad715162b6c56f83e9827e07a21dfc21703860dbc10a846d021225ac0338a8b15b60ebe0fe84d287270bec0c54391907a20841df8840865725b41cc893c86470e1c10b807285df130c58841c380d20ce41a680590656070c108846904ba0bbc17d84c307220eba157c06708ae256a153c04104050a461f4829082cb00945dc816485430e043bc41c183821134235429986f60ea45dd832283b3141428684af04a611a2064c39f015208e404182a1098e2d0c0218ba90532032407a826503b2064c0db803109d202c214cc39f01522d0c5e7827b073a0e4c14c42a189561272112c795044a0a9c3ce82a10f3d0a9e15782a70f411456024823b03710a2e28a828a894b129450c41138b3a16d4089422d8082089c1168b2c8a2722744608bc9114d142e1088220834b064401e81a48457075c11544c78966131c1ce426d87be09b2148c0a90522046209dc13b0a150a4e100829285830dac0ff82c088bf04d44b64413964a30a422f81b486af0d5c2f14299852a04620c6c02f031a0d92030c5f30c2d01360268060839704cc11881fb0a5e0a620b8c5e10c0e104a05dc231014a0a240e585af0b6216242cc85cb02e202ea20fc367083d120e23283350392115c24187a2857f08146174299857e0a6419f450f8c6e2dcc24b450b8a660ffa124c4e704910c7e18f82090662246a281c043056514062d2849689ff04fc0e98b2f07ed10661ba854508660ea420c44d586622f42139c48d0c4a09ca014c02909aa256a269c45709a513c650b84f1141d13ee366819d0db113ce25f853c83d3115c0f444f186621f1a05dc03d026602ea277c7e90f5a06743f840bb846202ea270c8310c16209a26bc299057d072e0c881ca89ab07dc54141a58462069225ac287127a00f44ad4287807600e4504410f8752053414383db0242180c30285950bbe12d4087443b83ea10ea115c0430455134e3f987af08ee1fd2086c10d16fe188a0f7c8a903de227a264c893112a09921abc609094107a60fe84890c4d044629b84c8821b0d5c1a6862317161022028c23b05a5002e0448051051215ec2ba80930b66164c086811100160d240f444cd9692130c1d044cb8a622e6a134c43704d112f627e8846897305641c8c443031509de0d98277072107560ea81cf04c903be02c833901dd12d6003802482c3016419c8160868712d408a434186820d0c089c113001607a21e4c3a90866151442440a781f20f2405344a7887e2e8224ec4b90739105e1be83db02a6105a24cc5070a1213740db422b844e08ac0d844958672129a15bc31d056d124659f850909be102a0bac049047608fc0ba802b032a2d24068444b840205d221dc28917f2002c08642bf8a5e0c0c15f42c18a5e0b02216c31311f910ae427885d0aca206a20fc52d058110561a584038bfa0ff21f6c07907b62efc30e43d38786140a1e4c6290c610f06244852d09250ef6222836d08110b2e11d82ca87230b1c08c4019805600640684377844e08a416942cb859605d21b1c48906b714bc09e87c486a704f4044434584160882027c3df0156013a11fc201047d013e024808307be18ac054804e81b3063c06c818a84eb080413a41a18752068218ac0f9031d08ce0a1823280a30a240958051062909ee11d827a864b0db421f8402861711045c64309827e14b43e2430181d604a405e42f180fe2fca176c3a90e650b96026802485c316545ef42cb8056304a162c48906ea15aa161c48906ea179a137c121051209ba160c489093108e607e8238856f112c1b242b3844e08ac25984c508b606da0ecc1d903a20992155c3a9050d08e611c8c12825f0f64097807c854b122c5fb85a509350a662e6861a852708ec16a4287829a0f6c20a427b8152304a0d7c3df17c106a60d781a884ef005c5d5427584760c4c16d427383222f72137c3db029a0442136c22d0452046206ec0dd01b2304a027c157009e1912134c4fd07a509362758242849713ec0718264848b0de45d7423f847606ca036c37500d908ce0ff8c16834f01240d3422585561f92111c3db0c41084e0078344841b0ddc6034209866e12520f1c04118010636227818c802b09ac00a41e1808630720efc3711819) (ReplayFast.packedGroup 6 0x2b4166c2ed12420b344bb42ed8036303a166c09913c102b6176844515c20b34056839e859b0c6c18c82ed08860eb422282cd15aa25dc5758af318060ea450e83990e650bb616682ed093e25dc57084b10e6e0f1c39d44b19806299c1cf449f8036008c3d843c786360c641e383bb0cb624bc399446b89c6116a176c397059a0d744bb8ae111ea300c2588aea85cf18742cb820c859b0d7400d802d08d62b1417383bd088a12cc25d80f901960b3418a42e7893e021401680ad05ce13042bb84bb143a0c6c18c83ad027e2c345808b05096e0bb2260c0e714010f0e1da83c30cb902b600d831b005a03e405644b18732287224fc31d06322be456a8aff08ce1194347446b88d60a7424f84b1097612dc34144bb86ba0c6c1cf83a109ca0ef225bc39715d612ce1ae834f0fcd127e235829d07d6127c057839f0d060e64570449f893e2874258c02300362ed401680f902aa2f3224fc9e108e30264490446b82862bac016835d02560a7452485cf07790ab633e86ff055a1c92152c1f1054910d625884f2821f10d4087446183ae01ca22ec0e716d2284a215c099122510461ba863487c3145c26d853c87a713a426643cd899e0f4a1cac4dd072905161ee8408812302440a2859f0b8d0d461a8854c828f0514073814686ef2d740738953023a251a183c2051845039e09f830701ce049451e40e7824a0ddc474812501ce26820bfc17f09a9039e05781250262289c1f0845d085605f41b68445027a0df4244836b146a28ec5218a4106620834232806d0752178c2f083d50c1217bc2cd84050942039c1cb8411079911761b6844507ba2df41c084a709ca0e845a784bf084610840ae854c8857049452343e1824a29121e5c4fd07950d5e244854506f211941ab804c86ef02641bb43d189fa10cc1e84377824a2682183c125147d0c0612a825102cd08d605c823485d313941ce42e18a322e2a16ac3d706f22ff214ac0a50601096e1ef8371174e005c2a085cf0232102c17b82e1052909661ef8b870726059a12bc38107c20d92115c4890662143a114c4df08c107be020806e83bb1194139405b8856016c0ee81ef10fa07c443741ef885607740cb81fd03dd077602d824f04ae10ac0f5825904b6077444f887d045621a445481f3158212dc04f84c883bb077402d842b03d6134c174821f08d610ac0f5837683bb016c21581eb0452089c0ee82e9043e0b5418381f708e10c1e43781ff11410ba626284b3044e116c0d941dd80b6134c215405b975a2264033842b03e2229c21581eb175a019c2a384b3098a117412c824f1846077428482570982153425d822708f60e2c02d81c9033221ac409880f0ab2204202dc42b00ce07ec0f881eb175a151c25984c508ba09641278c2303ba142412b84c10a9a12ec11482270fae1ef43dd87d50fb61f3c135805b05160ba424f85590b8a1ee42e98219060e1f02269c86d03ee225a25bc31306ed11c60fa887088d71304259853c88bf118c139442b916a131426084b304ae093c26984bb0a9a1424215822b08ba019c45c85470fe61fe43fa849f0ab61f8c10c87ec8857134c25d8069049e12cc28482570982153445a8215043a10ac44488c5117e22ec232845f041e22a222fc7fd1012156c403442b8436134c25d8069049e12cc28488b5098a1304277850308ba151c21585270a7a0cfc10286130b56176c22f847111020af410788a488bf221c289887a8857140c26984b3098a11742a388b5097601a445c84ef04360874127850904ae13042a6825908560e2c2358554885710ac25b845e8a07086c28184d28aab221c10788a689df086c10e821509a612ec12b84c10a9a140c26284b308ba151c12784b30a121ee43fd8803100a20042ad84771185134e269886510e6026444044d3898a1304259825904ae093c25d8865115e2eb422d88b30a9a142445c81dd1132134c23d81c9043a08141c5853d0f861f7c2ab85610ac6215a25bc4ef096d016e3eb87cf0fb6156402d4547982222ba22fc8170ac221321f6c3ed12a6117c49e4535928e25b4094893c83a3010c0e8451b919e027449943ed87da284c0988a6e87db04e409f8a0286f729cc0988a1683a3074428d407186f60fb2009c043002601c2173c2e7025a04a44a042e793220494511428d85ce0a32008c68d002200c2263c535098e1e9a29ac5350f1a11bc3c7453588ee11f43d2446b88d611ea295c3710a91149609b812b144d146e0c981b489ff04fc50644f189e2266456044f18a6214bc57344ef8ab2157c430448192ca07d44af447f83fe07dc550447b88e21f1a23cc13d142511c623c847108fe11ec3ee4479890211d423c87d689031f54240885a898f1ea42398790896f217c42e8555109912b648d809913b509361b3836b12d906a60d4824c860300d41cc8300854f03e415344ab86ce2fc20b2c43502c9128e28f854a87970ea421983ca85c312b425f8611074109be22b8ae483230a24137819114722fe2087c373021d0aae10781c282cb0f6c0a6833106e60aac0b28603000e0b82236ca0715b511a62348a728837106c5f4446994ea115c52a411382261802226c1130be10f165e283f6878307c459d43bf86de017a1dcc36707810ebe1b484fe85fb110417e439584fe14221c9c0a917d90a2e174828a85430db415040df81be0e521c8c0350ae1)))) (q (q (q (ReplayFast.packedGroup 6 0x51e37f835d069e0c6c085828d146a28fc2e382d70816167c0a3816d0c1e195a0cdc26b0ac21c1c0cd86ae84d71c2c0cd86b2822b0d74016811908ee0452121c4d30ac2156c3bd41db86ba0d3c18d837b075a102a090c199015a089c27384b70e52156438b802d00220d74163811906f611141bb40cd858e00440cc80ad069e006c066853f05a208ec0ed808d0052156c36940cd844e139c25b802d06ba04641a7801b04861ca437f85590e2e1004066812105a208ec369808d0051048638b834f0c2209ac13f852512a604844a3427f81f20604353810b04fd09ae51a89650216047c353818114c5090e11384e7096e00b41ae8119069e006c2ad81970e1a100415180cd04f2076c51a819b04860a2c35b41db844e139c25b834f00360b4411d808d00521b9a06dc199015a006c016831903b6034406584e501b608d4200826b032e13dc28b805b016109ae38987170776156445588ad09661ca211ac01b005a0344272831b0739076e0088199063608f4379826b09a20a5c29f829d03b618b42dc823509d21c420edc26b03b60e7c38883cd076a195c3da8712852f02b40cc801100b60d3c00d829f0e52156438b84010e2202e40928a0d05521bfc28e82970606280c09b808b12790c0e016835d022a0c6c18c818101560ec41e18a10852f28344fe829702421a9c50189950882054c50a429f8a2e13dc1ae834f063a0c6c016811101621394388840501722c64506811505522c5c37f423d815a0c6c2ad823d09ca0e8211ec011069e006c11e829f040e0b7c04583ec85bf00441ae802d048e04642bb85be853f00441a7801b044a286429f801106ba0d3c00d802d02320a3c1648a0b011a0fb449e857703ee153c3734247869e006c112423d802202b41ae834f080a08f41238a0d06060ac41518a030dfa1bc422085be848f0d7401682071632045458b824703361bc405c870083370a8c0cd42478d4202e4354423d863a0c6c092820709ee016c08842078e8202e437e4125863a0c6c446823c816b02b400881990e4206fc200873b06ba0c7418d802d044e0b1c08c870705460a7c0928661016a22340888a0c824b139c113834f063a0c6c13c8be5048e04441038891111a049443a429f803600b414f80cc858f139c28e82c70a790a7e13c84e7037e0d741a7802d02321c1c15181b5048628d408586af051706045318549023e25920dac34f00360b4411d808d036908be00d802d01a208ba0dcc73b0a7e0044017801b005a14ec4a584e70eba1be406880b9045e0b240dc86df04e3067c504422f86ba0d3c00d802d02320896045837a837f0d741a7801b005a065c3a684f70a2e016c05884e509ce1014068873b0df20fbc0dbc0b91425008e18e8022836b00a436f4197832e1d5c2ad874c832f15942ae8776802b1c6c0cb831d005e006c18c86f3036e00540df85bd0e3a1834237844708b105ce27e8ab8816f0e2c23a843a8047137422d4011833202b433e81b500221a4c01185630aba1a6434e84db1069008e00886930046141c33a402380221a4c0da81990cfa0d7c1a7801b06360d54016822f04ce008c32680cb02e61a6429f84db053a0e8c29d88350d06170428e869d09b202dc5b582d30cf2286450989fd0b6e07ac1b383d90b860fec14585ff091618620b9c22f00221a4c0da81990cfa02b418e831b0a4e155c278869d05ae019c3b9852d09be284c05b86828047004459c8692802306d40cc867d015a0d74017801b004600b413885610aca156c34c86890d3a14fc41a88331632145c033894b053a13942738671022a199c00880d10cea08940b98093135d089616f834f003605ac045824d01260c1449989a113ae26542ea83d90b762c4c11241b5833219f4056835d063a0c6c0168395076e1a4c2b2855b0d121a7427b88331632145c02d8671022a199c08880b1162e139c33c8675053e06d21dbc1990cfa0e54056831d063613d41db86890aba1a7402d811107c10ede0cc867d072a2cac32684010d0600b400d80cd06ba0d3c18d83190922141c12a8675076202dc34283b714210e56056835d069e006c18d802d0d32102c2b086930452141c26f80cb074109fe4a389a1013223a211ec88b022106d604989cc805300a413f419983320c4c03387d103320bb4017801b043a087c11e8395036a00a436f86b908fa1b621cacaf512e22aac1ca81f70cd911de20e85be872b05bc4b8427f92e630cc5494199815a0d3c017801b00ce087c10e808d07ce1ae423b850704fe0e5459f8b5903321b8c2978a8688ef0d3c00d821d011a08641f386c90962087c23b845d863a0c6423343e787ce11fc240423d863a00bc00d810908b608f40d8437b88ba14d20b7ca73115e22c41bd811f0272290c572829102de0e6c05844e989ca0e8a0cdc10b1469066627d819903361bda17cc2f916b5131626287710aca1d4a269c7770aae1dc2267c2ff11ad133605687250e42154c2af872905761c5a264c55f0e2d13162b085630e99130618e83190e3a06fc35e44bb8d86155c36244b789ee12ce28b80b089632bdc555820f13b5127e24f876888ef1b7c36d84770d71127e3b385610e3910ee387872d0ac21cc21e3c12d14690b362ca85ad087502b616683c7015a29e2166c2cd12ed05be1a7831d063604440b743c781362782166c93905990eb627683a0815b) (ReplayFast.packedGroup 6 0xc4c5fd4185891a07cc14482130899046611881190b5d04760e3842c8033006428a411382260612016c135023a00b2089c289022504860fa8120844f0cb4018422585e215d421842079672141c1418b330fd5080e09f852d03a600bc2bc83490805070e19881c283db052415341e383c611e455d41e3828613fa0eec143078d076e0fe83ae839b00e41a941bb87be06ea0b3c167170d06ee5c38393037a09ea0b3c3df010601241c9816682af0dcc2f482e481a307340dd80d0822f055c1478116837f0f5c1b3842f0a660fd20ddcb4b019506e65768457151d030606081b397c60ff20cbc4a30a9614840a3419181f20b2a0c2c367032d042e1b3810a82430d9c090414b9666052a045c1ed011505360f881908297141c14181b2802b00544ec8a710296290200ac015135e05344d0414f8132246a015c02b1015002e09581f30015032602180f9030a080c0ab80c8802b053c00a41b781522f320dac3c5041900c604180a9006106a609688e8834f075c2164175840205d20d2c143027e04b455e82fb1419068e1898186833b28245178077151d05de0f18ba882cf05dc0b3419b881a05242124017974e005c1b881df07be2dd20ccc17916f904ee232813a823723fc22b891c81bf037c08d41978a662e220c0c4270496108209dc05302750046008835082f30044170417780222e520b9c0110351031600880c482df004428c416d8022069a0a3c01106c900c600880308277083c2468410825f07b459d4125841e0772007c00f068e14040d14121842604ba08ec5fb02331624001411583da0692088c52d0acd042e0a181ba8187286c5058bc9132902fe601897c8007030c00180be819b0e9c07740bb862e0f5c5d940b986620a6205bc36b17b102d61d880e3084d02ce4b2853312d902c61b08358814f08b4053404f83fe013a056c31b04ad007601c801c81230db4253408d85e6235a045c11d0175013e01c835a805f00e4184402d86ce04ea011c26d009d00760ff836280370c5c161401582a6289a008c0ad00220054048808d016a00b405b806700361dec2968a13073e081a00dc015015a00b40458023002202342ab82e30df61d8413382b10036198c0bb80b3003a16e42e98304803700540568091005a022c0118761011a1bec05a8011005e006c14282290e7e0a0c24c80b909760674504408b8022005401680b5016e02340cc80ad0e4a1bcc033852d142602cc05c865704521c42016c0cd002a136c05a84f500220d741a7831d00360c6c01684910116093c05881110a3a046406dc0db01ce2594093894681b728344fe812b1279033600a84db016a00441af834f00360d5429f853b0b82089205ac08d002a006c01680b48123023400a801b005a024405ac0d10452032a048c199016a02443798725002a0044056831d063602dc27882d70ee6137c38883f3036d02d600a835d069e136c28b84b70a76093c2484091802a0d741a7801b005a023404882290816034405a8011003602340168015012208a4068834f06ba102c37d873f0172284c1f78753022a091a048c091002a023400d802d019602dc05ac0b500cd02de1ae834f0636102c26f83a0816b004415c808d0332266416f82db040a0fb2048c011011a006c01680cb03320d3c33186fb02ee02cc1588a0d14060b5c2df857716fa091a046c507002b00440cc80ad06ba00b400a81190242036c05b870705ba0a8c04684c50ee2019c176852d016a076c05781790122042c15d86ae816b131438382a3005a0d7408c831905ae066c55b8ab9083610743a283a91579023606d8011002a02dc38382a3024200b41ae8119015a06fc0468b190d5e042c44784b7016a139c09240b781b6048405b80cd047a089c27384b6816f036c05685610332131422e849f016e036c00880150e160a8c0568199098a0bb402d812109ee00b41ae81190036290c4b88abf021605bc07382d905ae1acc0c08a1705fe08dc10d863f0959036e016801106ba005408c8199015a036c39282ad00ce14a42968147099a1a9a06dc1990e42048402d84b709c6139c38d80db08fa11bc26040cd824202b400d802d019a036c06884fd09ca22ac25b4121805a00441ae80150232066405681730e421ca42a9872505da04840b6823506f505b60cc817302421bcc39080ad0e52154c392816d003600b420080d1052d0486056819902e60bb439087290aa61c94066812082e702b400880150486065c2ad870d0546016c0da81b902e62afa0dcc31d063604443cc84f911621d94237876a836b06d411a823c836b00b4008835d002a046417680cd06f5065e0568243033205b4016801106ba005408c834f00361c1c151805b011a02d409282d1036a09aa092c31b05d208ba05ac011063a006c18d802d016a100408886f901a21cec05c888c811b004400d802d0a7e02d420086f901a21cec05c8a0c802b00440cc80ad003600b4046816d002a090c28e82c70aa2034411e873b0df202e415881b9024a283200ac0ad033202340b68011003600b439087290aa61c9428e82c70aa21bcc068871109a20a5c05c853f12960a7416480150e3609c4369416d832e2e8a046c199015a0c7418d87730b7e05b404684c50e421324392408d80220d741a7801b005a0b1c27280d1080a14fc164808d06f615dc1f6426b811a0dea0b6c11505f1)) (q (ReplayFast.packedGroup 6 0x23dc0fe80b70332184c1158a6a82b707e41f580270132056c12982511235056e22280fb008203e40b080a70b3606dc13184f702b605a2129c44511fe226c05340cf8a0e0284067424b813223820fcc1f907d6009c0a7824b07d6094c0134257813223da129c09904a3247408d81fd016e184c2d58bc91209092e1f58027039b026447f410586d6073206cc4450626166c0c580d9020a05241408345182908ae2ed812683f3092c0fc822b00b60424129846907d6009c53a81fd016e184c2d5825084a70f7c18980ab030e094c222817d077a2b3c1d988d315f20f24576425386260f7c041844506da05f41de8bff031614dc29c80a30f962edc1d084c308ce123c23d8385028d08ae0fc822b0495094659d8a5c84570fac013824f14e6298c53a822b1405093e1ef844506da0ef45ff84e5086a0e82115c13d03d107e612581f907d6009c128822b02fa0c4c57a8a17148611141b6836b03fa062c1118aed02b62df40ae88d6845705f4127822b03fa28620fcc24b07d6009c0fc825194e6280c1bb81e914e907e60be81f9157e285c57a801d15f107e61278a0d03f208ae507822b1431093e07381e900cd08ae1b5845700a608aa125ca9114aa05f4549818995060624544424783fe0fc2121c02703e2022e295808a81db0cdc46d408b811627544ed8a67137a042406381df02d6300c08088db01da07243c08c2103561e0a045ca670396077c04582428397077c12d408b9806022c1238457013a243c47080d503962432123c09d1239090e04e88fe8117022c04e89108117027447288ef01162422116caad03862a8a0f8c02703e208b4499418d81060f7c0b3818d035d08b604e88cf1266087c4b5422992d20cc44b84115822a25c210fc97102a2045608a896883e3009c0f8851a841301944b840df8a46037a0f8c029126507be21f814483330104077806900b20ce424a81ef054205e61778b14824b25cc1238970805300a4092412786620af2092c37d130225744b0820f024a25e4034846304e607c44c141259306048e1be81f1024900a6091837d12d2256c4af802900d2083c22f412392e20456198895f055625ca086c43f012205e40a24017980611140ef810d002d02fe05f842281e7056c069c445077a133c046818a812f11041ee80ab02b209f2049c0eb024501964b58337119d00d6467895b127a25dc03384b5009603ac1214027806a009c601896c804f00d42c38953006a024c032858712e2161c499837f02c2111407d850d00b60db42c3896b119e21d44bb804b09fa03cc0488b7d012e11444af820f022a009c0e7821f024d009e1cd817501a6009c0bc411584020854377817881e725dc4b785450866036e42b8749032d025e2c3897712e621d402d844506da2df4293895f041e025c30a833f03d60f9c189817500a2062c06c82f703a9035e219841680cb00d42c38971006a024c2c3893306fe161c22280fb0a1a04245cc832f02c20abc4b588cf12b625cc4bb804b006e072427e87d700ca087c0794035812600d406b803f15ca2eb45098a8d13ae2b5c48b8aeb007a0cdc075804b09fa0194573403f807e308c10d849481af024c4b6803581b6045406b80348307280c4d78a5514c6035452e4035975a29e450188f714da29cc4d78a5514ea13f40258035066e03ac032411586fe05f400bc44516e202041b681df002e08740c7818b01b22d14358819905f9036e4a9805b126625c41bf8b99065e11140be836d12e6233c4b58875127a25dc02580eb006a13f4032895b12be083c04b80db01060f7c0558183035a2ffc0ea83d302f2080413b40db92be036c10083130452062c16d82d305ee0aca06dc94712ca036c08a40978912187c04b824512dd025e1be857f0c3e025c5d281490a860c2a05fc4cf0841024e1048093180625ec4c580bf066208b44c6424389fa0192104c0930b0e093a049c24b0412024c49c8acb175a2b9c572891709062a32049c937131626344be897b131213542f185e10c12181c049899084130944104825704a6090c5354257848629ca129c243175a23dc53a848314a9090e19d8b99088a077c086420992d6233c4b98209126625c4121896880cb072422b8065069a121a049c4890832024c122425194ce093e4b5897312e225a4123c331048d092e1258ae715ca275c5658ad702ef0cc40bb424b84960cec150415b887e0db41c083dd0efe10840ad8b6f02f5092e1508067065e092c53389688497299c123c93312e2090e155895e8313083c0e140a7814e0c520b4c0f9062a06241878168847b224400f423785ea0a4a11ac0b312ca07ec19f422f82822a44521803d014b08c41ec80a5018108b649b898f045a25ea00fc05b0082007a0fac20103ae094c12883110a15079e569805313bd06ae4de8c191399061e2208bfa82ef0aac553401f8626061c07c815d0356007c0bb402d873208c4074802c822b0a240fa848b0b5a0b3404981e681ab04bc06a8114845b0aac4b141a5834a2aea114c3130b36036413c810484270a240fa834083e7057414d41138916044a0e6c1ff0399066e01b80351411048e0e48122830b13945a741278316041c0c74123814a049c11883908227048c1ec81f50225006e09683d900f20612003c31707b201e4244834b0b32006c30f85dd08ca0e2419084a1000e0e9c2a1819a838f) (ReplayFast.packedGroup 6 0x5e40374005800a05ac01a801b02a2002c4b98aef15a22bd41b483d70f5606da005c00500160d9c244816b006a075c0a883eb003601ec02581a70402082c0c88057073e0e6409f805507ee17dc340806280ab2b340e18aec80970014005836702d600d40a8801b00960f5c2178055021617fc214815a80ab2adc0368abe80972af45668aed06620af45b9815a80170d9c0b5803502a2006c4b7896907ae01b44b84009946a292400e89fc800b019c0b5803503ae0544013837d06d612240258005034e0804105819100ae0024005805507be02aa02ac0830402069c078805b0086045c108826103a2078402a84eb070a0adc22d4057941e070c50b400b9476070c521400582d6009c1b5803502a2001455b8abf018201b2002c16b006a0544002807102aa0324054805704720f7c1a1400582d600d4013836b009607fc060815106fa0184095822301960354005800500f903564518aa7088a029a065ca0b141e0c5c03e40c1809605ac01a815100860f541ed806100e2032407c81af0152032c16383bc80e301c4107824f01572b2c0e18ae480e3093c553406182d600d40a88a3b1486070c1078a30809705ac01a815100362b3457681c3041e2aa2006c42f07ae0e640a0803d04620b5400680c08013054c038861d00122c7a015c399052a2f8c0b4401b8056006c06a836f077e0cbc0498c0d175a300c025816b010a009c03080668127300c221815907ca02ac13e406186ce01840498abf142e14cc1cc822e8127115c0e48125158a29240498a1c80c30d9c5438a97145e282429984370732018201bc457006e072415240d580560dbc5d68c0d0056006c601891b11c2243c08d88ff01aa2412015c01b02d6049c083805b0055006e0b58939003504361c0810c81f70c5c0ab40cf8086081a05dc3730341025e59c80ce809f0dcc05d402b8056013c03b8099012d02fe03b8201062609d4028851d03e6062a04bc37d123a241447481a9041e07dc090890f040205d410b8792809f02641b4891d11c224141cc81f704062482015c067009e025c06180490702110c1b683dd054205ec5c083bd01f6034c05f877f07560c9c194815d04ca075401581c5043208540c78bd70361025e1c08110809f053c0618489012e02644708921120a013c07384fd03ee243c100814b0f35044619d8b990185006e0208107022a044407c816100ee110c1b4837d03ae166c039832f00ce05dc5558a4300362afa0bbc36906fa05dc09d8a3b00362ada0bbc3691546001c518411180ce05dc50b8aab007204fc0fb84310af610a4088417782a212240bb813b03ee283c0178ad482ef282c1168039041608cc0d38aa0822b01040a8806701e62b940bb8aca81e70f7407941078082016c0ce81150706110c083807702b230141d5827c820f0df403d844303e221d44b9895f128e12241ec812112ca0c4c0d1859b02ea062c07d81cf020d068e10083eb06560fac126897112ee052c21b852d09fa1d2c5fe419d843e010209dc3310275056e1b4848903fe1f8205ec39901d602f206fc15907ca037a05ec3670a6605041fe85f70bf615ac2c4800d01790106093803502b6067452a8257008229bc1bf8a7306d229d453881a314d5049e01a819d04ae056c01a819d14aa0e04020c46914de29cc1b4803b14ea07f45ec86130c36176c2be812703a60fc45358a03025a0ce402c8041044e289a0cec03512a501861ec829517c60fd201ac15b00c200d2061c099122d0186061819d00c2071a0d2c099123101860d2836900c22bd457681fd03c60f5c03d82c50c26044620f8af880c30da40e68061022205c604c891c822310bc1b481fd08ae2f6404c8617124217cc27e85450221018621783d706d205840b88ad115aa115c27e85450a5a0ee4030856682e301b42248170839b2bbc24481fd08ae125c04c86131232176c0b08127159906961b48a91151e2a4c1eb81cc833b030c20781c7033a00ec1b4807700f6069457a8a4303fa0f6409680890aea0b140f1cacf02c2053a0d2c03b06d201dc2078067046607f422b8bd90132186c2be83f1025a069411e81a8833b0da40578a91152606741ec81cd80da2a240b081cc838f2a34573824d04de07f45728bd90c2602642ed8917024e058456540c3838e078c1cf81f90452019c24481fd083e00bc30985ab018507e61b4837d00f62a5c5478a93141210dc29683d7091204fc1cc868117f9078e5468ae7049a09bc0fe8bd90c2616ac1e08aa6838f078c2218287073e07e41148067091214b40fe82330f8a00bc50681c706f508a60338af907d228720fcca91152e019c504843709fa14b41cc8843014621020f1ca8d15ce122413781fd1426189c07381e3062612e20d1c3d700d901960fe8202806b056c032803482e30df409383a902e101960f8895b034625c44b980651836233c0e48977024b13f409241a383e2256c0b08229045625c44b78969085e0f5c14c81f9029305240d1422b82c203e44ad84430b3625a44b881f9824e17744b9861508ae08d2092c3a5077100d60ad803512e1037e60280df084d00d6092806500690496195839f024a25a419c87b3021225cc24e84bd12ed06de1be807b062e17a4093400f891200dc1be807b08ae072424d800f17e905a61ff833d07f1056e0fc815b07d6009c04c846914aa29cc1f5802714ea))) (q (q (ReplayFast.packedGroup 6 0xc58481df0219005e00b802f175a018200bc017005e018c0ef80450096001400181cb048600745278ab9029a2aca00bc063002e00ba031c04b00062b5a013c08b004d0186025800500062a641218a9e80a702c4029842080b312fc1f18053016a1082029c3e30a3e051a025c04b00062b6a025c045005e24e41f58003057e2ae429f8915005e2eb4084800308da14cc54581fb03921fdc10d87d88083057c5c2402f800600144b540238d2e09243394013981615da002c01300062b7c002800300450016017848d041e00141be800301f2058456d8ac900a611940f2841115160cbc230402f80062a92002c0050006284200ec00314fd004e00180991229001604d8005000629b2002c0990082000c56e800500062454244800315c22a940fb802f15ae05f456482ab15b50016001832f000a01040228ae1003a2ae4025845108da075c10080128097000c022804115c2007455c8313154a12241b5800303ee083c5d8802f092e039c56b8613030e17ac1228ad88083000c56f400d8076003201ac143006900360fe8457001a022201fc3db01f500d601f8246805b084c0904023813629b2007c48b03ee00ba002c9150007003c002802315f6300c50d8939006a2ba401683671806286c48f80eb175a0afc54a8ac30a66050411880030b1217ec02583fd15e20f640498a46806b008c00780179272005a012c4c3091e02b2011c023004a001402c4025800a00d4569800f004a2ba445b804100c6018457b806915e2007c29f406386622bda030c005004a286c0168ae9004604fc1cf803515a62bec1b58041001e06d4578844315fe028c5de8af6806b00940028023001e058450d802d15f60dac5748151152a019457f40258046001402c800f02fa001456981e7116e111401180a7004a03cc5784025800a2bdc1988a1b06da003c22282e7004a291c2f08bff0bde0e5c01a8afe80830184011806700c60102034c00f000a10bc1eb80f7017207b45234041800a2bfc57b84fd00822ba4296843710aa0764599828310a6213c23987d2808300145698af706622bfc45b800f06da01a450d8407014e02845be833b00822bc2034c00506da06b45238af706620b9c0a28af080c7019c002806315d22bdc57f84fd0a5a10dc42a81d9013201a448f4063801e00140be805880c3003c0028061088a0e2c0118ae900ce2bfc569852d000a2bfc57b833109fa20e404c87b3123d01860078443001e1114007800500c201644ba406182c205444ba8a1b15d22bec57881db1529016604c891e80af0e640d9829480ab0e64052404b873206fa021cbd3052901062198074807f2cbc085400f800a003c53b403586620f2a016c39915d100a61b68091030a07ba00dc43f07ba2e743bf400f803600140148a67001d00a604d80228037006c0028ae88037019c00d809b0051002e1cc813501d2002a014c439000a008c5d68c03060e2a5450d802d1585008e002897480370014007c09d123d002e1348b4109550016005809b0009003658e80b6800b002c04c800514e6002c0428041000a23dc0a88a6b02762972005c00b013a001453a800b013a0014005800d004e003c15f800514c5003e60183eb073e0174080829d0a66280c07583990a7e1e1a006c00b013a00144a9400b801a002c6018029119d002e005800d975a233c5d6821e8017001400583eb001a04041cf88f711c20e64074891b0212046c3c2400d800a003401f8307001e006c0118a191416083c02b40238872008c568802d156d008e0118aad02762bd2011c439005a2a840918abe80372a4c0c48a90801f11a40c1400d808224f4074895b07d60cac4b9836712ee04d4244852d095617fc2fd84290b12107c249819f0005002e0f88243122e00fc5658aa7151a2b9c0918ae48013010c005400582d60014004808506de300c013800d123a286425280eb181e011c0478a93040a2ab4560812f02820462006c009000a2eb408482bf175a05ac042802706ce300c00d807b001a008c1eb8c2f03d600d45438abf158a14b4007403583360d9c244837d00f614cc05e8a09001e285a011c3eb073e2a3c55e8a1503720e6407582310f0a0904406400d86ce122448c890f11c223fc299800c80130014004817112e5002600480050036008c0d280990069006628e853b09ca138c00c4035885e0d9c48d89210a5a151427e85670c8617e430a8b91010e107a011c00906ce12240b58035000a006c1be807b12de08244b883d7085e008c1008977029614b42a284fd0ace190c2f3876f11a61dd2011c01b12de10bc1eb836707d612241be807b016625dc29f854509fa159c32185e70ea20e2c3974009809605ac0138035000a01841bf80090402052c061801b088a0db404c891b00b22482004c061009605ac01380050012030c1bf801b088a0db404b802300aa2afc56280598a8a10cc27e80da804705ac01a86030132219c011892101ae23a2004c16b004e001402c8009049e2bac55d801d1425016602c836b03fe088c1254061809605ac0138035000a006c19d8061040210ac1d48063009208ec20980d101320c8c48d406382d6009c18f820d0bca160406c80c280c300140b58027085605ac013831f041a177402a80598132243a02ac615058211c2025c16b004e001400d81a4800b24e4002400b867201640778069092a) (ReplayFast.packedGroup 6 0xda403c8095069617dc303810b01760524055400180ce002402280110272019c1b4807902a2007405e83170916002c009802f07ae0dcc02780010449004e02d8005017a075c21c80d9002618c407a80fd0042064c0ca826500460804186823f044211ac11b40238872001405581130082030a010c005009200c422580c3022602aa009c06d03ae0fac0028021089602ac299809b09fa033c29f80f28017054400e833100d900260228369017200ec0fe8139011215ec214807e800b0024002801680130024016809d00ce02cc1cc80130012103c015809b00da10e407484ab001613f42fd83310bda007406683ce801300140048016802704fc0194009813a00bc05983d70132006400980b500f20da409f83af07ee17dc03381fd0012012a007c3a7075203bc00e400982a202e2002c009000a00bc05980450132019c01180b5004a019c04c8023016a0dac02980d1012e0274023801d00da05fc01c84d5041602ac2ee81a70c2a02e40fe807e8013019c0368009016a02cc002816b013a03a449c8101001e04cc0ef80aa801f072c0b58163002a1df2004c0b3000a00bc098809903d202e404e80e9003e002400e83a909aa0cc42f085ef07a2026a002c06d0052009c05981310132014c068805b005a10fc1ee8381000a0db404e80e905420ce400e806701da026c0f48039087a13f405c80ab0e921e240fa800f0205009e05a8027013100d602280f7015500ce49c80b4804b017400fc097005a006404c801f06fe01b400b836d013e019c022802f013a026c2228545086613f401280db0156028c2d4852f10b1007e04b809f005a006404c801f008a007400b806706d601e4244844506da022c038806f007e0ea4199854508660304270808317fe0e140cb806b1091007e00f801c804b166c1898b3903160ad442b401f812e0264016803300ce026404b804d0bc6182407f820b066a120c2b685dd0c2a119404f802d003e0d5c04d401f8126009404384fd0582121408e801e8067027c04780d500fa0d5c05b402d8032026404b8005010a00ca00cc019005900ce05a809f008900b604b801b016a027c015c02f00530014022402580c20014034401f957a001405240198132019c00d80b5012e0f5c019809d085e00d4055848906d20fac1bc809f008a007c00c80b9017a026c296803700d9006618982010476014400c8274803f02741b4807907d60e7c059813f07321a045f5401b8132004e01180668023027c04b400f84aa097412f80110301001e21f801a800b004c04b8443000a0fac00380b518060c1c1cf853f0132008c04d8065094a132c5604007801e0e04221808101be0e34197800506d201b40338099003a030c1ba8006801f003c1b780b50026025c2218b83000a01dc00f81dd018602ac01280b9007600b2012c0f903ae0e1c039400f800a0dbc05a8067016602f4007809a802700a4002803d016a0dbc601801301860fac012802301ae018c0328ac1019614c4015402587d601ec05680c901620d9c07380eb004900f60198005005202ac0338233013100b603382470aea164c2bd85b3000a00b405e4029857e02d4002844306262fec061812d00ce0da40368099001a02e415f80b5000a110c1898bfb018604b4033809d006602f405f8431008602ca012c3d900ad001600b83dd0882001401e80b511ea0dc420484e516e20e04601810d059e062c0ae8011169e1082002c44107ba019c00280ed0052009423f81f7062601d4069871480531104076800507ba087406987150135009622086d5004a028436e809b0aca15644a186d1011a1b92012c36d02f50016220836d00be0e041ee8005028e016424784af089e009429e817b01ca00a4062859a80b30db41c0816f004b0db40f7401b86da0e041ee800500b200941d8801b04ba1532015c4370055035e56080d70282300c065408186fe2f0203fc099018e2f62023c17d012d00f604080b4804f0fac0134023980602cc15f80ab0046021401e813503f608c404d84d7083d00f65d680b88047011401e808506ce0dbc2448c03181e004c02382bf00aa00bc05580f1017a0de41eb8533028201fc01180fb082900f65d680b9180602cc04280c3007a0afc05540fb8732027202acc03016500f6094803d06ce14cc02a809c810b005c013c085004d03de00e80c3021e00ba079c855071620e2076c0a101460c92001c00301d903c600181aa818f000c06340eb8006264a073c00313e10366001888481af000c4f740d5800626da068c0031105032e001899a8193000c4e840c380062682060c003134d02f600189c48173000c4de40b7800626e205ac003126502ce00189948163000c4ce40ad800627aa055c0031399029600189ac813b000c4ea409b8006278204cc00313bd025e00188da8127000c4f2408f800626d2045c00313e5021e00189f480fb000c4d8407b800627e203ac003139501c600189e680df000c4fb406d8006276a034c0031351019600189e880c7000c4fd406180062702029c00310fd00e608285750bb615ec3048429007204f40ff836b066201e424480ff06ea119416082c517b2135419087c5094214441c7845308aa0bac254404b80060b144e94045800626ba017c00313b1007600189d2802f000c4eb400580a6051a001c04b00062b5c0258005048600bc1b88081002e)) (q (ReplayFast.packedGroup 3 0x36405340038002001400383310006005c0cc801c800f00040028017001210fc048839b0a0a026c21e84fd0e92001c0cc802c801300140578055016a000400b816b001202ac09b800b006a0664008400b80ce0dac000801706da001404183df170e02a412c8393013206f418080e1001a02e40c6816701ba05b41bf81c10a0e05cc2634009805e00140578055016a000400b816b013e025c0078009170e09640dd82910132152c04d80e3018e04242a2884a801300bc0b580c3002a058c08f81650f160ce400e40018002006c05a4001813a006400080670012122c05e400982d600ac0028161003a0dcc18b842f07ae) (ReplayFast.packedGroup 0 0x9d00da000c0008017008a001c0028c03003e02d2003c005088a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17226 : (runProg 6 (evenMask 217) (s17226,get4 s17226 0) p17226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h34 h71 h78 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1132 88),(R Z7187 u128 128),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2367,Z3749⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1428 91),(R (R Z7473 u108 108) u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2667,(R Z4155 u78 78)⟩,⟨⟨(R Z613 u108 108),(R Z6799 u108 108),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1606,(R Z7786 u128 128),Z1606,Z1606⟩,Z3075,Z4480⟩,⟨⟨Z810,(R (R Z7018 u108 108) u116 116),Z810,Z810⟩,(R u104 (R u101 Z1986 101) 104),Z3390,Z4946⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z7273 u108 108),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,Z2429,Z3823⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),(R Z6406 u85 85),(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1502,(R (R (R Z7578 u34 34) u85 85) u98 98),Z1502,Z1502⟩,(R Z2827 u56 56),Z4204⟩,⟨⟨Z674,(R (R (R Z6847 u34 34) u98 98) u128 128),Z674,Z674⟩,Z1786,(R u121 Z3143 121),Z4544⟩,⟨⟨Z904,(R (R (R Z7058 u34 34) u71 71) u98 98),Z904,Z904⟩,(R (R Z2167 u98 98) u108 108),Z3488,(R Z5127 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1354,(R (R Z7357 u34 34) u98 98),Z1354,Z1354⟩,Z2465,Z3886⟩,⟨⟨Z484,(R (R Z6694 u116 116) u119 119),Z484,Z484⟩,⟨Z1527,(R (R (R Z7694 u34 34) u98 98) u118 118),Z1527,Z1527⟩,(R u121 Z2941 121),Z4290⟩,⟨⟨Z690,(R Z6916 u128 128),Z690,Z690⟩,(R u37 Z1879 37),(R (R Z3210 u118 118) u128 128),Z4620⟩,⟨⟨(R u91 Z977 91),(R Z7090 u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2235,Z3575,Z5367⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5862,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u91 Z1391 91),(R (R Z7420 u85 85) u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R (R Z2593 u98 98) u116 116) u118 118),Z4112⟩,⟨⟨(R u91 Z555 91),(R (R Z6754 u34 34) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1559 27),(R (R (R (R Z7753 u34 34) u98 98) u108 108) u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2976 121),Z4362⟩,⟨⟨(R Z771 u71 71),(R (R Z6964 u85 85) u108 108),(R Z771 u71 71),(R Z771 u71 71)⟩,(R u101 Z1901 101),Z3277,Z4688⟩,⟨⟨Z1047,(R (R (R (R Z7136 u34 34) u71 71) u98 98) u128 128),Z1047,Z1047⟩,(R u101 Z2313 101),Z3647,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5580,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1146 u85 85) u118 118),(R (R Z7205 u34 34) u98 98),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R Z2379 u78 78),Z3756⟩,⟨⟨Z272,(R (R Z6158 u71 71) u118 118),Z272,Z272⟩,⟨Z1455,(R (R Z7522 u34 34) u98 98),Z1455,Z1455⟩,(R u37 Z2703 37),(R Z4164 u78 78)⟩,⟨⟨(R Z617 u108 108),(R (R Z6814 u85 85) u116 116),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1629,(R (R Z7825 u108 108) u119 119),Z1629,Z1629⟩,(R (R Z3101 u108 108) u128 128),Z4506⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z7022,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,(R u120 (R u104 Z2051 104) 120),Z3415,Z5039⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7300 u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2433,Z3837⟩,⟨⟨(R u65 Z437 65),(R (R Z6438 u85 85) u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,(R (R (R Z7592 u34 34) u85 85) u98 98),Z1506,Z1506⟩,(R u57 Z2929 57),Z4220⟩,⟨⟨Z678,(R (R Z6867 u108 108) u119 119),Z678,Z678⟩,Z1800,Z3160,Z4552⟩,⟨⟨Z918,(R Z7068 u71 71),Z918,Z918⟩,Z2175,Z3510,(R Z5184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5822,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,(R (R (R Z7361 u34 34) u98 98) u128 128),Z1358,Z1358⟩,(R u121 Z2516 121),Z3951⟩,⟨⟨Z501,Z6716,Z501,Z501⟩,⟨Z1535,(R (R (R Z7734 u34 34) u98 98) u108 108),Z1535,Z1535⟩,(R u121 Z2945 121),Z4316⟩,⟨⟨Z724,(R Z6925 u108 108),Z724,Z724⟩,(R u37 Z1885 37),Z3234,Z4662⟩,⟨⟨Z1005,(R (R (R Z7104 u71 71) u85 85) u118 118),Z1005,Z1005⟩,Z2243,Z3596,Z5377⟩⟩,⟨⟨⟨Z182,(R Z6018 u118 118),Z182,Z182⟩,⟨(R u27 Z1396 27),(R Z7441 u118 118),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2642 u116 116) u119 119),(R Z4126 u78 78)⟩,⟨⟨Z578,(R (R Z6769 u34 34) u98 98),Z578,Z578⟩,⟨(R u27 Z1566 27),(R (R (R Z7757 u34 34) u98 98) u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2980 121),Z4374⟩,⟨⟨(R Z776 u71 71),(R (R Z6992 u34 34) u98 98),(R Z776 u71 71),(R Z776 u71 71)⟩,(R u37 Z1914 37),Z3317,Z4704⟩,⟨⟨Z1067,(R (R (R Z7155 u71 71) u108 108) u118 118),Z1067,Z1067⟩,(R u101 Z2322 101),Z3663,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5640,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z7250 u34 34) u98 98) u108 108),(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,Z2385,Z3799⟩,⟨⟨(R u8 Z305 8),(R (R Z6256 u34 34) u98 98),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1483,(R (R (R Z7527 u34 34) u98 98) u116 116),Z1483,Z1483⟩,Z2771,(R Z4178 u78 78)⟩,⟨⟨Z642,(R Z6835 u116 116),Z642,Z642⟩,(R u88 Z1643 88),(R u57 Z3111 57),Z4520⟩,⟨⟨(R u1 Z836 1),(R Z7026 u128 128),(R u1 Z836 1),(R u1 Z836 1)⟩,(R u121 Z2093 121),Z3434,(R Z5085 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1324,(R (R (R Z7322 u34 34) u85 85) u98 98),Z1324,Z1324⟩,Z2438,Z3861⟩,⟨⟨Z462,(R (R (R Z6556 u34 34) u98 98) u116 116),Z462,Z462⟩,⟨Z1512,(R (R (R Z7615 u85 85) u108 108) u118 118),Z1512,Z1512⟩,(R u121 Z2933 121),Z4246⟩,⟨⟨Z682,(R Z6890 u71 71),Z682,Z682⟩,Z1826,Z3174,Z4584⟩,⟨⟨Z930,(R Z7073 u71 71),Z930,Z930⟩,(R Z2220 u108 108),Z3522,Z5324⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5844,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1379 91),(R (R Z7382 u108 108) u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2541,Z4058⟩,⟨⟨(R Z510 u78 78),(R Z6724 u108 108),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1544,(R (R (R Z7738 u34 34) u98 98) u118 118),Z1544,Z1544⟩,(R u57 Z2950 57),Z4326⟩,⟨⟨Z735,Z6935,Z735,Z735⟩,(R u101 Z1891 101),(R (R Z3262 u119 119) u128 128),Z4667⟩,⟨⟨Z1018,(R (R Z7126 u71 71) u119 119),Z1018,Z1018⟩,Z2248,Z3614,Z5400⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6058,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u27 Z1401 27),(R (R Z7448 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2650,(R Z4136 u78 78)⟩,⟨⟨Z587,Z6779,Z587,Z587⟩,⟨(R u91 Z1585 91),(R (R (R Z7761 u34 34) u98 98) u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 (R u27 Z3012 27) 57),Z4424⟩,⟨⟨Z783,(R (R (R Z6997 u34 34) u98 98) u116 116),Z783,Z783⟩,(R u101 Z1940 101),Z3352,Z4724⟩,⟨⟨Z1102,(R (R Z7162 u71 71) u128 128),Z1102,Z1102⟩,Z2345,Z3670,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R (R Z7254 u34 34) u98 98) u118 118),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,Z2407,Z3816⟩,⟨⟨(R u8 Z354 8),(R (R Z6362 u34 34) u98 98),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1498 u85 85),(R Z7546 u108 108),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2777 u56 56),(R Z4184 u78 78)⟩,⟨⟨(R Z669 u78 78),(R (R Z6843 u34 34) u98 98),(R Z669 u78 78),(R Z669 u78 78)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z3136 121),Z4530⟩,⟨⟨Z894,(R Z7047 u71 71),Z894,Z894⟩,Z2130,Z3446,(R Z5091 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5786,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1347,Z7347,Z1347,Z1347⟩,Z2448,Z3875⟩,⟨⟨Z478,(R (R (R Z6566 u34 34) u98 98) u128 128),Z478,Z478⟩,⟨Z1516,(R (R (R Z7690 u34 34) u98 98) u108 108),Z1516,Z1516⟩,(R u121 Z2937 121),Z4256⟩,⟨⟨Z686,(R (R Z6898 u71 71) u118 118),Z686,Z686⟩,(R u104 Z1851 104),Z3203,Z4598⟩,⟨⟨Z934,(R (R Z7081 u71 71) u128 128),Z934,Z934⟩,Z2228,Z3564,Z5334⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5852,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1384 91),(R Z7408 u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2565 u34 34),Z4082⟩,⟨⟨(R u91 Z544 91),(R Z6733 u71 71),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1550 u78 78),(R (R (R Z7749 u34 34) u98 98) u108 108),(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R u57 Z2956 57),Z4348⟩,⟨⟨Z754,(R Z6943 u118 118),Z754,Z754⟩,(R u101 Z1896 101),Z3270,Z4674⟩,⟨⟨Z1029,(R (R (R Z7132 u34 34) u71 71) u98 98),Z1029,Z1029⟩,(R u37 Z2285 37),Z3620,Z5406⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6075 u108 108),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1423 91),(R (R (R Z7452 u34 34) u98 98) u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2657,(R Z4144 u78 78)⟩,⟨⟨Z602,(R Z6786 u108 108),Z602,Z602⟩,⟨(R u91 Z1592 91),(R (R (R (R Z7765 u34 34) u98 98) u116 116) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 (R u91 Z3040 91) 121),Z4460⟩,⟨⟨(R u8 Z791 8),(R Z7002 u108 108),(R u8 Z791 8),(R u8 Z791 8)⟩,(R u37 Z1972 37),Z3376,Z4730⟩,⟨⟨Z1112,(R (R (R Z7170 u71 71) u118 118) u119 119),Z1112,Z1112⟩,Z2352,Z3743,Z5498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1133 88),(R (R Z7192 u34 34) u98 98),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2376,Z3752⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z6131 u34 34) u71 71) u98 98),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1429 91),(R (R (R Z7491 u34 34) u85 85) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2670 u56 56),(R Z4156 u78 78)⟩,⟨⟨(R Z614 u108 108),(R Z6803 u118 118),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1622,(R Z7818 u108 108),Z1622,Z1622⟩,Z3076,Z4490⟩,⟨⟨Z813,(R (R Z7019 u108 108) u118 118),Z813,Z813⟩,(R u101 Z1995 101),Z3395,Z4985⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5755,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7282 u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2430,Z3824⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R Z6412 u34 34) u85 85) u98 98),(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z1503,(R (R (R Z7588 u34 34) u85 85) u98 98),Z1503,Z1503⟩,(R Z2829 u56 56),Z4206⟩,⟨⟨Z675,(R Z6863 u108 108),Z675,Z675⟩,Z1787,(R u121 Z3144 121),Z4546⟩,⟨⟨Z906,(R (R Z7061 u71 71) u108 108),Z906,Z906⟩,(R Z2168 u98 98),Z3491,(R Z5162 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1355,(R (R (R Z7358 u34 34) u98 98) u116 116),Z1355,Z1355⟩,(R u104 Z2470 104),Z3888⟩,⟨⟨Z485,(R (R Z6698 u116 116) u128 128),Z485,Z485⟩,⟨Z1528,(R (R (R Z7695 u34 34) u98 98) u119 119),Z1528,Z1528⟩,(R u121 Z2942 121),Z4308⟩,⟨⟨Z691,Z6917,Z691,Z691⟩,(R u37 Z1880 37),Z3211,Z4626⟩,⟨⟨(R u91 Z980 91),(R (R Z7092 u71 71) u118 118),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2239,Z3589,Z5370⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5971,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u91 Z1392 91),(R (R Z7434 u34 34) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2594,Z4116⟩,⟨⟨(R u91 Z557 91),(R Z6757 u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1560 27),(R (R Z7754 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2977 121),Z4364⟩,⟨⟨(R Z772 u71 71),(R Z6965 u85 85),(R Z772 u71 71),(R Z772 u71 71)⟩,(R u101 Z1902 101),Z3280,Z4690⟩,⟨⟨Z1063,(R (R Z7152 u71 71) u108 108),Z1063,Z1063⟩,(R u101 Z2316 101),Z3649,Z5425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5587,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1148,(R (R (R Z7217 u34 34) u85 85) u98 98),Z1148,Z1148⟩,(R Z2380 u78 78),Z3763⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z6194 u34 34) u98 98),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1469,(R (R (R Z7524 u34 34) u98 98) u108 108),Z1469,Z1469⟩,(R u37 Z2710 37),(R Z4166 u78 78)⟩,⟨⟨Z621,(R (R Z6815 u85 85) u118 118),Z621,Z621⟩,⟨(R Z1631 u24 24),(R (R (R Z7831 u108 108) u118 118) u128 128),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R Z3102 u108 108) u116 116),Z4508⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z7023 u116 116),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,(R u120 (R u104 Z2054 104) 120),Z3417,(R Z5063 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7301,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2434,Z3854⟩,⟨⟨(R u65 Z443 65),(R (R (R Z6542 u34 34) u98 98) u108 108),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1508,(R (R (R (R Z7593 u34 34) u85 85) u98 98) u116 116),Z1508,Z1508⟩,(R u121 Z2930 121),Z4230⟩,⟨⟨Z679,(R (R Z6868 u108 108) u128 128),Z679,Z679⟩,Z1813,Z3170,Z4566⟩,⟨⟨Z924,(R (R Z7069 u71 71) u85 85),Z924,Z924⟩,Z2214,Z3517,Z5295⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5827,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1365 27),(R Z7377 u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u121 Z2519 121),(R Z4050 u78 78)⟩,⟨⟨(R Z506 u78 78),Z6717,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1537,(R (R Z7735 u34 34) u98 98),Z1537,Z1537⟩,Z2946,Z4318⟩,⟨⟨Z726,Z6926,Z726,Z726⟩,(R u37 Z1888 37),(R (R Z3258 u119 119) u128 128),Z4663⟩,⟨⟨(R Z1010 u24 24),(R (R (R Z7106 u71 71) u85 85) u128 128),(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z2244,Z3602,Z5379⟩⟩,⟨⟨⟨Z187,(R Z6026 u128 128),Z187,Z187⟩,⟨(R u27 Z1398 27),(R (R Z7444 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2644 u116 116),(R Z4130 u78 78)⟩,⟨⟨Z580,(R Z6772 u108 108),Z580,Z580⟩,⟨(R u27 Z1571 27),(R (R (R Z7758 u34 34) u98 98) u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2981 121),Z4378⟩,⟨⟨Z777,(R (R (R Z6994 u34 34) u98 98) u108 108),Z777,Z777⟩,(R u37 Z1915 37),Z3321,Z4708⟩,⟨⟨Z1095,(R (R (R Z7156 u71 71) u108 108) u119 119),Z1095,Z1095⟩,Z2329,Z3665,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1229 88),(R (R Z7251 u34 34) u98 98),(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2403,Z3810⟩,⟨⟨(R u8 Z308 8),(R Z6338 u118 118),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1494 u85 85),(R (R (R Z7528 u34 34) u98 98) u118 118),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2774 u56 56),(R Z4180 u78 78)⟩,⟨⟨Z643,(R (R Z6839 u34 34) u98 98),Z643,Z643⟩,(R u88 Z1646 88),(R u57 Z3112 57),Z4524⟩,⟨⟨(R u65 Z859 65),(R Z7037 u71 71),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u121 Z2096 121),Z3441,(R Z5088 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1329,(R (R Z7325 u85 85) u108 108),Z1329,Z1329⟩,Z2441,Z3866⟩,⟨⟨Z471,(R (R (R Z6558 u34 34) u98 98) u118 118),Z471,Z471⟩,⟨Z1513,(R (R (R Z7616 u85 85) u108 108) u119 119),Z1513,Z1513⟩,(R u121 Z2934 121),Z4248⟩,⟨⟨Z683,(R (R (R Z6891 u34 34) u71 71) u98 98),Z683,Z683⟩,Z1827,Z3178,Z4592⟩,⟨⟨Z931,(R (R Z7075 u71 71) u108 108),Z931,Z931⟩,(R Z2221 u108 108),Z3524,Z5329⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5845,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1380 91),(R Z7398 u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2542,Z4062⟩,⟨⟨(R Z511 u78 78),Z6725,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1547 u78 78),(R (R (R Z7739 u34 34) u98 98) u119 119),(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u57 Z2952 57),Z4328⟩,⟨⟨Z739,(R (R Z6936 u34 34) u98 98),Z739,Z739⟩,(R u101 Z1893 101),Z3265,Z4668⟩,⟨⟨(R u88 Z1021 88),(R (R (R Z7128 u34 34) u71 71) u98 98),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z2249,Z3615,Z5401⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6062 u34 34) u98 98),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1402 27),(R (R (R Z7449 u34 34) u98 98) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2651,(R Z4139 u78 78)⟩,⟨⟨Z591,(R Z6780 u85 85),Z591,Z591⟩,⟨(R u91 Z1586 91),(R (R (R Z7762 u34 34) u98 98) u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 (R u27 Z3015 27) 57),Z4428⟩,⟨⟨(R u8 Z785 8),(R (R (R Z6998 u34 34) u98 98) u118 118),(R u8 Z785 8),(R u8 Z785 8)⟩,(R u37 Z1969 37),Z3357,Z4726⟩,⟨⟨Z1103,(R (R Z7163 u71 71) u116 116),Z1103,Z1103⟩,Z2348,Z3727,Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R Z7255 u34 34) u98 98) u119 119),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,Z2415,Z3817⟩,⟨⟨(R u8 Z355 8),(R (R Z6364 u34 34) u98 98),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1499 u85 85),(R Z7547 u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2778,(R Z4186 u78 78)⟩,⟨⟨Z670,(R (R (R Z6844 u34 34) u98 98) u116 116),Z670,Z670⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),Z4532⟩,⟨⟨Z896,(R (R Z7050 u71 71) u118 118),Z896,Z896⟩,Z2162,Z3447,(R Z5099 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1350,(R (R Z7353 u34 34) u98 98),Z1350,Z1350⟩,Z2451,Z3880⟩,⟨⟨Z480,(R Z6590 u118 118),Z480,Z480⟩,⟨Z1517,(R (R Z7691 u34 34) u98 98),Z1517,Z1517⟩,(R u121 Z2938 121),Z4266⟩,⟨⟨Z687,Z6902,Z687,Z687⟩,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R Z3205 u118 118) u128 128),Z4612⟩,⟨⟨Z935,(R (R Z7082 u71 71) u85 85),Z935,Z935⟩,Z2229,Z3566,Z5346⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1385 91),(R Z7412 u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R (R Z2588 u98 98) u116 116) u118 118),Z4088⟩,⟨⟨(R u91 Z548 91),(R (R (R Z6738 u34 34) u71 71) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1552 u78 78),(R (R (R (R Z7750 u34 34) u98 98) u108 108) u116 116),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u121 Z2973 121),Z4352⟩,⟨⟨Z757,(R (R Z6949 u34 34) u98 98),Z757,Z757⟩,(R u101 Z1897 101),Z3271,Z4682⟩,⟨⟨(R u88 Z1032 88),(R (R (R (R Z7133 u34 34) u71 71) u98 98) u116 116),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u37 Z2291 37),Z3642,Z5407⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6086 u116 116),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1424 91),(R Z7468 u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2661,(R Z4146 u78 78)⟩,⟨⟨Z603,(R Z6790 u118 118),Z603,Z603⟩,⟨(R u91 Z1596 91),(R (R (R (R Z7766 u34 34) u98 98) u118 118) u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 (R u91 Z3041 91) 121),Z4464⟩,⟨⟨(R u8 Z794 8),Z7003,(R u8 Z794 8),(R u8 Z794 8)⟩,(R u37 Z1973 37),Z3378,Z4732⟩,⟨⟨Z1113,(R (R (R Z7171 u71 71) u118 118) u128 128),Z1113,Z1113⟩,Z2353,Z3745,Z5536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5576,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1135 88),(R Z7195 u108 108),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R Z2377 u78 78),Z3753⟩,⟨⟨Z247,(R (R (R Z6132 u34 34) u71 71) u98 98),Z247,Z247⟩,⟨(R u91 Z1430 91),(R (R Z7494 u85 85) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2672 u56 56),(R Z4160 u78 78)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z6808 u34 34) u85 85) u98 98),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1627 u24 24),(R (R Z7822 u108 108) u128 128),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4502⟩,⟨⟨Z822,(R (R Z7020 u108 108) u119 119),Z822,Z822⟩,(R u120 (R u104 Z2043 104) 120),Z3412,Z5023⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7296,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2431,Z3825⟩,⟨⟨(R u1 Z411 1),(R Z6414 u85 85),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1504,(R (R (R (R Z7590 u34 34) u85 85) u98 98) u108 108),Z1504,Z1504⟩,(R Z2830 u56 56),Z4210⟩,⟨⟨Z676,(R Z6864 u108 108),Z676,Z676⟩,Z1788,(R u121 Z3149 121),Z4548⟩,⟨⟨Z908,(R Z7062 u71 71),Z908,Z908⟩,(R (R Z2169 u98 98) u108 108),Z3496,(R Z5178 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5802,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,(R (R (R Z7359 u34 34) u98 98) u118 118),Z1356,Z1356⟩,(R u104 Z2476 104),Z3890⟩,⟨⟨Z489,(R (R Z6706 u118 118) u128 128),Z489,Z489⟩,⟨Z1531,(R (R (R Z7696 u34 34) u98 98) u128 128),Z1531,Z1531⟩,(R u121 Z2943 121),Z4312⟩,⟨⟨Z694,Z6918,Z694,Z694⟩,(R u37 Z1882 37),Z3219,Z4640⟩,⟨⟨Z985,(R (R (R (R Z7097 u34 34) u71 71) u85 85) u98 98),Z985,Z985⟩,Z2240,Z3591,Z5372⟩⟩,⟨⟨⟨Z165,(R (R Z5990 u34 34) u98 98),Z165,Z165⟩,⟨(R u91 Z1393 91),(R Z7437 u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2600,(R Z4122 u78 78)⟩,⟨⟨(R u91 Z558 91),(R Z6760 u116 116),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1564 27),(R (R (R Z7755 u34 34) u98 98) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2978 121),Z4366⟩,⟨⟨(R Z774 u71 71),(R (R Z6982 u34 34) u98 98),(R Z774 u71 71),(R Z774 u71 71)⟩,(R u101 Z1904 101),Z3283,Z4692⟩,⟨⟨Z1065,(R (R Z7153 u71 71) u108 108),Z1065,Z1065⟩,(R u101 Z2317 101),Z3651,Z5431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1160,(R (R Z7238 u34 34) u98 98),Z1160,Z1160⟩,(R Z2381 u78 78),Z3780⟩,⟨⟨(R Z296 u72 72),(R (R Z6196 u34 34) u98 98),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1470,(R (R Z7525 u34 34) u98 98),Z1470,Z1470⟩,(R u37 Z2716 37),(R Z4168 u78 78)⟩,⟨⟨Z639,(R (R Z6817 u85 85) u128 128),Z639,Z639⟩,⟨(R u88 Z1634 88),(R Z7836 u128 128),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4512⟩,⟨⟨(R Z828 u72 72),(R Z7024 u118 118),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u104 (R Z2059 u72 72) 104),Z3420,(R Z5082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7306 u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2435,Z3859⟩,⟨⟨Z455,(R (R (R Z6544 u34 34) u98 98) u108 108),Z455,Z455⟩,⟨Z1510,(R (R (R (R Z7594 u34 34) u85 85) u98 98) u118 118),Z1510,Z1510⟩,(R u121 Z2931 121),Z4242⟩,⟨⟨Z680,(R Z6887 u71 71),Z680,Z680⟩,Z1814,Z3172,Z4580⟩,⟨⟨Z927,(R Z7071 u71 71),Z927,Z927⟩,(R Z2217 u108 108),Z3519,Z5320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5840,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1377 27),(R (R Z7380 u108 108) u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2529 121),(R Z4052 u78 78)⟩,⟨⟨(R Z507 u78 78),(R Z6718 u85 85),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1539,(R (R Z7736 u34 34) u98 98),Z1539,Z1539⟩,(R u57 Z2947 57),Z4320⟩,⟨⟨Z728,Z6932,Z728,Z728⟩,(R u101 Z1889 101),(R (R Z3259 u119 119) u128 128),Z4664⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z7118 u34 34) u71 71) u98 98),(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z2245,Z3604,Z5384⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6046,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1399 27),(R (R (R Z7446 u34 34) u98 98) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2645 u116 116) u119 119),(R Z4132 u78 78)⟩,⟨⟨Z583,Z6773,Z583,Z583⟩,⟨(R u91 Z1580 91),(R (R (R Z7759 u34 34) u98 98) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2982 121),Z4398⟩,⟨⟨Z778,(R (R Z6995 u34 34) u98 98),Z778,Z778⟩,(R u104 (R u101 Z1933 101) 104),Z3326,Z4722⟩,⟨⟨Z1100,(R (R (R Z7157 u71 71) u108 108) u128 128),Z1100,Z1100⟩,Z2341,Z3666,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z7252 u34 34) u98 98),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,Z2404,Z3811⟩,⟨⟨(R u8 Z309 8),(R Z6340 u118 118),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1495 u85 85),(R (R (R Z7529 u34 34) u98 98) u119 119),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2775 u56 56),(R Z4182 u78 78)⟩,⟨⟨(R Z666 u78 78),(R (R (R Z6841 u34 34) u98 98) u108 108),(R Z666 u78 78),(R Z666 u78 78)⟩,(R u88 Z1649 88),(R u57 Z3118 57),Z4526⟩,⟨⟨(R u65 Z866 65),(R (R (R Z7043 u34 34) u71 71) u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u121 Z2106 121),Z3443,(R Z5089 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1330,(R (R Z7343 u34 34) u98 98),Z1330,Z1330⟩,Z2442,Z3868⟩,⟨⟨Z472,(R (R (R Z6562 u34 34) u98 98) u119 119),Z472,Z472⟩,⟨Z1514,(R (R (R Z7617 u85 85) u108 108) u128 128),Z1514,Z1514⟩,(R u121 Z2935 121),Z4250⟩,⟨⟨Z684,(R (R Z6894 u71 71) u108 108),Z684,Z684⟩,Z1828,Z3181,Z4594⟩,⟨⟨Z932,(R Z7077 u71 71),Z932,Z932⟩,Z2226,Z3525,Z5330⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5850,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1381 91),(R (R Z7401 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2552,Z4074⟩,⟨⟨Z512,(R Z6727 u116 116),Z512,Z512⟩,⟨Z1548,(R (R (R Z7740 u34 34) u98 98) u128 128),Z1548,Z1548⟩,(R u57 Z2953 57),Z4342⟩,⟨⟨Z751,(R Z6939 u108 108),Z751,Z751⟩,(R u101 Z1894 101),Z3267,Z4670⟩,⟨⟨(R u88 Z1026 88),(R (R (R (R Z7130 u34 34) u71 71) u98 98) u108 108),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z2276,Z3616,Z5403⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z6064 u34 34) u98 98),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1421 91),(R (R (R Z7450 u34 34) u98 98) u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2655,(R Z4140 u78 78)⟩,⟨⟨Z593,Z6782,Z593,Z593⟩,⟨(R u91 Z1590 91),(R (R (R (R Z7763 u34 34) u98 98) u116 116) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 (R u91 Z3029 91) 121),Z4446⟩,⟨⟨(R u8 Z788 8),(R (R (R Z6999 u34 34) u98 98) u119 119),(R u8 Z788 8),(R u8 Z788 8)⟩,(R u37 Z1970 37),Z3372,Z4727⟩,⟨⟨Z1104,(R (R Z7166 u71 71) u128 128),Z1104,Z1104⟩,Z2350,Z3729,Z5496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5744,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R (R Z7256 u34 34) u98 98) u128 128),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,Z2418,Z3818⟩,⟨⟨(R u8 Z358 8),(R Z6386 u116 116),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1500,(R (R Z7549 u108 108) u118 118),Z1500,Z1500⟩,(R Z2779 u56 56),(R Z4188 u78 78)⟩,⟨⟨Z672,(R (R (R Z6845 u34 34) u98 98) u118 118),Z672,Z672⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),Z4536⟩,⟨⟨Z898,(R (R Z7051 u71 71) u119 119),Z898,Z898⟩,(R (R Z2164 u98 98) u108 108),Z3449,(R Z5115 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1351,(R (R (R Z7355 u34 34) u98 98) u108 108),Z1351,Z1351⟩,Z2454,Z3881⟩,⟨⟨Z481,(R Z6636 u108 108),Z481,Z481⟩,⟨Z1521,(R (R Z7692 u34 34) u98 98),Z1521,Z1521⟩,(R u121 Z2939 121),Z4272⟩,⟨⟨Z688,(R (R Z6907 u34 34) u98 98),Z688,Z688⟩,(R u37 Z1875 37),(R (R Z3206 u118 118) u128 128),Z4614⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7085 u34 34) u71 71) u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2230,Z3568,Z5357⟩⟩,⟨⟨⟨Z141,Z5860,Z141,Z141⟩,⟨(R u91 Z1388 91),(R (R (R Z7413 u34 34) u85 85) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2589 u116 116) u118 118),Z4092⟩,⟨⟨(R u91 Z550 91),(R (R Z6741 u71 71) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7751 u34 34) u98 98) u108 108) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2974 121),Z4358⟩,⟨⟨Z760,(R Z6952 u108 108),Z760,Z760⟩,(R u101 Z1898 101),Z3274,Z4684⟩,⟨⟨(R Z1039 u116 116),(R (R (R (R Z7134 u34 34) u71 71) u98 98) u118 118),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u101 Z2304 101),Z3644,Z5409⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6090 u118 118),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1426 91),(R Z7469 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2662,(R Z4148 u78 78)⟩,⟨⟨Z605,(R Z6793 u85 85),Z605,Z605⟩,⟨(R u91 Z1597 91),(R (R (R (R Z7767 u34 34) u98 98) u118 118) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3069,Z4468⟩,⟨⟨(R u8 Z797 8),(R Z7016 u108 108),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u37 Z1974 37),Z3380,(R Z4904 u78 78)⟩,⟨⟨Z1114,(R (R Z7178 u34 34) u98 98),Z1114,Z1114⟩,Z2354,Z3746,Z5537⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1138,Z7196,Z1138,Z1138⟩,(R Z2378 u78 78),Z3754⟩,⟨⟨(R u8 Z261 8),(R (R Z6154 u71 71) u116 116),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1447,(R (R Z7512 u34 34) u98 98),Z1447,Z1447⟩,(R Z2673 u56 56),(R Z4162 u78 78)⟩,⟨⟨(R Z616 u108 108),(R (R Z6811 u85 85) u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1628 u24 24),(R (R Z7824 u108 108) u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z3100 u116 116) u128 128),Z4504⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z7021 u108 108) u128 128),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,(R u120 (R u104 Z2049 104) 120),Z3413,Z5027⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7297 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2432,Z3830⟩,⟨⟨(R u65 Z434 65),(R (R Z6434 u85 85) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1505,(R (R (R Z7591 u34 34) u85 85) u98 98),Z1505,Z1505⟩,(R Z2831 u56 56),Z4212⟩,⟨⟨Z677,(R (R Z6866 u108 108) u118 118),Z677,Z677⟩,Z1799,Z3158,Z4550⟩,⟨⟨Z911,(R (R Z7064 u71 71) u116 116),Z911,Z911⟩,Z2170,Z3508,(R Z5180 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5804,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,(R (R (R Z7360 u34 34) u98 98) u119 119),Z1357,Z1357⟩,(R u57 Z2490 57),(R Z3903 u78 78)⟩,⟨⟨Z500,Z6715,Z500,Z500⟩,⟨Z1533,(R Z7713 u108 108),Z1533,Z1533⟩,(R u121 Z2944 121),Z4314⟩,⟨⟨Z695,(R (R Z6922 u34 34) u98 98),Z695,Z695⟩,(R u37 Z1883 37),Z3233,Z4650⟩,⟨⟨Z989,(R (R (R Z7100 u71 71) u85 85) u108 108),Z989,Z989⟩,Z2242,Z3595,Z5376⟩⟩,⟨⟨⟨Z176,(R (R Z5992 u34 34) u98 98),Z176,Z176⟩,⟨(R u27 Z1395 27),Z7438,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2641 u116 116) u119 119),(R Z4124 u78 78)⟩,⟨⟨Z565,Z6764,Z565,Z565⟩,⟨(R u27 Z1565 27),(R (R (R Z7756 u34 34) u98 98) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2979 121),Z4368⟩,⟨⟨(R Z775 u71 71),(R Z6985 u108 108),(R Z775 u71 71),(R Z775 u71 71)⟩,(R u37 Z1913 37),(R Z3285 u56 56),Z4700⟩,⟨⟨Z1066,(R (R (R Z7154 u71 71) u108 108) u116 116),Z1066,Z1066⟩,(R u101 Z2320 101),Z3661,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5632,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1164,(R (R Z7248 u34 34) u98 98),Z1164,Z1164⟩,Z2382,Z3794⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z6254 u34 34) u98 98),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1476,(R (R Z7526 u34 34) u98 98),Z1476,Z1476⟩,(R (R (R Z2748 u85 85) u118 118) u119 119),(R Z4172 u78 78)⟩,⟨⟨Z640,(R (R Z6829 u34 34) u98 98),Z640,Z640⟩,(R u88 Z1640 88),(R u57 Z3106 57),Z4516⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z7025 u119 119),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,(R u57 Z2076 57),Z3432,(R Z5083 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5771,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1307,(R (R Z7310 u34 34) u98 98),Z1307,Z1307⟩,Z2436,Z3860⟩,⟨⟨Z459,(R (R (R Z6554 u34 34) u98 98) u116 116),Z459,Z459⟩,⟨Z1511,(R (R Z7613 u85 85) u108 108),Z1511,Z1511⟩,(R u121 Z2932 121),Z4244⟩,⟨⟨Z681,(R (R Z6888 u71 71) u85 85),Z681,Z681⟩,Z1818,Z3173,Z4583⟩,⟨⟨Z929,(R (R (R Z7072 u34 34) u71 71) u98 98),Z929,Z929⟩,(R Z2219 u108 108),Z3521,Z5321⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5841,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1378 91),(R (R Z7381 u108 108) u119 119),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2532 121),Z4054⟩,⟨⟨(R Z508 u78 78),(R (R Z6721 u34 34) u98 98),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1541,(R (R (R Z7737 u34 34) u98 98) u116 116),Z1541,Z1541⟩,(R u57 Z2949 57),Z4322⟩,⟨⟨Z733,(R Z6933 u85 85),Z733,Z733⟩,(R u101 Z1890 101),(R Z3260 u128 128),Z4666⟩,⟨⟨(R u88 Z1016 88),(R (R Z7121 u71 71) u108 108),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2246,Z3613,Z5397⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6050 u85 85),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u27 Z1400 27),(R (R Z7447 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2649,(R Z4134 u78 78)⟩,⟨⟨Z586,(R Z6775 u116 116),Z586,Z586⟩,⟨(R u91 Z1584 91),(R (R (R Z7760 u34 34) u98 98) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 (R u27 Z3003 27) 57),Z4410⟩,⟨⟨(R u8 Z779 8),(R (R Z6996 u34 34) u98 98),(R u8 Z779 8),(R u8 Z779 8)⟩,(R u104 (R u101 Z1935 101) 104),Z3341,Z4723⟩,⟨⟨Z1101,(R (R Z7160 u71 71) u118 118),Z1101,Z1101⟩,Z2342,Z3668,Z5470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R (R Z7253 u34 34) u98 98) u116 116),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,Z2406,Z3814⟩,⟨⟨Z326,(R Z6350 u85 85),Z326,Z326⟩,⟨Z1496,(R (R (R Z7530 u34 34) u98 98) u128 128),Z1496,Z1496⟩,(R Z2776 u56 56),(R Z4183 u78 78)⟩,⟨⟨(R Z668 u78 78),(R (R Z6842 u34 34) u98 98),(R Z668 u78 78),(R Z668 u78 78)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z3132 121),Z4528⟩,⟨⟨Z883,(R (R Z7046 u71 71) u108 108),Z883,Z883⟩,Z2117,Z3445,(R Z5090 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1345,(R Z7346 u108 108),Z1345,Z1345⟩,Z2447,Z3874⟩,⟨⟨Z475,(R (R (R Z6564 u34 34) u98 98) u119 119),Z475,Z475⟩,⟨Z1515,(R (R Z7688 u34 34) u98 98),Z1515,Z1515⟩,(R u121 Z2936 121),Z4252⟩,⟨⟨Z685,(R Z6895 u71 71),Z685,Z685⟩,Z1838,Z3194,Z4596⟩,⟨⟨Z933,(R (R Z7079 u71 71) u118 118),Z933,Z933⟩,Z2227,Z3563,Z5333⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5851,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1383 91),(R Z7404 u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2554,Z4080⟩,⟨⟨(R u91 Z541 91),(R Z6728 u118 118),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1549 u78 78),(R (R (R Z7748 u34 34) u98 98) u108 108),(R Z1549 u78 78),(R Z1549 u78 78)⟩,(R u57 Z2955 57),Z4346⟩,⟨⟨Z753,Z6940,Z753,Z753⟩,(R u101 Z1895 101),Z3268,Z4672⟩,⟨⟨(R u88 Z1027 88),(R (R (R Z7131 u34 34) u71 71) u98 98),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u37 Z2278 37),Z3617,Z5405⟩⟩,⟨⟨⟨Z194,(R Z6073 u108 108),Z194,Z194⟩,⟨(R u91 Z1422 91),(R (R (R Z7451 u34 34) u98 98) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2656,(R Z4142 u78 78)⟩,⟨⟨Z596,(R (R Z6783 u34 34) u98 98),Z596,Z596⟩,⟨(R u91 Z1591 91),(R (R (R (R Z7764 u34 34) u98 98) u116 116) u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 (R u91 Z3038 91) 121),Z4448⟩,⟨⟨Z789,(R (R (R Z7000 u34 34) u98 98) u128 128),Z789,Z789⟩,(R u37 Z1971 37),Z3375,Z4728⟩,⟨⟨Z1105,(R (R (R Z7169 u71 71) u116 116) u128 128),Z1105,Z1105⟩,Z2351,Z3742,Z5497⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z7272 u108 108),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,Z2427,Z3820⟩,⟨⟨(R u8 Z364 8),(R Z6390 u118 118),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1501,(R (R Z7550 u108 108) u119 119),Z1501,Z1501⟩,Z2824,Z4194⟩,⟨⟨Z673,(R (R (R Z6846 u34 34) u98 98) u119 119),Z673,Z673⟩,Z1765,(R u121 Z3142 121),Z4542⟩,⟨⟨Z901,(R Z7053 u71 71),Z901,Z901⟩,(R (R Z2165 u98 98) u108 108),Z3456,(R Z5116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1352,(R (R Z7356 u34 34) u98 98),Z1352,Z1352⟩,(R u104 Z2463 104),Z3883⟩,⟨⟨Z482,(R (R Z6690 u116 116) u118 118),Z482,Z482⟩,⟨Z1526,(R (R (R Z7693 u34 34) u98 98) u116 116),Z1526,Z1526⟩,(R u121 Z2940 121),Z4274⟩,⟨⟨Z689,(R Z6910 u108 108),Z689,Z689⟩,(R u37 Z1876 37),(R (R Z3208 u118 118) u128 128),Z4616⟩,⟨⟨(R u91 Z971 91),(R (R Z7088 u71 71) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2231,Z3572,Z5366⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5861,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u91 Z1390 91),(R (R Z7416 u85 85) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R (R Z2590 u98 98) u116 116) u118 118),Z4098⟩,⟨⟨(R u91 Z554 91),Z6749,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1558 27),(R (R (R (R Z7752 u34 34) u98 98) u108 108) u119 119),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2975 121),Z4360⟩,⟨⟨Z766,(R (R (R Z6961 u34 34) u85 85) u98 98),Z766,Z766⟩,(R u101 Z1899 101),Z3276,Z4686⟩,⟨⟨Z1044,(R (R (R (R Z7135 u34 34) u71 71) u98 98) u119 119),Z1044,Z1044⟩,(R u101 Z2311 101),Z3645,Z5415⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R (R Z6129 u34 34) u71 71) u98 98),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1427 91),(R (R Z7472 u108 108) u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2663,(R Z4154 u78 78)⟩,⟨⟨Z608,(R (R Z6796 u34 34) u98 98),Z608,Z608⟩,⟨(R u91 Z1598 91),(R (R (R (R Z7768 u34 34) u98 98) u119 119) u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3074,Z4472⟩,⟨⟨Z809,(R Z7017 u108 108),Z809,Z809⟩,(R u104 (R u101 Z1985 101) 104),Z3384,Z4945⟩,⟨⟨Z1115,(R Z7181 u108 108),Z1115,Z1115⟩,Z2355,Z3747,Z5569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17226 ok17226)
