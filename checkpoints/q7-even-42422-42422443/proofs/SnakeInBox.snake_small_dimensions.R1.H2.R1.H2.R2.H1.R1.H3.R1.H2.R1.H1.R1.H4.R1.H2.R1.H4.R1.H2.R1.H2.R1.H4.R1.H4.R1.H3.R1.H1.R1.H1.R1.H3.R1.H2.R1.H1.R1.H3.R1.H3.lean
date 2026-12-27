import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s37106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889394241) (lf 8707746005082144538672) (lf 57349)) (node (lf 35736342732825) (lf 878300894658461736) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197630113) (lf 806241099449761800) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616135) (lf 8781641045777941495816) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 110512261243017) (lf 3211553) (lf 9445732873716808532038) (lf 110512261243017)) (node (lf 97318121824393) (lf 126457260564582) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062970472097415308) (lf 1112497969947000858) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792478821) (lf 1062926485121794060) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 99516339626131) (lf 3424597) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080969475564830864) (lf 13422952492) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 6376104027) (lf 1112518863621029958) (lf 6376104027) (lf 6376104027)) (node (lf 111830139851395718072385586) (lf 8707754996888236507156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952629915) (lf 123158389325835) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2056379) (lf 1144046257217454108) (lf 2056379) (lf 2056379)) (node (lf 9371954918371161194702) (lf 7305577260705321746440) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8389615675) (lf 129752707727386) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1089541) (lf 141303956119745) (lf 8781650074967428808752) (lf 1089541)) (node (lf 123708011454623) (lf 117660831105068) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377215173) (lf 666609714087493644) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 8707529812508821061644) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918820095555379332) (lf 3375413) (lf 1062977062656868432) (lf 918820095555379332)) (node (lf 15704998062) (lf 1117010368419266646) (lf 15704998062) (lf 15704998062)) (node (lf 22549241934) (lf 16577200160) (lf 22549241934) (lf 22549241934)) (node (lf 1135039063399416012) (lf 8707908114877520871436) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 5838725143) (lf 3514795) (lf 5838725143) (lf 5838725143)) (node (lf 1482901) (lf 138551888052348) (lf 1482901) (lf 1482901)) (node (lf 16846119067) (lf 135805658841168) (lf 16846119067) (lf 16846119067)) (node (lf 2007157) (lf 8191345242015231868948) (lf 2007157) (lf 2007157))) (node (node (lf 88521223397525) (lf 123158389719136) (lf 88521223397525) (lf 88521223397525)) (node (lf 1135012671697354908) (lf 16107765804) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 70925010214945) (lf 8191047997842755108872) (lf 70925010214945) (lf 70925010214945)) (node (lf 68727732019293) (lf 8191147090228696973344) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1613957) (lf 3178761) (lf 129755526299716) (lf 1613957)) (node (lf 15369314437) (lf 1135014320159031342) (lf 15369314437) (lf 15369314437)) (node (lf 8486466157489704943750) (lf 999897532962947084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 8191075021639542636556) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715081) (lf 3522875) (lf 8560289170271767347292) (lf 10805715081)) (node (lf 16040468655) (lf 1117019164512288870) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1062946277069520944) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735759) (lf 6493974571253223391252) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 31338296188937) (lf 3211631) (lf 31338296188937) (lf 31338296188937)) (node (lf 1368215) (lf 138554572406908) (lf 1368215) (lf 1368215)) (node (lf 123709890978005) (lf 17181335680) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549845) (lf 8781370839695903424538) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537312397) (lf 1026927927625547800) (lf 10537312397) (lf 10537312397)) (node (lf 12953575599) (lf 1117024661869101120) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 96766150443016) (lf 15772459235) (lf 15772459235)) (node (lf 139104664527069) (lf 8781541979780278698016) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122313) (lf 3326229) (lf 999907975236288582) (lf 1122313)) (node (lf 15503581351) (lf 1135014320964337722) (lf 15503581351) (lf 15503581351)) (node (lf 1679555) (lf 135799618797588) (lf 1679555) (lf 1679555)) (node (lf 1925227) (lf 8117450174931155845132) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3211591) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381414440) (lf 864776900026302492) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098999269653364884) (lf 1062957271447273523) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363505) (lf 8560081965106489327636) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 828750302635262088) (lf 3506553) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 1117024659184746520) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 5682227753418909384712) (lf 53332690034775) (lf 53332690034775)) (node (lf 113643749955258445950943288) (lf 891797393983979546) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805829783) (lf 131954482839580) (lf 10805829783) (lf 10805829783)) (node (lf 11806492703664705503264) (lf 1080990369439334496) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 130307497681093) (lf 9127460872) (lf 130307497681093) (lf 130307497681093)) (node (lf 140204578824415) (lf 8560280130087163756576) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 90119) (lf 141304358969585) (lf 8781541988576371720240) (lf 90119)) (node (lf 10625612834976808796184) (lf 963877533915988008) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 581699) (lf 1112496869227397128) (lf 581699) (lf 581699)) (node (lf 108203214755541699262988326) (lf 8707908112678497615880) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7379454317793297612932) (lf 3457315) (lf 14898937936) (lf 7379454317793297612932)) (node (lf 11879653513) (lf 138551888470140) (lf 11879653513) (lf 11879653513)) (node (lf 7449747535) (lf 10335182874) (lf 7449747535) (lf 7449747535)) (node (lf 1639378441399517284) (lf 122055186694156) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 117108257235077) (lf 3408215) (lf 117108257235077) (lf 117108257235077)) (node (lf 417827) (lf 136349106503724) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 655411) (lf 8255168603) (lf 8255168603)) (node (lf 2007251) (lf 990873288056635412) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 107213659177000) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953542837) (lf 1135039058096914462) (lf 12953542837) (lf 12953542837)) (node (lf 9371954918370892693662) (lf 8191020976244990836744) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114248139091603012690067514) (lf 8560280126788628873242) (lf 114248139091603012690067514) (lf 114248139091603012690067514)))) (node (node (node (lf 1409392645) (lf 9482770506747171569856) (lf 108864805060676) (lf 1409392645)) (node (lf 123705863938193) (lf 136352529055788) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670170696942895236) (lf 1112477078286237708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 7231817308207136849932) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10671497351) (lf 3506485) (lf 130856648556636) (lf 10671497351)) (node (lf 164933992316973) (lf 131956428505099) (lf 164933992316973) (lf 164933992316973)) (node (lf 5839167571) (lf 1112511164489383968) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324327) (lf 9445804899425009385484) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429659287) (lf 3539301) (lf 14429659287) (lf 14429659287)) (node (lf 516119) (lf 1135023663994601556) (lf 516119) (lf 516119)) (node (lf 68725718605909) (lf 14765416540) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121131061) (lf 9445723839029763080212) (lf 8121131061) (lf 8121131061))) (node (node (lf 86322065875085) (lf 16107307075) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 131956831207468) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 6493974564656153624584) (lf 123710025212065) (lf 123710025212065)) (node (lf 14020102025499227619436) (lf 7305793446681575456800) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 8560280149878373056580) (lf 4764803079)) (node (lf 15302197380) (lf 1026927929504596020) (lf 15302197380) (lf 15302197380)) (node (lf 128106595131529) (lf 1112516660705427468) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 9445453618654073847820) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 97316510998665) (lf 3440961) (lf 8707908158857985982556) (lf 97316510998665)) (node (lf 16040583343) (lf 138554572824700) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 891820486345408580) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203773452463) (lf 87970862596116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543157) (lf 1080949682676662296) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 1112518865097424988) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443416757) (lf 8117360110635189665818) (lf 16443416757) (lf 16443416757))) (node (node (lf 8117288054694580748428) (lf 1116999920173121560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325087) (lf 131956429357152) (lf 12819325087) (lf 12819325087)) (node (lf 57731139264581) (lf 7305793433487435923464) (lf 57731139264581) (lf 57731139264581)) (node (lf 9445872513900345131228) (lf 999887084515360800) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1188972293469052934) (lf 3522841) (lf 122059079008326) (lf 1188972293469052934)) (node (lf 26940786663433) (lf 1008913531800387648) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794255) (lf 990873288056397844) (lf 1794255) (lf 1794255)) (node (lf 8255299691) (lf 8781532961585907662860) (lf 8255299691) (lf 8255299691))) (node (node (lf 15944596496403) (lf 3162443) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783057) (lf 1026906486611935260) (lf 106114751783057) (lf 106114751783057)) (node (lf 1761367) (lf 1112519962998456388) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 882786896194338836) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 85232590831888008332066826) (lf 3309947) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 131951864676380) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 630578719991365640) (lf 69825364451415) (lf 69825364451415)) (node (lf 141303956283577) (lf 8560181047596826542106) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10671579287) (lf 878294296917508126) (lf 10671579287) (lf 10671579287)) (node (lf 17248559295) (lf 1135043461646352504) (lf 17248559295) (lf 17248559295)) (node (lf 130307766132933) (lf 1062924286098538504) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881521099733975230) (lf 8781650066171335786528) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358772929) (lf 120958090969136) (lf 77978150488493595035746308)) (node (lf 10625756967207516209176) (lf 131954482937896) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630403) (lf 12013600776) (lf 1630403) (lf 1630403)) (node (lf 131407277777063) (lf 5903624713299868942348) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 221195) (lf 3457321) (lf 17180917840) (lf 221195)) (node (lf 15637749897) (lf 1035944475614822484) (lf 15637749897) (lf 15637749897)) (node (lf 14966972615) (lf 1071955127940530202) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091627) (lf 140746884644876) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822122132367603810436) (lf 3178845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466515) (lf 1026922979286351930) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 120952453726259) (lf 14967087323) (lf 14967087323)) (node (lf 2023603) (lf 1071938082557263892) (lf 2023603) (lf 2023603))) (node (node (lf 51129237069845) (lf 107214867136570) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980074677) (lf 8265006128515753967656) (lf 16980074677) (lf 16980074677)) (node (lf 70925010329693) (lf 9445399573259522048008) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980598971) (lf 8707908122574102265882) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 8781541999571487998020) (lf 10000343173)) (node (lf 123708011454617) (lf 878307492130979886) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027664488512300269574) (lf 891811141905858572) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311464) (lf 8191048000041778364428) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 95668115996806) (lf 3424567) (lf 130856782774366) (lf 95668115996806)) (node (lf 11142328850567662002214) (lf 1135030264486920288) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14295916691) (lf 891811144321777712) (lf 14295916691) (lf 14295916691)) (node (lf 13503516619794991923246) (lf 7305604288900155785236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429708439) (lf 3539303) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 1026943870007279712) (lf 1515687) (lf 1515687)) (node (lf 53332555767837) (lf 16577708126) (lf 53332555767837) (lf 53332555767837)) (node (lf 7852564565) (lf 8781713109969049321492) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506572230797) (lf 139651064135806) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523358271) (lf 1035937877135769646) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095008) (lf 87970057289736) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050875) (lf 8191237162221244547104) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 10134560903) (lf 3260685) (lf 8707863109667572662340) (lf 10134560903)) (node (lf 2751782947) (lf 1135014320561684532) (lf 2751782947) (lf 2751782947)) (node (lf 127556839325832) (lf 1153057303689166860) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803273) (lf 8117360102938608271372) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1204243) (lf 3547567) (lf 8781713156148537688168) (lf 1204243)) (node (lf 1450033) (lf 1144052856904466556) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 13154803780) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762365821102) (lf 8707583860102396117012) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101715631349909) (lf 3506547) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543145) (lf 131951596240920) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 1071978764487606323) (lf 139103053717661) (lf 139103053717661)) (node (lf 974951) (lf 8781442897289941483546) (lf 974951) (lf 974951))) (node (node (lf 52229017165847) (lf 878294296783290396) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114325151) (lf 131956832010342) (lf 17114325151) (lf 17114325151)) (node (lf 64328477483077) (lf 8191237149027105013768) (lf 64328477483077) (lf 64328477483077)) (node (lf 69827243663423) (lf 1153009474127659040) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 110511187370119) (lf 3277083) (lf 8191345269503022563398) (lf 110511187370119)) (node (lf 57728185999369) (lf 1116999922857476160) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925339) (lf 1062947928283119636) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 8117459182130410602508) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 1144000076923781148) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631495) (lf 135802974240838) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153054011731837104) (lf 8560172037099036901396) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 87421711769747) (lf 3441021) (lf 87421711769747) (lf 87421711769747)) (node (lf 9150449853405299277976) (lf 131954818383900) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 8559919828922833928200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445854497302812360888) (lf 990876586591518746) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14966841503) (lf 963877533244899358) (lf 14966841503) (lf 14966841503)) (node (lf 12953526433) (lf 16576544819) (lf 12953526433) (lf 12953526433)) (node (lf 15638241477) (lf 122054918258696) (lf 15638241477) (lf 15638241477)) (node (lf 70927023841401) (lf 9445777888822361391136) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204359) (lf 141304224686305) (lf 140749300564016) (lf 1204359)) (node (lf 106113677910169) (lf 107214463729708) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221260487139394) (lf 1062947927477813256) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076870068535266394310) (lf 81373255860236) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1206988890263601156) (lf 3440943) (lf 1071977664975962192) (lf 1206988890263601156)) (node (lf 128105521160329) (lf 1144030866671910996) (lf 128105521160329) (lf 128105521160329)) (node (lf 1827023) (lf 1112497970349654048) (lf 1827023) (lf 1827023)) (node (lf 139104127590605) (lf 8781641047976964751372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230220957885309060) (lf 3162463) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1387172460461703188) (lf 123158725263456) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967070931) (lf 135804584968272) (lf 14967070931) (lf 14967070931)) (node (lf 1859795) (lf 127553281785876) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521677) (lf 116561319952468) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980123805) (lf 1117002670025932840) (lf 16980123805) (lf 16980123805)) (node (lf 70925010329633) (lf 7305604282303086018568) (lf 70925010329633) (lf 70925010329633)) (node (lf 16846119099) (lf 7231916398394055458848) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1155205) (lf 3416479) (lf 1071964470836330564) (lf 1155205)) (node (lf 8265006124671624773776) (lf 1026927929101942830) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486466157489772093634) (lf 9395658764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608659625) (lf 7231844329804901122060) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 113261375897734) (lf 3359035) (lf 140753058660456) (lf 113261375897734)) (node (lf 16040468655) (lf 1117018065000661092) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 1112510066051481648) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735787) (lf 8191048004439824875540) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13745439023113) (lf 3195245) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466519) (lf 1117018061578109028) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 16577822828) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712114405) (lf 720660608143589402) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506840682645) (lf 878307490654584856) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228243487) (lf 1080987068354265146) (lf 4228243487) (lf 4228243487)) (node (lf 6913040483) (lf 8707583853505326350344) (lf 6913040483) (lf 6913040483)) (node (lf 17249050869) (lf 9445615759235775758368) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1368199) (lf 3178773) (lf 8781695121958818873412) (lf 1368199)) (node (lf 6912598055) (lf 954870335869190202) (lf 6912598055) (lf 6912598055)) (node (lf 647179) (lf 1112496870032703508) (lf 647179) (lf 647179)) (node (lf 9150666052579048063144) (lf 9445525676248111906828) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10134659219) (lf 3260741) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 131951597060120) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206549) (lf 999906877402497092) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363565) (lf 7305703368091958116372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 720660063086346376) (lf 3408249) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120639529) (lf 1135017067461705752) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 1071984266676387944) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023655) (lf 8191237158922709663770) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615255) (lf 878307490923020316) (lf 88521357615255) (lf 88521357615255)) (node (lf 70922862469153) (lf 1080990368634028116) (lf 70922862469153) (lf 70922862469153)) (node (lf 13134604255219359170628) (lf 8117459179931387346952) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 141304358985967) (lf 129753110380576) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 110511187370117) (lf 3408159) (lf 9445723866517553774662) (lf 110511187370117)) (node (lf 89464347826477860678582280) (lf 117661167542358) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13758931085) (lf 720660606197432346) (lf 13758931085) (lf 13758931085)) (node (lf 1958123) (lf 9445624755439914237964) (lf 1958123) (lf 1958123))) (node (node (lf 83418980840616371454885892) (lf 3293521) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1080969475564880040) (lf 1116979578671136798) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1108003719927611542) (lf 1044943972181000243) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958547) (lf 891794095449096212) (lf 958547) (lf 958547))) (node (node (lf 120409073885339) (lf 3408255) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414197357163462682) (lf 1080987066340999196) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 123710025162911) (lf 5682263782215928414216) (lf 123710025162911) (lf 123710025162911)) (node (lf 2056315) (lf 1153006175592775706) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749213) (lf 1116999920575774750) (lf 35736342749213) (lf 35736342749213)) (node (lf 17248559265) (lf 1112466082901360648) (lf 17248559265) (lf 17248559265)) (node (lf 16443547845) (lf 140746616209416) (lf 16443547845) (lf 16443547845)) (node (lf 70927023808577) (lf 107763951239216) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 90117) (lf 70926620958785) (lf 8781532981377116962864) (lf 90117)) (node (lf 53328528777241) (lf 878304193193394216) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933327044768) (lf 882780298319126536) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808365639) (lf 9445723832432693313544) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 6198790635083801870468) (lf 3277089) (lf 8781695123058330501190) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 16107765771) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 84667764465690) (lf 1695823) (lf 1695823)) (node (lf 59930565189677) (lf 1071933684510752780) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 117110136283283) (lf 3473749) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 116557896908844) (lf 1466419) (lf 1466419)) (node (lf 6241869907) (lf 1071965574978715718) (lf 6241869907) (lf 6241869907)) (node (lf 2023669) (lf 8781541973183208931348) (lf 2023669) (lf 2023669))) (node (node (lf 981886983818403986) (lf 107212585435160) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856923) (lf 9372080982320913285148) (lf 16845856923) (lf 16845856923)) (node (lf 8265145767599913156766) (lf 666607517010395144) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8523833435) (lf 130852219371546) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 872488965) (lf 141303419248833) (lf 8707908134668730171440) (lf 872488965)) (node (lf 106113677893785) (lf 126456924258348) (lf 106113677893785) (lf 106113677893785)) (node (lf 8412670172896167502018) (lf 806225706555179020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 8781316788803793485836) (lf 1908841) (lf 1908841))) (node (node (lf 112159850864772) (lf 3391797) (lf 122060555403356) (lf 112159850864772)) (node (lf 1917114) (lf 1135024766928781398) (lf 1917114) (lf 1917114)) (node (lf 184724396580942) (lf 990879885126164512) (lf 184724396580942) (lf 184724396580942)) (node (lf 1135037413930598604) (lf 8781695091172493295628) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893331) (lf 3375461) (lf 10268893331) (lf 10268893331)) (node (lf 2007221) (lf 139651399680126) (lf 2007221) (lf 2007221)) (node (lf 9224371956933029675162) (lf 140749501890640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389599349) (lf 8560280123490093989908) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223397517) (lf 125357412974692) (lf 88521223397517) (lf 88521223397517)) (node (lf 138551351525532) (lf 131955623100460) (lf 138551351525532) (lf 138551351525532)) (node (lf 12987084341976450695200) (lf 8559982879317617229832) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889492573) (lf 8560081971703559094304) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1105927) (lf 3211529) (lf 130855037943876) (lf 1105927)) (node (lf 15369412741) (lf 878307492533633076) (lf 15369412741) (lf 15369412741)) (node (lf 128106595147973) (lf 1112511163147206668) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 8560009903114404757516) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11879456905) (lf 3350935) (lf 8707863122861712195676) (lf 11879456905)) (node (lf 1433767) (lf 1135033563021803622) (lf 1433767) (lf 1433767)) (node (lf 64327672045637) (lf 1112519961656279088) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735727) (lf 7231844334202947633172) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330428900450345598996) (lf 3285391) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023591) (lf 139654084034686) (lf 2023591) (lf 2023591)) (node (lf 139103322218715) (lf 17181892736) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549813) (lf 7231916395095520575514) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572181645) (lf 1035935126880305176) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 1135039060378615872) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 8117360100739585015816) (lf 15772475619) (lf 15772475619)) (node (lf 16980549869) (lf 9445624766435030515744) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 9740061028098481635332) (lf 3375385) (lf 1044943972181082182) (lf 9740061028098481635332)) (node (lf 15503515783) (lf 109964250579008) (lf 15503515783) (lf 15503515783)) (node (lf 1794253) (lf 9932529684) (lf 1794253) (lf 1794253)) (node (lf 7449976939) (lf 8191237151226128269324) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161240211) (lf 3227975) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 109961632940060) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098995421161226388) (lf 1062957276212330564) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419347177) (lf 8707655917696434176020) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1135039057694261272) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 5903588682303826657288) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872528070710259515448) (lf 108861986488346) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12819112095) (lf 1116999920441557020) (lf 12819112095) (lf 12819112095)) (node (lf 96718788228421268019740704) (lf 1117024664016584800) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906676963) (lf 990866690986868744) (lf 15906676963) (lf 15906676963)) (node (lf 140203773386943) (lf 8707854082677108604960) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 155655) (lf 141304358969537) (lf 11811815472) (lf 155655)) (node (lf 10625756950164884652056) (lf 1008913530189774888) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 680003) (lf 891811141637423112) (lf 680003) (lf 680003)) (node (lf 131407277777123) (lf 8781695088973470040072) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7379454317793767399558) (lf 3522851) (lf 15570108496) (lf 7379454317793767399558)) (node (lf 15637815465) (lf 139651400097918) (lf 15637815465) (lf 15637815465)) (node (lf 6375989319) (lf 990876586591281178) (lf 6375989319) (lf 6375989319)) (node (lf 1639370194860933164) (lf 127552744914956) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117110136316053) (lf 3424599) (lf 117110136316053) (lf 117110136316053)) (node (lf 417811) (lf 138548129792044) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 1466448) (lf 6376087579) (lf 6376087579)) (node (lf 2007219) (lf 999880487445594132) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 13087408172) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953542813) (lf 1144046257351671838) (lf 12953542813) (lf 12953542813)) (node (lf 9371950412022486253726) (lf 8559955857719852957704) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114833147) (lf 8707854079378573721626) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630618117) (lf 9482770506746634698944) (lf 8117459212916736180292) (lf 4630618117)) (node (lf 123708011454621) (lf 138551552344108) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 806241099718197260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738601) (lf 7305604284502109274124) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11745239175) (lf 3522869) (lf 140752253354076) (lf 11745239175)) (node (lf 1433647) (lf 131956428505155) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1062947929088426016) (lf 6107603027) (lf 6107603027)) (node (lf 69826438324271) (lf 5903651739295679725588) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671546515) (lf 3359079) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 1008923973939626070) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 51133398294557) (lf 16577691740) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389566565) (lf 8781650059574266019860) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537361557) (lf 16107724944) (lf 10537361557) (lf 10537361557)) (node (lf 4362592315) (lf 136355548954668) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490593) (lf 7231844327605877866504) (lf 141302345490593) (lf 141302345490593)) (node (lf 14020102025499227619420) (lf 882793493264105504) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4764917767) (lf 3178765) (lf 8707854102468317904964) (lf 4764917767)) (node (lf 125356406538372) (lf 1035935128759353396) (lf 125356406538372) (lf 125356406538372)) (node (lf 127556839325892) (lf 1062947927746248716) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835899593) (lf 7231916387398939181068) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 97317584773261) (lf 3473729) (lf 8781713149551467921500) (lf 97317584773261)) (node (lf 1958063) (lf 139654084452478) (lf 1958063) (lf 1958063)) (node (lf 12544308438262509879316) (lf 1112497972765573188) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372026984762366017742) (lf 8117288049742616723476) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84122774184073) (lf 3359091) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 1080950782188306456) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 1071977664975962163) (lf 123709890928797) (lf 123709890928797)) (node (lf 9298276040562678857908) (lf 8191147086930162090010) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 1135014318682636312) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 1035953272043389028) (lf 17114325179) (lf 17114325179)) (node (lf 59930162520133) (lf 882780299124572168) (lf 59930162520133) (lf 59930162520133)) (node (lf 2089087) (lf 1044923081460154400) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1188972293469052932) (lf 3162395) (lf 129755660517446) (lf 1188972293469052932)) (node (lf 57727112241161) (lf 1026927930309902400) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925327) (lf 990873289868673044) (lf 1925327) (lf 1925327)) (node (lf 13355992209000642732130) (lf 9445615748240659480588) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607919) (lf 131951865495580) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 108857020432435) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731837160) (lf 107762072190996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85232590957989897477251082) (lf 3375485) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416524441) (lf 8264925057125391384604) (lf 12416524441) (lf 12416524441)) (node (lf 52232909938719) (lf 76974940848136) (lf 52232909938719) (lf 52232909938719)) (node (lf 136905641238713) (lf 8707755000186771390490) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12819095707) (lf 107212987269150) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 1144050660901109880) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 1071931485487497224) (lf 15906709733) (lf 15906709733)) (node (lf 9445881518900173848766) (lf 9445732852826087604256) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1106053) (lf 141304224751857) (lf 122057602613296) (lf 1106053)) (node (lf 88521357631633) (lf 1116999921246863400) (lf 88521357631633) (lf 88521357631633)) (node (lf 1728707) (lf 1112510063367127048) (lf 1728707) (lf 1728707)) (node (lf 128108608413863) (lf 6493920523659648335884) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3506473) (lf 999920069864292432) (lf 1155085)) (node (lf 101716705222793) (lf 131955624009812) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040714439) (lf 1112519960179884058) (lf 16040714439) (lf 16040714439)) (node (lf 139104127639781) (lf 8191345237617185357836) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957885309074) (lf 3195229) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 1116994971833925690) (lf 1482805) (lf 1482805)) (node (lf 14832853203) (lf 120958292295760) (lf 14832853203) (lf 14832853203)) (node (lf 2056419) (lf 1153002877057892372) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 107215269789760) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980074653) (lf 1026930677478359080) (lf 16980074653) (lf 16980074653)) (node (lf 53332690051105) (lf 5903651732698609958920) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114816747) (lf 8781695098869074690074) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1122437) (lf 3195139) (lf 13153992772) (lf 1122437)) (node (lf 123708011454609) (lf 109964250431534) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106338197510) (lf 891789700019830796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404901) (lf 8559982881516640485388) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 113260302041222) (lf 3473719) (lf 140752387571806) (lf 113260302041222)) (node (lf 11879702695) (lf 1144037463741677664) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1112497971423395888) (lf 14698602707) (lf 14698602707)) (node (lf 13503584176538449985582) (lf 693635711844433940) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429642887) (lf 3309929) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 131956428898400) (lf 1515671) (lf 1515671)) (node (lf 68725987057693) (lf 15570108467) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852564533) (lf 6493974574551758274586) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345243) (lf 878287699444989976) (lf 14832345243) (lf 14832345243)) (node (lf 4228341807) (lf 1080987067548958766) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564941984) (lf 8117288043145546956808) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16980599021) (lf 8560172043696106668064) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11208302727) (lf 3293453) (lf 8781650085962545086532) (lf 11208302727)) (node (lf 3154452519) (lf 1144021519816441908) (lf 3154452519) (lf 3154452519)) (node (lf 127556839309448) (lf 720657307662549012) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905372803241) (lf 8191147079233580695564) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812111379) (lf 3178821) (lf 1812111379) (lf 1812111379)) (node (lf 26941189365801) (lf 702645114417414168) (lf 26941189365801) (lf 26941189365801)) (node (lf 117112149942421) (lf 16577495108) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762097385646) (lf 8781370836397368541204) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 101715094446217) (lf 3539315) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 9371756720948718764056) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 1112519964743286878) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 974935) (lf 7305793443383040573466) (lf 974935) (lf 974935))) (node (node (lf 10551816850933027127318) (lf 107212853051420) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1581121) (lf 1117019164847833190) (lf 1581121) (lf 1581121)) (node (lf 64328745918533) (lf 8560172030501967134728) (lf 64328745918533) (lf 64328745918533)) (node (lf 69826438225983) (lf 120957017227296) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 110512261111943) (lf 3326235) (lf 8560280150977884684358) (lf 110512261111943)) (node (lf 10920724719606218145800) (lf 1135014321366990912) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1053962173398220994) (lf 1112518860265586708) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1941739) (lf 8191246158425383026700) (lf 1941739) (lf 1941739))) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030800529) (lf 963857191340261406) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976533143) (lf 13289021510) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731804336) (lf 8707745989688981749780) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 102815008792731) (lf 3539325) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1080980469271134236) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 8707493781512778776584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315284664) (lf 999883785980477466) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191210140627843104918) (lf 1008913529518686238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17248559289) (lf 630578718045208584) (lf 17248559289) (lf 17248559289)) (node (lf 134706081079493) (lf 127552476479496) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023841377) (lf 8781713116566119088160) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1597575) (lf 141304224686273) (lf 8191345257408394657840) (lf 1597575)) (node (lf 123705863954585) (lf 107215269134380) (lf 123705863954585) (lf 123705863954585)) (node (lf 1459212463387459588) (lf 1112518859460280328) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9076870068535266394278) (lf 8117234002149041668108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1206988891270258698) (lf 3457327) (lf 1153042459476590672) (lf 1206988891270258698)) (node (lf 8560118009301034123400) (lf 1008923977362178134) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1958095) (lf 98417028759584) (lf 1958095) (lf 1958095)) (node (lf 9298240007368016167116) (lf 8560289126291302236172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1237015) (lf 3277151) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 126457260146790) (lf 1515701) (lf 1515701)) (node (lf 16846151899) (lf 127555362160720) (lf 16846151899) (lf 16846151899)) (node (lf 1859763) (lf 129752305074196) (lf 1859763) (lf 1859763))) (node (node (lf 51129237020685) (lf 117660831580246) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980025501) (lf 1080987067146305576) (lf 16980025501) (lf 16980025501)) (node (lf 70925010313297) (lf 693629114774667272) (lf 70925010313297) (lf 70925010313297)) (node (lf 9372081034554964132026) (lf 792721500716531744) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 120959433146436) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 1035935128356700206) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7896134315035445444742) (lf 12013633548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 720652911562194956) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731940489) (lf 3391803) (lf 130857722298476) (lf 9731940489)) (node (lf 11879702695) (lf 1135032463510175844) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1044933531652653104) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 8559982885914686996500) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143619768329) (lf 3244397) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564839) (lf 1135032460087623780) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 15972810803) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114389) (lf 87971265249306) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805813389) (lf 109964250251288) (lf 10805813389) (lf 10805813389)) (node (lf 8523341871) (lf 1035937878343729216) (lf 8523341871) (lf 8523341871)) (node (lf 7181475939) (lf 8781370829800298774536) (lf 7181475939) (lf 7181475939)) (node (lf 141304224653533) (lf 891800692518862880) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1630343) (lf 3195157) (lf 8781713136357328388164) (lf 1630343)) (node (lf 11745435815) (lf 1008913531397734458) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 1112497969544347668) (lf 876635) (lf 876635)) (node (lf 8855486620552901755048) (lf 7305793435686459179020) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403094675) (lf 3293509) (lf 10403094675) (lf 10403094675)) (node (lf 1369121227842879528) (lf 756690508969213980) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134704470204565) (lf 1112511166905303108) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 96766955749396) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 828750302635278484) (lf 3424633) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639513) (lf 1080987066072563736) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 1112519965414375528) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2023639) (lf 8560172040397571784730) (lf 2023639) (lf 2023639))) (node (node (lf 10805829787) (lf 109964250284060) (lf 10805829787) (lf 10805829787)) (node (lf 11806208975238511067168) (lf 1135039061720793172) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 130307766132963) (lf 8191246156226359771144) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358985951) (lf 130852622024736) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 92919001391241) (lf 3440927) (lf 8560289158177139441734) (lf 92919001391241)) (node (lf 11879653543) (lf 123158724870155) (lf 11879653543) (lf 11879653543)) (node (lf 15906611405) (lf 792718200235491354) (lf 15906611405) (lf 15906611405)) (node (lf 1925347) (lf 9395896332) (lf 1925347) (lf 1925347))) (node (node (lf 83418980840616371656237060) (lf 3342673) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080961229026295952) (lf 1134993977180651550) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108007568553853078) (lf 1044943973187911750) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007715) (lf 108861583835156) (lf 1007715) (lf 1007715))) (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564859) (lf 9371954881531346681884) (lf 1564859) (lf 1564859)) (node (lf 140202833862815) (lf 5903624711100845686792) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523849851) (lf 120956614574106) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342749209) (lf 1135014319085289502) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288670369) (lf 666607515064238088) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074085041039229124) (lf 8191345235418162102280) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023611969) (lf 8117450194722365145136) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155653) (lf 141304359002353) (lf 108863462883376) (lf 155653)) (node (lf 53330676293661) (lf 878307491728326696) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 882803942382665736) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 8707863076682223829000) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379382255801213173892) (lf 3326241) (lf 9445804931310846591046) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 16107765955) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 98416626106394) (lf 5436465223) (lf 5436465223)) (node (lf 68726792478765) (lf 1152998479011381260) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525703317) (lf 3490133) (lf 117108525703317) (lf 117108525703317)) (node (lf 434227) (lf 123154966773804) (lf 434227) (lf 434227)) (node (lf 8255152219) (lf 1112519963132674118) (lf 8255152219) (lf 8255152219)) (node (lf 2056437) (lf 9445624759837960749076) (lf 2056437) (lf 2056437))) (node (node (lf 981886983952621714) (lf 107212853870620) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 131954818400286) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161194654) (lf 81372987424776) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8523833403) (lf 140747824168986) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409359877) (lf 9482770506747171700960) (lf 8781713125362212110384) (lf 1409359877)) (node (lf 123705863938201) (lf 16106676268) (lf 123705863938201) (lf 123705863938201)) (node (lf 7822338331541218279556) (lf 666609718650896396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755045) (lf 5903651734897633214476) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112160656195725) (lf 3424565) (lf 127558113624156) (lf 112160656195725)) (node (lf 15704998062) (lf 1026943873429831776) (lf 15704998062) (lf 15704998062)) (node (lf 22549364817) (lf 999887084515123232) (lf 22549364817) (lf 22549364817)) (node (lf 1135039063399366860) (lf 9445777877827245113356) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10671562903) (lf 3391845) (lf 10671562903) (lf 10671562903)) (node (lf 16443154581) (lf 1008922874427998292) (lf 16443154581) (lf 16443154581)) (node (lf 1810525) (lf 140754065293392) (lf 1810525) (lf 1810525)) (node (lf 8121131109) (lf 8707854076080038838292) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805813403) (lf 126456924602470) (lf 10805813403) (lf 10805813403)) (node (lf 138550948823196) (lf 131955757334572) (lf 138550948823196) (lf 138550948823196)) (node (lf 12987084341976316379168) (lf 8707556831907562078216) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 68727329366109) (lf 8707655924293503942688) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 140750642741316) (lf 1543577607)) (node (lf 12080971908) (lf 109964250480692) (lf 12080971908) (lf 12080971908)) (node (lf 110514274869385) (lf 1044912086343639052) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 8707583855704349605900) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879587985) (lf 3375425) (lf 8781650099156684619868) (lf 11879587985)) (node (lf 16040452263) (lf 1144040762276560998) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 891820483057057843) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507191861423) (lf 7305631310497920057364) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10330428896601853558792) (lf 3309935) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2023575) (lf 6198808653873847435288) (lf 2023575) (lf 2023575)) (node (lf 121510733455517) (lf 1044956071842349148) (lf 121510733455517) (lf 121510733455517)) (node (lf 16443547861) (lf 7305703371390492999706) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345237) (lf 131951596429336) (lf 14832345237) (lf 14832345237)) (node (lf 17114341567) (lf 1144046259633373248) (lf 17114341567) (lf 17114341567)) (node (lf 1053968771944571074) (lf 8560081958509419560968) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 16980549853) (lf 10738073632) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1188963496369373188) (lf 3408153) (lf 1071965570347958342) (lf 1188963496369373188)) (node (lf 1035923583082487942) (lf 954870336271843392) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1925325) (lf 12013699092) (lf 1925325) (lf 1925325)) (node (lf 8255283307) (lf 8560172032700990390284) (lf 8255283307) (lf 8255283307))) (node (node (lf 7748434236364146507923) (lf 3293511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524493969) (lf 954848892573876252) (lf 97318524493969) (lf 97318524493969)) (node (lf 9003002017000365523092) (lf 1062957272185798724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 8781442893991406600212) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673631771) (lf 3187075) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 1144046256949018648) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 7231754255613330292744) (lf 53332690001951) (lf 53332690001951)) (node (lf 13872496543863466164280) (lf 8117459189826991996954) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14966595743) (lf 1135014318951071772) (lf 14966595743) (lf 14966595743)) (node (lf 11806492703664302850080) (lf 1135039062526099552) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 15369789637) (lf 999873890375827464) (lf 15369789637) (lf 15369789637)) (node (lf 9445881521099734106334) (lf 8781641058972081029152) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548871) (lf 141304358904033) (lf 999895880608383024) (lf 548871)) (node (lf 10625756967207516225564) (lf 1026927928699289640) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 811075) (lf 98415418146824) (lf 811075) (lf 811075)) (node (lf 128108608643271) (lf 8781713103371979554824) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7379454317793767399556) (lf 3375401) (lf 15838576720) (lf 7379454317793767399556)) (node (lf 12416524425) (lf 1008922877850550356) (lf 12416524425) (lf 12416524425)) (node (lf 7449731143) (lf 1112511164086730778) (lf 7449731143) (lf 7449731143)) (node (lf 1639378441399517228) (lf 129751768203276) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 117110136348821) (lf 3473751) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 131953476108340) (lf 1482931) (lf 1482931)) (node (lf 6107586587) (lf 974928) (lf 6107586587) (lf 6107586587)) (node (lf 2023651) (lf 1044916484390387732) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 107214061830190) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980123835) (lf 131952669982760) (lf 16980123835) (lf 16980123835)) (node (lf 1843297) (lf 8707529810309797806088) (lf 1843297) (lf 1843297)) (node (lf 16980599019) (lf 8781641055673546145818) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 9482770504547611443392) (lf 8191246189211708604484) (lf 4630683653)) (node (lf 106113677861009) (lf 139651063988268) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 882803942651101196) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311524) (lf 84671790792716) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11745353873) (lf 3359031) (lf 127558247841886) (lf 11745353873)) (node (lf 61027123601455) (lf 131956429316192) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430150867) (lf 882803945067020336) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 6493947549655459119124) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642899) (lf 3408231) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 1026938372449140822) (lf 1515699) (lf 1515699)) (node (lf 68725718605853) (lf 14899634270) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389566549) (lf 8707908119275567382548) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572230805) (lf 136352529252472) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592303) (lf 8265006131814288850990) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474209) (lf 7305631303900850290696) (lf 141302345474209) (lf 141302345474209)) (node (lf 14020088513050675347548) (lf 107762877497376) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4765048839) (lf 3195149) (lf 8781641078763290329156) (lf 4765048839)) (node (lf 15302295684) (lf 131954483036212) (lf 15302295684) (lf 15302295684)) (node (lf 110514207752328) (lf 1071955127001006092) (lf 110514207752328) (lf 110514207752328)) (node (lf 136904835899561) (lf 7305703363693911605260) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 97317584773257) (lf 3506497) (lf 9445795936206219739228) (lf 97317584773257)) (node (lf 16040452263) (lf 1135043458626453624) (lf 16040452263) (lf 16040452263)) (node (lf 12544308434414017740820) (lf 107764152664132) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9372026984762366017710) (lf 8191075026037589147668) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88520954929289) (lf 3391859) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639449) (lf 1080956279746527256) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218701) (lf 1112519964609069148) (lf 139103322218701) (lf 139103322218701)) (node (lf 991351) (lf 8560081968405024210970) (lf 991351) (lf 991351))) (node (node (lf 34636831121435) (lf 1144021517937393688) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819226783) (lf 1117018065336205412) (lf 12819226783) (lf 12819226783)) (node (lf 64328745951333) (lf 107761266884616) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023726687) (lf 1062937480238071840) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 84122371432583) (lf 3195163) (lf 130855172161606) (lf 84122371432583)) (node (lf 57728186064937) (lf 1035935129564659776) (lf 57728186064937) (lf 57728186064937)) (node (lf 1794243) (lf 1044933529773604884) (lf 1794243) (lf 1794243)) (node (lf 16040960235) (lf 891789697402585100) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 3244363) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849681) (lf 1116978479159509020) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104422856248672278) (lf 108863664291910) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445818464107210014896) (lf 8117450179329202356244) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 85232590957988797898440714) (lf 3391869) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622825) (lf 9297942725255005323292) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 8117197971152999383048) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956185273) (lf 8781541976481743814682) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966579355) (lf 878307491057238046) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744801) (lf 1144052859924365436) (lf 141300197744801) (lf 141300197744801)) (node (lf 134705812644037) (lf 1152996279988125704) (lf 134705812644037) (lf 134705812644037)) (node (lf 9408965512754617893054) (lf 8707908125872637149216) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 129754184122416) (lf 1204357)) (node (lf 123705863954589) (lf 1135014319756378152) (lf 123705863954589) (lf 123705863954589)) (node (lf 1859779) (lf 1044933528968298504) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 24740957888517) (lf 3375405) (lf 1044956066809086032) (lf 24740957888517)) (node (lf 128105521225897) (lf 1117009268907638868) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695943) (lf 882803943993278496) (lf 1695943) (lf 1695943)) (node (lf 139104396091621) (lf 8560280119092047478796) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230218758660702340) (lf 3277149) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387172460663054386) (lf 1135009370343440442) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16846135515) (lf 135804450734160) (lf 16846135515) (lf 16846135515)) (node (lf 2056403) (lf 120956211920916) (lf 2056403) (lf 2056403))) (node (node (lf 18143888187405) (lf 13422952459) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953493661) (lf 1035937876733116456) (lf 12953493661) (lf 12953493661)) (node (lf 70925010329681) (lf 6493947543058389352456) (lf 70925010329681) (lf 70925010329681)) (node (lf 17114816731) (lf 8781713113267584204826) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 999906875724660804) (lf 13221568645)) (node (lf 7084274890716363292816) (lf 954870335063883822) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127008023060679) (lf 1112497969007476748) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835916005) (lf 8781343810401557757964) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113261375783046) (lf 3506487) (lf 129757942218856) (lf 113261375783046)) (node (lf 12819243183) (lf 1035953271707844708) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 12013928496) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538181550126) (lf 84672327663636) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7895918115861830975622) (lf 3539307) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 1135030261064368224) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 15570722920) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852433461) (lf 7231844337501482516506) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223348365) (lf 878288798956634136) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341791) (lf 1080987067951611956) (lf 4228341791) (lf 4228341791)) (node (lf 140752589668512) (lf 8191075019440519381000) (lf 140752589668512) (lf 140752589668512)) (node (lf 16980599005) (lf 8707745996286051516448) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13355786375) (lf 3326221) (lf 9445732872617296904260) (lf 13355786375)) (node (lf 6912548903) (lf 878307492936286266) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 1112477078823108628) (lf 745551) (lf 745551)) (node (lf 132506789159081) (lf 8707655913298387664908) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5570256915) (lf 3195205) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622125) (lf 109961364504600) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206597) (lf 1112510067393658948) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372022478413690945710) (lf 9445453623052120358932) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715631349897) (lf 3252619) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120705081) (lf 1080969473886257176) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 1153057309192093790) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2040055) (lf 107762474844186) (lf 2040055) (lf 2040055))) (node (node (lf 86441664369572614550798358) (lf 878300893853155356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738356162593) (lf 136355549610104) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304280644) (lf 8781532959386884407304) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 115457138711704186634747966) (lf 122056528871456) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 84122371432581) (lf 3490077) (lf 8707854103567829532742) (lf 84122371432581)) (node (lf 10920940896786848227366) (lf 1144021520621748288) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14832738501) (lf 1112519959777230868) (lf 14832738501) (lf 14832738501)) (node (lf 16040943843) (lf 8707754992490189996044) (lf 16040943843) (lf 16040943843))) (node (node (lf 83418980732527781374738436) (lf 3244369) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607889) (lf 1008893187614048286) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568553951430) (lf 16577511494) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011597586608) (lf 8781532965983954173972) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 120407194837147) (lf 3359103) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414197357364863026) (lf 1080981568782778396) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 105785658228184424395685918) (lf 8781280757807751200776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1121531563521933496) (lf 1044919782925271066) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1318945) (lf 1026927928028200990) (lf 1318945) (lf 1318945)) (node (lf 12953460897) (lf 806221308240166920) (lf 12953460897) (lf 12953460897)) (node (lf 16443613413) (lf 129751499767816) (lf 16443613413) (lf 16443613413)) (node (lf 70927023841345) (lf 9445804910420125663264) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1597587) (lf 141303956250849) (lf 8781641067768174051376) (lf 1597587)) (node (lf 106113677910161) (lf 13423370284) (lf 106113677910161) (lf 106113677910161)) (node (lf 1459221259480481796) (lf 1071955126732570632) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076843046387410583718) (lf 8191020978444014092300) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887652997285959254020) (lf 3211569) (lf 1071978764487606352) (lf 9887652997285959254020)) (node (lf 1523886) (lf 1035945575126450262) (lf 1523886) (lf 1523886)) (node (lf 184724396580942) (lf 135800424103968) (lf 184724396580942) (lf 184724396580942)) (node (lf 1135039063399416036) (lf 8781650055176219508748) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2080579607) (lf 3318163) (lf 2080579607) (lf 2080579607)) (node (lf 12416622741) (lf 16107765904) (lf 12416622741) (lf 12416622741)) (node (lf 14967070875) (lf 135805256138832) (lf 14967070875) (lf 14967070875)) (node (lf 1728691) (lf 130851816718356) (lf 1728691) (lf 1728691))) (node (node (lf 10478164982626875818004) (lf 123154966773771) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105565599989916) (lf 131953475354668) (lf 105565599989916) (lf 105565599989916)) (node (lf 53332555735073) (lf 84671522357256) (lf 53332555735073) (lf 53332555735073)) (node (lf 2072701) (lf 96767761055776) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3547567) (lf 122058944790596) (lf 1220741)) (node (lf 1306097771362959395) (lf 131954482987054) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 8486430125394151096454) (lf 16577036300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 87970325725196) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805715085) (lf 3440955) (lf 140753327095916) (lf 10805715085)) (node (lf 131403519221927) (lf 1144039662764933220) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132995625029) (lf 1112516663121346608) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203907735783) (lf 8707556838504631844884) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18143619751945) (lf 3309933) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564823) (lf 131956831551590) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 15973376110) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114357) (lf 8117288053041151606810) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506840682637) (lf 954870333587488792) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341855) (lf 1080987068756918336) (lf 8523341855) (lf 8523341855)) (node (lf 6913024035) (lf 9445453616455050592264) (lf 6913024035) (lf 6913024035)) (node (lf 17249050861) (lf 108862389141536) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13355901063) (lf 3227925) (lf 13288210502) (lf 13355901063)) (node (lf 15503532199) (lf 131954483085370) (lf 15503532199) (lf 15503532199)) (node (lf 12175328519692063621130) (lf 81369229582356) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9150634525732254580904) (lf 882782498147827724) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161191059) (lf 3342661) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430828) (lf 85771571003420) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269653364932) (lf 1044942877702815812) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363561) (lf 8117360107336654782484) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 828746454143238280) (lf 3449251) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 1080989265095852056) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 1112519965682810988) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2039929) (lf 8707745992987516633114) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282395) (lf 954870333855924252) (lf 105014166282395) (lf 105014166282395)) (node (lf 11806492703664705568816) (lf 1080987070233313366) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 128108474425541) (lf 8707754990291166740488) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358887647) (lf 140748226822176) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 110511187435657) (lf 3490079) (lf 8707863110767084290118) (lf 110511187435657)) (node (lf 11342766217) (lf 123158725681248) (lf 11342766217) (lf 11342766217)) (node (lf 14832738445) (lf 882803943590625306) (lf 14832738445) (lf 14832738445)) (node (lf 2056427) (lf 990868890010124300) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564880016) (lf 1144001176435408926) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798001593970114710) (lf 1112516664597741638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007699) (lf 8117459186528457113620) (lf 1007699) (lf 1007699))) (node (node (lf 837756402579759250) (lf 3539327) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325083) (lf 1117024659453181980) (lf 12819325083) (lf 12819325083)) (node (lf 122610245099679) (lf 6493920521460625080328) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389615723) (lf 122056126218266) (lf 8389615723) (lf 8389615723))) (node (node (lf 53328528793625) (lf 107213658357800) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197695665) (lf 806225706286743560) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 8560280116893024223240) (lf 1892455) (lf 1892455)) (node (lf 70926889590881) (lf 8191237171017337569328) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 548869) (lf 141304359002337) (lf 8191246178216592326704) (lf 548869)) (node (lf 53330676293657) (lf 109964250382376) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 882780301741817864) (lf 565315) (lf 565315)) (node (lf 108203214782563847118798886) (lf 8781650052977196253192) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7379454313395251101828) (lf 3359011) (lf 14764703824) (lf 7379454313395251101828)) (node (lf 12416589993) (lf 136352865214584) (lf 12416589993) (lf 12416589993)) (node (lf 6376005711) (lf 135800021450778) (lf 6376005711) (lf 6376005711)) (node (lf 68726792429613) (lf 120955675049996) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516071190661) (lf 3359063) (lf 99516071190661) (lf 99516071190661)) (node (lf 483379) (lf 16107307052) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 1153057307581481030) (lf 6241869851) (lf 6241869851)) (node (lf 2007267) (lf 9932767252) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 107212988088350) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 1080987066475216926) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161129118) (lf 8117233999950018412552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8255266875) (lf 8191345245313766752282) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4630585349) (lf 9482770506747171700928) (lf 891820483728162884) (lf 4630585349)) (node (lf 106113677893777) (lf 16107724844) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412634141899923931268) (lf 1112470481216372748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 6493947545257412608012) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112160656171140) (lf 3473717) (lf 129757136912476) (lf 112160656171140)) (node (lf 59926672416781) (lf 1035951072684589152) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 999897534305124384) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 8781713105571002810380) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3457381) (lf 10268893319) (lf 10268893319)) (node (lf 516153) (lf 1026937272937513044) (lf 516153) (lf 516153)) (node (lf 53332555817045) (lf 14764703795) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121131093) (lf 8781641052375011262484) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506840682651) (lf 16107307019) (lf 121506840682651) (lf 121506840682651)) (node (lf 138551351476380) (lf 131956428505132) (lf 138551351476380) (lf 138551351476380)) (node (lf 141302345490653) (lf 8781343808202534502408) (lf 141302345490653) (lf 141302345490653)) (node (lf 114852675792889672658419804) (lf 8781442900588476366880) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617319431) (lf 3260681) (lf 8191345268403510935620) (lf 2617319431)) (node (lf 15302295720) (lf 954870335466537012) (lf 15302295720) (lf 15302295720)) (node (lf 128106595147913) (lf 1044933529236733964) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 8781370831999322030092) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 88520417976457) (lf 3408193) (lf 9445732885811436437596) (lf 88520417976457)) (node (lf 1564847) (lf 136355549569144) (lf 1564847) (lf 1564847)) (node (lf 64327672045589) (lf 891820490371940420) (lf 64327672045589) (lf 64327672045589)) (node (lf 131407411994799) (lf 720657309608706068) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10330428900450345598984) (lf 3342703) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9076653869361316282518) (lf 6420169582758764707864) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928845) (lf 1112516666074136668) (lf 123709890928845) (lf 123709890928845)) (node (lf 16443547829) (lf 96767358402586) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832345229) (lf 131954482806808) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 131955758268502) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 8781442887394336833544) (lf 1876069) (lf 1876069)) (node (lf 16980484317) (lf 990879885126402080) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1188972292462395396) (lf 3490073) (lf 120959567364166) (lf 1188972292462395396)) (node (lf 1384489) (lf 963877535526600768) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 16577101844) (lf 1695939) (lf 1695939)) (node (lf 7449960547) (lf 8707745985290935238668) (lf 7449960547) (lf 7449960547))) (node (node (lf 1220629) (lf 3342663) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 1008892088102420508) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269653250196) (lf 1071964475467087940) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419347121) (lf 7305793440084505690132) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 85231410240267290920763402) (lf 3219847) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526425) (lf 900806797361922076) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 7305541231908302716936) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956283625) (lf 8191246166121964421146) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122608365609119) (lf 1144021518205829148) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575585) (lf 1144046261780856928) (lf 12953575585) (lf 12953575585)) (node (lf 134706081112293) (lf 1044909887320621064) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881521099734106302) (lf 9445723845626832846880) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 548883) (lf 141304358904001) (lf 1071953475720052784) (lf 548883)) (node (lf 10625756967207516225560) (lf 1035935127954047016) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1614019) (lf 135798813491208) (lf 1614019) (lf 1614019)) (node (lf 131407277777095) (lf 5682263784414951669772) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 106507) (lf 3408169) (lf 15972810832) (lf 106507)) (node (lf 15637881001) (lf 1026937276360065108) (lf 15637881001) (lf 15637881001)) (node (lf 7449862223) (lf 1071941381091909658) (lf 7449862223) (lf 7449862223)) (node (lf 1639378441399468076) (lf 130851279847436) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 6641530511650192507012) (lf 3490135) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1532083) (lf 1008908580776837178) (lf 1532083) (lf 1532083)) (node (lf 8255135771) (lf 2023504) (lf 8255135771) (lf 8255135771)) (node (lf 2023635) (lf 1062930883168305172) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 107214464483380) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550840477) (lf 8264925063722461151272) (lf 12550840477) (lf 12550840477)) (node (lf 53332690051153) (lf 8781316786604770230280) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980599003) (lf 8781650062872800903194) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9463472261) (lf 9482761497348356702400) (lf 8560181070686570725444) (lf 9463472261)) (node (lf 123705863905425) (lf 878300895061114926) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736550504854511682) (lf 1112496869495832588) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621353597059760168) (lf 8117261023746805940236) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 13892968593) (lf 3408183) (lf 129757271130206) (lf 13892968593)) (node (lf 1360121175547961382) (lf 1117015865977405536) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14698586323) (lf 1112496871911751728) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538450182222) (lf 7231817312605183361044) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671546503) (lf 3457383) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 1144031962760986710) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 14899142750) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566517) (lf 8781695095570539806740) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537361549) (lf 138551552508028) (lf 10537361549) (lf 10537361549)) (node (lf 4362592287) (lf 1026930677881012270) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 720650712538939400) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224768237) (lf 8117450185926272122912) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1122439) (lf 3244301) (lf 8560289157077627813956) (lf 1122439)) (node (lf 1368103) (lf 1116999922052169780) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 1112519959240359948) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 96766418878476) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 792721505079361672) (lf 3522881) (lf 8781713150650979549278) (lf 792721505079361672)) (node (lf 16040583343) (lf 1144050657881211000) (lf 16040583343) (lf 16040583343)) (node (lf 121510330785989) (lf 135802840023108) (lf 121510330785989) (lf 121510330785989)) (node (lf 8855513644349823500462) (lf 8560009907512451268628) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520954912905) (lf 3473779) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639541) (lf 109961363685400) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 1153057309057876060) (lf 139103322218653) (lf 139103322218653)) (node (lf 1040503) (lf 8707655920994969059354) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165851) (lf 878288799225069596) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325167) (lf 1144039663100477540) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971973) (lf 8117450172732132589576) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023726655) (lf 1071944679627030560) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 92919001325703) (lf 3244315) (lf 140750776959046) (lf 92919001325703)) (node (lf 57727649128457) (lf 131954483134528) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925315) (lf 1112516661242298388) (lf 1925315) (lf 1925315)) (node (lf 15906726115) (lf 108861046964236) (lf 15906726115) (lf 15906726115))) (node (node (lf 46732801155093) (lf 3260747) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751733905) (lf 1134992877669023772) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104419007622332438) (lf 108859637760070) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1085498367919587504) (lf 8191237155624174780436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85232590957989897410068490) (lf 3416479) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622809) (lf 8264952078723155656732) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 8190984947447971807240) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315284712) (lf 10335420442) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14966579351) (lf 109964250300446) (lf 14966579351) (lf 14966579351)) (node (lf 12953526449) (lf 135800021213210) (lf 12953526449) (lf 12953526449)) (node (lf 16443580645) (lf 120955406614536) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 8781695102167609573408) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 130853695766576) (lf 1597573)) (node (lf 88521357598865) (lf 1144021519011135528) (lf 88521357598865) (lf 88521357598865)) (node (lf 1613893) (lf 1112516660436992008) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7305577262904345001996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206980094170578948) (lf 3408175) (lf 1062970465587003472) (lf 1206980094170578948)) (node (lf 128104984289417) (lf 1135023667417153620) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040845519) (lf 1112496870838009888) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091597) (lf 8707854071681992327180) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7822230220957683957892) (lf 3342685) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363716797751741530132) (lf 131954281414720) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832853147) (lf 122057803939920) (lf 14832853147) (lf 14832853147)) (node (lf 2056371) (lf 122055723565076) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521685) (lf 13423370384) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980123829) (lf 131954818482216) (lf 16980123829) (lf 16980123829)) (node (lf 53332689952801) (lf 7231817306008113594376) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114816699) (lf 9445804907121590779930) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 1044942872669454404) (lf 10000375941)) (node (lf 8265006124671624773784) (lf 1008913530592428078) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023044231) (lf 98415686582284) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608659657) (lf 6493974566855176880140) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 113261375897744) (lf 3522871) (lf 130857453863016) (lf 113261375897744)) (node (lf 1450159) (lf 131956697751652) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 16577331248) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090855) (lf 8117261028144852451348) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1253401) (lf 3178861) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 1144037460319125600) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 15839158380) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980582645) (lf 7305631313796454940698) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805813397) (lf 878300893584719896) (lf 10805813397) (lf 10805813397)) (node (lf 8523341883) (lf 1144046258828066868) (lf 8523341883) (lf 8523341883)) (node (lf 140752589652128) (lf 8560009900915381501960) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224719085) (lf 8781532972581023940640) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1237127) (lf 3358995) (lf 8707908145663846449220) (lf 1237127)) (node (lf 6912532515) (lf 109964250529850) (lf 6912532515) (lf 6912532515)) (node (lf 876623) (lf 882803943187972116) (lf 876623) (lf 876623)) (node (lf 136904835670185) (lf 8781442889593360089100) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82814444134824463330082835) (lf 3227973) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622121) (lf 1008889889079164952) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330671253) (lf 999906875724562483) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 7231916391796985692180) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6789122479188201341064) (lf 3375481) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825541145) (lf 131954818351128) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 1112518865902731368) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2089207) (lf 8117450182627737239578) (lf 2089207) (lf 2089207))) (node (node (lf 10551960982613844549654) (lf 878304192388087836) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 70922862534689) (lf 139654084493438) (lf 70922862534689) (lf 70922862534689)) (node (lf 13134604257418583777378) (lf 108860778528776) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 115457138711704186634616894) (lf 127554087092256) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92919001325701) (lf 3359007) (lf 8781641079862801956934) (lf 92919001325701)) (node (lf 10920940896786378440712) (lf 116561655914580) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15906480325) (lf 1153057304226037780) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 8781541968785162420236) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371656237074) (lf 3260753) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 864788446912512144) (lf 1026907586123563038) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1108007568553951382) (lf 1112510067527876678) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007733) (lf 9445615752638705991700) (lf 1007733) (lf 1007733))) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751532957909018) (lf 8486511165991677591580) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862871) (lf 9445363544462503018504) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153058410315186360) (lf 1071941381092147226) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18144022470681) (lf 131954482855966) (lf 18144022470681) (lf 18144022470681)) (node (lf 17248559281) (lf 630578722608611336) (lf 17248559281) (lf 17248559281)) (node (lf 15906676933) (lf 130851011411976) (lf 15906676933) (lf 15906676933)) (node (lf 70927023808609) (lf 882802289357127728) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 106662426886276) (lf 141303956250817) (lf 8707863098672456384560) (lf 106662426886276)) (node (lf 123705863954577) (lf 116561319460908) (lf 123705863954577) (lf 123705863954577)) (node (lf 11953940565910645915652) (lf 1112519958971924488) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 8559955859918876213260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 85771571798148) (lf 3309873) (lf 1153043558988234832) (lf 85771571798148)) (node (lf 1917102) (lf 131955758227542) (lf 1917102) (lf 1917102)) (node (lf 184724396580942) (lf 12013797408) (lf 184724396580942) (lf 184724396580942)) (node (lf 1080994218402152652) (lf 9445732841830971326476) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5838675991) (lf 3490145) (lf 5838675991) (lf 5838675991)) (node (lf 16443187381) (lf 136352864796792) (lf 16443187381) (lf 16443187381)) (node (lf 14698569883) (lf 135805524607056) (lf 14698569883) (lf 14698569883)) (node (lf 9224480056518695862450) (lf 140747421515796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478164982626875817996) (lf 123154966773827) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138551351525556) (lf 126457259802668) (lf 138551351525556) (lf 138551351525556)) (node (lf 70925010313249) (lf 8117261021547782684680) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889607277) (lf 8117360113933724549152) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 127556503011396) (lf 13221666949)) (node (lf 15369412777) (lf 1116999921649516590) (lf 15369412777) (lf 15369412777)) (node (lf 8486466154191170060422) (lf 1112510063635562508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 8117288045344570212364) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879456909) (lf 3506491) (lf 140753461313646) (lf 11879456909)) (node (lf 12819243183) (lf 131956831969382) (lf 12819243183) (lf 12819243183)) (node (lf 51132995624981) (lf 1062946276330856496) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192058031) (lf 8781343814799604269076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759285257) (lf 3162479) (lf 31337759285257) (lf 31337759285257)) (node (lf 2023615) (lf 136355549151352) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441811996) (lf 15972884590) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549861) (lf 8560009910810986151962) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832378013) (lf 1008913529116033048) (lf 14832378013) (lf 14832378013)) (node (lf 12953575611) (lf 1080990367291850816) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 7231916385199915925512) (lf 15504023779) (lf 15504023779)) (node (lf 17249050845) (lf 8117459193125526880288) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 990900775847329862) (lf 13356032135)) (node (lf 11745419399) (lf 1116999922454822970) (lf 11745419399) (lf 11745419399)) (node (lf 1695949) (lf 81371847065620) (lf 1695949) (lf 1695949)) (node (lf 9150666052578913616040) (lf 107761535320076) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403111059) (lf 3162439) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381430824) (lf 810733704497758236) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 990909030104334484) (lf 1112516664463523908) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074417) (lf 8191147083631627206676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 828750302635278472) (lf 3473785) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 1080990364607496216) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 13872528070710259515496) (lf 8781532969282489057306) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 122606352326811) (lf 1008913529384468508) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806492703664705568800) (lf 1080989269927690336) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241507) (lf 8781541966586139164680) (lf 15638241507) (lf 15638241507)) (node (lf 141304358756543) (lf 8191345248612301635616) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 110512261177481) (lf 3178785) (lf 8781650087062056714310) (lf 110512261177481)) (node (lf 15637749927) (lf 125357748936804) (lf 15637749927) (lf 15637749927)) (node (lf 15906480269) (lf 1112496870435356698) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 999876089399083020) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 3391829) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855301943827497287824) (lf 131952670801960) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1794139) (lf 1062958375723958342) (lf 1794139) (lf 1794139)) (node (lf 679987) (lf 8560181044298291658772) (lf 679987) (lf 679987))) (node (node (lf 981871590655615122) (lf 13423370251) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1532059) (lf 1135039057962696732) (lf 1532059) (lf 1532059)) (node (lf 140202699579551) (lf 7231790284410349322248) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389615707) (lf 127553684439066) (lf 8389615707) (lf 8389615707))) (node (node (lf 53330676293663) (lf 878297596123529256) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197695649) (lf 666607519627640840) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731273482311) (lf 8707854069482969071624) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926889590849) (lf 8560172052492199690288) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p37106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ec02d81e5016603040628df7202e008c153920ba4160262696c2131a5a47fa908c2c1053d0ffe34690f101350fb61f683ff068d483e230920d8622007a905d0f10d1948261539120a40b02d435f8b1c9a5b11d42438d2d237f428c2ce8fd49a5b121c23c8e8908be4824902805b240642b48df80b501660aac16082cd202634c469690af23ca0a9c8908df1006a11140aa8084a37f121c23a80c5202603046f8845f2412481402d9203215a09bc22c84552416072c0ed8023214642bc7be82a7237e064c04c89671096210c4b2806710d6002c0b4520ba412016c902845f240148262429207890e41a2902c487091242c2890c02304de4482901c60f088610f2900c2cb017147fe243903ca3fb20bc36188289f530b2c05a4213890a121c244847708fe11ec8fe8fa923fe414c823902d1cc6016c36c859d163a3ec416590e703b6084c7ac819316e147fe8fe8fa908ee1634232846308be47e436c87dd163a161c05686d0a3fb11ec23b903b23f7166c8224fa988ee121c7d4903ca3ef247444f4fa988f611dc242858d08ca118c22f91f723f21b643ee85870d9610d481581e50b3a3ea28fcc489208547de23d847709121634231845f0b0616043ee904d0b3a07947db51f583ca160a8f9c8fb122e127c22a8538a36b00ac8da51f1a15642442c790b2a3df11fc05351ed8532054c04451eb807e11d426b8424a22711ec88951e9811e00a40ca8096a3cf021c042836b02b547960f081e3068d478e12a90d2a3c3167425251df80520274878868aa3bb247449e51db808210a22c4c36b02bd16162c484690b091b0623584710b051ae636086b908e5476609684f6a2df1d5c1e5916e8fd31d5c3f44e379c6e064c7cf51d78b5215628eac8d511e5474e24f918d90aa230c47d44e78eaa139a422c95510891dde3aa877692eb46344ba51d192ce24e2885c7552215471e32991c6a39f0f144078402a39b04140ad4f4983323d221bbc30702ca0dda8e5c30706ed47264bb8974a38f1d541b68770a38b0cf420151c381a605a28e0d1b3013146fe2838193109a21b48dec097000a05a246ac96711a946ee0b491b9a1e6212a8dad1b5012d139e32b84e6a36f12b427c51b5883646ce42a88c311b946c648c896511e1233e46788d112e522964ae88a4a35f03bc18b48b992ee22e28d6c1931d5d46ae31f91a6a353064c6c951a784ba18728d2c18b1d5d468e0c58ebea343176c38f519f81de3bc28ced183062d45ae3aa836d22d5252e4a58316a3371d543268770a3331d548b5487b860e0ed40b2874d06b6047443d51978e7e1a543e443158e9a0d3c18a51958eaa0db439b86530ee144ee324824c920f1d3439390ed0eca22ae8c6890690f70754195913b10f520f641e88aa862f0c1418b51938eae1e2c3f2519192de23fa8c7d189028922b61958765115a46364bb8956907320e445d837484f30d643a6827891232524448518b9192256e4ae895aa31320ec4b0427984f21d948c3c8911292257a8c2c3590e9a0c1439483158eca0c548c1c8a312b138960c88e24a303082c4268967110145fe41e88cea2fb3e2474a818b1fc145ee486892f929224ba8bcc7550e7245cc1988770a2ef1d5439e83630ee1252e8ba814290cb25bc432483f907e252c3805175914621928b9c5bf0c3945c646388a392de228a8b7c7970fd145b641f88ad065524ae4bb892aa2d71cdc3b84eab83323aaa8b4c78b0e3d219e0c9818b1d9520ee41d8866a2cf0c3c3ab87970e3d45961d991638f020dd28b0c92b12ee22328afc977120d45763c587e6a2b719cc14f485f9286217a8acc51702fd455e3ad8129095a13da8aac7550e7244ba8a9c75522a544a63aa912882c31c1438a84e082b305841998158a2a70db439d877497d32f045f487f517d545460dc84d70aa9453e0ef914d81b605fa8a5c03b014145263a285faa28f0dac14d5145836a0ff601b80a087d70ff41f583469267236c3178837906e24ca8a1c47f228300e4051493b9276235e4aa88d6a27f11f401b81c3014144f61b48776a1cb00ec87242b185622266195889922772574458443d882210f289cc75509cd44de01d84790145139e1b6877689bf137c38484e6a26b1c1438a84dc9137252444d51338252057a898c25d0c3d44be1b68774a25b042c271512b86de1dda894c36f0ee9449e13085bf0c35449639c876ea24704c42bf83d109ee1c543f4512181320b6c88fc84d12ce227288ec0b3016a021c0428131079a0dac874511b85721b3a88cc4070b9e009c20e48358132213c41a88d70839445e428911592862452889c67308e544463368472a21f053c08741dd86fa07740be4099811e0262886c04900cd442e39b8772a2130dbc0445107856e02d214bc297010d44161b38402a20713b43808909220325bc4a648df92ca237a87fc31521fb0cac4508977115943ee1448086a1f304f410550f78522021a5cfc601173d43ae1e8878b21d543d60a68346a1e7259443550f1927a247442950ef8a5e1cb43d5491f9242247a1bac30706e943b625484eca1d71d5c2bd88070fd143a63ac825d068d439e24d80b88483090400f50e588f2109a871c367045a057a870c7570d92437e1308620a1bb097430d50db860a0c5286cc12909ed0a0e14a8283068d435e02e8440a1ab0d241ee50d38b72181a3afc74d0ebd) (ReplayFast.packedGroup 6 0x465620791eaa2ab204c8ca464d8c9a4552872c40f21c94ba606282b703b602dc973c46b053d250e062805b092a441a48dc943123546ee047818f01a646ec04e52e58c2e0992971c34702a24b8618e810ea5bf235442152dd8516092296dc04108ea13542fc842aa54f145495352d98b8e092296bc033003d4b561c3871ea5a70aec13252d185760d1a4a2c91d12894b3e2ee85ed0e3d4b3623a92cb881e114421352c98f9a1aca8fac4990a2216a48fa51f9893647e2963c03d04914b163c882a2a57b014495e52c38bfa196a960c47d037a029295fc0330512092295ac08f25694af60298346a44b11f491252bb8cc61aca95cc6010c5945868b08274a56f107449dc93b0d150236015808ca56b008c046484991862122046c08d09414ace0d39158811b23cc42680968117022c009808ca56319e490852af80924872880c32b0e02440445752ad851e0d1a955c059059a02d2954c1e9068d4a9e289871ea0ff41fc245848d21390a6614c8346916f0cac46888b690db259c43652a589a21c7a94cc51d03da4a62951c26f00d14a86421884d92ce213294fc5c7253b103c0208426a50b008c942529b94d229d43fb8a70922b24544a188d8a53305fc94bc01901654a560ed9230a23f008c1378099223e0b821f9c02307e54a4e2e3824aa5230b1c1a3528f809e00c4041528d8596439a945c59f0a7513e63ad84f8a51312b438f5287851a054c041528584de44324a6c94d0e0121f6490887ca50749bc38f52818b8e1a2a93fc02b0b9e20d293ec12523cd49ee29c9279922623ca914c1ed245124e649c896711e549de15582dca4e711d4939527581ea216e421806b92ce216a034c06b000201a2939c40f0aa613542679262a4e303e442ec95510b9242e4ae890aa4df105433d8472a4db19f4934526b882a007a934c67b0e3d21ae435896510fd499e02780bb0169490e1659242a3af14448eb5265809e00bc05d8086910b230c4425263a4c211ca8dbc75b236d498633b86750e3d497e0f287b0a4bb092c92dc31d068d41fe47f9065091e418247fc489090e41fa432c86511fd49661378066a4af04dc088525586e60a8a929c51d03011ec62d587b08fc71f8c2c352518fba1b428a8c47522a1493e01c80a6a49b105438f51c383460284231817e88b3116422a91c2a497053c0425249802a060a923c039048921564618854a48b0b2c91548839286220a489c9671225490e33c86d0a48319e4239523f816e48f605c804f019d48ee28887dd0b4e161a91cc2cb246f19e414f5235809e02ec0595233881e11e401d85f1084d48c606d9158a45f013c06080b2a45b008c910522b8cf20a92914c0db244f14740bf5225837a0282911c0230131488622b920aa4331d6c3ab858aa3e31d6c3ab85809a5b1194161829e927b0cdc38d861a92670a34044489f926610721f9c097109621344b2896710d6210c0b4800b00cd084e1f991f1113e11d410985a12155084e696889f08ea11e48f8893d0426122422f805b1fa6079405980b9018a03041558def1d0e429c854901124060a9c89090a4913f47c449e8213090e115c90c85a1113e40f290fc0c523f30b0405a489fa3f2016c44f51f9a3f240ea44fc45f1f5a41040f280b30172031406082ab1ff2227c6e6521987e64112900c1e524011dae3b5871ea3e324f41f982130912166c2ce91fb0a4a11e47ee8e9123e2016c22f81e5016602e406280c1055637e485f90bd2032480c1539121217124f61f98485127a166c837493d890a4864814489f854e008c04c8853123a24f444f868d10020b7290ec02300cd484e1bf818087e734b41f99213090a122490c859d20da118c22f858d0fba161c0f28fbca43704441ca8114a43311d42429066a413062c904521387e612148145209a3d2034c8dd4871928621c2884c59d21510fce1f9910908ea47e623e8e5ea21334b42c6846308be442423c91f90fba161c0f29205a07646f62ce8faca2131224743858d08c6117c2ce8e3d1d1e07943d8c7dd0b0d1da601a8088886b1ec43dc871e87ff0154222843c87e7163422a84591a5a084c1ff809308ae1194231845f00b6484c3ee85870b02072c0f281ef03e207b427892170ed248642408f7b214a429c0c591bd07e610f436a844505560b046f7920920210fce694875b00b6024c232845f0c2e10d41a3920507e602b436886e1019e404401a82a70d1a1e74414836d221148663ad805b0126117c23a87bf19a2486430b8435068e48141f9882910560db41b786e1019e00cc044521999a2485c02d846508be486a3b4d2170eb6016c049858d08ca117c90c8481192a1efc3b4921b887a1b5422980ad059a0d1c1f9882906da0dbc01980828ed332543ad846508c6185430b834707e620a43b4871f07021e6a90cc4751fa5485e232845f0dba183c3655213891234b410983ff23f211d485443ff8126122422c845708aa1634292859d09020ffc299846308be016c9098587016602e43ee82ab1fb642ec06080c51bee405c01182a7012e214c48e893d113e1a2c16d85c704ce48560208248a427016c2328461039607940f68fdb1fb23cec90a809b10962594435804102d2034400f43ff88c6117c90987dd07fe161a8dec937127a259448e886b10a646f21ffc46503ca07b47ec8f3b03260ffc90ac2a724223e72909c45f1fb6)) (q (ReplayFast.packedGroup 6 0x143428793b7899623a648288e8a76b4e0c23953b3895216e426585d7124a240a9d8c25522c2254a9d7c4a909da132c8c8890890d721ac10553ad82a64af29d5c4bb21a54ea602f8346a74f034c07a47c188f61f0426c855aa68317dc9a053a5888a00fc26b8111022e04941b0815ea74700ac2e793a1a70a025a9cfc13d00c924062498900a73b11fc92751b3a3664be29cdc85d10dd4e6639e936ea72f11dc2f491daa64f00cc993539581b6007a9c9c10f0e9204429c8c1e5093248ba9c7c0c1093624f48f2922ea71b03040278fa989363ea29c5c5ad0ab12ea63008ba8a71317f4220521f8936487a9c3c48d0c0210ba9c2d1b308394e0e33893818cde1c7a9bbc47b26ed4dfe3dd86a0a6fb4a9c38f867108e54dee2e3841ca6f3103c23b8472a6ef1a7c35187bb0de54dd630d871909ed45ce8b986cea6e7099c033411988ee04629b8c60d0b894dbe1b18772a6db037425c41198bee4a72089c119002a044a9b5d223254248729b4c1db01714d9e28f871e85ff03148f682c1127a078c0f091e505060fec17f53658596456a9b1c92d11de175a983c1db260d4d769ae8096a6c34a8404b535f83361314869535d909e2114032535b8ce64ca29acc47f005e031c0515357898a03d2986c03526194d5623d87bb0d354d4e262841aa6a301042fb842aa69f20bc416878b0fd94d361e587970fd946862f391a0a69716fc30d53498bae249445a534788be11ac34f53458166015c1a35343895a13da9a0c66d0db61a7a99fc66d0dae1a7a99ec2b722b54cee283816ca673140429c50f582aa43d299bc8dd266b215404b533391be234a998c8df08654cbe37285eb0d3d4cb6155915a82f305e4151532b88ee17cc35187410855210646f8840a65311dc37285e90d3d4c9e1488082a61b111402a80848f631b743d887dd26194c963ee8580a647034c0c88168a6430d1c98fc12b025e007a98ec26705b54c6e02a801ea6331e8c3465317a2ae10ea98ad2df08394c4e01c809ea623244429c530fa57a020a8a5c47922954c3623886caa617064c04d5309923a24b2983c1a122994c161ef88bb118d4c0e24a805b055602e2980c50702d54bfe269871ea5fb23044be46158c2a171297dc5e50bf21c7a97cc4c5083d4bde3ee882aa5eb053414052e3807a4b8a979c9450d614bc601a8055088a021a96dd0f30a0e4b6c0b452ef911225ea976c4bb0a714bae879850702da4b6e00788aea5af141c95bc0d302d94a663008432a52b10cc93fc6b1128a239292fc8c106e9490e0118096a47711d401f84d7085525be285896ea45b0a9c9115209858202da901c4930875182e2ef860b0b8947b606282c1093602da8f1c49500b63ea28efc49500b602e28ddc5130a2a179438f46118c220992480c60f08790a4e02d890085030a041498346a36b125402d80b2a25b11d48ed511d80aa104496b50ed856e02e244fc407113d4356027911ca1a7023c8da507f812248224bbc08f23bd20d6015883492df00a48dd496d890a4ad24b4c4850941259e203927e92cb0a9c916487b83ee21ea18ac7290629257601891ec8f63125c3d849558936497a3f1c4970fc5254e3a891e290cf063c43349518e9244b24a7c75121a518263a886088c0f1d44303441b880e106a20fc407083d10662038418883b101c20e44ed8ea613b24a6c75321d91d8e3a687628ec31d343b047658e9a1d92277c75309dd1f5e3a787d68fab1d3c3ea4379860e0de20b7c09102dd059e048816682db02440b6416b812205aa217c409085d10ce204843282d302440b44319860a0c62218c409086125261d590d4812f023c04b409b811e026a04ec08f013924fe0d09294926b23fc83f49278936490a490c499253123fe24288fe9203124c90148d1892e48ea419c8d11065230646888c090d32344434488992ba2222461c95d120121ce461887290c3230c43048b192ce22c2008c9670021243e490890e920b24844824875924221d211ec949047924964a48926923b25bc4a6491992de25b2477c96f124922ee4b788ba90af25dc42b40d792ee035a43bc97710ed1e2648e878891c7255447148af92ca22ba418c965106123b64b2893e91d7259448c478992d21e22380c9530e0123a64a88700916b253c380466b926a19aa22ec8ef08b922ce476845c916323ac22e48af91d21172195c8b50655222e459832a911322c41954887915e0caa11ec8890479215e443823c9067222c11e40d790ae035a008c833002120c64188010a557101c2e78027256d476e01a8426a34f1d648d351ab8eb246aa8ecc4b523b145763ab915ca3370db48cd5179881e476a31ac63522f145ce3ac9172a2471d5c891512b8eaa44aa892c755224944f63aa913ca25f1d5489751278eb2449a898c7592261110620884408873104421c50d78822435a3f2c7570fc91fb63ab87ec8fcf1d5c3f344b9882612e23bac7550ee91dc63aa87708edf1d543b74425881e10923f5c7570fd5039618880e48ee71d543b9461d8eb2187286fc75921bd18863ac86208c331d6430c50dd8eb2437230dc7590c35187e3ac861e887f104421f443b882210ea2e2c4150b89108e20784228857103c2154429881e10a2213c40f084d43663ad90d889eb1d6c27a44fd8eb613f227bc75b09ed13ee3ad84faa3d7103c96d493d89364aaa388c7111279) (q (ReplayFast.packedGroup 6 0x10aaa1dd43b00c9544e1339512aa5b1234218552b84ea54a68c38764aa4f12a42655525a3a6025aa91c5b9220154860c5949eaa3f016c24a843aaa3b04a427c551b867a0cbc0af55198eca545e4778958aa2b11d42155513807a092aa88c4752a1f00d4215550d88ea108aa85c12301c954260e28112aa0f1c9c3b155058a921d043e455038af60f443f5550188fa071c053540f89f2503c27b41098e9a0d6c08e888881ff042407f801ea9ff4beca77c041085502760698029013a05b2465c30f061a53ba1d1c1bf0745226e44d88caa62b009c98a94f6a9fb049c091801ea9f74af400f54f9a3aa127aa7bc02700c953d60158098a9e706fca78c7bf0aad53be0df83f90f7e0e82a76c1bf0aad53ae01694e490e321c447b54e9909a539e47984a0a9cb173c20e54e38db251b2a02c781076a50144ab54e18bb64a9a9d0c02b2741537e096801ea9bb13dc22054db8066092a04ec87110a20272a6cc2cb08e20a7aa6bc77b28fe1eac48c8978a9ab475425054d3805a106aa51c4a1005a528a9fbc72927ed534641e8972a99f22e44b551c18056470420d54cd8eb21d5c36554cb88e20a8aa64c03d021d531e3318489115d53160e584e90ae9530e153868ca983064c2838168a97f066ca5394bda22e14e2a5dd429297323cc46a93528abb140424388b08aaf155c231855ca96f062c153809aa96b04bc0928084a96700aca1e54b1a22a14fa4a3c855128d435601a844521a94c8e2839322a95f19cc151487390e6245aa56c41b122a14e2970c15325c152ae23294a986fe0a8aa53c0290336025aa52c0490861528e8ea841aa943064ca4fc02b012d527606d949b86fe060a45ac8911169526624d9266a92f09543138276a92b0914124864522ed1a963f587e5065e1c143b9469d8d3a1194352549384c2186aa48c78d0f1e11caa47c3bb0fa95236312894ea917004c1265489859e078c05b4901888e01544805487881e11d42395485905a20ac39b912e906b101c41a48078f16201c3e454838e521d92a40c05b092a02d2a3fc77b0fa951f640283cf0d8645728c4c727028646243b1547b8fea0ec41ef54798e0a1c242bb84f7067a1fa2a22c6bd0fd52f4e1d783de979b51143b14bcb823a2e66077814297272f2c5cc8b950c4a2e4a5e5cbcd0c5618a45e54bcd97a6189c5e65477890e12748d8856ea8eb0ebca39c7ff06aa1d8ca38d18b07bd51be47a84a0a8db19b4350546b8f161fa2a25c84f109a235ca25841ca8d3144424b8472a8cf01042f892dca59b010496654658db6126c36754638942115c345546189121282459c4091165517e2e3862ea8bb0124a2dd29928b3508c4b4545783325084a14545587a21fb2a29c59b0939514602180b2a89f1e742a9544d8cc21e7435046c18d8216041e887e6a897012442188e100ca019c21993b186ae4ec2281c0490a02140a9f6c891114d4ebe9f6914c911f09d444785d6840701249b08027080e210c47088f300ca10c424f813b0b2e080c04b90d3109e4ebc46b8731083908ee06281e504750bfe36f82fe8dff1bfc276544988e21a7a447c8ef111d511e2388554a88b462c1ee53258b4e4c92a21c0370386029a9cfc025273d4bfe26d92fea88350fc8c69428a87f008ca1ec199012d50eea13849ea64b125c992445d88ba445429b514f8342453aa1cc7550cb14e06352869f0f1a4e0299fc5e9267d50de24c81e5016550d60f28238a8671eec2d6855908e21a6aa18c0410be210aaa17c6710cde1354a16c4cf0e3d50ae45788f0a853167424f48b3a532198c4595427909223eaa0ad41508655096024936180464d82966c5f72599508e47188f4a2e719b436d82c1093624f48b9869ea843463404b541fa31a0262a0ec5071161506e0f291eca83303148f682c123ca0fec14382f6a82f00a404c54158c4e4432a09c4110b7e007c21f843d09224762499c153126550463098346a81f124421e540d88a24392a05c47f0145040600f8101049950261d982b0a80f07bc059540388ca0a7a9f1c51b27c54f9e28d851927cd22ce47188b2a4af009c20d925700c9140e2828503004e10c4032811f2805495e25d9256a80b22e41ba5403883610742188433098616e488152a589b24a929cbc449272d50062289194a7ff48d41e69266a7fb11bc15153f9a7f2106a86ac49500aa10f486a843aa7b700bc9ed53fb898a4d4c9fcc91526714fde1a78760a7eb236446e885f10924fc69f880f4a7e715642aa87410f1a1c7a9f8c00b00c94fbe06993ba87971e5c1e587e6a7db0f240c15353805a4d4a9f5c9190f514fa625684e0a7c300ec23c93e0a7cf17842f9871ea41302fc90453e58092009494c8841273d4f8e33e8472a4fb49f404241b18362029a9f0c0bf01454f7e23c924ea7bb17c412553db8192028a9ecc44523294f5e23d869ea47f07c491f53d58cc61a2a14cc28505314f4e42691e8a623141c9dd859321e64c429e8c51122254f3e24788aea5a302cc96880b4a79b0c4c07953cb859a0b3c1a353c989a24e0a9e3c1cb06e6059a948c2c325214f160f781f1068d4b461e692d0a1f700cc02780c321f54f0e25a84f8a673164c99c53c1835a036c0c153bf81ba4ef627884b89183230438053bb839e142c0b45361832a4d849cf53b980ae01641a3534188ee4d0294cc48d25314aa60f592a88a1f) (ReplayFast.packedGroup 6 0x63c04e543388f650ca8c4c35b23112f2e1a68bcaa6231c8ca3a47b1831a4c4224bc4970f614d7e0129644a3070d3c8c152e180624b82419c2c128c90c2e203935e81af0c2c06b4309861220ca11ec3090479215e1848856a5f300b497c4315860a0c52ac6c0312b1957fe1a795feab1f00ccac751c3817a470aafbc3b12bed59ae0659594aadf189cab754f38b5a53caa41c34f2905522624d9488a413126c90452d783224b5a4a9c62712a524ee49d841cab9f11f4ae7553b807654eaa97c4792a5d59a633d85c48ceb04a48db460b8cea182a8ecc75b23b1466e39c919aaccf11ec6884bef86062fbcac456658e3e0c8c1265663acc21282af1c47b2bc559868ea841cacbf124420893d0acbb145c0d38558acb719cc3e386a2acb31074b2bd1d528c1595623d87c72ca719cc35045298a521a222b8c5010ae146c633186b08d5714042c786ab2afa46c42b954d5a9aa106ab28c193294246e4b27c30b060e4ceab26c411272918e62df863921b9592e2d48554ac93142c0b7527180560c2c18294a7098a49c28d9c02b2366529ab23c5f122f149c60cd9271109d434e20390d2ac8b0c2c1829643827a03ca918c1ad2461476e22291daac830124a7b563f890a554a9fdc5170366156a97ac19727f507760d281dc85030a0404292f5010d0a06029805121ea0a04045563d83be58f215ac37b056a0a72b1ec51d034a05fab1dc67306f60a82b1cc501297d492e018924aac6f00cc14896358bd60922b19c36f0ee558c6a14918d2bb50a5e01a8449052d58be3399376ac5b180459e445983121162438d61710e24fbab15c17f08d202ca960c0bd25811b4e3698572ac3703f400f45438a8611ca9ebc67327ad585e243961aa4b7585c92d56298a0214eab13c2a712cd4936209924ca88711f4a2153ef83124fba92bc1a901b6495a8f9c0bf23f121862ce8027098a04f40cb91f3109221849f85625835248a2aadc007001a019a9d3c189274d4a86aad89688edf1cec3b75263881e133c2a09262a23719e436f911aa50b008c94292a12a9d588e2048501091622ba33bc6cf0d9a0f4433b96218af61fa2965c03f2595453e28e914eac3f0314aa1535188ee4d42b0ec035088a1092b0dc597093d4f3e25684f4a5fb14049e746d3876e1e141ba92fd0fa91b36369846b0d99460eaff918327ed586606d817cac2f104402f801eac2b032c8a156138252056a467c77b119e51eab08c7810f553a5e0c781911d2d583e2b2953cac1b1a1c3d4560b8e4a18acb04c3590ec1581e1ad9506ac0b047c0a156039172458a18bc72f062d233e46787a8ac03194c89c55ff8e52436a40bc81706d2442a9d4c729275157f639b876eabf71e048e555f9879e1faaafbc7f52beb1dec3eb55f38ef60ec445088a3107a472446389730fae0f7c2c987aaabe31eac48c8958a8e71c8ca3955ef8f7e15629e9d3d311e551b636d946cabdb171c9d047758e7a0d8c3ba55ebabd63cec0c98fd2abd7062c0cc8f7aabd357a40c5818f1d9157a675a81951e75579e37395e58f7a1a82af1c7c70d4157860c88e2c9343268400f51c383b6068c8e180a10032117c05955df8e7644a2aeec36b068d576e0cc809aabb30b2ca4c55d780660c6c1468244abab16342c355d3805e031caca55d185b60d4416e55cf838e493aae6c0850caa020aae5c37f03da0602ae4c27f2b8f184c13255c58a2e526aae1c7c50e3d484e28b81b3242557061a3929106f60a72adfc37f02f952760d5949caa330c8401e82448bab54642ea55bd92b21d92addc05b003d56e63df9590ab6f15642aa84730f8a1ed4268924cab6b062c7ae55b386360a3c12250f9832e43e2ad8c79d2b5f0f4c1d3559d809256744b455ad895a0452499c0331265560e02d88f92b06251422d86aeab57119415155a9a4f214eaad3c46f003d5696a15849c84e7222c4488272a83324f4a0c55a380260922ad0c48d2aa549fe246927f2aa5567e2df861890b7216c079559da84e019aacdc8f3094556662509427243944364b49427255d2106024910d10824a62acbc0df03b205faacac1bb013d564e0d59228ab2306dc1fc83a6ab1f09f4122558d81b2052c08a558b8ce652a2ac4c5f50bc61c7aac3c5c7048d56168e994a6ab07125447c88f1128a23ac2b9856f039613a405c8441055617f435a5581845208548da557f8172087c05a557d8b1e121c251557b8942084c252557987f20fd437955778912121c8294203890a080aa24c463289155d601a8428aae712249a991d528a555c61b0810b02b955be12a956d8b721822a0ac02711e623c447a88d511be2114a0a841caad71224251556986fe0a82ab3c6630cd24d22ab2d4d529c9558605f82b72ac2028c0099563a5ce02d2ab0c2b72805557e18983730f3a0e92aaec507031a05a2aadc9390d155566013841aaaaf013c05d927d24695556015841aa61316e42e786652612253a348c47b08e21a442ad5553809210caaa8c79d0d11553e1538098aa9b0a9c910554b826213daaa4c5eb0d394cd60cc89178a764cd448b55478e821382aa2c0bd2a8707948da5541a372025aa9fc7bd0d3952f6a5e809aa53b110c94e4b99869a2e62a9ec12112994ea61a7876280bb01749d4553b88f21092a9cc029012e54de8c68968aa6b01ec1b58156aa67085c2c15531845a01f40ac552f8076)))) (q (q (ReplayFast.packedGroup 6 0x401e2428487200d406e2ce901aa41f483c05143fd805e02ec027925b0352483c1fe572fa6a6429ab96c44b16395cae3548572ae53070404f572790da5572b92c30d0e161c6c2fd824aae47013c9465711ae223a32b90c28d04fa0d1ab8ac1ab03055c46b8a829100665c44a8c8485094223cc46a82490b8e10740168e18ae3f3a3c7448e2d0cc65a925c7c2d905aa2e3ab8ece1d2d4a383ab8dce732d4a38aab8cc48512d25594998c8f100024cc2b8bc01f01b24a42b8ace8b2e2212144b4956511e2000446f92992e2748e47475711a47e39baa08c0b508ce11ac24c801f054a02c40bdc12b02f548fea08923eae1f501cb875411a822125405d940724ce1044b72970fabae4a42b76cf1908b23dfaa08c495246a4ffc05d9410aa1304c40f954eb8b2e46faa08d11d262604ac0b881f2a50f3f5ca758ec892bb111c4ae9411087948fe91f8e8ca4b700cc02780ad250e4aa291fc4112dca00cc24a804f24b6111c148843b087a022430981292a125bb44ae923eaddb12540278447087600cc148808902525bbc0ad5509a4b6111cb76525ba472496cb879508adf300cc14696f8a607072c981570f88225b9424a911d01b20c84aeb958f247d542674585cf2a115c360f69212aa133864747802d2cb1496e92d84071d1638f47448e8f0b9e585cb30911d0cc623c400180db2d4e38b292dce8b0b9e38f47448e19005a5982918c3212a110b3e0f882cf23bd07ae0d6923101b6045c0f481eb24b55b3e24a96cea6af0634013813d01a64d5a94bc49903da4a5c0c2570ba3b2007ab83c5072e0d5c263ee86dd124d5c1e0c68538836311f40d85705859e07c4873570387b2166410657018122141ca1496ffa98e23c2956c27f25595756a1492db11e1250633188f3128255ac35987cb2ba95bf628b855aadf70dfc14e56f580b6104401c96f5003e4a44072828f2df30c74122524986fe06bca5594cb2492029a45dc8bb110d4ce60cb9338adef036c0d594c8a673131499c523f868e4a4491f56a581225a92b7ac4110072016c00f91df053e07b423280e52de7070492743c980b6104401c83c9003d5bc69f98472addf0d8412256ed80b6125421d91d922395bae05d96e9805e028ab73c5fb0e8e091249bc1cb23bd0f268ef829d02f70f240bd81f291db23b449b53c18a2e4f02b72c04f0066483279ed0931f8e3dc49f78f08816f0afc05b83c305f93aae4338eab032a066c79e4eab90ce3aac75b56e38486007a180c247072e0c02b70c01504915b7e186824cadbb0c7412356db80864dccad1540780ae501ab6cc7570eb607942c556d5864206dcb6a56d78822113c4cb56d587ea0e9ab69c46308e21a82968c05925a15b46062805b236a078496856cf8eb21d6c02d8440ad9b076c0c042958dca17ac1458ca3048e0c3414a469188f61a7434886a29f2f3e3c2ca8f96ad97031415f81e301615b2628385011b415b1e244848721895b1624484851bbd5b0e2c7859b1aa90a5606293472d860aec15f90e907f60a5418056c3818a02d405b82fb00ae078c14156c1829e4a3a419c0c505825a24a44866d09361b6c368883305fa1c5c20087e8ad7f00aca0fd41f09415af66de859b1b655aee339869ead733b149a98fbead6f12242428fc09fd7163c2cd8feaad6b3b249a98fd2ad673f840cd8ecead631d6422056af8896021a9bec47b26f95ab60cc9338ad571234a5256a980925052928c6e709320b043369250acc35984b0b56a7890e5a9628588aead47091ca4582f305ce02d2b50c31306423c24b4fc13d273e002c079569d8dca5522b4dc04925315a661439680accf14ecb28c5070a023dca9c2c50b039e05aa9b3c673056e0a82938c673056e55a2863c30d061e0e926a8c311061e060a6a5c5970b42431a688d24d003d322e0e587cb0ae5322648c88969907145ca4e4c79851a020a5f8c74509c52fbe06d81ab007a0c8408b430397de322499e830319162fc42f585f50bc6320cb338d110f8e06fc95385590b5a31e2641cbf1060659449388c8318ba4c1c647c52126cd322e5f78c890b8e00ac645847b0f8e06fc8eb8c8f2cc5329602780c12495323e244848724723542645cc890b8e00ac20e88d711ea5184ac593651a9659446474c798ce64d9437986a097df31e46448d090b8e00acac593850056025c0c385c70f8e11ec20e88d711ea12942c685590a26144428a8bef031612842438ca498f33224ac58c79191657b2b4bc24d07221a8ab4ac46d003d5a4e2449428ad23106c8ead1d509493226644965b88f6596a693c46308e21a8a644cd272ca2562c644568f91e655f2b46c03d2d170c8412656898932079405b5687802e0912b42d54102cd5a0e24c80b8ad030c6c123567f88be11ac35153d3a7a612929a2d439088143a68f2934490670b0424d866d106647e436882fb05fa02dc09783d106ca43a2b3ec5b50ab150e63ad8131068d328e3ac943898f331e4b288ca2991706640c58c8aacf70fac17c567988f61f1c0df91d6acef063c0b352c9891e4b22b3ad587083959ce3e68b42ace300acb308968acdf1074b36d1d52af95916092815aac1b171c3ce869c8d57115c3554281819a0a02467c7f5119d57ce3f995f2a8271c34a09417988e205e29cac03d27294e969d29194a5d7024497552db81224b6aa3ac72b2c1951962429428813b) (ReplayFast.packedGroup 6 0x5c9c440567582c6009c7848f3d027a0624437806910ba235c13396a12ce94fd684993f51e155d06ba08fc4a5bf009cba592df2ac6019aba0cde12e825d64b128f6eae9b3acc9fa8f70ae833784bad97592e9a234c46e88492e82421abadcde128865d66ae7908727ea3c1a973d2e71e0d5d4e09e8f06ae9f4e7c7835309880e237c457930908655d068798507031a009cba052558cc24952ba0c1c12a32493c133846500ce0a8c005837302d95bd6331848d115d5ad6331848d1161440e26184bd22054fd6013813d26a613140cb93f4ad170c840e08113026e01a4ab1c2672a31544e1e287eaa4af544c03341eb807a07aa42dce7b0793048cab183c92472216c799c489202d216e1e496b524723704203803910b65a2c7d08fa70cc65bd47cf858f093a23cc47888f511aa1574b52884526a6002479992571d815bd601c84a1080e23c4b5281b11e655a2e1e496b52472216c6e08027080e128447988f12e9e235420e85c72ea65d0492486632d165bd2ba9d01d10c25a2c772574fad6a0f2491c8dc1004e216c01c840711e623c447a806b11aa211420e85c7202e06c4ba7866328865bd676f96a51d59216e42d97531f4e3e7c250840711e623c446a83fd26a65bd2ba9cdc1080e12844789741202e404476d83fd2ea5216e7ce8dc1094223cc46a97590822016cbad8027083a171c23e885aaeb35d64badd4431db55d6647a8845027a59048025757804e5592baac8f323c145864a9825502824582ba9d6251e8d5d462ce9010ae83218480856f59d82589479954b1a6a613140cb94b111b15ae60e7850b0ae5216e09e885aad6b0f2480a45298876110430784528a1f121cab243c98a1e0f24a3092391fb50f26294850f2e825ae447995cf004e235420e85c722323f5cb5a805b0072104490696cf2e3a007c14780d901ba036c94896f507915d0e229843cad735ae44b4946124723f02b5cc02711e6235420e85c72b9e5d0cb4596b8ae87009c20e85c72e855d1e06d81f2ae83143c7ec572f8b8e5cda8bdc94d22f6254a899d1e1214d322e06c95c0924f126c1658927191602e2635d1d9022e04441b091328a1f14a4b9792392b9e143ca3091e12151143e47988f111ea235442297472e82122401388d5083a172c2e395590e62101cb45971d2492099c0338009298e143cb808eb48a1f31ac634850f1d6d5d1e01388f311aa10742e397472d163c7242dc0392e3a493c126801f04ce061c18980d110b601a2ba7c47d027a01a41338039014e091c0c383132d3d5d0eb9b959cae5f14a491c97432e8a23cc46a972f1e365d36013974b883a171cb455749831a4eeaba1d7430a515d1e47988d511ea2114ba05743ae865d16a3090baae8723cc46a88f5108a5d04a218f1aae83009c20e85c7027a5cdc03445298a5236c2b94c0392e515ceeb9d858687fb02441fe573f8b1e36d2b8dc60f088123a625488e92a4d14a66fa92390a5256c6a308df68a5314a498ec4891bed14a6b9f8003005a23cc47c95cf23ee244c203931d2e8214a422d86630d0a38042ce92490a7606346d3452991aa474420388b12b625a342e38529083156c60e0924f08ca0c84ba19519053e171c13382ab0d1256c416f531dae8a198cb8d8d8f05564c74a8c5745a3a222c434585c72e86141cb4692491af15d0eb468d86ae7f23ccae788d5083a171c203968b2e7e5d066c38d8f24925c046bc573fa6a637bab9dc7cb05561acab9cc5c72e395cde133971d80720922b8dc661053d5a2e01c968aa6c716e49b18606aac7048cab196cf17f230a461a802712d20124ace88f311ea099c46a8845083a4e7c2e392c7184d558e71e92391d1a5cdc74786632ac61254b8d5563ae6e558c09180cf1d1a48e41558e8f28c223d442288f911e62354013841d0b8e5c742448663128a1ac42fe88f12aca5cec059844102625ce2b9ec31d04955ce6013841d0b8e0b0c163968d2e7204f40348267048e0c3418d9290ae3b009cb6d571b804e518447988d5083a171c47a884511e212242358499080e5a34a54971d027a5904b8d573b8246033c0598e8d24725cdcab182c705863a3c244866328c2009c47988d5083a171c47a884511e25594b469739027a59047375739880e387c6119711068e4aa4a038e0f2e1e3872ab1d7372472048c06794812e7223cc47a88d5108a009c20e85c72db6558ab9cc96928c239dab9bc1231ad55c46147831b2b66091c010937aae1f0244b5356ef88a62c72a5ac91d125a254a979c92b12ae1d9293ec267049105c618d824c8247048c93e870f068a00bc05d804f2626028c22f8461246a007c0b881c101c949f661e8123824600bc05d804f014634b422f846127fe48d4933801f025600bc93e970f2dde020a973d353210d048e0918e7aa4cb099c317523f8c02173c331841d1276227c46d82d325e5048e91f81232e210ff628394c6824700bc05d804f082e5cd4973926507fa0204b7794b501460924122812308c25b8a932c02f0176013c24c940724ca054ca5ac2c729695c3e12d802f051a49f2973d2e724cd52d6161927da41e0d1a932c4990176501c0ad832d0932499c05d970e87fb00bc05d83fd08be028a1fed26504fa00bc05d804f27fe48d493394b503e60ff493e5735810a4c9c225573381be007ab98d617094212148345187a30e09da92dc30d0495)) (q (ReplayFast.packedGroup 6 0x129441a85cb0ba651849cd884b21e6214c8fb96ed0f3a14bc2c684bb08aa34ec854906d1a7e155c93b818703663e0c22c816902d603543c093b6addb048c94380932dda048c94392d50056553c42688f3094a1684153939b2e625c248375277839607fc93b91deaddb016c480975aa50f048c96a802b2a9e213c46b94e5109a23cc42590f3054e507c8e09461094a553425d852f250e12943ce858d1e3242940e28556a50f121c01594e501ce4a1c85b90ad214a168485c88d1039607b4b765767835a48a249bc2cb126d4b5609197672ed223cc42688d50056025c20e95550b8e12ec96a8f1b17de3e02bb5c313048d53c60e294f0aecf5d9c42688f32ed3518491c90baaecf47a47ec5765ae4e1072481c9030282224413a53c7a3be4f1c14e51e3819e478aba3c0d92e8d5d8e0dc8556847b095c11e5761827a5d7eb4f80690626099c1235063a0c63c32984c5d30092237c22b845b294a12a4984575d834e145cb66575b819e3ea2bacc48b2d49418e8318fcb284a379a420c26f10815d3695491deaa83062caa0955cae970f641085741832a062c78581ed1d6514263348509115d5cf6130861eaabb062c9dd51b1891246c29d8c02b011e101caae84a12aca23cc47888f5109a235446f88452486555420e85c70ba61a0c458852b0956224cb4696a11db2063c7a24bd78056023c203848512da0124b3889692aca2f5c2e993b10d0623cc47888f52c46555445888df108a12ac44956bf89125afab9dc02b2ac94ec646988dd11be2124b1f92af27625902b9ad68d1dc1224e886963f2c820d5c12a80ed04ea132c4828892a8971214a2557278b8e5a32ab3c6672acd5c7e33e829ead43076caca567586ba0d1a31fc63f0ddd433e24390cea7f34b64b3852d5ad1a4b5287bc03321ed4e6ea9b8098a5ab062c0c78ed0a3874e6c07c43c9a7f2470a091c3c90072048c96a83c9879239eab33c48f2d491f8e06e84dc8fc316a428887e28ed7183c30585a90a2213cc27885870fc21b0c38f85ef0ed5495692a92d6ac5712640f280b8ab2b52a41bf81a508e20602aaec489090a4022900c0bd24024b52a7cc4e9039615c29fcc013002a02f40ed81a32c552f5e013896911e623c447a88d511be2114aac8bd708394fd628384c5032214e21e4c12307924b7e01c92d5817a5652959c75b0eae1612900c0131f5144063008abe8533125421e91b50c26078c0f0829921ea022a1e4c3c91c9d31e6300862e87930f242448e8f02460f242428487220239ba1e4c3c9004e128447988d5083a171c63c9200a47f0b1c161801f01b20d1c956973ca4033a1c9a9968d1c31440662f8e8898f33a341e4812318f248e488084a111e6235420380272aca23c420e85c70abe5b3c61d8e8b2e3e076c0d385172566565c8ef801522f70b1c9568248a2030f240308417089a39bc09183c91d1a31e491c855f004e128447988d5083a171c47888df2aca101c02484332b3a30f461d8e8b2e3e17f413381db034e145c95996cd0cb6197407186f10ece3cf6b3492d498f33a341e484a111f225140918bc71e7a31e48808e89092a07942d4851123be161c15587cb25763a3a880ce731cee12640f285a90a22198cb9d80b89e7b016c7374c7982460f242508bc71cde3a240918c5f83ca0b2c8ef476b868e4ab43b58658978f23c446f94a5178e3a2262ec1b70642044a5ebc02717ae019a620c11f12992f5ea5284332c82047c8bd43c9879235aa5e3c4e923e92e1624c920090df076c95943c990de048c0609391009e105c01987b11086053c61e83c90522021c2238b8518764e3a5c2c8ff122338647448e8707ab0f549a9486f882e048c4378881829e210a43fd29104c921be61d81230182013c20b8843187a05343d8886f252202c2437c1232722105c4218c3d009e03043d8938f00660f24148808703c6086410d8e8910de09243258b3310fe1efc417487f8b2a3a42437c6510c8e1bc412594f30f7e0c8c27188290e2a1fb21e4cc3d1876048c20b8843029a013c06087b100663a349c8938f0dde216c27d844b0792021c5e3827d2e4247940588b85079e15b45eb485b88221254a4091b523ca007c13091d90881210e02780c10f6200ccb9a808308221254b6791b504fa5b940f190e88f6300cc0aa8c7887ab163ca7c43c9a72239cc2429391188638747398c411d3600b49c7923f1d39048e09183c910b6402c6f0974107aa1ec241cc0d9003d1ec67e48fcd0f623b1c41c88431f8d211e32a971c9087009c203974b25be234c00492391f9e198c97e48398f62510c76347b19f9a101cae78fc726a6234c91c8fcf0cc6123cb5292491e710f56ba08de1211a0f5401381c12b9e5d2c96f924f11ba010c005846110925a2c25d90890f624e547b747b18f62421a1ead5cf07aa4924ba643d5ab9e4fd40138163039e20e44218847122621b446a88831e7a4fbcaae841b083a164c0c6966718ba317c06a84c30b964e1410687a10e020f5492f4839ab9e4fd40e78163004e59d497a8593031a317462f93f9098612f44408141027620e4033800b008e21bcaae4839804e4fd40c693f9097a130c97a8c5f18ba164c0e7816304ce09a443793852e72107446c8883222a0834b3383d50f4220e4443486f90de43cc46b887f1222107410696670b960f543d0910091030634032820b0016) (q (ReplayFast.packedGroup 6 0xadc8ef80d700b60a2cae396cf00560a7ca8c96fb1f121194238829d056a0c3c67e884f109a235c479841d08365c442e384bb068e50e412396e1094a12848f081ef09720e3c2c693f32d8d33f692191e9234514a640a939882cf016cb67828b03b2105c15b95c723be33f48ef81cb00b6125414581670dbe183c17c85290d9a0fdc8914167aa325bec14e8ed31e820dcc069818f02ce46e49214cfd8516076401584072612518427f88f3109a2354921841d0836171c25d8247061a061cb4c92c725524a2c75548978056101c244930928c2510447988f111ea213446a88df108a490c20e841b0ba612ac44980d684a30fdc17c40d78056023c203848926125184a2088f311f223c447a884d11aa2514422924323d2107420d818b0ba612ac06b8047112e464426540d780ce019409d84cb11fa464406b889704a220c244bc4890cc624b444b956d23621abc1dd82ae992323549bd4bcf8712091a5d7d1592bd10766062841703b2013cb6e82b729020a2401996ae8fdb069411a41d9a562076217ed34f290a44bc38287ec83b3031401581d9056e5c2417e85cf083a234c0478407018a5a2414f95ad25d211ac330827b050e0ad414e80b5061e015c8748c911a425a9c6a942fd818a35646ad829f2b5a11ac13d8287056a43a20ecc0c5056e5204b848417089e5a2433f802b053e56b415a829d07ea11ac33d826704f60a1c187934d05fa43a437587030eaa17ecb4696a3072220a42d681d90b9e227c5d786ad179d076668e8c1719fa07644b6570987ea0a2c17b552b86b254aab7fd1b12dfb251447c9460adef198415b829eaddb031415b9688adbb0a2cad6c0c52b5958a62ca849cab5b0fd4acbc2b705ed324e6c2914f1b3932466488c93068d51568bb824aa897236442f80faa79b015421f4f898bbe31b26a2c391054531b6306966883b33514185819318da31bc75d81d9068d35167918d451a8e063c1a38f8903b30764aca4c15982e30541a342b384f60acc17b53b78cc61a229d8c5010a6d4e3e0e58166a613023c973d6ff28c14b962fe91b0a54b0e440c1528b853e0a7423283910ab5495e1459518905b1d543ab882ca47f483487a42bd857a4b9288dc663255543de84384c51e0d34fe0ef95949a1b515411b4d098056512a5b7c4bb29e52d9e249860f223525be02d843a927f066444049378316073cb8148818f464a2a42cc74f0ea21aba421cd8f098a38023b5c3212ded15ae0d696fc82475b3c67b40d581aa048c80a4319831e025a091c0d5024615ac91c90170cc6402c244802b011e1dac7ce96a11e8e0c6476d818f10863704a30918d2485210eb508f4701a632dc65a900b082e101c02793910182210c3d89013026e0534b5395c110b24f34ac74319a01648e480b84890ed63e7420b88811b820c649d8476b80561284479884d11aa47a420e97271db515ae091802b01aa402c1679239202d0e16015939a863300f4208805b241a5b3c073802b0912518418c956511e6477c46a81e303c210742e39735255a4b1a18cc03d241a039c015848928c2559447988d5083a171c91f9734859f1224a0f42cd81b64f045f7926b07064a9206ac0d5211a048c1538d3f21ee035420b83190936343c6858de12446259c427908b11ae1dac78392e7070a016c29482cd211247644378f6f126e25ba166c05b0936079416782cd2c550e166f082a72446213c46b92e71e0e211442588df238220d46848d0d0d4e00ac0478417080e417422692af009209a4032930901da0e14844848b2eb252944578f6f0ad6076c0d38b66870b0a9c911884f11ae4b9c2d491f509d20e123b5c2a71bc2259c84588350b8e342c687849b082e00f43b5841100b614a4b85805b059e13ccb1593cb255a5b723b5c2a72446213c42288350b8e00ac82e80490642495a380d1d92b5a13da166c2cd0ed50e16015954f109e235c973884b11be0a9c8e084bb20ba5294aa6879d29d90c660918d3f21ee03546f0908f0cc60a9c911885323ba530c9ea85cb0ba6171c955908b109e235c4258d0b1a1e023c20391c109760c6497387012112123cb3388af1ede13fc43781a72d9a565c1c292ad2dc11c063ce85a929d90c66331808f080e0c64844966725fa3dbc49f90868633039c25d879d1a1234348a7938f1ede421c25e81930a5e1e8c3d090910e0206dc19085ab107a0c645b7523f807a48fa9c7c5a92ec54b66148824890b7030402787b100664e4420896cf2dca216a96ad29128214a1e1488033088e447407e8088a1ef048c01580d51f8a423415388350b8e34fc6f090f72a9e213c42e8845032a5d8293bc5932c51485e06c81169a7f03540918d3f211943deb468f069a7f00cc153896721160a4496c8834892f079424b4901809e030487b40d581aa048c91c8d3f00560a9c4804d3f80560264a0f91c1109a122425d88f321761294aa6858d0a5e1e74a7690a89a771b743ee83f91055240685d94612cb223cc2e3884d012e5a34b508f1b031e3e020b5c05b082203043d896e5271d05a602780c10f624e3a06ac12325aa00ac153941f2a9a1e748e0954f109a23cc252852f0b1a12ec243848328c24e6c42991f7250e024c20b80d51f7a3f4c7ea8fdb00b624042888553019e14a48da94810afe0aac90b82dd10023f7206ac12325aa00ac153941f2a9a4704aa7884d11e6) (ReplayFast.packedGroup 6 0x4cccb4d55c786b209d2ae1cdcd284a3baa061c2892b5a00cc02780c3056e5042ad8d5611d1d568620780352419452e8a58031010a0414a9d55698316025ca85c84d11e6585a932c5c724c953762d084a2a99315a435754858912507ca03c00128b524e649c93d4a75b1264a0353ab806617029d1ce1926a63a1a9c7c489090e3a723f6c1db0fd94dee38e871129b948fe03c923ea637062c0ca8ebc8d2300ac42688d5012e107420d81870d213dc60c581991ee12f5e5eb9464a61f034cb3b5309832a54e2961c5311e294a962bc84f6a5171ed4ae14d4b8b3a352a79bc59f2125367e6cf819503163ac2762c19503323c226cfcf37031e3b126adc4d101ba04425eacd5b0332062c6cf4b9797aa2f443148b96a4d3378c1858d82a4bb091cb7092a4a4570a1c13d8346a45336e40cc8dfea42f00aca748096a3ab107420d86918b8e12ec34851a9890a127a8d1c0e30305456600f825f068d0c06372828b0bd60c04b4e4f9388f61a74b698f930ab1452628b81bf06fe0e8c0c187b50f8a038c93482a2a25f1a743e19380a24714440dc964aa1f721a40a14fcf8b8e4b0a7e0c2fb1be93e4e0c395ec8343036c0d0810e9f130e4408b4f41a3aa107277cc7c708f61a8a6dbc70f09b9364e37296549ab746a46d94d598dca4d1a6a9c6e527ad33f63e38690811700c404393ad01153276208931a99234e643b9873904951c360d5914c85f7035c33f841705f517061868244864712640f680b285f70a2487d80c3257e0bec32382892a320a2401992bf056a575c122830d064617ec3868719082a170498792bd003e52a4a854c618a96137a5ebd18d29650bee15b82fa979f06ccae24967833206546c348b585060bea41cc2b52a3209ec208803d2a320a1c1a3805d1071215601e925b00ae497225cc30d2ce90ae615c922a89572114b6d4251adf63aea0b3c8b504e9035e0ec80d70956059c6d78de70056173c20e88dd10aa4e8ca5991e9031609420b3c4b92232237442488550956035c9d1818702ce47a40c589671d662e0e15b96fa92cf5464190826704f60a1c03481370ed653246438c851915059e88c88d311be07640158c9d19364ac47e782b52d363eec15b8167092a477c14f827b050e19ecae094390c36435a449d6fb1e7112e625580d7211512ae06b84ab03b200ac20388930b9e259c95893a30316061c2e7802b2cb2598425c8e072452369a4b3d2b12cb236ea449c08f1b6e4ac4705866309121284479884d1162025c8f484ff0316362c41ad49d1b450af602d827b057912ae06b84ab106a171c4b396bf03b24ac47f788932d1a3cba255c0d70955224e0158195027a47a49d0884f0b8e211442e975e89570adc449867f25620a7c33d829d061e12ac5c184b889570a74187829f0cf64ac444982d10cfe12acb7d8b831e5e2f5c67e8f93032a034c841884b21e64f1a5c1c417007a5a3419095190b8e45242fd827b050e4e8438195c1030e485a5b6d68d192223ca449c1d900564ac414f866108ca11c444985cf22324e8cb2c88db11ae061c8ee88f50d1212943ce85330b1a15647f2489380563fbca3096fb11e63cfc42688d5248610740c785c72d1a3b3a25cc02b0b9e4e8cb2c81951e390d160d996e122b109466cd8de31906360a06bc0d71bc200ac44984b9106a171c04c884f108a035c12882b7053e11ac15b96db017109465b681d9056e0a2c128834496db0a2c0158099109e2174422884b21e6470425d88350b8e07b42af81cb056e0a7c124829d048e11c401e837306265d04b4f838f1d664a2c9808f0889730a2c06b889316da4ac425c4b6d856e0a7ca8c846b053a02e418780130086016402b95b326c23184ae044b981ae224c0ec82b704a22f3c5b68345853e5beca8c846508e219ec33e82b5053a07cc0bd8345026212e412385c72742062c0ca8eb289730c3c2038323071e0e4438f967d09723aac9d54b6d83e2157c015829f2a3219f414e97410fce4e8404b85c70d0e212c427824711be211442e8313071e0e44b4f8b6d17063be478886ad2b412f3e06b82b711260764b67805b2b8e354c24a96fb056a0a740f9813112de435c31e8637179e0be26a9c55f2a320a74ba0830f27424f142e396989a43237c42542518dd2094268ed49d08e255a2449c0d71125342615b91de912707647e24167856e0a74a8c96fb23be0dcc7638f390396063c069968481af035c449816696cf47243eb4167a472059c01596c505160adca8c94e9112d059e0ec92b102cd224e06b889316ce00ac1459519056e225c42688f32b61225e04b91e903165bec6bc489381ae2d9c0ec81679b7612240ec802b094223cc145884d056e5464b7d80971af6063c6c940d782ce035c44992b1051600ac04c884f10ba21141688623059e342441a85c7258e3c0c0ca976b2d3d224e0b3802b059e07649588fda82cf188c168828b01ae059c15b84ab17ae48e414f846b053a5464b7d83731e063db467e819526c2034c425804321e64e3c05c44ab85a2225a0b3c28b0c460adc0b381d905a248e47e095192df634247698f41031e490a0b3c1d905a200ac203930928c213fc479884d11aa490c20e841b030e171c25d852b048e059c9458fbe82cf5184479884d2486101c984802b11aa106c29584ab083a174c47a884511e2237c44940d782ce4ac41688623085a))))) (q (q (q (ReplayFast.packedGroup 6 0x30c1398db10276239c5ca88e3191209cc09d80c31f960d14047842d11662db44498fc691c709cc5ca8e432d36238c47a89691c752e56a3388e696db14042838fc92b263ce2473c27311ce35a4a2e8fd6906b008c1674273aac209ca3e8c3fd11e109ce13987d1027610b40618b9528ce2db441a8c211776518447988f1109a237c94c8001012e48a49388bd49777240c7044835811e1234204842d28c223cc47c88f1109a5ad441b88df09fe5004b4685c717760664b80809700024a6441a4bbb9bfa558c63c4b6d818635c43008bf71ada1674ab588f311f223c44a288df25324e1c00484e916da123420486632d6a0ff4357855d09fe5a125d8c1c50ab52e5606187d11bc12db699e8d728f134cf46ff4273827600f421680c31ad2113c3c487d10d4e0b446c18c0f16da301c6018dd30c0225a45e88b1b11e20bcc17a82ed11be2e545dd8bb12532094c1a883ad009609ca5b6c13b005612345b684a09b07030c6b88601267a030c6b88d652e3235ca6b4d2570275354e2f394e08f131f4406187891ad1303e898959f04911f46ab087d091cb198c95047d18276123447287d1181e5104a2e8d5317ee4292607c7d1027610b40618c0f1b05366e65193829b071f44472813b0812354c5fb946111e2237cb4d8ea11d2a0ff471982b71a39354ea3387d191ca04ec3e88c891cbd34860c58f5699135184612c8f5108a236a472d33d11c9303e23b935b0bee4b2a472c13b018639ec4738c0f18420adc68e8f7111ca008c0478409012e212c46f96f52d363dd42839094984310b4a004c0f913e04ea472c8e5212d2fde21680c32801239e73d87d10276546414588e697e711a42ad49038bee11dc96548e7a06e5a6c473884911b52396a1f90a11096237cb4d48dbaac64aba44fc28b0be24b1a449d195247617c422847d1aac204ec449933d0fa1225e0e7972a9127009cb2b97648fa3423417d8e7a8c5f1574b474203809206ce4b49427273d04eeab0813b040639ea0a0c51705165b8412395a3036605040c192d305760e2431e82f884d70e5c17c41678696059a101c13b0186080c1358daf0c5e1e266e582fb267a37a2317c0c31b063034607842d008218bc6f1860588ea181415b829d07024bec2678451084918be0618de7267a37a404780c323d2198c204884b0c5e4bf424c8de48c5f198c300848d0812214c425894511be5bd497e86b12532141c6f282ab0086366c281c1ed017109ae101813b085a030c024826b01ae418c740969b11c2213446a85030c5b1f1c34845038a063b14a4f45039d8e4d4c7e3426b8092080c09d80c305a2140c13587891e1a5a6c47388492e9d09ae292808f091a10b47d58fcb0c025a6c47088e523a2251441b92cd1f9a198c459927f0d5e0eec3c186050b8e4edc316862f0e461fc413587ab19120aba302c4510601140e101813b0a063b1c7868f092d363484a1f4503840604ec28186050f134f9484546058cc6023c7e58fc70c0222cc93f85070556224a281c203027610b4061834527ca418a1a2d33d1f99080e09d80c304060d142818d9305f637a2281c0c324d10d16101813b0186012406b933d1d01080e09d80c30406519c6e54301808211d421342038276080ca338ee88407509409d94671f5504ee24680c31cba080c09d83011ac6357c5f98bf71ae200b4300933d1ae6198c2e794e5113e236c46988d723ba251441b88df11ea4edc35786b10c5a4a64b0b87f107761dec3eb825306b2012c9774301a8ba3a2a09dc203027659f20a0d69925520d1209dc623040639741688049004e0c0409d852528c2567447988f111ea235446f88452ab21074b1f96ab273e590439886051206549a09dc0270092188c24682d1267a57b46108c251c42386c33194610b3a567447988f911e223d4b4888d511be211425e84c3083a140cb1f96410b9618140a0813b04ea0adc14e888d06e620fc8b687a10fa21e22180ce3d0407397406182031aa60c0499e889686030c046a9c0c301ae51746a99425267a3cb26a9d45d091a3b3c79a84a08407397410180c301ae4cf46fa43018186035c99e8db884070a2c01580c301ae012479f8bd726c2080c42688d5248610740c3818b0b8e5b841808f252b8a4c6a180c28b2dc2091c18086e52d3a51241cb82f9015a05fc6a98eb69e7f030c06b933d1fb13cd647988f5109a235442292432ab203b4b204e5d81863cd479f8e5d1ad6570ca2e8e1eab870124af64e5d9e6a397406194671ac9397679f8f3528ce397470a4f3f9e6a030c6b18f3f28ba390aa27c47523d60104a8a85c70bca1a24953944e9e7f519c71c4f3581863cd479f95c32d7e5b6c44b57098b3a561244bc48d12d223cc47c88f1109a251446f91e91b16363430092990cc61ac400082ab112d5b6e21696c788a20462b5fd3091afd5a9e3ce853eab87030ca338dcc9e7f5094a2e8f3f1e31094615b82509e7f030ca3395c29e6b030c6d8945d1e6a3b3c4b6818f056e5bec79f4f35ad4e519c79a56a7a8ce3b0a79ac96d031e0adcb7d8f34aaa3171caa85403a806108a172c0b905ca02cab51c67326f15a166b787cb1ac212640f6858aacfb030c6b55677866218829e8c49927a159d62f48422ac97030c6f04e5d8092509472e95eda73e509ca304f0fa84a3c1a740cfcd1d024d8478748b3809212344595333a232) (ReplayFast.packedGroup 6 0xfc90696cf10710dc6945855a868b0bec81942ed83da3422107c82f10561db43ef834681af083c8da400f81ae003c09d8e6f09823bea06bc00f0186035c1768d6a8603001c1fe42ed818613046c24209909a23cca3040f5800e025a06bc00f01ea035c1048e18841f0bb48ef42098412083cab588f3109a490c0c38eab0a3a572a107c59d1e29082624484a111e62134b8695e9248507c6221816681af03d400780d71c3207c4ab588f3109a490c1048b831d5508260f8956b11e6474447c8945109a490c02d84950cc6082422085fd23620aacb7d95e88413061c8ec820909ee04c45d7420988ea061c25984ad0ab61e7434485c729dd07c62cb8f1681eb003c06b80c3027a130407a815903e208241a2819703120dc40f68e2e8413167474341f18982030c0ac81f1027a122433186a704121254207851108ea11cc012813d2d9e16347458c3b0b4e12840f688f311ea38b48e8806b108a06249f884bb289d07c602d813d092a5b3c221896f087a13cc30981f104130d140c4837103da38b20f8c5a118763a4437481f107d60c0207ac00f098208241a281971d0e003c09e80c301ae03d40ac84c104120d141b8956b11ea2114478849508ea083c9cf94870012003427f94c686e346d48ef82ed05d22d2c0fc8b54841f0824ab588f111ea21149cf8009001a531c27f813d00d2099c1a2818711f6221402d84950396083c1e98371088204c427b84ad0aaa156c15b85b510320be21b8c6a70b860d0419d8b8303e50d1624486632ad623e44a2885911f6221447a884511e601ac012813d26be082c10883af273e4fc4034969f008e01141a8873521fd03d606b800f098204f402d84950cc6110c4b7843d0bfa0824ab580f511e623e40c3819723a225148d882ab23be04c427b84b3095a3a1c23a855b2aa25432104c5971d1103d6ab588f911f622144a2820b260646c2007c00f1e0d018e41f88fd0999003eb2580f501ae198c09d820919de39b4675819523d2212c020837120be003c8308499068a43b48f4884f108a33b46788025027a010c02c805700c6099c122831b2b810d1687985ef0689003e8f48851222a220c427885d108a212c0ca808f004a04f433196ad0b264bf493b84bf098e0844206800d001e1e8441f806301e622841a890da86e301046768cf101861812104ce7b0d8204f40ca91e910a2220c1b88d090186056407a867f0d4e0b440e581ed0412072456980ad168e0eb45a486eb05e61fbc5a2835104a60f7444d82ae86e347a44288883032a04f41b8814182824222360c6c11cf5169e02d8495236a477c17282bb05da0ba45a685c316be0c04313862916b62d745b085a722491b0609e819523d2214444186c106e1170e2e1861a8d83125406b80f511ce1444a4386a7027a06548f4884f10ba211423a80250b1a34245a785810f264fc43c686c0969f035c07a88e709e213cc02d81ed01ca103c46648e78d4e04f40ca91e910a2220c427885d108a214c8ee805b092a5b3c012806927e212ec47384410e220dc4331858d289d239e13380c302b20dc42c688e7236a477c17682e90601239e23a867f0d4e072c098820909ee0f4c2598553056e1efc37582f891c7016c24a840f12de4764466c041003d03d60618de101ea3c1a1b8c8b3041503d607a8e7a85071d1c38f41f18dd207c414183709167072c68440f5827603d482e488190fa23323c6c4bb0f7e154a2f7c1cb03da11647b04345839607b496d8f6081eb47a44288883032a04f406b86a7092a016c459848f0bde115402d8495088610f4306861312de5b3c8f48851222a220c427885d108a212c8798195081e163484484f101ea1fbc440908708ea144423983450172161c15f87930fcd0d160e581ed08b23dba07ac0c302b204f407a90910dd22d240e483f703da0c065aa81ff169503d62c685110f1a009409e80fb01ea0c4c068800b01a6018c1808267068a43b2459c05b092a035c221843d0bfa06548f4884f10ba21144298945004a04f433180c327e212ec0ac86b116ae0aac31994028f1b163425d84752a1a521c2a985ed0f1a342c38f45d3a136164c84f4371868e1db42f8865e868b072c0f681f104123214a1c83d30eda0dc2180cf7903da06141e5858682cf17c418041418b26421a06bc0c3068a050406b8dcd0186059c17d8d5e82cf1224061802d2aca37ca06bc34501ae059c70a946111e621349218b832349059e06b85d30689035e1a281410912030c01380d72aca3a2a0a0c0c30282373417d967c82830d14244813b028222cc77381671cb522ce24480c3004e035c2508e1711e6235420e85c7116606245c18e2a9167122425088f5108a23cc03597608283050477585d38982397a2e5c1971cc113062448167a9d247a20a0c0c301ae38640138489094223cc46a841d0b96174caac88f5108a23c406180d7080e198c9cf84c1001222bc9d184ff11ea211409e806904ce171c479806b2d9e030c0b38687048e5d84186818703120564716814124ba2d620b3c13d0cc623e44a2885911ea2114479806b23a25b3c31180c305a21a343ce877f02ce061c0c490c702b238b40a08b4e82cf4e7c023813d00d25a7c9af81668bdf082c0e590ec868b39ec09d80c3068a3c1c0ca91e9109643cc5c18f6f056e034c9e3431f863e17bc12343459cda035c813413baac2)) (q (ReplayFast.packedGroup 6 0x1024b7a52af909a23cc25252a9859607b476252a18ce611ec9bf52978ce6456c019804f081e33fc2fb93512656007c146937709625c5c2704769888a015414885f10ed2476caba845f262d49fe05d9136a4d31124919525d9692176e05d9142801f176c0075257807606ca914c84d2ea9485637387bb2da63e220dec1bd249d483e05f80d4a34b17c4b8e48b581ba4bea05bd1f900ae0b0436f80b71169460617d80d4a2e747e402d917285ef100417b513f890a50ea891c6632985443e38c870709c143c62bc9342a1db0c341af91e4a18f053c0db8234a1674e6408750a18c02198c24686b0a13f0e2c15150978d860f3c3f35095802a0064043507181de3baa831d05f17d141865f4906120bf1fe482f50618fe22f0a82fc7ff17d93c7e8559045098a3c7a813cff92022131476d441f80564cdc20f4fcd8d8e09842e143838a420e0a7e5c195230247a2740ce8127f53e263dd938a9eeb5b4c2ac4f71895a10ea7b0c0c5027500de01b91ee9e7f50bca434f398922015421e8639010d3c5e26b91229e1b16ac97b493f854e576c429885123ba445498c845b127d16ee2dd86810efa4d22774c19324853b3e0d7924e9d8b013cb414e81838a036c7c493c09cdb1cec9f44e5d903e19143b84e3b86d21ce441087729bd308c41b3961284ef436c9f682769bcf0d348d74db78ea216e4a5a4d1189be036c9708db71bce44d401992bd1a22042c0a597210496007c3a2924c9a23137c06d8db71bce44d49c98d109b6f1c0c6db4de78e3a1c2c26e4de58b2a372a093c125024e02ca6edcddb2156163c8484ddb8b2216548434dcba16642242cd90a29b5f012424294150941360e9b280d49ad3103c23a94689aa302d41e680b29a6f34dcb598e429a6f34dc74a81951e4534de0cb81991c3d34a63c2837499ff17dc90a4cf1806609241af9721257a5cca677c4952da133ae0c9809699c7167cba54cab896a04b40724ca78e761dca64fd4592c7d1c5e187829c873b2c3433f80770e2e1c2c187830d07ea0e740df87c9073d3276020828b1199322602d84950879321601b913f036a3062638c479228931360dd939c98331c2c38e830d0622137408b4c078062443a5b6c28b0bd6091a360c311082256ea0d3c1a70d812d2606180d4873b0c3c18683f5073906ce23b81b2961b25bc69b41b38bd2110c21341758b1e58e203bc1b305a225bc06a807719c6103c0ba8041241905d64b7807703660b4406a8ce3113630646558c070086016c67f9425169231c203bc1b305a225bc06a807711365b942088cc72a6e05d23efc8f312d105d603b81b305a225bc06a889b2dca11b464a8c07054e026ca5b81871aa231f203bc1b3180e0a9c1968339061a0c4403b88f3109a026ca0b92230132061c5fe80210fbd01de5b681b305a2033c603896f01aa51842528969094255ec2438cf30906115c15383350e3a0ce4208805b290246d490682ab00420264aa6885323ba47dc34595d105ba0b6c3958c4d00ee110458686bb08e615f465381f321b2081c102817515a52c361868b0d167a436c4a9892f114d01de18686bf0d922c3403b8b42989b01046734c4b81aa226c6684c2380820932610c30f2489301e5b68c3a80ef57cc86d406f80ee01bc00f4c038b3a00b4a5d84c508aa52b25b6cb6d005e013c05d920e97ef1214a5d4b6d807206cc1688337065a0c34188824d048a0a6c324864f16da2a1400f4b6d80720c3c5b68bbbab56028a5b6c30f16d92ebe0128b9584de56725b6c0ab05392d86207803b24192d2e01c8b4a96bb008ca0f447d88fa4f6a5aac8f12ad52d2e14585c092df0c3ca5748cd861a4f7215cc289275506ce64f8cb516aa25bc20783110366016c466427388ee110cb3a41b383660ae45a541b3836633cc207803f241a010c5a48273057231325a4c485007e0c34188802328822d2408a8117026e061c9ae4b4989ae34a20d9ccf3169201245ae81b318452d76a128c6496b31a743ce853a92df2d5465a8cd112de0bec99e8d3692df0c3c99e8c4b001a25ba5aad56119690ae618782b8969f062ca8592429697030c60e827318152d260618c10968f02fcb944b458582126c33686db0d9d25be15c8c4c91fb0c4464e48e78a3a4a5a44dc04f2b4120e619383748fbf057c08746c18a2e35421a2c04f003d0c0623f96e881eb0a2c2f5969d0736091a007c5e726f9003609d800f068a003407a8e6f0912030c36087df107237640cc942911e623c4ac9884d1b320c0404b48398186224a3efc6c10912030ca20889320cd1e3687893d48d83030c3c6848928820bec81597671ea6062c95a40f5801a0d14007813b1cde198c061808f0d82376cb0b88f3109a1f7c4498dd9033203d42ae47df81861b043c6c2fb1b911b0624480c32882008c360889320e255a45c18f648d830bec011902d2ad22e0c7a9400d8d820034007878d0822016c01f920d05c91e3602d84950d4e030c229843d0e220b92360c00d0d82003a2f7c05b092a10442f746c180b65b3c20886c1007e483441c44bf807e12fa360c0c3007a181602d84950822114c2f7d70b12dd0fae0c695d4801b495c007400980120034a634345868a04ec82e42e5aa3209ee02d84952d9e09ec14382e48707036c1c19714868b39ec00783eb06890b969e282e48b4f10d410744bf80b659321f5c41100b6) (q (ReplayFast.packedGroup 6 0x2b9474382a7295e429a579c30d010e425402992bd02fa542c5794b038842137a580cfa11f363e7a57ccef31cce06547da4af79e96063c76f4af596f254f45be4add8f3649324b8c6f30bd61bc24b5c3c105d2100a461c3c105d6100a142c7270e462f6a0afc28501fa041c3aa838902be4e62433cb0f1cc120e61e2880b08051c3e01692f9098a512a2e5cb7316f214bc5bf418982ae38e42e58e1480f33aac03c8e2f1c36062471f43f79c5239840c88e14850b01d4ab18361050a056a03ac07507ee55c225cce590f4639521fbc07502161d2457c8361061a06040ad83e987ce43d41bcc70f09c106060198af480eb0c8403a415f87d24b4203ac36100ea056a03cc0791c4a384203cc197031a383a03ac079072a0e5c1188ae500e902960c88e2680eb01e403a8af9072a0e2474395ab0149027e017809e82af055c77681951f5d055e0cc819b1d85022e5a480ce80f308b4a75407580f208b41b083212a6a01d40ab4079872e0e54045837902be08c403c95a103020c84571819903363b041538ed086f32c2c56e8535160506061188af907ee16da045c15f0462022c03c8af9072a0e241cb8361160212e45748b39164e2c4459d87230f02060415383211bd2055c4338b2d06f222f44619527032a4afc7cf418195f256841ca83891fc606040c5819507863e2cb0c8f24897301e40458b1f072e01e40af8b0115f2568425c8b210d0e2c7441190cc897301e40af8b0104620e541cb8b2115c61a1c3f88181078a2c8a0afc07916020e541cb8ae5011601e457c95a1072a0e241cb8b1915c62c840af8219078606043438b39164e2c443fe87230f0258444b8896b12b622e441c950683032be4ad083891a923f8c25c81951e4a041c8be415f872a0e240af868715ee532c0c04af781260c8432d415f96722c4457b87fd0e461e041bb94cf2c21022e03c815f0115196e7928e971f15022e871808a82bf01e40af8285845a022a0afc73d00f20d843ba87730116056c1f4881f101601ec0368c8d0cb5022e39e875506c20c343ba877307f20fa40ad815f09720a1404552d184be12e28bec0fd04bd34861b0917c962b0d8458a425f9a42097c14e407986c201e48bec32102b901e6040807904912caea858af309712c265858b0915ca2cac5824d5586c2570a690d5a70545323619280fd020e0e241cb830d0eb212e4b4a95a70f364934a084b258a2e144c0724af986c22be458ac2312b852c4e7d981951de12be61ca83970712532cad5855895eb09f41244af3a5661d543ad8af3191a355457a8af886870d0c9684b0f9a423eba03ac07504912bee8be8f7f031a064c7214ae5964a2b9257acaf515f6059457387fd15dd2bee58a87fd161d2bd657a87fd15f52be65768b1302ca2be2ae1c32102b53e1e7ef8e9303163e1aaddce192bc23a1aadbc46108de1a8aad1c477085556861c494ae86ef0ed41bb558392b61d8aab4c567077a57d24edc9db003d02c602780b0aac7192c3ba552b85a654aa7cdc5930b1e3e6a5c9c6230c3a2e4a5f9c5170aa52eee22f8bf2965f4df47e94b2980722eea592c187164a2ca2595c7fd21552bf622f84630b0d2bce5958b2f15fa158c5794b2f8aca159c5975557878607ca6edc3c104be12e26e5cddb1b9554f63fe8b7eaa57094ca95552984a6571c1ac87272a5136b609d8dac966f15b4a9e4b2b966e2cac2b68af4aa7f156c2db550b8eae0f1425c54e5a9ca2b1aa75c36102b553963158a10a9c314d42998a8ca823098ca704b3580b25042592c5350a662c9215dc059057602c2572cb2915ce14bc5724b2995de2ca42988b34a9c3041cb0d4c71817a31c2a61c0bb21a952ee280858f28b14ebeb3693529e733ce49d7493992725182a5ac56926554e969379302824f5d1c9d240858936013c49e8085010e354409395dca95b00d422485f108511e4e3c987e4a8b31314a5f5447a1ca5c7c97d543b80820a7cb8f84650cf6226697d94ff0e3e1d2412642af91320aba888c49b22211e363c6809aa8731194a23542788ca19ec98153eba7d62562a0ac7190e26148aa01c7190e0e1372a00c12527ef15ec0f94437a3b2007c21b813309f500de0e08036a76b103c9f393b4a7e706a492753f1a7ce51229f4c1c127bd485e2429216a7bb3ba49edc84d11e655ea9e3c03f03654f16015956896ab531c5aa4d29917234a29e1c9392ad544fe024913ea78349846b44873a56e21cc9fa53bf896212bc0c153b784a60b4c13a5061861a0d7c1a343e58c6e4d2a1f0c3e5064e0f8282fc729233a4fda5f4d06117d2417c5e253af80aa111401a930d010e455c31c93cca757016ca4093a3ac56033a78bc4751e2d4e2e01a844500aa0222963c1cf258d41863e590609f1311ec7c4431980520c629bfc4092eb118461628610a6fb07d4a754feb8b3a3faa677d6cf19dd39761b48e5c919b01044664de78e6a379a694c3b71a510c7e147831ea6bf14649df50d5913643523f0c6e72a7d079e0f387e0847b16f411e535d81825b0299bc4992db143c609890f0825b04b49e14c9b80ee326a931c1c52b6d151e2a3926287e702441f9532b891e560a98cc02527e14c5e0179556820300f4080530388e24fca97bc02710814bbe3a1824aa5c3036c9d78d10a5a7076c06291b4852f033414b52c7a7de165c0c4813d10d5257602a895ca56b) (ReplayFast.packedGroup 6 0x12d42204243854e090c7ec467daa320364b9043458cfa0e041514243848617dc1a286971f89134606e84d08d2f19cc14f802b12de171cb2c9671083a235c47a84a10906121c34b84af0d8a17ac9b2805b224e3fa4467c4f108811b169b296b68d2f5b3c64c44afa95e0e04ac4434592de19cc7d58c97295e17d42f194a907020dcc79d9589249a12bc1a280d101ba3b0c0c78319109643cc0b692d70a163ebc9e88fb0868b19cca548f3b295e0dcc34b8fb127a23ebc24c847327ba36ac01983448d2f142c34b8faf09a23b0c0c7831923724ada268c03d038a0c8426881168d2f142c0c9858f2afa23cc426891325da1a5a257cc970a324a9c25b84af1f623ebcabe918d0d2f529c6758ec30042008ca8c8321022a01bc6d54243acb619cc04982d1053e5a34a57958b1d560dcc79d81c9119e091c1268021002e00cc56d87bd071a2b7c34b947d22aa090c04980cf0de6025c5788ae115da1b14920884b0ff213fc87992b71da92b7e04982d1019e2baa121c623012651f48aa80cf15be2bc4570824315d92b6e12d869d074e0d9446186e30535233e04982a72cb65a34ac581c916fa3ceca5783810ce60a7c1e38eab12de0b44189831b07220e24adb869d173e033c5748aef15c21cac16c8adb04b60a6c37186d70ca61f9c5768af106aa233a5cfd4af06e600cc5e58fc71d8e3eac5cf802901a613148e14bcb97963ebc7618b9f23720c625e5d49f1096213487988f3173e3b2c2508455256d2e7e96b933b18aa0344a7d47c188e21f049e445bb8e5616ea5bfc673295e11fc9ce85eb07261a8a5bec67308ee52bc2fb80412d2d2dce6a881f28c2f017c30b843c9673126c59c4b4ba9fa056a59dc44902cd2ce62a585450aa249ca05bc49b016d151e26a8546966f0a44a8c4b2d88ee00fcad1935f01f92cae9588ff2964f00f4b8b4b23860a0ebc2a6d0fd1605150e2a68542964322f445295fe963f0d540fc8bd291571c9c59b88ab0ec52c561aa872703f62f2c8ba91ae961f200c5874b1186d21dc2410c3691042329a587c355040a51c4a834b0b8e4e12a448e4b09879a4c82581c72f21b52bce39d96328dfb379c8ba8b9889971bdc37e84ca826704cca6f4ae5823a07f45cc493b823e0512496c4ad281d23963c991930d4123862449452919b02fc8a0471d838e1f1c7ba471b8a921372385c39d1969172e65a82b9196a172c64e8d348b9732d42e580c50e21172e31185cb0c46057438545cb80b6172ca1b871180ee342a385c4511639172e19c805b092a47e49bd439d856e1c5a0aec39d02ba25bc2e580d51959172e1ce871b02ba32ec18685f1184505764b7815d0b960a9c58645cb8e161c4418685cb0c92093401c8c3a8b971c2c388839d061a091446680390b951c461ce8337065a1c42385c0330b820a44385471b8c461c2e1ce8337065a0c3c4b782a30e1611bcb72829a8e230a6c385c71b0e160c341228247008217ea1cec7110dd22d2c64e8b0d073a30dc17d8ccc8e2325bc38d870b061e0c3438885fb11ca091a388c30f12590cd602d84952e8505760ae8b0c84871fe48c1415f892a016ca8f863d088105760ae8243169632740af83350516198c061830d0e2207645fa80272b0e24ea388c71d1999090e0ae80c302be090c38895610cc61c7417d8bf52556311a38ecc2d106a3012388c15d01861c72121c15f02ba4f8412180c5066b003464d424382ba4f84061815f066e0cd4196833911c2090c60a8835188d090e61088e100ee2b940ae93e10186057c3888bf5048630c2388cc210e220574061815f15e62e7c41a8c0a95e70574061845095cb0ce402d84952a864dea470cd1b11c233b402086c091c305740618c0d02be090e331969b11c247449408242925b01042e088e585ce0a7238ecccd02be303468d911b1619090e02096de82bf308469e415d9a16090c1338c2100ee2c3433f86ef0c7e192432a82910e3a32240af815d1821057e33f80d518ae057c05e8c8482bb0c3c919804102ba109c23282a505560b6c44e91f7109a23e4911896918611c766108243161a19fc377863f0c921954148871d04ce239401c96de91cb32240af88e5005a0e141678d028e3b090c6108b0d0cfe1bbc324865502ce1c748bc48e597ea30c4012959c8e3b1c74073870b09c105760ae8c2a8487090c586867f18951fa6ab785f38b7224b447785d8848730846858b0d0cfe1bbc2f98b0d0cfe03544668ce70fd2090c01c85c70d82239466347e9961a19fc06a8c05004a0b3c2e545f39a16308403b8b0d0cfe1bc437788cb18ca01dc0db85f28e1f0c341888c068be7233401e8c188b9703546164557a56a212a1f4c9b10ff226b212fcb4911363332121c03924b50576658815d1801057e6028c2d199a331c0aec0232735041e2bf83d102621fa438a84fc81fb17cc9da405380a6348203ac3f907ce08640298b15072a0e241cb836102ba041c07e961904be2caa029cb1500ea0e541c4839706c23554116821907ce0fe40a7823f0486014c0af807115e5057e2ab8243047e1d1c043842109c6104c25896e280a701d46aa814f048608fc1168747061a057c1f48b0300a6021a0afc3951aaa053c03a8b1507ea0fe4ae9839702be171c09b831320223b6c727819b0e1e3fe49a885f10dea172a0afc15f162a355411683f92ba60e541c483971612)))) (q (q (ReplayFast.packedGroup 6 0x912683cd071b7a40627e1c38f04893ee60fe81fb14d136f623088cc9a0f01d420782d11a0e3ee406a80751a0e3f0c2ed8dbc9f8701d42088d071f8612142078fb9094223d442280271b5e01240338ff11e0b099c8a24d07a2e20b4468380d49b23118400b80a29a9f0b6450e4d0780ea01dc00b84112a02502c01b91ef030e341c62585c71a9e41e46018f049a9f1214b318027005a02ec6c84d079a0e353c5fb8c7692e3118400b80a680eb01d405e89709d4b009c2428e79ab3a5cbcb314971882201d48b88971220e005c7428e79018203546bb8daf1d4a17ac93e897122e2104403a8e791d0a03046bb80272b39451600b9634a20f031403a50858bd6312a4b8d17100ea25c469180c522f203524b8c075018a45c4208897129ea2134479891b28c20e148424971a2e2035480c846f0546441c1538b0d068a104cac485c7053e45c4015807508da119c48d80ad12e2578c90c8d4f2d863d02883c46f08c2005cb4b4f1f8e92138a03ac0752032006c233910680eb1184207801700ea48948a28f1e80eb01d47485183898a528a03ac07502ab103c208844d132d01d6848841120de463c4cb8017235a05540408075192226b203ac997231e45c48d6808113120534311838505b2460c4c98075131d46b600b801b2b9a26aa8c7c99722fb1044207844aa2f3349420984af189545d639f85fa9e3f137c78f5171881e411278fcf1f133103f623b80fca2ab047c1ad918f0ec505069be8140a2a30ccc8e2511b8a22103c26a84cf1e9543de46b88f52351077e0d281df24a51f8e08987e3021d39462f58e8a9963009cb374c05980a23ca188c31101c6562261fc4872c5130a665891ad1dd9309e61f8c292962309a3ebd0f720651bde37b87d68b1301ec2c4448d891a4a52052ccb1014a3942882c0ef1f5543f61b282f1239d1bee343872b0c56582c4af8959124a24642eb86fb28e91be68b886f8947f1ce42fd493b94821ffc51f405180a25cca432d015018637d2094c129024a162a266c4a91276219426650e38e461ff43b142e387820b8c201494b8e5e436c9f693b6869b0d34075872f12952e6608f8b989cbb04c49524c0b8756458a58fd31703911be61d683dc8acb04842b28803163e0d54464895b12161be24a9d19b0d3923b639c8e5c8c130d442dc82550e66436c45088a71256249444889530c12175c13a8c0b0cc6123416c92bb11da1a3286ad4e90135433608f960510c621a48af89630df313b437c8762833b57ec0ce8875117d3df67be8faaa12b3c8c70d8d871dba4a1477e4eb79d6e2bbc717419f833a2bbc0cf505fab7632b65778cac83ab05940ea4fe3a77202e27d5c34d062d3dfe0b28f7e9f3703c407689b684ef1ccc13b4f97abd2397a7c5c0ed1e293e2611691049f0b228caff4f7f823a07527bed60311413dd6323844a9ecf1b2c13086d09ec711dc2fb869e9e974f8c9414f3988ee109276ad26b0c3934f63d1859b1a793b1e1a28e269d2f17c4b46491ba562360a47bc58f0a02121c160849b11ee15cc0e580b9008610cca11957c91ef246c47b4e818f7a340a72cd23b22a247ac8dd4e27a476134497d4e258a2a52442ad4de989a24bec2f2928b0a2a156a6f3c5f72d191f862e387e09a7b553468d4d03864256425f8cbe317ca1ffc5de4aef95de063c5f88d9c99db16b4af74ce79f121b8c6814bf199da030c5f880d519ce2fc46588195031e3cec01481871a7936ae23a961d099e13548ed8055088a00d42348515087223f4a09871e9aab1af44144d3d9eaa11d47c082a72a9e34d44298457090e1214aa691dd0d161e742e391d723b63d9a69ac2a7283d3486892876f2a29346e8e9954e9a07354ca194bf1830e063c0ca8f3b19622fc47aa93970f8e17dc6938ef90d3a3e2433686f297e3039c20b8bf095df2bbc676c18f1edd339e0c78f46998f133c95396f088731d6c3ac8438801f19cc889800f1df12bbe6588cc7032a063c79d802915de3dfc5be8f8119ce3d1c9588f8328ba250c7b14ce780c2024c16882a7172a4484a0f8f630556121c9d58f7c95df063c663816708862bbc7b1442388ea144c28a92cf084613542389371254d331e0ca818f1e76039c0c38cc71eaa2fc6b3c87c708f6339ca7685590a262fc46934ce78b5a3df47c284872c52333634888f2998f331c0c780d51ea9331e0ca818f1e76061c6638f5505f63e02663c47b0f8e59e490a946d198e518447986911ea9331e7af8f8f1f2e1a44243959a99774a9c2679261290d32c60c7819b1ef532b678a81931d691a663de86e30d391a4e349869908e5327601f847509ae3a02007c51308d2003a64dd09f014d32661df83c10549323623784610f661a82642d4072cb131561c782a298971eccadb4c47869e417a61bc7af0f6e49323d9c7b30f864932618c2c322b530b623f86730d464e741c994ae9857071c67e4c23835e4f7a610c33b065e0a6a60ad1b925ad30462be954a981b110c267950c83ab0ed48e581d510fb21f445f4c0b84a60b5c13a4c07875a51ca22ec501091e1172602c9131162513429d4c018b1e1404ad248f791ee55f25edc58f2b092f2e02a844701112e7e01a8f3895e3043412641bd88f206f2577c0410be22bb693e910c95d3030486a4ae18ce611fc2394adf90161f9a56dc78106ed1b1602092fb2cc91a5e93d84a2896b) (ReplayFast.packedGroup 6 0x45ac32889d0946b28d456887fb156128d640087f51565274654487f515151b5e4e685e707a601d423784610dae1a6c43dcd070c962a1236bc5e7139a175436b887b2732099c4e8487b80ea0f6416b83d3082a104449d90e1212e57e464687790f2e157c12a8a3510f62e643ff8a170aee26b452f89f9154208a409081d513c521ee56689af14c22ac4114821f045e27944fd887b139528d640088031599273603a85d505ae179c1e98371139a28d449d8ac51a0d2a365cc8acd10062ac251ac9cd081e01d41ec84af1f66175416c82d70bce474c515880122ee0dc48958a35158a28ba51ad1770ede12bc1b8840f002e007408a8ef1146a2a3407789be946b2af451a8ac58d861bca55ec0ef01e2260c11489b2939b12bc03a840f0baa0b642f38017003a283c8b5917714561fd4529876f2256045454c919f1399283e3fc8a2c941332bc1ec8c968bcf179c2078cd2940b103c7fc49d1802e17ac12545e792de1eca2eaca090baa1d54885832d0f6517564e88a0922b612bc03a840f08261754a3e83cf28d6157c563835510062ab4875857713ee2a7c09089070e362a4a2eac0750cfe12bc50789d10bce281420a915b08221b5c86f85d51426195454345d586aa1fe455e8ac50e4a16e42ea4a0588de118434f45e793a2282403a86951762283c2f3846f082a104c8b382a293a327445078a0514de472e32a8a628e371d0438d516b959e1fd45664a09a2d62824507516b93a2283c03a8f29142219445034a1780ea2e643ff87f52a062b3a505c07514e629c43f887fd14ea540c53449d1941e27445018a0988de118435086492b6d280e2378a01871a0a8a4e8c01713a228444f4c6950491274650784af06e201d450a8a110dae45ac50987f10ffa285c50583c50fce1faca8187790f2e157c2bb89e91406282409089d106ba2804a02948293a3473c0fa822b03aa27428b5ca0f142211bc23086450d4543f6508836514dd33463fe8a6897331ffc4008aae953b27243ff89b8949702d410e80b8941f12bc4e1c40f207d23b6237829e895f188c66884af11da270c34a8a0f082a005c2088ac1234e0922507c4af138605746688623141e18ac52587570f652a4635e861894971a5403a8a910ff2472c5254a91882a104456291a7142d292e20a841114da469c5024a0f8d2a057455a87590f65270e23784110c46105466884af11da270c50786190d7e0a7a507c40f08222b043158ab51eea2a024e1c8ed095e3344311837100ea270c5608c8d1586283c3f887fd06ca2b1455391cf046626924e1c4150822186420a8411234e1af45098a150fe2285a476c623082a1044476861d06621dda476c623095e005c476869522d60922476c62319a201d456188ed158a1fd489e8a6c91db334456184af0c460dc42378461138629b447686a2938745dc525872f00ea103c00b8413003a10441a48801154e44ac3b789c3022a2a448d780ef11523b5c41d83d917322a7487bc57709e912be03a862321ee33441b8841508222afc8d3861d066e0cc419d84af29ca43f453784030f6631dc7bcc233135533463118f7921ee103c8e98cd10f65474e23784610d4143de2378467299a43da789cf13158d47163138a10a1fb2b1c1e98075081e104c3ae87f91a0e2adc56587570f163344ac44f798c4601d400b815d1ef24714adb824d22d61d0c8e991d721fa18943fc8abd242b1d5c3c5924ca3af29c43128a6aa3a73de4adb91cb802e0e5c12650fda38a3de431191cb220246ec4d64b0386922c0a36ac46f08ce43f41b288c30da944068808a7ea39758048e2cf790c46005c8e286270c52515455c51c58c46103c208844b140d3de631183711ef21bca8e1c629150d3de67bc915aa2f314bc4ef4f79a2f25a1c8a2869500ea1b0cad08f290c522b347bc8acea2f345e48cd869500ea470c8e289b1135e1fc44d651c58c4601d48dd91aca3871b0c8ad51bb881e104403f844ea35b2a1c54487f1151545e631183710de545c6207841119961804674493b927628c2794cf291429451600b9494a20f005c12451018c4a2a1a87bc411082a18642078ccb19be4404674509ba33609127dccac7157e3c4e3148a10895f11bc23091990ee21ce434d437186e201d4237840f08ce12bc66f8f1319d21b6ca664f13881e104466587570eaa1d643008ac1158a1fe453683f5027532367898ac2944728a4511862913f912be2378461191a05743d986a3082612ba7bcc7f514e13ca650287ff14253c4e56087ff14d937b62278d9194c62a1c3ff8a88991b25bc6464d4395962b1c3fc8a6e9a0f2b2456387ff14dd31de5568ac90ffa2b1a5d8cacb0ff22b1a1b8c46f08c24cba046cacb0fea2b2203ac41120de01d47ee8d071d2201d4848807708de11b42308467011a45c40158bd706e2350c5d892630976163487b841a86e342448b88bd721550236207904521222f5c015808f090a01d403b846d08c2105420994d5011a12ec0c381951e5231dc1b84d41802e006c00e89a09a4b118420a841325164fea5d8c46d08c2105420990ab1a8635049458bb083fb4fd49d381fd2645348e7dc89f3040e27b2683d1711a0e483c6c84d0788c2005c0538d071a46349403a8fd122e200dca8081af18963c4c84d8f790b8e4be446c885f26ae5bac6f6507987260a8a7f8c2d9150a193c5084dbd98aa)) (q (ReplayFast.packedGroup 6 0xdb462a84c90bb2153c5598757082a104c4018f0515591766546854b2d0e341c3118415082219248d58c8d0bb224a4477883d12b21ccc5278b0315991cce3ff948314a1176639987ff152e2aec2dc87270bb11cce55c8acd0e5628fa264c36d13ae063c1b8807508de105420784c90bf61c1439f8d070e6645ac482d097053d1cce1b8840f00ea0db426484150bf61cfc4eb87ff1bd9132662a83ee86db275c03a903709920db4b00808c899301d481b818f06e21054207801704921ce443d85fa86db3ee48cd89d700ea1cd481b8c5506da20044e78525149a2ab455b87331606152c7bf88a915262a7c48284a9099141e600b909b0499315639a846f18a941c64018ac6956741c455987f9155d41c640187fb159d40de3aa89cf1b7b1054209928b065a442a50dc40f0822194422549d79b7a1cd44eb80170492063c5358371081e410450d8a430e6629b45388fb98c8a44e250dc39b14e61a1c50d4a6d94d6105400b84111486092caff91ab114e29b44928625147f16e42ec49e7a732092a4ebc735031e11bc4f38c5514e601d42378017048a466c5388d070fe2275c53a49e788de41e24e7c735139e11bc0c789e720f229ca4f3c0750f3a063c00b8a3f1a0e279c8e586d70491279e03a8371081e1e740c78d0720821e8c53887f114ea41242ea8a6d0c523ca44f386f4947f103c1b884151b7a191451f8dbd002e58041244645802e191432982489b7b063c53746578cae092a4e7c7351b7a273a7bfc413082243da6dec46f002e36f423780171efe466c62a824c9eff01d43ff879d031e3de62378d0713ae45aa4e7c46f139e41e439a49cf939e37b603a8acd0ff22b440c78d07162b11bc4eb49e7881e104414582891bd9275e14f89d588de425c3cb82a2939f201c1b649b38e7613721b6c371082a103c1b687390bf61914564436d881e005c00e939914a2092c1b68ca7152e26cc4e5811520e126ce89586531591201e1b8846f0e6e4b143e44735831e0dc403a89d91ef2273c4f1873510021fec4f289e70e6e1e2c3e447358e6a27544e7939913c51cd64ef89cf13c63de40c789d906e2103c00b8413003a0c4c1a48b151366043c7bf89e50e6e13943e4880713ba1e444f38735235e275c69488a09eff0c4c4e789e31ef2063c4ec837100ea105420784130f3a1fd44f383a12082459c3d1873b1dda03bc4ee4b15939e278c00b912b2c661ce44f086530495273e7bc818f13b20dc403a87ff10061fe44f289df13ce201c87587410e86273c4ee89d5162a26cc2db89df045e26127bcc18f13b201d420a84131a4a3de44f187f913ce27843ab8f049ef3063c4ec8d25082a104c3aa89e11e0b05749454d2580ea11b4230840f002e104c00e89e50ab61ffc4f18af327321cec669c10f09c5315e5638acb0fe22b22504c7f7158d28063a084e2939b315c945418f9412063c2378a01158a2732500c227135527365008017003a043c4e64a01845a26aa4e6c46f14022734236801d19a605fc10e89aa99a727842368461081e0fdc7bc8558941311bc14f818f14120ba44d54c99802e1cfc9774a0988de282464c84029413005c1ae8367031e11bc2308c9b08de103c00b801d05460e2c1bf8a08992b05940fb8f3a831f063c625c46f002e0a8c1c4913b04892736230801713992a4608e86fc8ddb15ec8b743ef802e09320c7c18f07de0bae23782eb053d175620a841115210fbe1b886f5031f26ac237909f031d0f0655b86871591063e1e0818f06e211b4230840f002e007405385d50dda0bd41f782ef12d628148bb8b1123321cec08b855b03112816a728ab692d7105420780172dcd1bb61e0818f08de1bb45028b1312d60a7a589c41508220cc41b2861d1f7128161b886f48ddb45dc1b491990bcf0e941df8402871b01d4237829f054625ac361838d06d22e622eac5d505ea27822eac3710dea27821e0c3f5044e0874116823306e201d42ea83c113c2277c376846f053e0a8c361838d13ce1fcc4f243c188c2005c053801d08da05fc20783c107ef30a41fb45d5802e11bc00e8ac5021d0f06230846d08de28042ac418f86e211bc2368461081e005c233801d20ae337c66e83c107ea089c10e82331ffe05fc7ad80a71cca0a9c4e9818f03263bc493190488783103c1b89057192e11bc230840f002e029c73283c113a60a9c7ff84af85d20a7a1e0c40f1f66337466f8b13031606647ad90490706349426c924c86e301d42078371095e179c50288ed078217547c4903718963ecc20185a106ba325464bc38b27f932562078fb3206e005c00e91ef021e39949e98ef09897103c66e8cdf0f6611b42308017003a089c10e823323de15640bf8e6520923d6c2cd819313bd175650285d504ce2ec6207801700361044b5796d697332e645d88ab30fe22ac25d8c7f70ffa2b425cccacd159e1fcc5574ac587120a8a55ec9f313be296c7bf89be9463103c208844c941f17ac34d4a09821e3e5c4f04a059e0a17524e6c0a7044e028a2f3c9cd0bce175413384af06e201d42078a1b05a628c4537815d1e0a337c3d98a73228a29c43f88ac514e9274620a84110d7e437a4e6c37114091b5e53186d70c96341a2f3c3710bce281243dc87b0daf191c3228d908bcf0dc403a840f07b227342f38a090bd6103c64a8c4a8bcf27342ea82d90bce01d436b808d141e) (q (ReplayFast.packedGroup 6 0x45da085c075100207e40fd810b146a152484b8705238e0db2085c1fb021607e42aa83710a9a286c4e88a8b1efe425c38287790f2e58cc8e38a0714ee29fc4dd8a7914ae2a041a882550e5a047c3a984a9060e0eaca91454d86e201d420a8411011a2a4c55b8f7f21c21cb45428a9f157e139c3a984a9238a16e49cc8a4d060a2c0c45088a7107e24943cf85d686e301d41e98415082610448cd87390c6a58cc1ba808d152628444e38abf1efe459c39683510ea2095454f8a5d023e0c1c1d5916d114246bc526887b22ed07ee08581f900ea07ec1b885550a9a18ec0468a1b151518ee237846708223dfc3769503031e1de4320863b0c6a0dd4367464188ce45f450d86410ced18ee3538a85140e29dc53f8a7914ae1af439684a9060e36dc540454d89ce2a2c0c78705238e2a121b8c075100215321b6c37106d907ee0fc8075100207ec2a6c5492c0215341b6c36d06ea2a922a6c0750a920dc63288a7c86db171c00b945483f707e41b8960103f20dc41b68375143607ec311863b0a9a28e4506835112964e64524454d8e561a1c2a64555881e104c39d83491a4a13722a6ca0714662a0416a835104a616e444741fb86e20db40fc8375143644ac8bb876f03f62a2c5038a33148a17541a8894b0c4e2a020fdca8f13ea270452481fb15210dd68cd914486e307e403a808d147a27dc7bf8a9f0ea6048454284e714224e641a88253164629321b6c1f9143628721a4c40f0826152c4d94325882a104454091ab140d07e603a87ff07a63de20ecc797212e23b20adc15b0d7a1b0c64682591275056e1278075082a10443108c8d04b224ecafc855f03ae21f41ba410b80ea1ffc1e98017003a061c0ad80e706e2341c5468a010216043c4e4939302220c941008a5f075607e44fc83d10af651140ec41f9881e104c0b2819d0a4a1372085c18700ea0dc45468a01147e039c3ff841106d627e40fc854d075e042c33a8a4f06da2a841a4831714be0484450916f10ee157c0eb454d83f2039c0c38017003a045c54a83250a6a297c1d5816503390dc60c38017003a0dc45799399022d0dc60c38017003a42ca0eccc8d03b21d440c38075151a280451f83d31a0e039c3ff84150826149426c916714be0c1c1d5836d021627241a98201033a05944fc8a1721e21b0c550893b023e096444488bd22c90db60738187002e0074527810f06920c5c45088b915b627e41b5c3d1043650020ecc75100ea280454683d31a0e1ffc207841309ba44d43a49479212e293c550893b060a0d2418b83ad04b222848b6812113f2063e1e8962082b701d41e9840f08220db42aa815b03b2112c6c8415b80ea1ffc0c7815b0a9a293a0adc18700ea2a345008a3f07a6341c3ff8415081e104c208830506920c5c4508735153a19d455084e30ea61c1484b893b075a0dc479491ab06d632340ad825922d91cd603a87ff151a280420784130402138ca3c8aa1023e0d320ecc18700ea2a345008a3f0eae0f4c683815d0ffe062423684610ab62a5429a89711c3601e48428f2503b23b741538a288caf192c32b4555a732061cad7436d86da4e640c380750ffe0f4c5468a01147e15342aa8a9501da2a74546818708c2493c03c822f1359155620784130a9f1d24272454d830e11b4230840f0826275a1b6c18700ea1ffc1e9846d08c21054207841308220db42ac855b0a9e341c5008a4f147e0c141a480eb153a19d455084e30ea61c1484b893b075a0dc479491ab06d6323412c854d02b7046c090815b043627e21b8c3ad0ea60d24182825305ae2c0c45088a322da231c08d812107b627e40fa83d127ed0db603a80170aaa063c1b6837106de1cceb008c908aab1ffc2078a4f01e20e8626f8a9486e33e6c52380eb13790db654980f11499063e20784de83130624399836d030e15542a78371031e0e841bf88ee8e671ccc0c487551b791cce40381888aab0dc40c4836d030e005c00e811715e6043a2a7c46d08c2103c209855b0e76138a2a4cac910022ab21b8d39903134ff41b68187031e0dc403a8017003a06242aa854914021e441c89505022e1cd454a8a4f158e03c4399854e8a9301d40c781890aaa0db40c38371002e00745388a6f14ea1fc453987910722541452181170e5215248cb8a6c8aab2acc94d4189831e01d420a841322ce45bc3e28189151a29c46688a7283130db40c3846d08c2103c00b801d07221d0408b8555014e0fdcb1e81888f8b104c20a91670f2e0db40c3837108c2103c00b801d147e24141c895050f8a045c41e490588de1e5c0c78075120a341a54cc79712090c9620a8413064a459a51fc46d003a060c376817e940345ac3ff87f915a1275e78f855a939f08bc4c949cd8eae1e2c0ae924c8a9301d40c7836d139e273453a87f714d2152453280f1081e3baa4e7c15d14dd27363ab841508264a2a39ac075081e104c3fc8a010e6a0db40c38461081e005c41e836d030e11b400e949a91df103c0c38461002e20f605383f68e6b0db42368461030e155420a840f082600743e287330e6a1d5c8759167251605fc0ae8c7d13ee059452e4735953203c45294733882a103c2098c59139917661c893fc8a9f0dc400b87c9232e13263a1824c86db063c03a841508261cd44e789d706da315426485d90a9e2acc3ab8733155e3c14838473380ea063c39a89cf13ae) (ReplayFast.packedGroup 6 0x964445832b125e243ca46894d14d61d145324109811a27b45388107148627645908376820f014c0468a750eae01d420a8413061a4e6453887230ffa29a409489d902b649348b3877914aa041c533811b0abe15ec4f6810906ee04840fb88bd1372242c2a6894d14c9046e0468413082a014c53a815b22ce295418380a1273229c439180750ffa29a40948757061a49343bc8a3f0e9a341c0c4818513da282c1e8836b0d4e1b0c35e81f3137224ec646811b06b60ecc12c88b70b660ac44b9852505a21eb40c7c67f01a90616209841500a6023453a815b22ce02849cc8a710e4601d43fe8a69025227642368461039604240fb89b90a9a156c2d9410788261054029808d14ea056c8b3939914e21c8c03a87fd14d204a44ec84110aee041c86c89ed021207dc4dc415b811a02849cc8a710e4601d43fe8a69025211b423087492a7d04a6046807500a629d42078411025229946c88f7f14ce056c3828747031e29ac4f681210896023453880751a0e014c53a86230caa3ca41ac8765120e255c2af892b0c6a1f920adca711b223dfc533874d1a0e0c343ab8415082649348b3877914aa0c1c8be86230dae195431e8a6b1e5232342dc8359161656f2094c40f082604342a5854e814302342368461014204a40ad8a6914de06740cf8559273206120cfc08d0252028453781f9011a0284094815b14d229bc0ce81bf030906761b78a630ca21dda0c2ca4314de005c00e89b9030a299408a852f01de3c520c2c1fb14c5056e046812902b604a404680a106922994236846113b2156c29a89cf13b2299400b801d137204447c5412988de2b1483c80a180ea04a40c2819f01421ff4029819d1a81067e17a823318ed0616094807501421ff4046801b14d20614505821f23f1061604680a100ea1ff4534819f13720614029808d14ea01d468381f50f2e45bc1e586ed212e157c2bb86bd13da24ec53381d5191a04741dc825903b1067e03a80a10ffa0234534805314ea04a40fa846f043608940849211079504a603a80a10ffa07d4029808d0252341c53a8a69033e1e5c8b783cb0dda425c2af85770d7a27b449d8a67191a0ee4090825903aa07644e789b883b31d341ad814710c6457c37f916c83ab103c2088061089a36420cfc07501421ff4046812914d2067c10f8992833f0234094807501421ff4534818583ea04240adc2291325042600e846d030a02344f68a550f02103c4ec837702ca22f445f88a510ea067c292853514ca04244dc854d1486137c1a780e7062d04261da830700a6023453a80751a0e04740ad8108825301d405087fd03ea014c00b801b003a04a40c3819d173231dc4d083c5043a3e244f989bf03b2296c1838781076a2b6c55e88bd0abe0424a8994450d862a9c12c8a36833b01d43fe812903ea088411982311356261c4d88983033a07644c8419d823a0f144d583070f020ed41bb81d5117a157c0849513288a1b0c4d28259131904a6094822b04662612094c017003600744ef822713410286046846f14e22b140468a71149e139c09480a113923eac07589e3044e26b2050c07518ee2abc0468a7100a62b3c0fa846d08c2005c00e822d0432088c4fc817f13c61564050853303b2297c1da81651d6e039c0ce412980ea02345388053159e139c63b846f114222e409489c90432088c4fc89e315b62a6452f4129826e22a441d808d14e2293c2738aaf08da11842078017003a26b410e822713f215640878ae50741014e04680750f96093c5cc8c5700a61fc45388129067e139e11989ac867f01d43f8833f27fa0efc00b836388060d941224129849e023403a80530fe229c43e58c57173211bc1ae812911860e24152433f85ea26b2094c0750fe207d41108231045627e44e489e3023a04a41c48a5e82531dec209841103aa157c2b684f51541014e03a824f0f962e640468a73159a0d8c19f8a9700a6272c1ad812903ea088411589fb13ca047407681430712218c53088b90f0a0dda094c08d14e60d8c1ca8075049e1f2c5cc833f08da1184a9f405388da119c1188053025216d219fc24f011a29cc03a87cb18ae0cfc17a89ae867f1f2c03a824f18ae05740468a7306c61d2419f8b9906ba139c201433f88de11b419f83bf15b91536207841312a1139e11989ae86e30cec19882f506db08cc201436380ea093c3e58c57081e10441b18a890caa112a1b1c075049e1f2c62b840f08220db47ba91ac849f4e6403a824f06c6042c00b8e3b150a139c125436395921fcc556424f82160da400b8732821702345378a1b14c5023603a810b0f961fd4500808d14362a22085c3d300ea042c56883631a0e2b341b88abb049e188c31285d51919093e0858ad100ea0d8c1e98acd06aa0dc455d8725049e4bcc31a424f82162b4403a8363151a0f4c566835506e22aec6c88f7f15461c943a69503079627ec53083af060e048445680751a0e1054208824f0a9a18847948c8d0caa096437982e7127518d668386a70d861af449d8c8d04b2253a1b8c07507a60d8c1b88d908aab18cc2ea454d9a0e09541298c8d13a224ea1b8c36300ea0f4c683840f08223dd21b1c10b06c60dd4564436382160dc45644349881e005c209801d15e61cec653834906c6334a1b8c10b06e215263288a8886e3042c8bb8a8909ce0db600b824a83f719443b741f98c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc52243058ef602843f7808704f30c5c13c82eb946602b44f7415582aa2a1213cc3bd0ada57d20aac155140e0c941ba8a8704f21fbc4118819101a298c5448a8b06aa1dec16bc315062e0b5c519427982aa281c1ba8a87064a1d440ae807501422a24175827914fe4404531872506aa1fe454590eb28fa48544f78a330e8651e41d78259148a29e4182812111590dd640e9600862b02843f787232b0625ea16bc08708261044afb855f09ea02b453c856d13dd09e640c8415082246ac04382f3046616dc36a87c70de105560438155150e09e4168831506ea2a2440c807505ae298c11985b70f8e035216bc7f905ae2a2ca3e8a3286eb05545438a7f0c561c943a682670826104405087ef10462034b058a631516255c16b877b1256472451995f713a2157c32e8a8109ea16e4ab78a7909d634cc41f431585d62a2405088231a9e298a13cc155150e0d6413c82eb1512028439187ef104620345318a8b07622f32175c08702ba118440c873f0d2a01d490a8a8b0ff2298c17a82330732493c045427982aa2a1c53f827905d6100c54442eb86b202843f78823101a582c5318a8b12c60ec48bf83dc84f305545438a7f04f22a2405087ef0df6287213cc155150e29dc53f862b103201d413c8a630ff22a2ca3e9529146509e640c808702ba105420982f5046632dc94585b682ab099c00b881d06ea279a043c9ab07560554043899682ab139418a40879356103c208844b089a018432a862302aa26b44cc83e913121c9c04382eb05ae09e2043c0871356057490a874328fa1f2c2078411089618f432a86231eea05543ce8a2f147628e430489fe87d305542a883e900e9159e34a86470bf5097620a841104b9155618687430e3d15460438315103226aa2a7c267220d15361e193a90ec61c9c5234535945228b450f89eb14420d544554509882a104c21a415582aa264a18ac31502ba26aa18ac01d002e006c4d085090a6a01d4043846d082a104c2338435242a47c44d883151a6114d60aa8993010e1fec4d589cd136114260aa8993010e1ee439b8075100626b227cca091559139e39b921489cb021c201c40f08261c6a1e1c1050e82103c209855109c90ece8af894c8743105420883a10c310eae50d8996862b0f0c1d541559406021a05ccab90c522ad2043c0b913560c5400b801b02aa021c1d9865113590ee620784110dc6112a05cc315002e006c0aa80871356103c2088f750896188c31e83b901721fbc4d787232c12257c448835902aa01844d1949713490f2e509862514190f0e2af8563067e266a1dfc40f08261d2426e43b9862a26221a4c72906910ece18a8bb08757159c4c343a188de005c00d8467003a10447b38ed50d950e361d5930518150a0e20a8413061a0a0a1bbc7550eae209a1b1cac7153e271c526836315250dc65638abf0c4a2ada18ac3151355097612e86430c390dae199834105350d9e236841308ce104427a84f90262161a1b1c0ef22a90d261a7919d27510cfe2098411026213f218ac315231d0cae8808a80862f1ab4a474315989619243298623082a10448d5808d0fde26bc4d289ad1346264c4c5872306aa1a1c2dc87612a2e175a046c08d014229ca029c0a100a62b42178c3c1144d0bae20a841104a609544c690e113490b8e2078411089e281a158c1bf19d9093e23f86a284630b0c59a422d87a6418a115c7ef1bc908964118370844700ac20e421d8fe655a210dc5df26e108662f8929c841f0da441c41fb88ee4cfa02fc05f2b9107e62598c1083ef124c30b40a18f3a02820ecd239252d07561868cf0833f20b4107407180e248fa0cec1a72291016602c8854830b119498141658cfe46020adc197180504a6012964282371224a6e400d83ea0032085c48f0a11041e02a928681d71024b5a40b9935e028603a810b017231dc5cc8107014211bc075838d07960a8a075c075021602e400b801b003a26b43fe89a0817302e408380a100a6005c075811b27fa0efc1c4836282370bd44d840eb962a02e608380a100a6006c5658f7f02361d3454f812905a202e45268389072a29744f08a3f12e20c1c07589c706b6047c64a89f72a061a9c8fc82c105de28f45088253281103ae23684610a9a0dac2ad89f72bd6059471640b98172103c208844d01d6271c05c807d135503ae08d834f017203ac45189592906188c8be40eb881e0c5c88280e701d62a4c63089e08253041c029810b15960f14050808d08060d7487e8a4d230a188c589411b82162b1a05cca85020e028400d846702360d9417882e308060f0c05c411b8216041c050811b0252281c2aa8a8715020d648e1899705ea473c4ea8a1d06ba28cc4a58a448253042c8d680748237014c5458129002e006c08380a10216046c1b380890312056c06795b7241d056e08d841508220cc45c9835d135a0c544c7412985d6041a085c1070142014c1b4810b14362a2c08dd1cf05ea265a085c10706d20284029846f0ee61c1456583c51072484456f4109a2ce4ff2083c10b011a041c03a8a710ffa29a405085b4820f023403a8a710ffa29a40838a43069e0c140298a750142157c2bb857b14ce27b4090811b14aa1e040848129129a29942a585b6825302345388f851211046e090808d14e21d3403a8d0700a629d420a84130f2e459c1e590970d4e1af449d8c8d0772) (ReplayFast.packedGroup 6 0x325c311807508de118400b86a1014e03c474390a7054e40421b4c46f002e00741b48c97158a045a1b4c01b2a62021a107c0ed2311081610b8075010e11bc257880b01422a5c1b483c5010e083c1028f89044e53b41e183e0861b09e410b8075010e203c17a80a10a920284311807508de118400d8acd0caa191c35186f10d860c32201c403152e27942988ab0880753848bc89dc87c7432483a860121950f864e589e5156203b49614375a376021a13cd17d0035085e20784110036112c10b8087046609e4174808b08de118400b8c9a861b285454b8a4114561c9ca954279842e01d4029882308de118450742178036021c1ba827900ea085a13cc07508da09e41e183e100a620941f4815d08de0c34926879b07125a1a1f0c07508da11842a9846723e234c46958c6725ea3282186c08700ea014c2308279104a0bd42378017061a1d1c1ca80a70d46022a186c07504f2103c2088053104a3dd43a5427980ea014c207841104f21d9c225427980ea014c518881f010e01fc186801723a609e4125430d8eaa11bc236830d0e7a0f7692683890f350f0e00b801d24350e6e20a841106e2469c502436f9bea0d467ec813d1e350c3e20a840f22e90bbe03f82ef053509e620a840f0c9617ea10ec30f0f220f0a05cc0b90c56189c56041838e7e1322088c2d101a901d600d8075081e10445a4844c80eb006c00b807507d227a203ac07512de0d4203ac11106de09e43de807482230f8c29483e3003a0e6c00d83ab002e100c088839706de08742728d4300ea11840538743061a16343ce808708da1054207841307221ef43df843503061d6c3ac83e10b8e17ec273821f07ba14d47f88cb689cf01e49d08c2689cb005c3a184c9099709241f4c4cb010d08761f1801d0736006c1d58017080604441cb8461014e1d0c1b789d913722994076821d00ea4dbc1f444cb8caa46ea264c415081e159a1f4cd43081e005c208844b1e0e3bec70c865527f108761d58403072e0c3420a84131032205453883e9043a299a1f4c9b9023e27643f7808708de005c233801d0222299439380ed2c0e12a48c4915512ae07d4030915f0a12033c27794cd027631d21cdc39b07c7006c2078411089a021c00d807f2d0d0f86043840f0822112c226807f0cb10f76043840f0822033422643c38eaa1cdc926436f86de1d5c3c581730036005c1e1864f04990f0e3ab878b02e65a1a1deca3100350eae0438375881e104403e844c86df1d5c3c5801b010e46ec1b78c9924990dbe2078017161a19fcb9243678e5e2c0ca6887a886a31d543d9434b810e0bcc37486e712d50cfe0d791ee81e3287c5148a1913a603c4623427989f22b2a13bc34b04ed085e1fc8052840f11b423383670b010816043836d011905ce20a84130aa9055640880a115910416391835527d61d8200dc15514fa09e45318a85020a05cc543880306aa01d400d8805151208141f088c912b6438a102ca63010e11bc0ff89ef015a0a7a00dca6314fa05cc543880300ea0d5400b801b003a20a410b8205040e276c4dd839b072629142a68a572316252210bca8b076229f4543880300ea0d540ae841508260f8c10b821d8eb610d210bc8c5239223244ad8a8714f2158c37b876282e7298c092821d151504960ae8124820b2a140ae827902aa0c5c08281259012139c046410582aa09e4542831714c629f4543880306aa01d44028a8905d605cc871896322fe0d440828bd313dd04160aa8a7d04f2298c5428317150e200c03a880515120bac0b983550822438c1a88961123e256448c872312fe021c2368461080a005c00d801d042e04142ac89db0a661eac2d285a31f7e1df43bf8487285625a2082c125010e085c082833e86a3021c00b801b003a07d410281ff13b627bc0828125067f54d46a78a0682e72a1c544872314c60d5453e880308da118400b801b08ce007453b85530a5e541c4ab895912c2457c8c88919123e0cfc0fa820503fe276c4f790ef2c22132c52b80e702e62c7c0ac433f94ee29f404384130822168c2af84f514f2583c7e9821713dd0bae53e8a8714c6200c03a8805151226ec10380872622301c175431782ba298c53e8a8b0ff601d410e8a8710520d541a889bb062e081c19f435194fa2a2c3fd8075010e11b420a80170826006c233801d08220d4453b83c30cea276c2c08a79040a158c2b289ef086a085c654435186aa0ec43fd801700360074a838b0f12ae276c1c98d2914ad0cfe3a08a8b14fa103c209836709c629e4073856321990c5e4dd8a87151629f453b960706ce255c53c915f0ac6310210ec7fb00ea204c544821d12fa45fc4bc89190ef6005c00d801d21de29dc18b947b03ea08140ff820713b627bc4dd836f024a473218bc35106a6281c4dd86532bbd0876afb821d0abe158c4f7833f14f109e613c8317150a005c0ae92150e7e132218bc27902aa29f45458a85103601d43fb8817150d0ba604382e911d909e654480a104f2203c5424279951202843f78155010e2a2c3bd8317140e0d9c53c837515020eac54391c30e461d7c4ab91c904f10dd61b38a8901420dd41d5c81f15090dd65458a7d14f2158c544877b01421fbc543882506b227448718a3312ae0eec5b3431795122a2c050815504ce2a1440f8305864a0d9c543872301421fbc53c830512f6256c3af93a92202)) (q (ReplayFast.packedGroup 6 0x4940a2c053144d049600d81890f7e11b420a840f080a104c233815d103210d466f8ccf23e2335436e8cdb19d2163c280898116a903c607882f082132bbca9c4053803a005c0298087020a042426583c08213103c00d9040820b014c00b85d9049903c600e8017099502e62fe801d06e202e41f483ca810f006c0c4846f08c2103c33f86a30d3e2c3436c86e3186e45c466f4053803a006c0c4846f08c2021c078808700a6099c00e801b0312103c00b841303061ebc78985c10bd6337cac440f187721a82043c05304ce0284b4385d901e2006c0c4846f158a0dda029c053010e028600e83e90c8e25aa043c01d010e284432791ba80a7014c00e801b031211bc230840f01421a84508864f19ba337c61b40a1803a006c1dc818880a7007400d818900a60ee4045c01b031211bc23095e480a7188c00e8087081e25ac03f8452803b2a1400d81890142007440f8052803b2a1420a8411011646ac00e86230656041434a830e820b022c5428267003a105420891ab06562a1c0508a8b064a006c0c487ef151208fc3bd8a45069e041441182d714c504160458267150a2a2405083051515028654284150822022c8d5808705e60074311801b03121fbc4078809101a2014531832b150e0bac544835500f6451c3918a1d047e096c5228a3321b60b5437c408b811600743118a85003606243f78411140e2a1c8e183590c562a0453f89d10baa567c5198a8b0d4e1b641dd830f15120c54a3f408b950a006c0c4881f024a014e40e8316803b007404580a103ea2a1400d8189010e014c06786e906960bcc2a782e280a702840298597150a006c0c487ef12fe29f440c881d101a208c5448a871516298c391877b07620d543b0895723921f54391801b03121fbc1aa876112b2246420281050f5614045aa4053950a006c0c4840f00a60424820405381422a14236846102aa014c53e82070b3a05140e3855882ab122433180a1150a006c0c4840512fe128447988b100a629f42ce8207151208140aa8a86840f2a1400d8189100a206c18b4205803606243f7877f0e4657c43af4053950a006c02981888117022c103801d0036103c102903f0826104427a8a79150a006c0c486dd126a128410b88f080a7206440e880d00a5085e00d840f150a0624371904112fe1fbc202821710322074406882315122a1c5458a630e4615a41d894c729ad081e04580a103ea006c2078525044a40d42c98206844b14940fa859d040f16c453e40f1868a0a0a045c01b150a062413b855f0142022c1038819103a014e411801b03121fbc029408b950a006c0c481f502ba021c236840f08ce1d5c4078809101a1f6c402924d0116160c53e82eb00f603c481981ff8b3a40ea078ca850036062436e846d08c2105420885530e8a136432e96772c89022e20984110116547469180f11369014e5458a89150e298c391805281e326fc0ff89b881430284078801b031216ac542808708da104c2338411044a081a13bc01b13850896407880905d65474a9940f1803a0284542801b0312021c20780f1044a203410f903d13de15b4545422581e2081400d840f207e085e00d840f150a062437190410dba121c208897f094229f44798561205203ac8214155903e049418b40f1814205540788205881e006c81e4155950a006c0c480870826104440c881d1046087c27a89f115422a8c9888a6681e30284209841101e213d454d41458036062420790490dba4132084c6e3207d03c62c7801b031211b4230840f056240ea076d2491e750286207801b1f59007620790330037021c00e83bd00fe006a046c485235201d6a11843280a70d543b089752bed00768838279003a191c00d401d84f2103c20980530e8a138c07680e7014201d4564801d011a1fbc2078411003620bc56383ab1efe113439189c7153e01848aa40ed84f201d400e808d104e0286325801a80a7105403a801d011a09e400d864b104e104c02987470211014e03a801d011a09e400d864b105e209c1d58f7f00a6105420991670e421fbc2078411089a01841b1405380ea0e7c00ec07501da02843a2801d00a60fba050c07501da00742368461081e104c26e84e3038a1562045c413082215fc27a405388da11841ca8559077d007603a8087081e104400d844d0896018403f801d0c46021c11982f51046089431e864722a202840298ac31576542c50a825504ee294200ec0ed10422b1c03a80ed0036021c1d5840f0822112c311815500a61fbc226807f00c203c4391875f12ae25848e4883b028a007403a80ed0036021c1d5840f08221134030807f0896188c0aa80f100a61fbc391875f12ae47244ac89611076051448c82330e221d241df8525040a022c3d3877923a634e4141408b810e118400b867f014e030c045420588de11b465183dc803b103c00b8413003a043c27187450495051602987ef010e08cc20783950a96137c2d880e70abe0514193835b069e57d45a941458692294c4db95f506520512078c075159103b61e98075010e085c1e282790c460c3410282e901da20441b680a106ba43f4566918514a103b6102830d04f2188c03a8c77192e100c07880ed152e2a54391875f12b22464b08838914b103b6186807508da11842a983690786325c2018f1513c203b44e340f184f20c3410282e900ea11b4230855318ee) (q (ReplayFast.packedGroup 6 0x237c20e8fcf0865028e23f80bf014645ca202c5c708050ba633982e8880711fcb5d43ef882e113402880cf1d0e167458c85b70dc62c721f4c13d227d0f8628383cf2e0e14ec334872d0952018a1eec8c122c5021601780bb01090f3e048941c844b559c45840519f7a0144061822481db17dc1244051a47203b200bc01700a1003e00b800e8797005c34943c5802e38921e1c0171e950f0600b8542877f005c98f43bd802e2c221ddc01722b104ce00b81328773005c5a543b3802e2b82037c01700dd0ec600b94fc8757005c88843a1802e10da1cfc01727a1075600b81d48737005c5934071802e01c21c4c0172dc90dde00b924086eb005c9064371802e52421b6c01728d1040600b810086d3005c9f14363802e4e52179c017222509ae00b86b88483005c120421d802e11ca00fc017003d03b67ce826b01da3f6c1798fd681db03b410e8db106bb00d41acc5f125b103fe00b8449006a0a4404485f101fe55d2179d45b00020bca193c0a1289d0a861bd82c705410c5e9cb81d8843b0874135832705f63eb210ec0ed043a0c5c7da421d843a3eb21a7c7c7065108761358327018608721a5cfeb1fcd0876076821d0db619b4af18db3061635ec0158b450582126c2fe86d10f9623dc6da92512b265af479d91a9231a33aa193c32704d50caeb7c85e7074d0ca634887de864f3eb401582f31f390c960709588862f2d246dc421d81da087218ac017009e456cb7c8b2684d709ac71e4289813e0a24594838f248d0c3e3e89460861b497c33542f5898a14e2135d56104d50bae01d950084d709ac89b82eb0cfe03547d642eb84d644dc17585db16923ed2175c26b01da450c6dc42778dc64d52135c0bb044b03b46d840af802e00e48ad94af185a02bc0558ae1003e1e6425b9588816f005c8f584750936109c21285e51672151c66340a3a3e6004c24d80bf0dbe02dc0518465299903b60768fbd04d6089413b92b10092516c723896d221a099ca8c8ed317062bba13bd2b102763fba112c0ed27c20892135c22528ce03b2112c0ed1f7a012413582f504d609dc17580ed1f7a1214187822525620c32187c27705d603b41688fbd0cfe0c12135c26b01da4ac41128fb684d703b47de813b04ee09ac0768b2b05f64ac4723426b81da3ef4135813b1fb509ae5b6969d0dca0a2c160826a861b3fccab28fee84ef3ef4076804904ee3a9417ac2f51f6509de1458277256204ec7db4277890a009c13b4305890a598ca6a89691b5e327cace85b90e6223d412a8845111e0d5cb2042f5a8b64ac47db42e3804e0b8a076c0ed1f390bc6288932481db3ef417880ed1c790bc601182f281db573c0764279821623a212ed66329aa1cc49b140ed9f7a09740768f9d1fb225a4479884d245a38f2076cfbd04ba03b423c827905e20094b798ec085e30bc491c8fa685e30124a2d8fa32b3a17c4b9b42799f7a09740768279004a48e423c8049081225a447882f105ea0c1423c96f31da50bd623c96f31d950bc623c803b1fe63b44a2d8fed0be2493c578952e84f348e45ca80ed08f21024ace896904ce23c413c82f505e20c161fe826285e3567413391a505e10bd68d28fec84f346947f040eda47209e4204896911e203b40018027004a3ed47db8ec3256a0ff427f949d1e7503b613c84092b3a25a413388f311e22354b8e85c7083a3ed47db83fd01d909e62428faf004e39e212ecf9d1f7a097413c80231c7909e624282791c790bce121939a85d7008c0138e3884bb48e412e42e9aa5e12ec23f93df0d46061cb53425d85d20bac12e42f19f4e2e547f742eb8bd230b2174c67f1f7a01245bf82e905d6009c7db945b1f650bae1718fb71f3221047d942e3890a25a4b5482e285d33ebc7f28fe125ee3e7a171c48512d25674b3194d5193e23c447a8731098a16e446f88450bae5294b208929023e0d5c87d42d7890a25a4b3194d5193e23c447a87310b72095446f88450bae4d8cb5596411246047c1d94283839607b49918f3a84f3090ca0f4277ae72598a131cecf1e75097603096c6844b04ec7de421d818636b46dd421781824c9a103c1a506fe5b32102c0c10161071e1e786c922b906260618dcc83071eec7c941738cde4de4a0141558e8a4a220a2c50720fd04962d88b3281f749e429b40f781f6001407b4105a842046a078c01704c6007a050c4750932446a03ac48500ea25a2043c08703163d22043ce371e75014e6aa882e803b016ca40849505564b94220401b888a547a00bc01700a608749fe401780a6007400b801b0ca21dd200dc01700a6007400d846f08c2103c043864b0d360bc482040878eea014a00bc12500a6007400b865680a7006c0c480870f7a014a043c053003606248e986e30249014e029801d07d2005c050824880a7014c00e808704ba2afa043c08700a600748838637157d021e00d8189082a103c20880f112d62814043810519be5a1c178861907421f640b9410580a62afa05cc3f9105d022e4b493312735021e00d840f0736415a029c0b9020a0514029801d003606243f7846f08c2103c208808b145228ac04386a1047e1c8c32389fd089e09541ac960900c2461a0a2c01d028a0fa4b4340b98036103c05c90408117014c2fe801d01160fa45114125881e1044225801c81730074207841101723dd40a240f186ea007205cc0b901e2) (ReplayFast.packedGroup 6 0x400c054846f1ebd093e27280d481ef023407b847905d2093c2a396eb1c11093e028848524d250a44798913049e37d21b3d2691bed0ba607b847900a20234030804928ca23d4422939f05d25b1cb798f2c85d30124a3288f5108a4e7c479891308f216742f894ef09765c1c1278f8101523c6a127c59d0be20ba207bc08d00a201dc07b824f06ce150c92e853286cf2dfc25b9040849f01442ce848500ee0124a3288f311e223d446f88452c7e4e7c1b39143049e0f8461685c70822337c0574411804e59821f0c2d7209d0d9e475840909923bcc828850101523d7444b83ce815300e40d480db01524c4a127c48500a2519402488f5108a4e7c479891300c21674204939d0bd6061c29a836724ee1e74aa4824f0dc619842d98c01089a29ea1b3c2d71eb206a477740f781ee0d9c8a18b7f0176382a1b3c4b720b503de2ce946511e623c447a88d511be211407b82d1017e104c8a1905a81ef519447888df2c7e0d9c07b905904bb009c242959d04aa097207bc04928ca23d4422939f0bd603dc78e436781aa416a07bd46511e616742428409273a14d40d48f82811b014404680f706ce11e4282855086cf42a423c83e112d223c4331840921465c3c9f98f7a81ef023433f805101ee132481d40a9a49e007c23180a9229903de862904d0b2e497406a91a91c020b4447988f106ce23d2046c05101ee4324860847f2286165c05d8dfd00920234252904911ea17dc9658845273e3c8a07bc051082203dc282d2691bdd104607b93e907c34df402484a511ea21149cf8f1481ef2dfc208904a81131214204805100ee0f84044867f01ee14146248ea309925c047328e33008207b4ac98e1f040635c476295d70a730b0c00b95c08a0b014407b808907c2121420485051d1e5c042a48051001a17c402092d9019e14e46b040ff809e03fa2a4c48508125c0400680610406033c74b8e0f0a730dfc47345058b3a19fc24c8485081201dc23084c92e0255ac6178e2911f207b428e89452b2638541018d6500663b1415592bb0f96162caeb82c302665702230c59d1cd2519406a8b4911e623c447a82d11aea0d9e46a88df108a104a07bc3e11d0d02261f080771d0e11842a480891d4231247518d7102760c5a044c04100a216742f885671d4e35cc09d8449009e0a4472a9575011203fcab584bb026e388447988fb032e244c035888519c6084429c853f01ee14141b345678b3a1264242939726a212eca1488f312265c1c6b0851d2d451526230805107c2152474345659d42240c70f4549a8ca012447a8845273e3a346f38e1888c301441f08e8708c215247338e650ac758dc6b2454980a20f847438077096e2fdc2a48c491ae2153e18a8e1e8a93152409d963707dd1526b1b8d7488c3157c030804928ca23d4422939f05ae39a47338e15007a04ec73285eb185e01dc06793ad22f6456a1f0c05107c2118423284790a925584242867f01aa1024821970129523d522a4c54f08c211e41f08549027615560618e008a9f11841f080510a9e11e42aa85618092519447a8845273e23c446f88f311aa1674168813b017e104cb948ef48aab519402488f5108a4e7c23c867f01aa3bac33f80d528ca23d442288f31226167423c96252d1612ecb838f548a9f014423c854f0aaa04ec1018f268aab19fc06a82031dd9153e5a384790a9319fc06a903a88c30f8402884610a92153c2a8d6eb1bf9153e23096eb0a9b12142048e0b2e023b3c6d14549890a102410185492de63cbcb808ecf1d751526b798f2288c311842f8926929de12ec24284090a9237bc6fb97010a973b3c6ce4549809215242ce946511e623d448988452e0e4e7c76796f31d6915261018529ade63c52230c67f08c214a481d96eb090a10246ea97011d9e365a294c529040619fc230848508125bcc77a97011d9e3aba294c67f08c2080cb798eec88c3483c8a043e18a5201dc1f084610a8642d42a3d143023202ec2284543a0ae176c6e9446180c21184254d6c72169118682b8cdf0a5d0f8602883e10b42167481d85f1214e1a6485543e187c212a42f88461185a37d2254cb7f20810f86242840900a201242a1847f08f2127c6708ce520b6412c47988f111ea244c46f8845193e52949cf86031de658947ae818d07c1018e254853b0e5a018a2a1c049090a01442a185f129de12ec61690a7285223cc47a8913108a5c1c9cf8f8127e63c6a2a1c049090a01445bf904b285223d4422939f2de63bca29ac913273a061c1e785070cc214ec3ce824e8a5314a492e855f00ee0b5c299c4b7182e14be05791428823104406a45298abe0b5c5bf84b68a13072c3e5857489f31444277c49b06ed139e9638e1e89cb0b4420944e39aa60bca26fc51705e513762d085971d3d136675193971cd1132e2648ea685af009c16b959c899304ec06a44b79692105406a408d8092121401391a9011a44fc47988f1027a235446f9559083a10c439893b2895f04ec74744678192119a239c5b1133911be20484850b3a128c479850111f6221447888eb10da06341fe81cf270a5c0c369446d81b6489c80f4467835e027a230c449005e02ec027914b163216c49d691e6886f2d2482d442f8ea21d4c2174435a492365a20ac13b1c19104e0248027227e58fc03391610839104609d90ca881f23d44228049004e4dcc47988f111aa)))) (q (q (ReplayFast.packedGroup 6 0x18048508ba905560b5414e838b177d08f66c3945d1e4d080624d9261043904e6049842d01460164028801101f202a45be92391bfe3c949f290ca814706ec008c0f9014602a4049842d1dda3d5c008805100b2080c6e7813912d223cc47c886d128a4fbc823849924ce0aac85095d9209904e607c80a301523bb4216801100a2080c6e7802f08de412a075c8f512d10046ae980f90146373c2658201014602a407c8eed1b9e00940248f570122034c24284091ff625a45ca88f311e223d464f801111be2114a528065027216f412b8091081208f4184890d1262181c33180eb2cce143427644cb814603e48259615014603e47fd80a91dda2dfc5d7904881f3558407c43e988fe233207cc0a3085a03e426584d91e8606ec02883e924fe3652265c4e501f2028c4b48baf11f2251441b85050996140c93f8623007210b491c8da50dde303c6d3860121422ea4169945f2819140e4b488f9128a3d746cb850308ca0a7c15590a12bb23d7a282c4e501f22ebc051847f09962df4281d6eb1b2d132e4b488f301f2121420484ca89cb024c21692df00b11366242840929ce132e4369255079d11ce18489310c0d0fa6012859d07d111be05d940a8513167402840f98512028c05480f924fe3aba07cc0a9081203e44b488f3122610b42048485018e01442ce9707097654ec1e7866108f200e49ef9141054601fc7e140c7818e44da07cc0bb22863bcc18780f8851311bc05482891af2517491c8ebe851311bc4b488f310da244c0518485081210b41e78661051211e40dd80510b3a5c1c0c684bb2a5e0a7c92782a3226e0dcc1c7933b248e02ac0688240851302a46bf945d051111be049842d00b2028c054846f03763aba237c0a3012610b402c8c4d08de06ee23c81bb249d11be05484091de60c3c144d2391de903e6aec8ef48147024c242842d01f201dc02c828908de11cc0168daf2aca497409d80a288e702a424280c3017e361c8a197571e4911be049842d01f201646d7925d01f20a2406a914300ee304c0574289aac211ba064c0c9051111be92e842d01f20144242942911e62354049805908de516c000841d0b8e5aa45fb859d015210246bc853501a911be92e8093085a03e402c80a900a22fdc24294292d5248e46c740a39bfe028c7004413818637f207cc0f92ac2063a07ccea501f23134ae98dfe840300e4b3540f983ea0b8c07c41b5a8ba3b9207cc0a9090a313407c91831d7903e628381b5005a4d4c26280d30322234c46c90f310be44540dd92d701f2557c29e41b58152574c6c640a9a88655849f480a908e611bc0da82011b9d06d6a2e9239209902a6237841327d210240da84cb200248e40549003061e3d0a265ccaf196a14ba0dac1b5040302ecb9441b5806e25a447c91f7085a113c0da81c12de6119491c8d2d053e546437782ab04ce451c5b882df04022d5a0dac42d036a014225bd2b1209911ce2378413012610b402c8c71209111b62368f4e88df558401b80d488c3024c21680591b5e19fc5868c130a5d10d628d821c8827024c216862300b206d60da80bd26250d7e24c850285d30b4c5d64059a472016207fc679295103de06a904a811b080c76e40898d3a1edc9c04059890a102402880770112023407b82e90826010402c80ff2e0210d46248d7106be38ca21ac0410be24b646b540ff8b3a3a8c74e8d750be2140422480ff2aea388c25d81970d2d0166209859d090a1024030804928ca23d4422939f1d1e04ec3319701019e01642398c0080b3033c020859d00ee3a6c6218e1d1c6217c406d85b117de0e0c3b58b191666134c26d871f2a36195402c926a882719fc23083ef8992397a1b3c03306bf575c29c96fa85d30224046807705d2105c1af836702760fbc7508c49062e35c21f7c0410be20fbc96c8d7287df4e5c6b543679d4e13646ba435f85d2014407b859d01120234242840900c20124a3288f311e223d446f8845294a4e7c3a98e8f0276033c74484eb0aca3a342f8850112264d4425d85b1187214dc4ce8b310b761572174c05101ee0224046807707c23944174835f189235c47328bf70a9d0d7e2b18bf72c6e2fe41af8d5e85d3022404683e100a203dc242840900c2519447988f111aa237ca5287531d1e04ec06782e90a0213ac1b38c451cca113c2089559132a1cc411243e18996399a1b3c051009203dca3288f5108a4e7c044808d00ee39441b38c2f1c2a0d7e01e94af22b609341e3824906be4ab402b839a86cf0184044808d07dd0ba616b8e6281ef0224743808d890a1024028808d0b3a03dc174847927c20f841b386632e0255ac47984130aba10d4934854a886b19fc2a686ef0176269a209c4791d9e5bac6d0436780a2023407b82e907c211e41b396eb1c150f869f0867f090a1024030804928ca23d4422939f07c2198cb8084131802000cace8267234a1bbc2288a82882711e49ef81c11d9e3ae21f0c47907c25bcc79743e18be25a3478e42e98cfe1674242840905d2104c33197012ad6132447983e10aba10d405d84728827104cab0867f01aa400c6ea846f01763d7c0d793128827414c92e8e0685d319fc24284090092519447988f5108a4e7c17486632e0213241f0855d00065674133951924923aba1f0d2491eb10ba6024946511ea21149cf88f111be23cc46a867f0b3a093c8298ef50ac2) (ReplayFast.packedGroup 6 0xc5477a40a180b247a45eb8f271a9a0c5202cc059247203e40fa8011095d0166008820500b203e421680a11676224c6b582031c3102860088e4f00223a2c02c82050082004407c81f5247203b4233842d0cfe1bbc2a7946111f223cc8e880e12a2a01dc2a58c3d01410386027866308ea010403b842d0b8e567c345824f1892575c1a2801f25f6133c070842525aa5704948807f04c9093e41b894521420b4c63c40ed840a010491c805901f207d4008842d049e04ec0618ea7259a0a2c076424f80223a341278119085a0f862b38450849f03e40fa807700221582102c205247203e40fa801107c219fc12783ef1cd1093e33f923901f207d400884850992035474e854d0b2e585cbab824e87c3081491c80f903ea00441f085751cd2398c2a8840f0ac5154600892391cd203e40fa813b185e016403b8e650aa23594019804f0ad252bc3398e15003e4ddc4388e29070e0c422bad239002203e40fa83e100b2119cb2d80110b8e321472842058aee19fc91c80f900220812233d23908cd08162ba82048aef48e402c80f903ea00441cf83e08aeb07d4257424f91e623c447a88d511be2114127456588ea010405443b189ae0f14713437b8a2656220d1c321007a19e415195d7053e563c1bd93cb077a4af433e8135876204cc09a405980223a1c21680f903ea016400881a328ba5c4a0d1c0f903ea004491c854d0345153e22880cf16390fa61a2968d116a007a0d1c1a3085a03e40fa805900223a3407c8485285223e44a2801108123a3c850830f05565bec71641a3885a03e40fa80590a9e19fc008862301f207d42168565034635d48ad86012e7a0fa22b2c0f903ea01dc00885648ad330bc18a4565987a0c522a6c13b0a99153e0088d6b002203e40fa8077187a38640ad83171cbd018e4368913079e19940c697070a0e593c031441d809e00ccb91841d003d13ee3a7875328ed10760bd924488331744261841887d3033c2278b1a864f47ac02095150b8a50b2102c0d51cbd03e691c80f88347114408c8d7282ef163c9d840f9802203e47474167826613ea07cc42d00a20814b6e8205034610b402880d50022397c19381670be211240bb946111e2198c0209515099e47ac008840901f2327c20e85fd2cce30f461d8e2d1e7a5d72193c01102ee3a1c0088409061e5a847164205834610b4028820500223a2c7b080c30a9d08160088e8b0dde0fa4216945d064e00cc078c04f018258b4b9e86190c3e44c407882050e320d049ae81db01c90c9e06a801117ea2fe46b98d6512d2198c2a588f31ade47442d4832687d30fa4008840901863d842a78ea11d2a0c3c9748e328a9f0044a2d945d008635cca1b854b1add0fa600880d50aca399c732945d0a96153c1f44565802210242b283e928ba3a8474a830f2d4238ca2b2c04101821bbc008842d181e58b474543e9802212142048d711ada35cca3086630a960fa447944eb899e4d42226c5eb2cb5068e0088e8f0ad2159431181a30cfe103c226801105ae397a226c40f0cfe2c3400893511d1230f424c85111e7d10760088485178d103e2b3896900c210b422686230022121447988f911e223544a288df2aa652943a884eb1872397c013840f2ab2107437187311d22559c99692c8802b005412545698aca068c33f80110ad20b8c74345698022159c72f44358ce210d22b3c119008217ac33982490caa3d8a2b2c1a300223a2c2a8c01128ba3a3a0d1c55101f258dc0d1455181f210b4028842d0c46154400880c10aca180474745658186188c33f8b0d002210b458d844b0ac330f418b45518066303a078c0f11da90ab615687d30d69153e9c88e6281430284744454d818635d22a5c96911e2237c47c8945090a1804331945b270e1abc2b48008876b030ca0d8df0861b112c76b8ca51b7d05b60618df680eb25a4479886d109a121420481930a0e0f3c6758001000a01d4a60816d0bfe1e1c1da830c844b12f41124549818a50d217fc2d10e163aa462882fe8a8f52746c645439096576a29cc1cb25b5104e2098535818a0fd4acb8267221914ce0618dee89c7138c9eb450daea2127c479884d287a4042282d391209d140eac58aee87d30fa46b744e58e921382233c0111d1d118616381e304090fa61e78d3f1ac10cfe2428309804634d20d1c0111d1505de0088e8c81f300446b540cb8f8e51b2008d5cf002102a624d80b706121142008c0110196119c054801101f200e4286833f01ed032e05480f909ca032c28683e91bfe36bc82540cb81522c3400880f90a1a05dc8a1939d0346118466a80ae815314140618093085a004428280cb00b2188c02880f901524f8405f813b089e140c58e92090dc207b46a585b31631140e11e82031c01032e06585028a0b19fc0bbc0d5002203e40548093085a141402c850d1dda3fec5d781771b9d14be35d821c8a1b308c0084505879200420bbc0390176013c9898b2902ee007a281c1a3262503e692480f889db14042c795a92af913663ed92ce8997516c7004473a8b6371a184d1eb0c1617c465d842a85ab16f4239408da9b20ac2008c08d24fe004212bc69f02731a8c051c7bd0de5023621680a300a2004407c80a902724f840468dc28273024c21680a300b2188c0288011007611e407c80a905a204e433f896911f225149279239181e1bbc11e82031c02)) (q (ReplayFast.packedGroup 6 0x1bc025848500b25cec6578cb500ea0eac0d19002811703547ff406f80ea2cdc03a806f029e03c40c380ff085a022c13290a52476135c089823f26b9022e03a80f100de03fc02c804b054e0e140458601030e053c21683210226080c26b82648407061c0a7832102261c3c19482a92d1901be03a80ff01e2080c0088059085a01440c5807700de02841b1406f80b2012c1539485014201bc91c8f8c80df036c3b5806f2a310d8e0198d4715f60d56027832581b649ac070420380b2012c1538385085a01440c58077064a5214028818b00ee0ca46418202865333540d1904c864b00cc66f90491eb6013c16640ff80ea10b4242805900960a9cb18805101e2061c07f8317829e0c84b4681130553108465240ff885a121402c804b054e58c40288187032603fa101cc7f03463d7a07fc70f00b2012c153838512d2013c9ae80c111f2099c146827d06c647dc1708c7f07a647948634075885a016407f832b00e90756b508aee80eb3b6c03a835d03a9022e02c8485011507560ea805900961214101826d805234d2101c96900b2012c15388f311e2213446f809900023c646338c65253205a478e41d581fe01642168051032a016402582a71e32521491c8f1c81ff03fc1ae807481ff54dc21680ff00a203c402c809700523b849c683ab1dc903fe078953700b2025c8f480011dc248e4a2d8ee481e3012c242804d00b103b60288f97032a03fc77a407581da0164216807501e23b5c0cd8aef032a3fec28b820700a103c603a804b00b2121469a80291dd503b60258059090a01347fc8075831e012a026c2a721a9012e06181d501e2013402580750d4e10b437780ed2476135c8ca959f0406408cb16807d2461080e07680f1009a48ec2f2842d00ea1a9cacf85c70096465426b847523d6105c10181870dde039c586803304da355c953804f0ab6007c06e928a84db518447888df11f220dc01980610c020aa49c38c7925722f6403e826d0e4e13345af40ed8096080c03a86a70dde03c40198059085a03b4a2d82a901aa010c00f80c101b656d4028420381e2012c03a80590756485c18b905681e303c40eac291009a2cec0258203208103c6078804d009601d435386ef03aa47ac0258059085a0c9403a804b0066030415490b4864b2c340288195263631cca548bcf01c649b20eac04b00ea1a9c37780f10066004421680ed0c020aa46078bd100fe080c0608af881e30134025807503aa2cec1ac9040809b01341ae80f1009a012c02c842d062e0c94864819303323e4407c8050864b03c402580750d4e1bbc019842d0c02303cb168bd100fe546218bc04b00ea2c341d58d5706425a34aeb83452b1e179497f958d2b8103c602580750d4e1bbc0198059085a0754102805101e20ab6864819b1e590aa6353842d181e58b20eac059075654e4796404d8096410402682910405013602580ed009601d402c842d075603540ea404b96fa58dc154804b00ea2c34026946111f220dc300951924ca5a32154c05900965c9cb38404d99be0c52025c0c3009a4e5c2fb804b00ea1a9cb17404d80b201342819637009601d4586803305523bc462c945b0086456cb2d95d7068a007c192929085531a9c02c83290f761bcc02c96710b8e4f5a026d63700ea0d641d5903e80972df418b80590a060c5c025963700b2004469b8f2303265a8475d404b862e01d402c808f090a1024216945b28c2010c00088f311e2235446f9387085e0e0c028804b1dda31a4060943729aa088c79087310b9209e2025c0590706012cac58c28809701640c9848528c223c446f842f270e23e441b894523ee23cc46a945b0002507c025804d0c02023c204830329aa088c20c852b097a172445886692206247441f8879112a0aa415681d3110e1aac13682df06aa18c21c1c1f52b163aaa18bc0c3070601d41d580592a724e5c5868c6f062d0e0e03a83ab00b210b41c1805106b20fbc0148097109a23ccb1b90492afa14121f7c359075658dc77843ab80b2516ca30800128410e0e02c930900b212141ac8eed0b3a5494000963728b63bc21acd21700b108160cc81951e4907560ea904a80eb030c03a40a189ae465491880812a3101d60508b7d00b210b491c8075040a432c23a81871aba2c341958f312476135c6f4432b832a093e57796a100a108160cd819903263cc402880f91f2901d658680a116fa357402c8075219654e47638f3080eb02845be803306b2013c6ae8b0d00b24344a9c8f3100ea3e54aeb839b1a3903861c192ff17dd028607080a0840700cc10141d58332066c0c980511de603e47ae40a181424102070c0d5014358dc0ea904103aa0284586896911e6213402c842d01c20144216824f040a09962258ca4849f01642819538840b3bd462c816881c347a40fa80e10f8e11ec33694e31df217d42f1820506420714195420588f6316495383aa84074fe402c41d5814203541a7805881f3053c3b540a1961a00cc02c8485085a0284028938d086e03e48268ce92722030402790532d5e1ec42c7827d23ca5614058839b1de903e60198059085a030402796af0f6209f407c8d4d23ca59c405985c701474d1c051967e81f3016418592172ce2064c2e3915b058e5a34019824d18ea075475f40ed81aa415a050c0a1247210da050cb0d00b24d944b488f3109a47a405080e199d2) (q (ReplayFast.packedGroup 6 0x42406540a1885a012c0378001010e03b4479884d00c603144498059014200a41958096814301bc02080ed085a303c0008475014219fc0258059011e10246c78d8b25ce58b427f82b10dd5018e037804b00b210b4028813b23d2224c6c74001810e0004a30816d00021214043842d0a6650a4abe83b500a1000607680a1010e00042aa8f61027601bc025805928ce0adc20996890a9637ea000c0ed11e2237c479808700de0004a338087018a213402c94a723a2028403196d50f3a0adcb46829f0b8e19843444063809610246c78d8b061e152c1d58d791b12061c4904001909a0164a538485085e0284043806f082e012c204842d00a204ec2ce9457183e363c000889f01c210c42198e0b1b4e17fc03140eda562021a054d6171c09028604380a1256210b4025806f015238347b09467009638340378041085a3824607860108a22c6a054d1eb05a2172c2fb92cd09d60a2c3728d9b2651028604382d1014223cc432808700de4d0405494610aa902a6037808702321214025842d285202a402840a180de0b442e580410096016442680a1183637fca538d8d25620adc20a943b09a6037419081b7022d038606d82d10b96010419080e124d61794a4540a9852a1142050c06f0bee046402092dd009610b42284087aa6e021a04ac4750151021e04380590142025404c94170002032c076842d009601bc028889300b248e4b50968d1b3a17c40c984cb1bf903b6037804b00b206640c58d9d193a37ba065c04b1b09025633f806f00960164242842d054e025491c80f728c223e441b832b1afa5a34a8c85c70be2099c63c8dc48143021c037804b00b212140268097000200a46be968d247217c42398dc4810f0284586806f0096016404380cb18360d14b508da515de064c6c68e271bfd032e5be806e810f01bc0258059012e00a404340a180b210b402891e9009601bc0658199031636745be80a1193a37fa065c059085a01448f4806f0096021e0438b7d1b1a3a5c704408780de012c1d58b7d24723832037d537090a04bc07680590096021c07f806f2486012490e82672b5a032a076c01100b2012c04380ff00de490c024921d04ce032c46d842d027603b2065c049085a54640a49361049d01bea9b811500de03fc820406f80de11ec6c980cb010e03fc81f945d208504562428115025f2114a374115810e016492180ff0022236c0978ff9010e016492188db00462e5408a412f9de6075457c411581fe01bc02c8503089a3bc207fc05902ca0164043802301fe0b4418240ff80b201bc1a780d481d70fd415b82b52b5a0acc14f828708d643a2043c08701d503de7068d351b8d021e02c804b010e035417d92b1082a383407b96dd1c1103de062804b085a188c300844f163a2c6c375973d22620bda043c059069e01be02c806f05a21c2c04380f701fe335408a896d025e4134a2e96dd209104be0c380c5243e47b4a44893d003204bc0ed92e31851045604380ff00de04ec25b40ff80b201bc07b8075085a1214a208051010e03fc0628193030e127cabe858d07ea152411c81db1eb103fe037842d01ee121402c944100a2012447a8845243a099cad640f7810e0624037408780de0b4402c802b05f60c1404340f1818a3524a2e94192195021e043806f00b20bec0258788810f01bc02c82fb010e0164185806f05f6012c07880ff01ee363207fc059060601bc078804b032636740c3842d17ae0144062829503b620cc490844f0576187c58d80ff2afa1d4402c808f090a102447988f111aa555411187310a5612f445781150c02559a08ac04b01ee210a07fc0590616012c07b8d8881e3016417d804b1bea01640478409090a527c42590d3109a23cc8d48527115e237c21793a1097a1cc42168bd700a20c0c078883302d903c61d5956681d7012c6e6408780b22f5c171406f80960164216806f010e03c408a819b0332061c0c98051029200f460c80eb01fd05266bf833f1dad045602c806f010e03ac0258059090a01346df40f19ff60cfc6e740eb867e3fe2043c18f00df012c02c808701d603c408a904b1ff6373c0118b9500de412208acb0d0096016421681990326014407f81152d423d7208ac059090a3a0446d884511ea47ec24f40ff807a30246cb81db260e036c3b5846903ba05240a883bb1fc503c602c8c2901e2562c82540f180b2066cac58ef281d7016401580f12eca235c07540f780b200ac025842d17ae064c028976511ba235c42488f511b655f46ce914f1be103c6043805901e203dc18180ff00920164015808f090a102425094d52ce2327c6d788f11e6a1cc43a8825d0b72237c16b82792a5903fe02580590a06361a078c05917ae012c185819305c602866c6808bab163672043c04b06b2373403ac96d00b101be2f5968c8097030c02582912a3201d2025c075010e01bc0258059090a10b40db831701ce19fc030808b2e760c32043c42d00a203c4037807500b2004407f8199014232d4019808719720d5207fc06f085a01440788075064232d4ac781150296054c07f83ab197a570207fc0750642563c0378cb501fe570208ac075064201bc65a80332d1a0d1408a8cbd075603fa08ac5e525f64bfc06e811481ff48e466140f180de012c33f808b009e01bc025848500b25cec6578cb500ea00cc078819903163fec1668f4281e3) (ReplayFast.packedGroup 6 0x414c1da90471eb22384ac2819311e63bbc42681b705ea0304575422983265492065d65504520d341dd8c4d0fde032c3e683ee84530eec1a6958b0f9a1fbc9b282290ce60a843f594af08462e041c984188847344c68a8aef08463c22114c7cd0fde4d942c8867312de0a843f58be704522e040c98aef190e10b21c9c38b07262f144008bec885b3acc211c0ab168510665f3822984522d0a1f7d3650ce60a843f583ee8277125402d8595091e1f3447c88f12656251447585fd2592110422d813a882b23c461f434d8fde4d9420a847b11ca10541dd85950f9a2f9c0fa8b430466087c117822917162d945c0811d0f8e1f343f78bed17d24e641a68bb6816303043f595f903c602c220ac3bb0b2a1f343f793650b5e0fce2078be707a6464c3528bf087770eec1f940ab807a456c1a2968d0156007c06e9588877759549b28595090e10546268e8f094623cc46a802b2d425d941dd4415882a59548264415989a39a425188f3109a0004818849500b633a433f8b0d2b0a3bd419084151baa03043d8922f2b1e479220acee92b163d7a209c7eb2bf258ea207cbe72a262ef21f9d365211d0fbe2d78be687c72f9c5c3856d17b903c600080f084bb09741f188030ff62faa1f1c25d178a1fdc5e043cb834a468a1e2cdcb0b5e09721ddd52515de3c9c0c98ebe876b166c2ca9046865f1fac3f2832f0e0a1dc21d5d0dd096a09020c8c191061a2bbc77e438596662cfc3fb8b4286cb5b3cba6431587120c52057c96f015d0a0e0f28282848f449412342758eae09d219bc55f028105563ad8154842f013c10b42ef86ca0bba196c337065905a61c48168870714649de4363808222621acc489128107f601681fc86ab11d488d434f89125c020f5d6cf03d50d2e9b29376801f25bc00743438886108a19fc421173d0cb61a0834286531c5ca1d430d8322064c5778eb085d32e3c1748b90860b11fc34f4015802a040c27242e380a23eea0c8ce711c2e06447154227844e08cc2ac42d78f76594a145c05b0515093e12782d705c63cdc7e442ad97c60ab45f242d9977a2e9c16c8b9a848f45dc89c824685ef01e40e48aea85eb37449218e62849f093c2e98fd085c716642c88fc685af16847f585951fbd0b56580859720350b3659f8b430fe22d02159cbe717ca1fd45de42ad8fe22f9a145c4930166354414542a99956007a14dc49309e2146422086bd0b150a563ad96b0851705742499481127a1afc9a2428796a22e745d58ba50e52455213cd0b90b36429213ac74122d1032e73e80cb1cfd09765f38be30ff22ef212ac48717b50176143805d0481094606d803d25c2045a127cd4b069508f63e1871e84074fbc6cc41fb9afa36a49f78d9483bb41ec7b492c71dfd0756790813d1fbd03b6076957c836b40642cd9010831f46fc2c78b2e83171674b9f418983b64a320bbc7ef0b5d05b602d948126d2033a0b2d18d1dd1054e97f935e829715fc22041498a0e0fca09fc59d1c7904ee274856e825f4e8c05a4115a45252ca084cb73016503a626280e9236503fe97c891505e903de2fe863081e31654834407580ea0f2a076c8f3122605da074d60d0a7d03861ec859f0419032e2c88e84814333aca1e8f3a812b0f642cf8bbc810f0e54923407581ba036c291406fa82a087202cd747003d0046196833705361702000c05900024434133951900de0284008404ba4da52a2008c07500220254958842d00020124043805926c201440378475067e19fc01180410096023c2428409221a25b42508c9f04ce2bbc47888f50bfa095428b884508a2019409f80e910620ac42de88571a421bac4468b9704e9025603a8059000210b48868267012a56b402840958002016404a896d00ea062c128800128ba2e0c75f4095a56201d602c8001085a025402880cb00b20004043833f00e9025602c8001010e0cfca128075a47203da008c06f0022519c02c8001010e0cfc03a90108023004402c800100ea021c07680e12562075404a40ed867e3b74065c1d512d9004604380750002012c02c8011085a0144a1290952562025205bc3c529fd021e065806f0142021c05b80ed085a000402c942500a201d40378041009644344b68c9f04ce2bbc2fe83e30a2e11d415884510dd634845cb90b4816f01bc02596da812b01d4025823d1e45021e03780a1010e2c3403a8059000201bc020804b085a44344b6826719fe0254a128051202a03c42288d39016d03c658680750002016407882ac812b2c34020842d0129021e07f86a7161a01d402c800100de012c216896d010e07ec02080959e4a31cc04a40ff80b200040118b9500de012c21684a8810f01640008023172a01240478485081244342508c9f04d223c447a884500ca03a416a883080eb032c24280590002021c19f80750326066c216944100a201bc07f94672d423ab207fd23900b20004043833f00ea066c07b8485085a510429a805081ef00040da8ee0810f032c037808728ce0164070819b247210b4037804b2d8e03b60008f3128ba3cb2043c0e1010e0284037408780b20004011819b00de2df404340e180ea0002065c0590002121461284a0814317c402c800100822bb2043cf2d172a3b8a031c17125220a7a000c0ed010e0004a30816c8003021c00080ed11e62134031806f00960164216889301420a2c2f896e110de))))) (q (q (q (ReplayFast.packedGroup 6 0x476422086c12d9e103c91c84131cb248ec893957e88270a9c2098e071b12106601482ce881f103c91c82a71bf6104e41a90b0881f0a9c04796a12472289485892e7106a5b221ebce7308a20eae1538ba085eb32ec152d2610c290a8604395d305420a9416cc0d520a10a961f782a1a112021c1a6800120d2048e2228055006a447447e91d924064f3421d875908be11ac21384250b7e17e431c9127269612c438f938b054a0d041c3814f01c9021e85782f521120f5c1a68001054241a420280872b9e063a043c00120d25b3c02d84952b9e12944798913000241a423c80770b624f7c5d381872de605645ad8123081e54bc2f29239068a0d8c1d5808705b1103e25d84210a7e1a1c5ef4405807617ba150c2a108f2476cb0e844500aa01dc698911d23b212c421f9203224e511a1ebd0af07ae0fbe1a68e89215a589c81e43d7869a0f5c067854f1d120a9ca4082ab07dd0fce957922c87df37c489090ac87af42240009069041b111401a820d00350eee5b794d4876b11d446582b107f220b41a143a98076110c36090e52a76547c2ee816102a90d3617a834d0743110c471439580820e821a6c2a121110cbe2d8818f16650cb624a84432a76439402d843d0c1a547c0aa93e902c10be60678b0685eb035481e42cda4da521a150c00120d1093e95795da845304f456c420d874232220eac7bf008211d41fc82b129e616b428a8513105e4bec0e8c77522a6092a082c2a7160d03a65f48233059903863f78be501c203a43f8913d17c503fe2da80e18fde2f9ca89919301c103a63f782b301c30cbc5f840bf865a43a204ad65501c2025473f80cb1f9202fc80683d926ca427481a87ef049e16cc849840f177a0664a5987cf16f221441cc83950716220c0748be5176a2ee47be8210812b5954ac580cb017e1fbc2d980ff0b424d9407081d11556122403b81d5020a394c7498c431c620f6404a88e1031a0004599840f22a223cc5bc8e73019e555c1e781c90732125491e86610d521a74150895d224e2f820eace6319b6411cb848b3301563bba0e8d0531d3a045486240f5804e598a05fd65501961fbc12785b3017e03d2091c1d51bf503d6ac580f481d30664a59911701d103fe06580e11fa903d69b280cb01c203fc3f785b3049e048c81a90931cfe59440cc802b03a21fbc9b2951316f20e6434e82ad0e7203d458841d1a6ca0be40cc8bbd0fea245a091d0b10912048c0828e931c62063428380c31ade009c24f966311e6171c4898b58820b00ac08281991f0d048e73190470332041401180c31ba103fe3f7824f1c823fa47e48fdf1f623cec015848904510386b2a812303a2032c3f785b3041a4d941a680e10f9a16642098be681c316649b29099201e140407f8e8303320bd4a2c94b30f3a3c444288883126e03847bb81cb2da61c3207fc50126ca00dc7888197080a03fa1a6c5990fde3fdc81c83d90f9a103a106c0cb0fde16cc0e8859902464d9417c87cd213240e41068e83006e0d32106c5010f9a1664015819916f2030c6f5943f28b2245c4288f110fea220c0d5820d039e3dda17cc7ef081e2f9c1e991932bf22fc44a982f8869b4d9484c92f51e210bd6015933483a3032c7e2812381961fbc9b2834d0246032c3f782f503a10c16b678d0483a3074418283d9024611fc168859501961fbc9b285b315522aac5de803722a20ea4b0b88f312264924aab8b87039e3e3499c8ebe8753121c2ca904d1dea1404a29819718090e4e3c987e50f2a0872182c3050f9a032c09185950fde4d942da847f0fde0ed2182c0cb024616543f793651f6e0bd49b285b315523f942038b330c5e02ec3308dbb060a32c2091d65502450c1e3e0821c82470744168859501961fbc9b285b30726585c1838b3311e61f34067884d12260ea40918e992672388c6278314824700048f494b31e4e048c18a43a99cd2413467494a7062a3bd21c9c59500a20e4c12c956a872716547238243174d0bd62da82f4869b1f342da83078b2a1fbc1f941d1acaa074217ac47b0e3907460e8859501961fbc9b285b307520c1c17a8393203a0d3472b42f5a6ca0bd47d343078b2a1fbc1c98306875316543f783a91c96400c23f87cd076b23945f343a98b2a1fbc1c980bf1cd10e4e3e683f2860b171c182434d88fe00dcb758ee510c2371a183c5951d1e02fe05f8b3284b3125402d87cd090e165412c42f58f9a121c2ca805100b61254251825991e204ec99588eb055617f48ef94c508810746b2a859501961fbc9b285b305ea1f345f3840f0fd64d343f291932bf20cf419d83a907a22ee438a871317ca2ecc5c3830723be014427e862107ae07440e78bdd17c257ec3a9825911750bd606593652086405c2ca936505ea0d342aa8b4f24e23e321a6c02b090e515a17ac02b090e3f9424f966f05ea23cc2e3884d2892527405042f59da652ec7f240cbacaa562c06582f5206a424c7b9965121260d343f793650ce60a843f58c4d1cfe064ca57839316862bac3fd838b162d0e4ea5783731a32345c05594a1182a3c2a1a6cc4d1cfe064ca578373069a21cc78581b715d50d3668c8d170156516478542f5819631347448c4d01964d9417a834d0fde372c244802b2ad654944798aef109a2354bb28f2129423ae21a6c7ef26ca43147c7859b0a0e064ca2c8f2b036e16bc5bc42f5aaee) (ReplayFast.packedGroup 6 0x3b406d41dd8002419a076c5f12a5e12ec0008121037616c45558aa917be419c07686810c5d04862c7906681b7021c039804b00c611e40dd80512472036a001c003000e18ba06dd61711ea2114479886d00023b3cb7980db0406360206dc00103ba036c137955a81b700040ee826f00d204f47818efd061e3ac2031c04b2b9e01cc025847900c6063c02d84950076021c24384a311e621b42d88aa91556036c7e99239249e061c00f80d123b24eec2208bdd0bfa04847678f8c81b72aac5548487094623cc48988f10a021574a63866101b64f7c5d381870861036e23c8219247236ec7fa8fef249e0a8c14f82c704de0e2c17e8b9a80c706ec025c0730096078c0b340618b622aa455594c6809701cc0308063010e078c028961711e62134153809b10da121c2cb8d1b000a55740149631000201dc01a804f040211d48f5841d003e036c9e185c72a1e48ec2678d9f18b6012a06dcf0301b63db2100ccf71dfa0c947b241e3841a018a030c08700e6018c0f1806102cf0004737406183c60d742438201094623cc68d8029054e213404d818723a200d4030841702ce08a40a7923b09ae356c2e3811309ea1a3c3ba879d17462eac5a88ba5050a0d6c266422980023bea0b3c201054e121c25188f3109a026c0c38d1b000e00a418b8001011e3bf40c881670ab9080600084870b1a163c6798cf520ce39641368efa83c71da4091406380e6021c031800103c639bc6b584870402128c47a88451c7a033c197822908863a2c067826f15fe01a41b58137027a125402d81090ed63862114d19502b208a470c42018b2e38f20f1c06305f107562cb8db083a7008c68d406380c63a440398063010e074c6fc4181aa3e53e48ef406380c601cc0438001074206020e9c4870611070e2c78dee80c701cc0438063000206067378001090e0c246eb406380fa018a090d4b525cd018e0398087024201042c68181090e163425188f9128a125402d92392afe007c15591d9088217f48d88e8e80230044b67849500b648e4abf8081058611041f285c304920dac0314181890e128c479884d054e488c6f78487094623cc42682a70136553c0039223011e064c2ae8d9d02cf1984a54412180e6021c0908e870b1e14045548aab25ce5c4a090c487094223cc42682a7244637bc1538487283e001c25088f3109a488c86a808f11f247dc0fa858f0a0218bc0c992e70cca36740ed8b8723be0aac16e95d1075e0f7c46291c910ee1f540e9812128ed051e22f961c80e742340e181bb00e501f646583f90b5a20b40ea407387ae070c039807d050e37848458e7b00b61254137911f22420f4c155957f23be078c848923905fa2e32087d1d9021e045a081c04107d103be02d951f01035a84154407d87ae01cc228820080e7070c1eb81230386031c0e183d700e642446878d0b03a901ce1eb81c30402059c03e80350102092412680730e92007c258810309c1020601a842b08ca5b7c0c090911a1e0a7c1518249049a01fc040828d07f20e3c1de823480fb1084077828700c207d45d28ba3171a051c03e8b50828f0d5c08f81470dfa21a45ce89630eea581c5d540ef80c20204326823f050e03ba0b3c03502cd02e62d687bf01710a1e1538e7a84030eac73d40ef97462d445ce80ef050d070e7e282012b9e0b6205bd1eb2a5e1794953803b08f2070c635936d016d0b6604383d7040210b421b84790b620cdc20282d9069212ec2108bdf081e2aa45558de3174e1a0c343845d247237aa1a4c5b12a5e3784845826f17360dac2c4864d047e2d6c5f18bb5027a0d2221bc4511f8a10dc8ca8159069a2d5a21bc5b1066e2f22218c68524ed10b693f820085b316c416c4201840239ec17cc2a705f102d6b67849500b602d4360801f254e476410e82a19f9a1102100c20d07ae153c1eb8087085a0a8473d93cf04be0a9c26784d709aa11d48458d0f20ba3f147839417032a214c425894521e6237c9f78f6f0a2e10c421b8201211d10de245808f0cc61804a6492b48863343c5ba93871672423a150ce7b085a021c150858d054e00d4a8a85c708ea42447e2843129e23c1a218d41710a6212c8ee90f30d1e4fbc3ce8bf31edd0a8621682a1010d10be8ec801e85430a9c02780352a2a171c23a842520ba3f1424582a11e0e48c403ec07d160d0a86a0b8195109625dc475845b0cc60a8216cc2d9166510b62d88087210e0b6473d841d054e023c555842d05c610bc832442d8a023f14153808f085a576a217c66325fa150a216c557211d108e28081990b2652f20bdc17b003d0ea663883a8865b00ec360832c87af0f5c1ae80870376573c6f085b108f2103e16c96f31f8a0564ba98b5a87af0e841eb4125819e0492087d157021d0fbe33189a925f90f5e73d808706ba0f5c6f083ef20ba11d4916884b10a6477420490910b5a103c33191232cce1e74b2e8f6e881f342c6878565211d0fbe1ae8de1245a212c82e8087210e023c28092b52472423a1ebc35d010e033c7e283d7112616c419b8b3287af39ec6f08f0f20b90d36ba98de085b30cdc7e242a1924e423a043d01305420b64150808721120d3400080d5017a0f24960902d135252047ac9047061e0b2c829434d87de0a868578087037642241a6800105420f5c20780868827125402d875d0c624d0c9c4440f9d12125402d8041003e)) (q (ReplayFast.packedGroup 6 0x483380e1888a015401a8123223a23f469f8491052a10ec0818caa8163043c3f78169018202c402a844525e2492c0ef8b408163043c060825f04da043c3f78169006a0a141258345009e4e447d485af0162038412e87c9072e17e412641df888a0154143961d2aea117c2fc824108761f248ec8cab0f22077a143c74102c21f22142c4490531097e08782870182043c0b487ef16820d143e4825f0e060a12125d399227244941254299852217c432f939929b50a1e3d19086850b1c2438386c484db166c0ee42338b2a4e44809419d8b9e3d020b4c19d00022d24087885b0fde332c060939102d240b40589673206108861198bc2833b2d248194185837e145caca837f079652a40ce867b0442061211fcf0715de2da211bc82d0b4d08d61f883e7068d0836000906e84070aa421d410fa72201849ac810e83f7000483641b1a0ce529c77d410f821e2df4030410f8362043a093ce8707aa3862087c1271cbe07ec093806126ca043c23d82d71d21043e7448e911d0e043cabe94b91c3107ee73d812780c219fc0938b0d03f608540009029024e01840fd80010cfe2c3410680010cfe2c3410a820320dd085602780c1088e5b3c14c420d809e03046989069088e0a62101c4870056598c2e386988403404c01590270836235c47a9011202e163cab541fb8182216cb9641d3a0220c2c7408eda836358dc030410f809e0304018814f194a4a3c1ba844b2d9e1254a4091b51aa2096c0f0906107da0bf4ac08113021e500c86e8440824f018484892a1210e3a04819830b1e0d02e6abb90531dea2f6c82640b586a60e32046c001205a40ac5ed8ee6810f3b6c9f78f4680c3021c008808d024e02e4030900b00e6530c7ce870b016a06c4b0b88f310da07ec76d92c71e8d06c604680b900c200ec0d840b5892a5b3ca6180b480c3023405c81270022018416a85b100e6530c9f481bd82b204ac5ad4127811a06ec05cc011040102360088e4f011a018400880b9019e01cc1009481236a0f34197812702b204ac56c4127838a049a05cc0870022018404680b9041a01ca05cc0b9090e1c2c00080d503423e6425188f3109a47a40f18ed68173165c7ce408d8022393c0e98011203206f406a8ff90f7e0fe42d6882b017253cc0df8475076a0ac4aef8515011a34320dec1d300c2021c008820120221c2c0de805b2d9e040a100c0d51ff1074e030801100e506f62c784872b0a3b6a095cf9d1b8204f476d41258eb210fa039c0012009018680580118022035482080612b9e01ca07cc49b00b6183c8ef84410d9a0f44a84407381aa004472f80870022035407c8073037a033c24381d3092a016c8da8125021204ac69a8021003d0496092806083a7000424380511b92165c0e94125854e04920dec0d500c2004482287bf0b5a0fe44159239269a0e8a07cc0612b9e01cc043848701aa004400080f900ee01ec25188f310da06840de82011c5238e49f781e31c29080600081a1090e128c479884d00ee0a9c04d8f9703c70c8402780332bae007cac78c8a837b00040d0807706cd0686b678cca824b5bec90980ad160d03e606a8061002203e472f82a7037e2da45778eeb064256e482240f980e6021c24380d500c2004407c81a1094623cc4268125034e39ac61783f90339069e1539416824b145c0928ef68343163400081a7037e52a4a55837f179e40a4235867b287259749df8019052a4a2a03dc5971f5901b611c8237225201b487a807b0c210496a5582b0816f0a445e540618022018406a904080c3004406a903b01aa01cc00880b7010e0494abe88f310da23c401c92390342016c00f80d100c249247db97491ebd0686000848700a240c433192491ea6073c1f54125810e01cc06a8011016e55f4478858f024a02f48da8b33042a4c4a030c5010b1e01820b5c0012051049600083c9017a48047a989a907fa40c2077c68509d903b6249971a816f004404380b700e603bc0768121090e00048158dc90b1e074a077c073016e004404380ed01de04860008e5a81df121c15380012056163cabe96312b0a346c47980511dce0084426814f0642068404d81931ea503b60398087016e059c243802b0002048468d40b781aa02dc0398087002203b4730957d11e2163c077841d1cd2198c2d88aab155218ba077cc2f02d6030473489a707dd03b605b8073010e004481d82a7011e121c2c785012c62346c0038b5510b648e47db40b781aa004472f808700e6004481d808f090e163c2808d1b000e008c5aa92391ba901f625d8c5c80e7004406a9032809706ec02840118022012c0398063800241aa008c0112986018c0f8801100c6012c0398087037a03b45868df5092a5b3c25288f5108a01f405ac4d7016d01f685a83512545018e008804b010e01cc03e80630b624fa40ac836f16b501f60dd8011841a00440f8807d0022033c02091eb08ea125402d91b51aa2007c05a83bf24de5d1c59240ed8b2e3f6203ec01103e2012c008807d2179004610683a101da049402d96cf00962c34081808701da010402d849503c648e4220801116662e9c077867b1f9a437452582e881df48e414f82a3015a4d341f14011802203ba0f1c041010103b6039804b010e018e2c790a68097012c175804b00e6018c06385b1031e02ec59940db8e060de2031c04b05d6018c0258073010e) (q (ReplayFast.packedGroup 6 0x63c02c8663001a01bc684956b039623cc47c88f111ea21344a288eb108a065c42c81350a02000c2b984e900121f4c220806700ca17f41ab811f2362094c71e94a718a60aba037c00d0a4a063cab588f3109a12fc79d8ee91c79016638580bf128601640378d0903963a3478d80ad1fb101be4a1852508ee043c9388079039201bc06b8190832f3a24a1f94a71d990166684803f00b60ad402c40fd892a016c6a891b5007e0162056c59d027a3f2a037c49500b61a9c0c785b115ce02b45b580fd03e60cec1e88b7b0d5a01bc5bb40fd868204c4220806f8c36170c037408988ee4fc49bc81971f9a16dc22084f101fa02220cbc477086a160c9bc858709e24e0c3f380fd0f6e1a720c8c525031e16c45bc417388ee10d4596817325fd05d6048816987d605960e6812282a7134c9af41518ce601042fb915b1ec60b9c124414f807e110c214842526be136457e405d856a5a34081951900320172087c6e5088611dc13981b3278e17a406d80131ab23dc489740e98326066c75e40bfaac21c2c0a7800d00a2519c33180bf021e054415b96fb01d23a220a8c049018a5a24155848d0c023a2a074c4090b1e18bc07480911c65043e385810e829f558405f814da67a3a32087ce6f017f024c05f800d00a2198c000852528c223cc42691d124860adcb7d8153032102fe24480bf2882014205fc14f0002024c292845128c223cc4268ee9248602fc0a68c81061a11dc01f92cb1e7217849b3838125fd02fe0a7946111e62134921818708a20fd406280010a4a076c49082390b5e02fc08c810e817f06941fa80c50fda076c386961902a211a4231847106fa02fcaf38d0082a75b543ce97270d11053e9ad8062821f00040878f00829b00047b5814b82ca51820a2d2b12b6205147ed9229287d051e9b28062828b4ac44a181fa826b121c2c78570824f17940a992fa8183558406041238cc6141c244956b16aa23cc478840d0816244c975853b22c61e943d088c080d7065c0354121863e1c7a074d69b284655aa070c6df0c1e052c36640d9a6ca410a060c0c10e160004a8c82b5007a0684915805701b20efc09a40c19cbe03a42ce800125624cf45c180c101c2003477940c19dea40c445980c081d303a472f410f8412529a074c0e9091200042928b83056e0fdc14f829d0cc20dcc08792eb10963ba418c8d7e821f3d4c4a18f3a81d300049588fb7128640c2035c13d0b3a518447988f511f601ac422888526324e7c03490f90422131c0058047008a09c41d790ff0251038624497088183529c4288883028a43e46cb40a386422fbc0d580a31a22500c647837d0f860e92058c47f0ce6100c35187bd0195028e190825080fb1fbc36e8060802f52bc0198387002e0c44b908248805b00b41ae807c811b0004ac28ed880fb02c49c686ef16fa00b2038c44500aa0ffc9e6892d028d01b624883688063135cbb1402d80623fe403880c10602216c0368071272200c4058900700fa038437190190466127447988d51db600b4a6990270f8e06fc8ea407d80da01c49b293910062112c652807d0402393a03ec0b1019601f4038408380665c840414071969200c47fc406da01600c623080c1009e1ec404680b102ba01b400081a10062240410b82910c7a053443f807080db02348194031806202c4065807d00da1bba03ed36500f901b6019815d246e575c361806c811b00c406a9365016258dc065807d88f61eec2d6815d2cf255e415883a3269a14542898d2710521d54ac4406d858a0b240df85ad0f7e0fe441483a70eaa1cf41de806c8063574c03e8031011a000442d902a811b216c018939100fa02c404680e11cbe000481682551dcd0236018807d024202c403e8031271a1bbc9c89577011a00040d083148063216c03e81dd01aa4d949c8807d0162028c9c780e9122203048da81e1009e12540ae821529025b3c9c88031029e4d7412d90ed021e1c04220410f8c361c1c0db87e281d34e4406a936500fa028c9c780b101d20384371810f024e3a7cab98e1c821f3a749d78e2281d34e4406a936500fa028c9c7844b194a2442051c85b00fa02c400080d526ca4e4447f80a301c21b8c77d8001098a56140ba859b2101028e03e826501aa4d94000802b009e0304058815d01d2596418587b10b8e316c6188461014643a2074c00106163c0a03ed5d3206602c403e87ef019658dc06a40e1809e0304018814f2b99032e37a93650de501f681980b100fa0354371909080fb39ec058807d0dde032c3eb90d301c2140c78440e18616064cac58eb2819701f405886f31d021bba03ed36500fa1f5c8e082a7211901f69b280b102ba01f41538d1f034501f60a7807d238102c60588b7d0162043c9c880ca8163043c0b480b10fde111414c80e0818f166c2ca90c28163031c0588062818f4234058c169018e05a401a810f0fde02c423a8b3b23d634840918cb5044211146d591db2c3a179426781e7037e087c2ac822701d2459c1d141e788ea58748ed844500aa4c34978833f04fa480c3ad915703ce43d2110c221024601ca110d00b0247048c0b48ae9018204140b3421f8f6a4a2c0aa87592799048e73d810502d202c40df8d0b1cf6343c09182a7043e484c1a28e27047d077e1108be4824706fc6858e7b1a1e0a9c72c8185047d02c60b4810f0fde097c14280b10f46) (ReplayFast.packedGroup 6 0x21341a292431c4e0cac76c41638e160284001816903e2058a0b4c1f12d9e17dc9a8942f0695058e377816300c205a40b990172d9e1c2ca3088f304b2213476f924323d22bbc0c28fa082e75b3c3858ec682d3395c035946082c7028400181f12d9e12548f5870b0a224eaca438fcd00310586221849508ea109c21285ed099e110c21c83430599037e33c8377068a144c95392fb0c29000e05080032021028606f80a11b99037e05080df017d053e2858d9c81d7031407540df8e16000c05080df1bdd04e60ea8df0815b02b46ba4135838637ea050d5612562000c38580a11cbe40ec09c816b2086114ca8f813509121284479884d2486053c2f78489094223cc4269243007a2e0c7cb414f830e00040d084f1056e342414f8579284d04d6b768453026904e60b59043207604e400081a1092a1b942714139827241040068fac8273250c0b5413599de3224a8f833306624dd208ec5ad08021ba402d961f19de5b2c3b6934e8143000c08e81dd02ce0284028813500024d6c228919520da1304114413580a200040fd800d20d50286000906d08ea0004a338451232a010421284cf28c223cc426924325d202845778c5a823b000c08e411f8912433a08ec11d0e16037e06f811e803b5bf400e40df84f647ac020851108ea5b3c24a805b056e0d54122926f053a0e3c1c880de823b0474092d33d214d0476854800d0239047e020805b056e34244a1817b053904764a18fd28033144423a849106aa0f0c27880190705046e23a84d7247655442ad41138eb6049207dce431c66139c74d40df8ab62eec14a92a6807f137472085951c91000e001803f1b81035e0c68168807f000c01f80728183096408d403f807e000c7fc403f800600fa053d2fb04910296a7f92fb09b60a9497f403fa47200fa035ce5704b2394a01fc06b0a4a0cb4035803f0182029422180cf023a46d4060951f03da15e44cf8f9d1e8e405c1a79014814b110ca8f9257278e09cc0678159025612b48da8e5d15ad00fe03584432a3e13a464485fd00b614941d480df023e00fc80b80a52c560aac727905f202a490c4a391b0814b405c29280a70556021c47c8161128a02948d88ee2814f477c0e5808711e623c442688eb01ae04d457b8e52807f01ac08f80df0a4a0ea42218c890c2618342fe951f092a016cb67870b007e06dc1d0855f2c560794a1b84f309e20aac09c814f036a029c47988f902c2244c4a2816308ca05cc0bc80fb0a6e071c25d8afd045e35140894179a0321e8c25c81931e9d05ce22a845b0a0e1ac47a841638886109c1b492ce829f16ac1f6814f033e4bfc13a8afd06e1058647988f9109a25149218e572362395209cc03f0c1a110c37886330b56053c21392ff0fb62bf208fc0df0a4a0ea42218c890c261834a8f84952d9e1c2c9e38273202e058425684e12a8e1d2408f84f3046a0e9c0c3958101ae213447988e120321b8c11b411f8a465a8a06fc4432a3e076c0d28d3f23b256fa053cf330945021eabe901280d7037c05380c1010e1bbc08f8159202e04ac24489c5093a23e4478894500d6198c1fe816280d73e946608cbf204601ac771411fa7d204e2043c11f010d058e42c8f3b18f63ab40358f4c8273037c053805b2d9e149438580cf0206072403c815902562b4a08fc4952d9e1c2c09c40878a4a037c16a84950b62047c23c80870dde01843f783930297051489e95fd0565051603087ef0b620f14156839927bd021e29280a701be047c16a8037202e55ac479886d1f3a021c80940a781be016c05383232492033a053c0df0a4a0b5408f81450dde01843f785b3037a00ec23c81a9014d051624a811f007647bc0bc83b2823f037c08ec0cf0a4a0b5407e85b102b204ac56b40df8376149406f814500b65b3c385810281f707d45f281df171208bc1d78b63023a0d4c0eb888107b5037e08f8d3f0cfe1bbc29280610fde166c3d1814b034a125402d936903b60dfc103817d0a42037c3e480fb0e0e524a0a5c7ef0b5e2f9208fc11f16fa3954812814b1e9d051680b946111e6213406b80a51d5a3ba4709413988ee19ccb5193f127ce04e2087c10f2cd1047e0b181db2b163954377902528c223cc4269243294e061c771846d2b26096403040fb892a016c07d8440821f3f34893825681f7476427b851f02fd035e9218e4e818316747ce405d80c205dc59940038006017405fc0011bad0176ab092b10182000c4a18b8300ba05446fb806f0a4a01e405680bf0a0e01646fa405d8e16017205fcf3b001a369202ed6cf00b902b66b9800d1ac5028615b832881134d946fb406f8b3a36c200cc019088101962c78df080b3023c2448b55000e5492001d5610182051402c8003017e250c032800d1d9238f4a53884b1a1243cc141406580b2000c05f870b00ca167438580bf000601640328d090396518447988fb109a2214a1f90f91c3101964a186a70a4a3f64087806503da518479d88f3109a21b477482831c21019624a805b2d9e035c8ef82bf0111016600180bf12861224ac980590cc6003479d8e3d0046064c050884b0a72342202cc0bf00061c2c4a184952d9e149402c859b0b3a3f647ee847702e611c4af34059817e000c3858943092a5b3c24480591fb2510474640598a4a2cb40b984bb09fe4f9c693879d01f65182001c0bf1286125402d84890a4a)))) (q (q (ReplayFast.packedGroup 6 0x19fc06080cf023a46d40f494810556518447c8945091203d401394d50e6223cc20b8407031e16c41978b1908a6188c0af80ad094e13da060c1f5007e5184479884d2486122407a80e10606105c06080f708a632242fe946111ea211447c8837004e1224a6a90a3214a09641379259254618c4022820e81ef171c34c90a304b242aa060c03f28c223cc426924311ea211447c8837091203d401394d50e62023c20b8407061612f429585311162199c334812b018220fc311826f24b24a8c4318453008a050c644835b01ed04ae27d8d2e81c3016c049803f05a24d9407080cf064604a608e90a9023a04547ed411d804e5184479884d11aa065c92140e181c2550cb67867f161a4d9405580a881c3550cb67867f161a5184479884d2486024cac580e0815b02b4ab388b10d661ac43c185b926910386055905e81831cc4203852b044902b63a787510d6902a6854830b1e39025608e806b007e000c05680c101c202540708db105f602a4479884d23d254846ce85170a8d03866b587c71b624d9434888f32c2e518470340c1807e35ac001803f00d6047405680c101c237bc00180ad00d600fca59884d11e602a2070c2fb1b7103066b5802b26ca36c40948dfb1c020304070412980564c74a2b40e19bf6380c3f09660815b0474035803f00060384b2f92b1015904960f691b481c300fc08e800300d64cf4092806f082e1204056849100d6000c20b805b0582439c0708453066a547c2be84f11cba087435b8bc8824b35b417d8dfe815b3f04056411d807e047405f406580ca04d208ec94300d5042667583191b0d02a617d80a881f3359c17d8ddc818b35ac6f893c51b39025695880ac810f527c4289115083e583429e406b9b8200fe01f800301aa01ac01f9365023a03e40438003004e535407a84bb0b8e30aa035c03f00e600fc08e8087000601ac0678095024a00fc0679365023a03e40438003082e04ac0ac8ad508a61b8c0628e4e812b46d402d849526ca105c80c80950de6057c09884df021104968da805b092a5b3c08e80870006105c38587bb02520494084412988f6145c0d683070ad5049624a9365068204c486b86732a3e114c1f2827680d700fc9b29017007e4d9408e80f9010e000c013812520325184a6a80f511e601ac25d85c7109a527c0c38cfc824b4d9407c8027077504761cf8087807e000c06a803f010e404206fc5c71859021e06f803f0006021c7ce815b1db5021e01b808681bf00fc00180d5189a021e01f80870006393c80880d526ca3e747999440810f00fc727803f2022037c01f8003004e105c04388f3109a2354774841b1e8e12ec5f79026822f1bc459940df807e393c01f80df036a000c80881171b063cca08bc30b093e23cc76d884d229e3ba47a340fb807a456c126831d073503e624484872041037e06f803f0006074c72740df8006035401fd561267a00fa062c7bb03061634666849e807f037c001870b022e0314000803f030a41f473a8b4f17063daa01fc70b0006037c08b80c5007e3a348578b4f17063e0201fc1f5004e1c2c17d800d01f2047401f848708225d5c0d185c701f60b0415e969906c900fe00682fb2d9e07d470e8e9b1d3a04f488c9757029a0b0446988dd007e477c87988490dc2072c22c80691c62099c0f482bd2cf5047617d805b1d12121cb0b859711e223ac09682c10dbe03b430791df09d2142436640f99236003417d8027080e3a74b0b88f311e22354b7b841b2e1e12ec0f58e34818b031403180c500a25b7417d92b11d1e39bc9998e8a818b03144a18fd8818b009c17d80c512860492062c2fb02fe016c20380f9080e1224a30866311e2031472096a51e75031635380c5023a5204155812881f303e472396f71c6a3a7408e970f082a0bfa094ce911d1204ec61f40f98582487c36f80f8822f000c08b8001025241ac0c2c00105f600349588e768253045c001819d030a06a4385827b05da07d41a8931b2742527c2e3884f108a2174a7b800b1e365dac09441a99d1a067608b800305f600340ce41858e160b92096c00d0309045e06f80030e1604b408b8051056e34245c1829d03963cec1b981a91c8a3b44577949f23724c3a096c511018a07942d49337035650dc9d682bb057e004c021922b068e0fec11d813706c24a4c98a4117822e0b9402841178a2203148fa81e52c3e16a499b81b903564eb4a1b812d047246dc0098ddb022d06ae062968883530bec71e41a5a8c218b447941a39d4e5594751419fa6ca3a3a0ced2b11d1d037eab080de829b009c0ce41259c86143c72040e189360b0402d80e123bd037e95880df029a4cf409290bb091251047ec800120d6587c969819f11e621347748f80833f55f48574197aeca3aaa0a6c0df0299064674090be81bf000c38580df05f6000473b8c35001a03ac02840df8006037c0c2c2fb1d1d037e17d84070cc60034a3088f101be0c3c716817fa5a638f206fce3f2c3e4b4c74996671c5d02868f5849308ea037a001c0a100063702057c0af2285000e05080031ff104861a281212b81058e339915b224e0d2a001c1632b9e000a0b1c00302c605f623a816882f711d41d84179a4462134479885323ba48ec2e3946282e75b3c02d849b08ea0db49d593c10d8e233a0b4d4d909dd058e00180a102c600047269009000232cc385946111e6) (q (ReplayFast.packedGroup 6 0x183c24b9044817f17ccab6408b804e397c007802700060a9c41a407da45a2134479867f05a2128425284872aee259403e880120a9018e24482592c51003e0008063001e375a031c00f00c602fcae7808a817f003c094800f017e022c96680bf004e000c244808b0002003c58682d11996396c25088f3109a19cc921834b068a0cacac484d11dcd02fe226808b811602fc013800f00025b1c66580ae817f2dfc04540b3804e05aa058c0bd286d022e0458119001e0f82045d365004e000400790311cb640ac244802328ae0144045902d0b1e54940c996a11ea5022e00780270006000472d902b26ca40c4244802328ae01446658b0d09320794058902f04de566404594508163000472d85eb26ca000481884892056008ca2b80511996079424c80230912128404588f5095602ca007c00f1bea2df405840b9804e000c16880cf01f902c60138dcc815716bc05e814a814b01843f785af078a51ac5f8409580c205dc5cd407baafe292c12e407582a6118c28d80a480db3c7409e8fda80d747847ed401980f640f2009c2ab0301003e00795cf001e006489b80bd08f248e4013800305a2004c03586ef092a01b400887ef018e0e4c2d98fd907b22ef489e814480db003c00c9137017a4f7c23c80270006004c035805b2d9e2c34036809500ea049c080409584de42d2044c05b092a547c22086430c6e5c7203ac35100d221147ec88f5226501ae009800f161a009c035904100760582035c00f065a006601390410027003cb6780ae801f003c0358e8c801f48e4035800f004e000c16886ef0026047c00884a1215e096485d401380ea009c001800f05a21254b678013161a4eac28882c3290e170c8f5801880eb009c001806b001e0b44377805b2d9e008c0098b0d00ea047c00880c709465494479884d2446040c0444075804e000c035800f00b65b3c0098b0d05a24eac155810300ea0224921884d11e65d12044c20504865a8404440758046448416790d08027004c035cb7d001e2c3403580271cbd01ae013800326ca025403580ab016201d482640ab812a01ac013800301624d94abb849500b602cc0e58075208e4124a30826f295e562c479959906e63d5c436800b2c9101d69b2849500b602cc0e595770046515c5ae824303b652bc1b9807524865494425858f21e64c047ac4075ad9e5204161849500b602cc8f2831b068a078411a81db1aa2061c61492e3074e01d4098406b804e4d94b6780b100d602ac05c40b1892a5b3c9b280c080d7562c104802300d6025a04ad365004e000cb2f8491012a02c482c904d00b6550c09280b304de3edc7af81cb03320522058d65f0046122401380032a860494a3082cf11e6090c426945710ce025a04ad65f0046009c001936505a2033cb67805b066a4eac130934b2926022c82680fb1dea529c9ed810e81175184479884d012e34fc035c0ab1851003e013808b001e110c644951f00d60e52044c0e90cb501ae2218c890c1a184ca8f96cf161a13c42798120801f2c340078013804e4102007c67300d6003c22181b30bd209cc23b801318da596c35181130111003e0138e5f2d9e1254007805b00d6009c0119577012901ae339849100d6110c2f4847726f210e4636806d0d46146411e406b804e397c013806b0046016cb67965f004e025625088f3109a025cac585eb01f60fda045d36505264102044c74108ee1254a8f937906e212b4647852280d712242b39042806f410c013c02702220314000803700d6025401380f8807f04f47814037804e044401f4027806e009c05f4037811200dcae7808a806f009c6f780f5025a009c0458c4d031655ac47888eb11e623544368913006e0b44244867f161a101c05892490b8e4be46bd8bfb1b122ffc6bc970701220634b8793852d72130c25e810b09da199c1db83dc825b105c33f8b0d011603d416896cf08fe124421a936501620ecc618851923424d2c19a410980de37ba07ac08b018b5584035408ba6ca009c6fb80f50116009c6d8965f2b16031207ac0271ad61224045802b004e36c4a2b8dee8117022c044c0270111022ea308027011659e407a8d6f17f206fc33f8b0d26ca105c24a82591aee339c060c0c1066903d60d2808a81bf125464480c1acb6003c618934a81533334a30408b8116009c6b5408ba8c223cc42684890056598c2e380272d1a04240454027804e02a400093650182341405740c18912037c07a40a9804e02a40b34027804e573c09680270912030407a412b8ce6003c1a54027ad9e02a49b28027025602bc74c412b804e5b3c057805b2d9e02a433f8b0d26ca456c09a80fb1c4604ac4308e46826b4d9420b85eb224e0cd2013c48901ea171c61680268263016cb6780fa804f009c24494d50152038424480f50b8e016cb67867f161a03ea096c0a9033d04ae0548c4d033d02c633984952d9e11fc05883b308061a8c636815f0f1e12cc11e40e19c32131474340a98152009c9b280e12cb60e7c2e389352cc5038605480e10253000408ed36520d903dea57915b0492093461883c720c10386244946101ea23cc2e3884d00025a340d840c18b8e596a054c4952d9e02a433f8b0d2cb602b6179834506f502a605693650152562c09440a9804e4d9485493650182166c7a085c72d1a02a2060d365032202a2056c0e10606024c047803f05a2) (ReplayFast.packedGroup 6 0x121c1558043025e40b2005c00f004e000c029922d109e211442590f310a6477401182a7009600241688495007e09bc88f8b5d07e6448492c806906a6115422b848724420aac1d6800b008a011c345880123be4eac0b685cd0396335c66c8f5902de22dca6089732c2100fe013804b007d014e91c800900960054013800305a2003c33f86ef1cd2014c01c8e6280a7012c0048015004e000c00782d127560cd415585fd2dfd012e0258015004e000c007845100a60a9c9168b5d07e6214c22b821323ba4a7c3454053809600240b3404b80a611d40b4806b00a611d424a805b0096009c001826f0012005400782d10cfe1bbc03087ef07260104690807d00f60aac03a82df113a47dc42688f9245a4e3c250407580b6125403d80410d825b3c1e9822d04ba0f0403a82a080fb1fbc06785b5070901ae0298009002a009c001849500b60b449d58511290e3f3422084f108ea5b3c02091eb0d820f0a029c49500b6012c013800304de002400a800f05a219fc03582a700464484916911f16ba0fcc155885307a6115c910858d042652048ef93ab23ba20dc345879d1002033c0f08dcb0b8e018437794ef0826014c414844103f209aa035d23900d501b616891e280d7010424a805b004e000c025826f0012005400782d10cfe1bbc03685ef00d6018404a87ef184244e42d787eb014a2ccc06782ef04b601ea036c009004e000c16893ab055601b40048e8f0082016c36096cf092a003cb7f85fd088201d60208103010101b600480c080d73a1c2c78e88809700540138003001e1254b67804b08ea01b41538023245a507c167885308ae477434585c7008247aca7786c1099e0bd485b404b801e009c001801500da0a9c01182cf245a213447990b7094a09e402086c1283e48843ce84870096002416890ad07f25b3c02d93ab03ca3c343ee85ab12aa47f414d8afd0b0a01d428d8e6d29fd012e02580770012009c00182d1019e0054007867f2d9e0284377806d054e008c0bc82cf00d501b600a80091d15012e03b8009004e000c16880cf002a003c33f805b2d9e520416586ef065e049408182f6807f005481f4037804a49d40344009a47200dc007867f002a009c00182d10dde000401f902f089e40c41379461163a23cc47888f5017a21141718069026e04f4ae78ee720561dac0048f52807f573c01b803f037611e4013800300020b8c025826f28c223d44228069027a518447a884511e223cc00096f31d9e3bf40048eb080970004171848908f200540078cfb19f241cc144942911f64f7cb798ecf110a061c77f8f6921f202440b2403f806e005401380030002420c83b826f009600048f088f5108a4f7c0e0803f00d101ae0ac806d15b100deae7803680bf3224101912706bd00e60318060806f003c33f8015004e000c16886ef00be114cb77951f191202f42fe80390c0a00dcb7f82ab23be15e49028bc880bf1254007867f002a009c00182d10dde11e402f80610fde08ac2d78393022e091c05e814480bf11e4aa2805f00d642a4a3088f5108a01a47e9813d0a5101ae00a805f004e000c13790a480bf551423c801500be01ac03e946111e623c447a88451fae098c004c489001e198c01380030a0e0f3c004800724b101f6244800f0cc611e42ce942911f223d44a2884527be5bcc7678859030e01a409e8c6302ea3ad2035c06b11ea211403496f300d9017eaa28015004e000c137805f11f2251403e8fd7004e000c133805b16c200ecb678495001e1674b8e85c727860b4c8d88345014e17f4467407d802a42da02fcfd72d2642da00ac01501120004737808900fa017c1d04089a472573c01380010116022481880bf2055022602f805b007210bc044408b807617c4b6f808a80bf026402f807d0432119410d80410922110c21c951f19121b0427984f10c260482060c0270006003c16880cf236a04940e58e8f1d0e38f4716866309120faa02fc0390132551403b96cf00b60224924801f026656cc655839b00be570204cc0150002026473740b3846205c4ae04099ab9e026405940bfa5be12240078663004e00046648cc505c60a249248f530122035a04cc1bb00ee022e23c803b0be25c74a77924f049a0a3c13f8749021a138406d84b12b82015c00f40158116009c001800f054e008c04c884d11e6024c00a82d10cfe02fc0788061041a1b7447f84a0817f000490384a28117009c001800f054e008c04c884d11e6024c03e80150002022c05f82e300ee33d42b291e120cd02fe045809300fa17c4020801503ca02fc2d491eb23ea35a4a8a92b3236e12b419c9260817f022c04980270006003c15380230132213447980150002128425292210b1a1e7469d9067004e000c0078d3d20dd022e04980270006003c153802301322134479801528c207ea00ac07d074201f4221951f00b6003c0138003245a214c8fb82a705a24eac27882ab05b6099c02081f10be2591c00a801e80fb009c0b580271cbe022c0138003001e0b4491682a710a647dc06080cf29020aac16e807d236a520402d8495245a214c8fb82a705560b6c134884d11e64774311800116ba55ec22b89650d161cac05f90430c1e03b459e857d0a5d0306007802700060a9c06091ff16b90306045800f004e000c16893ab054e48b442991f705560b7442688f316ba12944b288012086))) (q (ReplayFast.packedGroup 6 0x21b405d97291dce4c4c9f781af1ea500a60108007000600a4168802d00ee003c01780012b9e063c02780bb03420174377849b010a526422586bf05161104199828d23b213dc93587090bf65a0201ac003003b0b4400e40298042001c001800f0052002c01682d51ffa3fec2d880bb133a267c9898b05030e03bc3174029800e3fe423e80028043002c06a800b00421264003803500020684001804f005a00a40138077094a23ec442800f27fe02ec91a93ad0396020c09b820b030e027a01fc003005a3e7200ec02d003900d60038003005a3eb2018c0c9000500a6003903a804f001c8de4021ab9e004a00ec0071f59005600080072051004e00580d5001f397c003c00700060054016841d000600540168077000e003c222805503ee480c08984f109e65c14010400f803a000c0038015005a10740018015005a003c0094021868e24cc00dd11d25520392009c003004e005401680510036004c0009067000e126c00a80270002000c016805100ee33d401093d300523bea010c0150002000c23a802d00a2001c27c8020805307140bd40278006001caec8166803b051c003401b8002401400ad2b1000f001c000801520d9001e000801b003a000c9cb80070bee19cc1a540218b2e41a200ec1510037005483580072b9e002c00a801b200a24e41538e6e8037002c00a800700062cec377802d00ee171c91d946111e6213400d800700065444267912d167611d401a8249068a01fc89881052cd230d41b1401b800600b40288e4d23d23b6200ac003000e11d401a844500aa4f648ed8b3b092a017c2f7400b8186000a003c0010016419c00080070035004e1538014800f000400580031136004c5be84890006030c016805128ae001cb18801d004234040f14021800600b4028819905120164153834f09fe52747a2401d800600b402896310512561404682a71e01004e0058003006a004c237800301864e5c44d8c3503b1004e001927f0006030c016828900a2226c61a8c331cea55ac47988f110da078c1b38e2b00f2004a00dd06d0017002c001844500aa044c01a802d052e0ae4066828124964bc419e833b00e24d2c86e910f2ae900562ce824e8017000c00d80770015003e222849100ee015421d800b888a0154089911d02060d9c6554009827e3a1a001c003004e00246e64003801200046eb8003090e00246f8801d18be0052001c0010012375c00a817d001e000c00a805b00122e140324003802a002c049802700060b4403b804b008a47ac0b9400f802a05f400e80270006003c00582a7094623cc4268d1b00421b0401496cf00b6005400480311b3a4c2c0818d868063016c0c4401d804e000c0058015012601b200ac01d0912005200ec0010012375c0188015003a0024013800305a2003c33f96cf008e019401f806108ea057437786f106860ac2023c0270006002c24a801d01260b4400781e527560aac023804d034e2bbc426851d06b10136005804d030e5b3c24a858d0012014c8fa85111e2e521c2788bfd284d014e0048dee809b00240c9819b192500762c680010012012c6eb849900ee002c049802700060b440678009001e5b3c8da801d024a15f42788047030e2f5423a93a5290d011e0138003009a003a018c009263a011c01380030016000400782a700120b4468d84a3004200a447988f9109a47448fb89450136061c029845b0d161a34395879d0a5a01a424a96cf0d8200c4155806b00c500c624a805b01264eacabf803102da053a018cdfb00623622035c0270006000400782a705b646c431387e880c7363c0bd8e0080a7009c001800f0016346c01480070002023c0048b55183e377c60e8d8f00b6040a023c0270006002c000800f054e0024023845508b613fc68d84a3005223cc42691d101361a34296806300d212fc0298d7a80d336044498dd880a7061c0058093004e000c16880cf1242014c004800f003a02e48ec8bcf12cd014e0058001012600240294063830e36745ea94b7023635ea023c0270006002c0008093011e002400780470abe121c68d800700522d54029cd8f0172377a023c00b0126009c00182d1019e0024029931d008d014e00480270006003c0298d1b09125b1470381251b4d014e0478009001e001c0148b551b1e381cac98da6808f009c001808f0012003c68d84a3000e23cc5aa884d296e36ea005c00b000200246eb403f801216546f840398f3a0d542a9400b8016188c01f8047247200246b7802700060b44007867f0dde00e46ba404b801204e2023d23908f200ec3118495001e009c00182d10cfe1bbc03087ef07265404007867f004e000c16880610fde002403280ab00b900fe0048d6b247200fa022c009021100feae780091bde016c05880091b62016c058800900de129447888f311f22514436800f001249249ef8187002a198c24488591b3a004e24486630122593c0094015801237da009c123039a4b6a005c0090016110c6f9400ba4723224b6784950012003c013800305a219fc00584051ae235d45fa8d6f271e018c0308633002635b423a8343181a543410e84d524d9004e64485fd001e55f42c788f911e2251447580132361002e0048d6b2a3e125402d803b08f22d84872953b28260da40aa4009801e009c00182d100020054004804b0016396c81782a704de2d74890936b0906) (q (ReplayFast.packedGroup 6 0x4001801101aa007423c803b000e006492796eb030e002c00b924927d200c400d8159006a034c012800909320084009884104de003c5a6805b06d6007c65580e5009a1102010c479249e061c2f894312e3a12ec1338036802f1bbc91985f1108d005600880d5003a00040dd8002802300040018029015d0026010814127de073c4354001800e00bc0148019000219fc15380d5003a004424c8009002a0014019804f0a2247ac23a804106aa0f0c00f94ef01c603742e395e90f1900562888475000e0a9c331802f005200b42d4800b004600e490540098022000433f80d5003a010400382a70032024c0148009002a00140cc95db10a647749ea85c7002e011c025824903920a443778b68802f19fc06a801d008200bc01480cf275a02ca00ac0090cfe035400e8041000e0a9c331802d0016008c916920b10a6213c3d191dd23ee21749ea85c7002a1e740fa80092d42340c124824d006232b400d82670626141c04e80d305c202d40794011800219fc06a801d000e0064010802b000a005c004803316761bbc00887ef0f9a166407f403380820a9c005922d10a6213c8ee884510ba4f542e3923b2a2a006c01a84bb032a4c6200bc0070056001401080010cfe035400e82a7127e108c00b80610976002ca5686ee8057000433f80d5003a00b400580170012010400382a7003248b442991dd27aa171ca8a84cf2476006c8f584750cc6008c905879d10960084247802f005249b4015800f092a07c4a4380510dde07442a2854115de2bd4008402b805247ac0209515099e00bc93688df00924dfc21980310bfa5d741c38326802f001c00082a7003248b442991dd27aa171c33180232416212c010867f01aa0074020808f0f46588c030800f04921bbc221863f191100060138b7d004e000401e8005003a00bc014839f295e456c00483c72966212c427885121e6217488a802b009e00cc18a801f0036005c01f402b800e001400e839f001252cc42788d7108a066401580930016033c02a801308a609bc951822300ce2b8c01a85c70086040201ec001000a00740158027004200f4029804f006600bc01494af22b60f1c00f80d1002e55040184053800e007401580290032002c226801308a6210406f800e807b008400e802f005200240a094b30a02213ca2c88d70036014c2e38222800300740158027000e0064016800b0002596c2f581630026114c4208c89001d00060138057000e00b4005801d0056006400480010026114c420830b001e006c01e85ee80030074013805700420024280802f005217ac02980010036066ca5f80870dc6372a02bc39f0032001c00e802d00160794015802f0052002402b801310820c2c007801b23be0cd4893805280af002402ac5eb003a00bc01480530616006a029c03d01f6015c07b403f807e00c2028c5170439013638c90dc80970e241b340478712078a022c39d01d500461688010807f13140fe400180021f5a01ac001069900c60008f6e805f000468540298002343a013c001211900860009088803b0004819401b80023c1a00cc001211d0056000909080270004845400f80024172005c0011bc100260009086800f0004805400580023f12001ce7b0003000400996370005000600280090016001c00993650006030c0078001060a00ac027867f161a00bc08a8f4127a6171c07d8f26800f001c24a800500264d9400180c300020c14010400f800600b400d400b800a0052004c00500264d940238e8e800f00a4002c00300160b440168005000e0024a3088f3109a2354a4f802b0026562c0cb40098912002c002800700560b4400980a92cc61eec0134007800a000c00582d1005a1224003801924ba0024a3088f312260004001925d001e013c01980130cfe2c34a57915b062a0f1c00f80e1002e528c70797071c3500660058001000a0b44001925d001e008424a8e6e801f5b3c61a400780160b44001802d0026176c71e40058912001c0078093000200740d08019008a128c479884d10da47a401a8097000a004c33f8b0d000e000ca57831506e63bb499d80308033002c0078001003a0b4400c88f3109a47a400381a10026000c18a8021092a3b9a00cc01d002655ac1cf8018803b000c00e800a8043004c33f8b0d015a04aa007c0030026176c007400b891200fc0058021009a012c015850c8097004c00185db00950136010800b0026011c025802b000232dc8029659092a171c095404b8016393a023c0130bb6000a01fc00b007d011600381fe806b07d4009867f161a001c001819910ce055c66a80a2805f004c9b291088053000408e8012804f171c06593d68037004c9b28fda802b001c06c801380062d2400980072081004e0098b490005004e0098021005200540038001034200bc00140158006001c01a801505a200b48f4884d11e6585c81e9043094a001c0738003004e168481d904511a20bc40f784f1003500a60098029004100c6003800306ce3aba014c0030052001c00081a1005f0b44016807703c63baa014c2a708310086003800301863fe200cc1f5000e0062009c0030052004c018802d005e011c001802100262d240224047800600c401680130052011c017c02f016e0a44923810706c20ee2023c073006300c4009402980062d24014404580060b44016800700a20004816961711e6) (ReplayFast.packedGroup 1 0x1239000200640018005000e009cab0800c800f4cf40004003800200a402240018002000cae78015000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37106 : (runProg 6 (evenMask 217) (s37106,get4 s37106 0) p37106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h56 h71 h82 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s37106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3280,Z7649,(R u1 Z3 1)⟩,⟨Z789,Z4264,Z789,Z789⟩,⟨Z1652,Z5982,Z1652,Z1652⟩,⟨Z2600,Z6872,Z2600,Z2600⟩⟩,⟨⟨Z187,Z3470,Z7790,Z187⟩,⟨Z1021,(R Z4572 u36 36),Z1021,Z1021⟩,⟨(R Z1957 u104 104),Z6260,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2758,(R Z7013 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z491,Z3710,Z491,Z491⟩,⟨(R Z1253 u86 86),(R (R (R Z4803 u8 8) u36 36) u86 86),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u37 Z2278 37),Z6592,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2929 57),Z7262,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z668 u69 69),Z3946,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5189 u56 56),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2429,Z6755,Z2429,Z2429⟩,⟨(R u57 Z3112 57),(R (R Z7380 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z35,Z3309,Z7680,Z35⟩,⟨Z813,(R Z4340 u86 86),Z813,Z813⟩,⟨Z1752,Z6033,Z1752,Z1752⟩,⟨Z2646,Z6914,Z2646,Z2646⟩⟩,⟨⟨(R Z295 u69 69),Z3563,(R Z7812 u104 104),(R Z295 u69 69)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4640,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6324 u44 44) u108 108),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2803 u86 86),Z7031,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u27 Z531 27),Z3763,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 (R u82 Z1350 82) 94),(R (R Z4866 u8 8) u36 36),(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,⟨(R u101 Z2322 101),(R Z6624 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2946,Z7278,Z2946,Z2946⟩⟩,⟨⟨Z698,(R Z4024 u8 8),Z698,Z698⟩,⟨(R u94 Z1549 94),(R (R (R Z5469 u36 36) u56 56) u86 86),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2455,Z6774,Z2455,Z2455⟩,⟨Z3166,Z7429,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3351,(R (R Z7751 u44 44) u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z925 82),Z4416,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1817,Z6082,Z1817,Z1817⟩,⟨Z2681,Z6941,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z384 71),Z3596,Z7833,(R u71 Z384 71)⟩,⟨(R u71 Z1184 71),Z4700,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2126,Z6483,Z2126,Z2126⟩,⟨Z2840,Z7190,Z2840,Z2840⟩⟩,⟨⟨Z582,Z3820,Z582,Z582⟩,⟨(R u91 Z1390 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2356,(R (R Z6650 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u121 Z2978 121),Z7305,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u94 Z714 94),Z4100,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1584 91),(R Z5747 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2519 121),(R (R Z6822 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3201,Z7459,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3420,(R Z7771 u104 104),Z141⟩,⟨(R u91 Z980 91),Z4508,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1890 101),(R Z6204 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2700,Z6995,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z447 65),Z3644,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4757 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2166 u108 108),Z6557,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2894,Z7234,Z2894,Z2894⟩⟩,⟨⟨(R Z617 u108 108),Z3863,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1423 91),(R Z5051 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2383,Z6715,Z2383,Z2383⟩,⟨Z3074,(R Z7362 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u71 Z755 71),(R Z4176 u56 56),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R Z1630 u30 30),(R Z5843 u56 56),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2573,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2573,Z2573⟩,⟨Z3251,Z7475,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3295,Z7658,(R u1 Z8 1)⟩,⟨(R Z798 u8 8),Z4284,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5992,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2618,Z6878,Z2618,Z2618⟩⟩,⟨⟨Z191,Z3483,(R (R (R Z7798 u44 44) u104 104) u108 108),Z191⟩,⟨(R u82 Z1027 82),(R Z4584 u36 36),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u37 Z1961 37),(R (R Z6265 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7017 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z500,Z3718,Z500,Z500⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4810 u8 8) u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2933 121),(R Z7266 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z672,(R Z3988 u8 8),Z672,Z672⟩,⟨(R u94 Z1527 94),(R Z5308 u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2433,Z6759,Z2433,Z2433⟩,⟨Z3129,Z7384,Z3129,Z3129⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3313,(R (R Z7734 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z818,(R Z4360 u86 86),Z818,Z818⟩,⟨Z1762,Z6044,Z1762,Z1762⟩,⟨Z2656,Z6922,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),Z3569,(R (R Z7821 u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R Z4657 u56 56),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨(R u57 Z2067 57),Z6332,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2817,Z7036,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z548 91),Z3783,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1372 27),(R Z4874 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2335,(R (R Z6630 u44 44) u108 108),Z2335,Z2335⟩,⟨(R u57 Z2950 57),Z7282,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z702,(R (R Z4035 u8 8) u56 56),Z702,Z702⟩,⟨Z1553,(R (R Z5499 u56 56) u86 86),Z1553,Z1553⟩,⟨Z2465,Z6781,Z2465,Z2465⟩,⟨(R Z3180 u30 30),Z7444,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,Z7755,(R u1 Z92 1)⟩,⟨(R (R u82 (R Z932 u81 81) 82) u86 86),Z4448,(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,⟨Z1860,Z6088,Z1860,Z1860⟩,⟨Z2686,Z6945,Z2686,Z2686⟩⟩,⟨⟨Z391,Z3616,Z7837,Z391⟩,⟨(R u85 Z1189 85),(R Z4716 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2138 u44 44),Z6535,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2850,(R (R Z7195 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z592,Z3830,Z592,Z592⟩,⟨(R u27 Z1395 27),(R Z4917 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,Z6664,Z2367,Z2367⟩,⟨(R u121 Z2982 121),Z7337,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z719,Z4112,Z719,Z719⟩,⟨(R u91 Z1591 91),(R (R Z5770 u36 36) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2544,Z6839,Z2544,Z2544⟩,⟨Z3205,(R Z7463 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3439,(R (R Z7777 u44 44) u108 108),(R (R Z166 u8 8) u36 36)⟩,⟨Z995,Z4528,Z995,Z995⟩,⟨(R u101 Z1895 101),Z6209,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2714 37),Z6999,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z460,Z3661,Z460,Z460⟩,⟨Z1235,(R Z4762 u8 8),Z1235,Z1235⟩,⟨Z2170,Z6564,Z2170,Z2170⟩,⟨Z2903,(R Z7249 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z640,Z3871,Z640,Z640⟩,⟨(R u91 Z1427 91),(R (R Z5098 u56 56) u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2394,(R Z6723 u104 104),Z2394,Z2394⟩,⟨Z3091,Z7366,Z3091,Z3091⟩⟩,⟨⟨(R u71 Z761 71),Z4192,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u94 Z1636 94),(R Z5869 u56 56),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2579,(R Z6860 u104 104),Z2579,Z2579⟩,⟨Z3260,Z7481,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3300,(R (R Z7667 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z803 u8 8),(R Z4300 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6002 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2627,Z6902,Z2627,Z2627⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3512,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 Z1031 82),Z4604,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1995 101),Z6286,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2781,(R (R Z7021 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨Z507,Z3742,Z507,Z507⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4843 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6605 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2938 121),(R Z7270 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z678,(R Z4004 u8 8),Z678,Z678⟩,⟨(R u94 Z1533 94),Z5366,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2438,Z6763,Z2438,Z2438⟩,⟨(R u121 Z3138 121),Z7392,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z7739,(R u65 Z63 65)⟩,⟨Z822,Z4380,Z822,Z822⟩,⟨(R Z1787 u36 36),Z6066,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6927,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3575,(R (R Z7825 u44 44) u108 108),(R u71 (R Z347 u69 69) 71)⟩,⟨(R Z1173 u7 7),Z4668,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u121 Z2100 121),Z6458,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2829 u56 56),Z7179,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3792,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R Z4883 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2342,(R (R Z6636 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u57 Z2954 57),Z7290,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z706,(R Z4048 u8 8),Z706,Z706⟩,⟨(R u27 Z1560 27),(R Z5546 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6786 u44 44) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u94 Z3188 94),Z7448,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3376,Z7760,(R u65 Z116 65)⟩,⟨(R u27 Z938 27),Z4464,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6100,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2690,Z6976,Z2690,Z2690⟩⟩,⟨⟨Z406,Z3620,Z7849,Z406⟩,⟨Z1201,Z4732,Z1201,Z1201⟩,⟨Z2150,(R (R Z6542 u44 44) u108 108),Z2150,Z2150⟩,⟨Z2856,Z7199,Z2856,Z2856⟩⟩,⟨⟨Z603,Z3840,Z603,Z603⟩,⟨(R u27 Z1399 27),(R (R Z4962 u56 56) u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,Z6681,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7341,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z731,Z4128,Z731,Z731⟩,⟨(R u91 Z1598 91),(R (R Z5779 u36 36) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2555,Z6843,Z2555,Z2555⟩,⟨Z3226,(R Z7467 u104 104),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z176,Z3446,Z7782,Z176⟩,⟨Z1009,Z4544,Z1009,Z1009⟩,⟨(R u101 Z1901 101),Z6222,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),Z7003,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z478,Z3689,Z478,Z478⟩,⟨Z1245,(R Z4767 u8 8),Z1245,Z1245⟩,⟨Z2207,(R Z6572 u104 104),Z2207,Z2207⟩,⟨(R Z2909 u104 104),Z7253,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z645,Z3876,Z645,Z645⟩,⟨Z1446,(R (R Z5153 u36 36) u56 56),Z1446,Z1446⟩,⟨Z2404,Z6727,Z2404,Z2404⟩,⟨Z3100,(R Z7371 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u71 Z770 71),Z4224,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u94 Z1644 94),(R Z5922 u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u82 Z2583 82),(R (R Z6864 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3265,Z7485,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3304,(R (R Z7672 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z809,(R Z4320 u86 86),Z809,Z809⟩,⟨(R (R Z1733 u36 36) u38 38),Z6018,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2641,(R (R Z6910 u44 44) u108 108),Z2641,Z2641⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3539,(R Z7806 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨Z1035,Z4620,Z1035,Z1035⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6316,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2796,Z7025,Z2796,Z2796⟩⟩,⟨⟨Z511,Z3750,Z511,Z511⟩,⟨(R (R Z1332 u18 18) u30 30),(R (R Z4861 u8 8) u36 36),(R (R Z1332 u18 18) u30 30),(R (R Z1332 u18 18) u30 30)⟩,⟨(R u101 Z2313 101),(R Z6612 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2942 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z686,(R Z4016 u8 8),Z686,Z686⟩,⟨(R u94 Z1542 94),(R Z5379 u36 36),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2445,Z6770,Z2445,Z2445⟩,⟨(R u121 Z3150 121),Z7424,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3331,(R Z7746 u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨Z827,Z4400,Z827,Z827⟩,⟨Z1812,(R (R Z6073 u44 44) u108 108),Z1812,Z1812⟩,⟨Z2677,Z6936,Z2677,Z2677⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3589,(R (R Z7829 u44 44) u108 108),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u85 Z1178 85),Z4684,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2112,Z6472,Z2112,Z2112⟩,⟨Z2834,Z7183,Z2834,Z2834⟩⟩,⟨⟨Z567,Z3811,Z567,Z567⟩,⟨(R u91 Z1385 91),(R Z4891 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),(R (R Z6644 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2974 121),(R Z7299 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z710,Z4080,Z710,Z710⟩,⟨(R u27 Z1570 27),(R Z5689 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2490 57),Z6790,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u94 Z3197 94),Z7452,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3412,Z7764,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z954 27),Z4480,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1881 37),Z6196,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2695,Z6981,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z434 65),Z3637,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1212,(R (R Z4747 u8 8) u56 56),Z1212,Z1212⟩,⟨Z2162,Z6551,Z2162,Z2162⟩,⟨Z2887,Z7229,Z2887,Z2887⟩⟩,⟨⟨(R Z613 u108 108),Z3859,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1403 27),(R Z5019 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,Z6694,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7357,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z751,Z4148,Z751,Z751⟩,⟨Z1626,(R Z5807 u56 56),Z1626,Z1626⟩,⟨(R Z2565 u18 18),Z6850,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3239,(R (R Z7471 u44 44) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z182,Z3462,Z7786,Z182⟩,⟨Z1014,(R Z4560 u36 36),Z1014,Z1014⟩,⟨(R u101 Z1938 101),Z6233,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7008,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z484,Z3694,Z484,Z484⟩,⟨(R Z1249 u86 86),(R Z4781 u8 8),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R Z2220 u108 108),Z6585,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2917 57),(R Z7257 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z654,Z3882,Z654,Z654⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5174 u56 56),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2415,Z6748,Z2415,Z2415⟩,⟨Z3105,(R Z7376 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z780,Z4244,Z780,Z780⟩,⟨(R u94 Z1648 94),Z5956,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u82 Z2587 82),(R (R Z6868 u44 44) u108 108),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3271,(R (R Z7645 u44 44) u108 108),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3283,Z7650,(R u1 Z4 1)⟩,⟨Z790,Z4268,Z790,Z790⟩,⟨Z1657,Z5989,Z1657,Z1657⟩,⟨Z2606,Z6873,Z2606,Z2606⟩⟩,⟨⟨Z188,Z3472,Z7792,Z188⟩,⟨Z1022,(R (R Z4573 u36 36) u56 56),Z1022,Z1022⟩,⟨Z1958,(R Z6261 u104 104),Z1958,Z1958⟩,⟨Z2760,(R Z7014 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z495,Z3712,Z495,Z495⟩,⟨Z1254,(R (R Z4804 u8 8) u86 86),Z1254,Z1254⟩,⟨(R u37 Z2281 37),Z6594,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2930 121),Z7263,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z3976 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1483 94),Z5192,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2430,(R Z6756 u104 104),Z2430,Z2430⟩,⟨(R u57 Z3117 57),(R (R Z7381 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3310,Z7682,(R u1 Z36 1)⟩,⟨Z815,(R Z4352 u86 86),Z815,Z815⟩,⟨Z1759,Z6034,Z1759,Z1759⟩,⟨Z2647,Z6915,Z2647,Z2647⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3564,(R (R Z7818 u44 44) u108 108),(R (R Z296 u69 69) u86 86)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z4644,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6325,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2804 u86 86),Z7032,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u91 Z541 91),Z3775,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 (R u82 Z1351 82) 94),(R (R Z4867 u8 8) u36 36),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨Z2325,(R Z6626 u104 104),Z2325,Z2325⟩,⟨(R u57 Z2947 57),Z7279,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z699,(R Z4028 u8 8),Z699,Z699⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5477 u56 56) u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2458 u44 44),Z6775,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3172,Z7430,Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z88,Z3352,(R (R Z7752 u44 44) u108 108),Z88⟩,⟨(R u82 Z929 82),Z4428,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1847,Z6084,Z1847,Z1847⟩,⟨Z2683,Z6942,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z385 71),Z3613,Z7834,(R u71 Z385 71)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z4704,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2134,Z6488,Z2134,Z2134⟩,⟨Z2841,Z7192,Z2841,Z2841⟩⟩,⟨⟨(R Z588 u44 44),Z3823,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1391 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2358,(R (R Z6652 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u121 Z2979 121),Z7333,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z715,Z4104,Z715,Z715⟩,⟨(R u91 Z1585 91),(R Z5748 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z6823,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u94 Z3202 94),Z7460,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3432,(R Z7772 u104 104),(R Z162 u8 8)⟩,⟨(R u91 Z982 91),(R Z4516 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1891 101),(R (R Z6205 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2703 37),Z6996,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3645,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1232,(R (R Z4758 u8 8) u36 36),Z1232,Z1232⟩,⟨(R Z2167 u108 108),Z6558,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2896,Z7235,Z2896,Z2896⟩⟩,⟨⟨Z618,Z3864,Z618,Z618⟩,⟨(R u91 Z1424 91),(R Z5052 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,Z6716,Z2388,Z2388⟩,⟨(R Z3075 u44 44),(R (R Z7363 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u71 Z758 71),Z4180,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1631,(R Z5847 u56 56),Z1631,Z1631⟩,⟨(R u82 Z2574 82),(R Z6857 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3257,Z7476,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3297,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u1 Z9 1)⟩,⟨(R Z799 u8 8),Z4288,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5994,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2621,Z6879,Z2621,Z2621⟩⟩,⟨⟨Z192,Z3486,(R (R (R Z7799 u44 44) u104 104) u108 108),Z192⟩,⟨(R u82 Z1028 82),(R Z4588 u36 36),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u37 Z1969 37),Z6269,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7018 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z501,Z3719,Z501,Z501⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4811 u8 8) u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2934 121),(R Z7267 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z673,(R (R Z3992 u8 8) u86 86),Z673,Z673⟩,⟨(R u94 Z1529 94),(R Z5309 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2434,Z6760,Z2434,Z2434⟩,⟨(R u121 Z3132 121),Z7385,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3314,Z7735,(R u1 Z42 1)⟩,⟨Z819,(R Z4364 u86 86),Z819,Z819⟩,⟨Z1763,Z6054,Z1763,Z1763⟩,⟨Z2662,Z6923,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z332 71),Z3570,(R (R Z7822 u44 44) u108 108),(R u71 Z332 71)⟩,⟨Z1148,(R Z4659 u56 56),Z1148,Z1148⟩,⟨(R u57 Z2070 57),Z6338,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2821,Z7173,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z550 91),Z3784,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),(R Z4876 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2336,(R (R Z6632 u44 44) u108 108),Z2336,Z2336⟩,⟨(R u57 Z2951 57),Z7285,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4036 u8 8) u56 56),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1554 27),(R (R Z5503 u56 56) u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2471,Z6783,Z2471,Z2471⟩,⟨(R Z3181 u30 30),(R Z7445 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3372,Z7756,(R u1 Z103 1)⟩,⟨(R u82 (R Z933 u81 81) 82),Z4452,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6090,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2687,Z6972,Z2687,Z2687⟩⟩,⟨⟨Z393,Z3617,Z7840,Z393⟩,⟨(R u85 (R u71 Z1190 71) 85),(R Z4720 u56 56),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R Z2140 u44 44),Z6536,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2853,Z7196,Z2853,Z2853⟩⟩,⟨⟨Z593,Z3833,Z593,Z593⟩,⟨(R u27 Z1396 27),(R Z4933 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,Z6665,Z2368,Z2368⟩,⟨Z2998,Z7338,Z2998,Z2998⟩⟩,⟨⟨Z724,Z4116,Z724,Z724⟩,⟨(R u91 Z1592 91),(R Z5774 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2547,(R Z6840 u104 104),Z2547,Z2547⟩,⟨Z3211,(R Z7464 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3441,(R (R Z7779 u44 44) u108 108),(R (R Z167 u8 8) u36 36)⟩,⟨Z999,Z4532,Z999,Z999⟩,⟨(R u101 Z1896 101),Z6211,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2722 u21 21),Z7000,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z471,Z3663,Z471,Z471⟩,⟨Z1236,(R (R Z4764 u8 8) u56 56),Z1236,Z1236⟩,⟨Z2181,(R Z6569 u104 104),Z2181,Z2181⟩,⟨(R Z2906 u104 104),(R (R Z7250 u44 44) u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z642,Z3873,Z642,Z642⟩,⟨(R u91 Z1428 91),Z5108,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2395,(R (R Z6724 u44 44) u108 108),Z2395,Z2395⟩,⟨Z3093,Z7367,Z3093,Z3093⟩⟩,⟨⟨(R u71 Z764 71),(R Z4196 u86 86),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1641,(R Z5870 u56 56),Z1641,Z1641⟩,⟨(R u82 Z2580 82),(R Z6861 u104 104),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3262,Z7482,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3301,(R (R Z7668 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z805,Z4304,Z805,Z805⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6008,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2630,Z6905,Z2630,Z2630⟩⟩,⟨⟨Z247,Z3514,(R Z7803 u104 104),Z247⟩,⟨Z1032,(R Z4608 u56 56),Z1032,Z1032⟩,⟨(R u101 Z1996 101),Z6288,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2784,Z7022,Z2784,Z2784⟩⟩,⟨⟨Z508,Z3743,Z508,Z508⟩,⟨Z1307,(R Z4846 u8 8),Z1307,Z1307⟩,⟨(R u101 Z2307 101),(R Z6606 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2939 121),(R Z7271 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z680,(R Z4008 u8 8),Z680,Z680⟩,⟨(R u94 Z1536 94),(R Z5376 u36 36),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2439,Z6764,Z2439,Z2439⟩,⟨(R u121 Z3142 121),Z7393,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3319,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨Z823,(R Z4384 u36 36),Z823,Z823⟩,⟨(R Z1788 u36 36),Z6067,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2674,Z6928,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3577,(R (R Z7826 u44 44) u108 108),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u85 Z1175 85),Z4672,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2102 121),Z6460,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2830 u56 56),(R Z7180 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3799,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,(R (R Z6637 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u57 Z2955 57),Z7295,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4052,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1564 27),(R Z5568 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2485 u104 104),Z6787,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u94 Z3193 94),Z7449,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,Z7761,(R u65 Z117 65)⟩,⟨(R u27 Z941 27),Z4468,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6173,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2691,Z6977,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z411 1),Z3632,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1202,(R Z4733 u8 8),Z1202,Z1202⟩,⟨Z2152,(R (R Z6544 u44 44) u108 108),Z2152,Z2152⟩,⟨Z2857,Z7200,Z2857,Z2857⟩⟩,⟨⟨Z605,Z3841,Z605,Z605⟩,⟨(R u27 Z1400 27),Z4990,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,Z6684,Z2376,Z2376⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7353,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z745 u7 7),(R Z4132 u86 86),(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1606,(R Z5780 u36 36),Z1606,Z1606⟩,⟨Z2558,Z6844,Z2558,Z2558⟩,⟨Z3231,(R (R Z7468 u44 44) u108 108),Z3231,Z3231⟩⟩⟩,⟨⟨⟨Z177,Z3449,Z7783,Z177⟩,⟨(R Z1010 u18 18),Z4548,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6224,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7004,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z480,Z3690,Z480,Z480⟩,⟨Z1246,(R Z4776 u8 8),Z1246,Z1246⟩,⟨Z2214,(R (R Z6574 u44 44) u108 108),Z2214,Z2214⟩,⟨(R Z2910 u104 104),Z7254,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z647,Z3879,Z647,Z647⟩,⟨Z1447,(R Z5161 u56 56),Z1447,Z1447⟩,⟨Z2406,Z6728,Z2406,Z2406⟩,⟨(R Z3101 u108 108),(R Z7372 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z773,Z4228,Z773,Z773⟩,⟨(R u94 Z1645 94),Z5953,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2584,(R (R Z6865 u44 44) u108 108),Z2584,Z2584⟩,⟨Z3267,Z7486,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3305,Z7673,(R u65 Z27 65)⟩,⟨Z810,(R Z4328 u86 86),Z810,Z810⟩,⟨(R (R Z1734 u36 36) u38 38),Z6020,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2642,Z6911,Z2642,Z2642⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3540,(R Z7807 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z1040,Z4624,Z1040,Z1040⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z6318 u104 104),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2800,Z7027,Z2800,Z2800⟩⟩,⟨⟨Z512,Z3754,Z512,Z512⟩,⟨(R u94 (R u82 Z1344 82) 94),(R (R Z4863 u8 8) u36 36),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨(R u101 Z2316 101),(R Z6614 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2943 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z689,(R Z4020 u8 8),Z689,Z689⟩,⟨(R u94 Z1545 94),(R Z5399 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2449,(R Z6771 u104 104),Z2449,Z2449⟩,⟨Z3155,(R Z7426 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,(R (R Z7748 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z828,Z4404,Z828,Z828⟩,⟨Z1813,(R (R Z6074 u44 44) u108 108),Z1813,Z1813⟩,⟨Z2678,(R Z6938 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z380 71),Z3591,(R (R Z7830 u44 44) u108 108),(R u71 Z380 71)⟩,⟨(R u71 Z1180 71),Z4688,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2117,Z6478,Z2117,Z2117⟩,⟨Z2836,Z7184,Z2836,Z2836⟩⟩,⟨⟨Z570,Z3813,Z570,Z570⟩,⟨(R u91 Z1387 91),(R Z4892 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),(R (R Z6645 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2975 121),(R (R Z7300 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4084 u36 36),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1571 27),(R Z5712 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2493 57),Z6791,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3198,(R Z7453 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3413,Z7766,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z967 91),Z4488,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),Z6200,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2696,Z6992,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z437 65),Z3639,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4752 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2163,Z6552,Z2163,Z2163⟩,⟨Z2889,(R (R Z7231 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R Z614 u108 108),Z3860,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1404 27),(R Z5038 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,Z6696,Z2380,Z2380⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7358,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4152 u36 36),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R Z1627 u30 30),(R Z5812 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2568,Z6851,Z2568,Z2568⟩,⟨Z3240,(R (R Z7472 u44 44) u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z184,Z3463,Z7787,Z184⟩,⟨(R u82 Z1016 82),(R Z4561 u36 36),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1939 101),Z6245,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z485,Z3696,Z485,Z485⟩,⟨(R Z1250 u86 86),(R Z4782 u8 8),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R Z2221 u108 108),Z6587,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2923 57),(R (R Z7258 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z656,Z3883,Z656,Z656⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5177,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2418,Z6749,Z2418,Z2418⟩,⟨(R u57 Z3106 57),(R (R Z7377 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z783,Z4248,Z783,Z783⟩,⟨Z1649,Z5961,Z1649,Z1649⟩,⟨Z2588,Z6869,Z2588,Z2588⟩,⟨Z3274,Z7646,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3292,(R (R Z7653 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z793,Z4272,Z793,Z793⟩,⟨Z1659,Z5990,Z1659,Z1659⟩,⟨Z2613,Z6875,Z2613,Z2613⟩⟩,⟨⟨Z189,Z3475,Z7796,Z189⟩,⟨Z1025,(R (R Z4576 u36 36) u56 56),Z1025,Z1025⟩,⟨(R u37 Z1959 37),(R Z6262 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2762,(R Z7015 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z498,Z3713,Z498,Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4806 u8 8) u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2284 37),Z6596,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2931 121),Z7264,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z3980 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1487 85),(R (R Z5273 u36 36) u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2431,(R (R Z6757 u44 44) u108 108),Z2431,Z2431⟩,⟨(R u57 Z3118 57),(R (R Z7382 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3311,Z7685,(R u1 Z37 1)⟩,⟨Z816,(R (R Z4355 u56 56) u86 86),Z816,Z816⟩,⟨Z1760,Z6035,Z1760,Z1760⟩,⟨Z2649,Z6917,Z2649,Z2649⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3566,(R (R Z7819 u44 44) u108 108),(R (R Z297 u69 69) u86 86)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4652,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6329,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2805 u86 86),Z7033,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u91 Z544 91),Z3776,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1352 94),(R Z4869 u8 8),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2329,(R Z6628 u104 104),Z2329,Z2329⟩,⟨(R u57 Z2948 57),Z7280,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u94 Z700 94),(R Z4032 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5484 u56 56) u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R Z2461 u44 44),Z6776,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3175,Z7431,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R (R Z7753 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R (R u82 (R Z930 u81 81) 82) u86 86),(R Z4432 u36 36),(R (R u82 (R Z930 u81 81) 82) u86 86),(R (R u82 (R Z930 u81 81) 82) u86 86)⟩,⟨Z1848,Z6085,Z1848,Z1848⟩,⟨Z2684,Z6943,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z387 71),Z3614,Z7835,(R u71 Z387 71)⟩,⟨(R u85 Z1187 85),Z4708,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2135,Z6533,Z2135,Z2135⟩,⟨Z2842,Z7193,Z2842,Z2842⟩⟩,⟨⟨(R Z589 u44 44),Z3824,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1392 91),Z4905,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2362,Z6658,Z2362,Z2362⟩,⟨(R u121 Z2980 121),Z7334,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4107 u56 56),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1586 91),(R Z5749 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2537 u81 81),Z6825,(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨(R u94 Z3203 94),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3433,(R Z7774 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z985 u81 81),Z4520,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1892 101),(R (R Z6206 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2708 37),Z6997,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z455,Z3649,Z455,Z455⟩,⟨Z1233,(R Z4759 u8 8),Z1233,Z1233⟩,⟨Z2168,Z6559,Z2168,Z2168⟩,⟨Z2898,Z7236,Z2898,Z2898⟩⟩,⟨⟨Z621,Z3866,Z621,Z621⟩,⟨(R u91 Z1425 91),(R Z5053 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z6721,Z2389,Z2389⟩,⟨(R Z3076 u44 44),Z7364,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u71 Z759 71),Z4184,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R Z1632 u30 30),(R Z5848 u56 56),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u82 Z2577 82),(R Z6858 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3258,Z7477,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3298,(R Z7662 u104 104),(R u1 Z11 1)⟩,⟨(R Z801 u8 8),Z4292,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5998 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2623,Z6881,Z2623,Z2623⟩⟩,⟨⟨Z193,Z3508,(R (R (R Z7800 u44 44) u104 104) u108 108),Z193⟩,⟨(R u82 Z1029 82),Z4596,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1970 37),Z6276,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7019 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z504,Z3721,Z504,Z504⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4834 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2294 37),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2936 121),(R Z7268 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z675,(R Z3996 u8 8),Z675,Z675⟩,⟨(R u94 Z1530 94),(R (R Z5323 u56 56) u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2435,Z6761,Z2435,Z2435⟩,⟨(R u121 Z3136 121),Z7386,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3315,Z7736,(R u1 Z44 1)⟩,⟨Z820,(R Z4368 u86 86),Z820,Z820⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z6925 u44 44) u108 108),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z334 71),Z3572,(R (R Z7823 u44 44) u108 108),(R u71 Z334 71)⟩,⟨Z1157,(R Z4660 u56 56),Z1157,Z1157⟩,⟨(R u121 Z2093 121),Z6454,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,Z7176,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z554 91),Z3786,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),(R Z4877 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2339,(R (R Z6634 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u57 Z2952 57),Z7287,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z704,(R Z4040 u8 8),Z704,Z704⟩,⟨(R u27 Z1558 27),Z5535,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2477,Z6784,Z2477,Z2477⟩,⟨(R Z3183 u30 30),(R (R Z7446 u44 44) u108 108),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3373,Z7757,(R u1 Z104 1)⟩,⟨(R (R u82 (R Z934 u81 81) 82) u86 86),(R Z4456 u56 56),(R (R u82 (R Z934 u81 81) 82) u86 86),(R (R u82 (R Z934 u81 81) 82) u86 86)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6094,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2688,Z6973,Z2688,Z2688⟩⟩,⟨⟨Z396,Z3618,Z7841,Z396⟩,⟨(R u71 Z1193 71),Z4724,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2141 u44 44),(R Z6538 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2854,Z7197,Z2854,Z2854⟩⟩,⟨⟨Z596,Z3835,Z596,Z596⟩,⟨(R u27 Z1397 27),(R Z4948 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2369,Z6668,Z2369,Z2369⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7339,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z727,Z4120,Z727,Z727⟩,⟨(R u91 Z1596 91),(R Z5776 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2552,(R (R Z6841 u44 44) u108 108),Z2552,Z2552⟩,⟨Z3219,(R Z7465 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z172,Z3443,(R (R Z7780 u44 44) u108 108),Z172⟩,⟨Z1007,Z4536,Z1007,Z1007⟩,⟨(R u101 Z1898 101),Z6218,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2729 101),(R Z7001 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z472,Z3665,Z472,Z472⟩,⟨Z1237,(R Z4765 u8 8),Z1237,Z1237⟩,⟨(R Z2193 u44 44),(R Z6570 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2907,Z7251,Z2907,Z2907⟩⟩,⟨⟨Z643,Z3874,Z643,Z643⟩,⟨(R u91 Z1429 91),Z5113,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,⟨Z3096,Z7368,Z3096,Z3096⟩⟩,⟨⟨(R u71 Z765 71),Z4212,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1642,(R Z5871 u56 56),Z1642,Z1642⟩,⟨Z2581,(R Z6862 u104 104),Z2581,Z2581⟩,⟨Z3263,Z7483,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,(R (R Z7670 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z807,Z4308,Z807,Z807⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6014,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2632,Z6907,Z2632,Z2632⟩⟩,⟨⟨Z264,Z3527,(R Z7804 u104 104),Z264⟩,⟨Z1033,Z4612,Z1033,Z1033⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6310,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2790,Z7023,Z2790,Z2790⟩⟩,⟨⟨Z509,Z3746,Z509,Z509⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z4847 u8 8),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u101 Z2310 101),(R Z6608 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2940 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z682,(R (R Z4009 u8 8) u36 36),Z682,Z682⟩,⟨(R u94 Z1538 94),(R Z5377 u36 36),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2443,Z6767,Z2443,Z2443⟩,⟨(R u121 Z3143 121),Z7395,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3322,(R Z7743 u104 104),(R u65 Z65 65)⟩,⟨Z824,Z4388,Z824,Z824⟩,⟨Z1799,Z6068,Z1799,Z1799⟩,⟨Z2675,Z6930,Z2675,Z2675⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3578,(R (R Z7827 u44 44) u108 108),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u85 Z1176 85),Z4676,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2106 121),(R (R Z6466 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2831 u56 56),(R (R Z7181 u44 44) u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z560,Z3809,Z560,Z560⟩,⟨(R u91 Z1383 91),(R Z4887 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,(R (R Z6638 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u57 Z2956 57),Z7297,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z708,Z4056,Z708,Z708⟩,⟨(R u27 Z1565 27),(R Z5634 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6788,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u94 Z3194 94),Z7450,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3380,Z7762,(R u65 Z118 65)⟩,⟨(R u27 Z945 27),Z4472,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),Z6176,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2692,Z6979,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z424 1),Z3633,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1203,(R (R Z4741 u8 8) u36 36),Z1203,Z1203⟩,⟨Z2160,Z6548,Z2160,Z2160⟩,⟨Z2858,Z7201,Z2858,Z2858⟩⟩,⟨⟨Z608,Z3854,Z608,Z608⟩,⟨(R u27 Z1401 27),(R Z5008 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,Z6688,Z2377,Z2377⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7355 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z747,Z4140,Z747,Z747⟩,⟨Z1614,(R (R Z5783 u36 36) u56 56),Z1614,Z1614⟩,⟨Z2562,Z6846,Z2562,Z2562⟩,⟨Z3233,(R (R Z7469 u44 44) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z178,Z3456,Z7784,Z178⟩,⟨(R Z1011 u18 18),Z4552,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1936 101),Z6228,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2738 101),Z7006,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z481,Z3691,Z481,Z481⟩,⟨Z1247,(R Z4777 u8 8),Z1247,Z1247⟩,⟨(R Z2217 u108 108),(R (R Z6576 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2911 u104 104),Z7255,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z648,Z3880,Z648,Z648⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5168 u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2407,Z6729,Z2407,Z2407⟩,⟨(R Z3102 u108 108),(R Z7373 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z777,Z4232,Z777,Z777⟩,⟨(R u94 Z1646 94),Z5954,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u82 Z2585 82),(R (R Z6866 u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3268,Z7488,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3307,Z7676,(R u65 Z32 65)⟩,⟨Z811,(R (R Z4332 u36 36) u86 86),Z811,Z811⟩,⟨(R (R Z1735 u36 36) u38 38),Z6022,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2644,Z6912,Z2644,Z2644⟩⟩,⟨⟨(R Z272 u38 38),Z3546,(R Z7810 u104 104),(R Z272 u38 38)⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),Z4632,(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6320 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2801 u86 86),Z7029,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u27 Z518 27),Z3756,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 Z1347 82),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u101 Z2317 101),(R Z6616 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2944 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4021 u8 8),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5439 u56 56) u86 86),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2450,(R (R Z6772 u44 44) u108 108),Z2450,Z2450⟩,⟨Z3158,(R (R Z7427 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3339,(R (R Z7749 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z852 u18 18) u21 21),(R Z4408 u56 56),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1814,(R (R Z6076 u44 44) u108 108),Z1814,Z1814⟩,⟨Z2679,(R (R Z6939 u44 44) u108 108),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z381 71),Z3593,(R (R Z7831 u44 44) u108 108),(R u71 Z381 71)⟩,⟨Z1181,Z4692,Z1181,Z1181⟩,⟨Z2122,Z6480,Z2122,Z2122⟩,⟨Z2837,Z7185,Z2837,Z2837⟩⟩,⟨⟨Z576,Z3816,Z576,Z576⟩,⟨(R u91 Z1388 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),(R (R Z6646 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2976 121),Z7301,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z712,Z4088,Z712,Z712⟩,⟨(R u27 Z1572 27),(R Z5734 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2503 57),Z6792,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R u94 Z3199 94),(R (R Z7454 u44 44) u108 108),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3415,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u65 Z129 65)⟩,⟨(R u91 Z971 91),(R Z4500 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6201 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2697,(R Z6993 u104 104),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z441 65),Z3641,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4753 u8 8) u86 86),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2164 u108 108),Z6554,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2890,Z7232,Z2890,Z2890⟩⟩,⟨⟨(R Z615 u108 108),Z3861,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1421 91),(R Z5043 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,Z6704,Z2381,Z2381⟩,⟨Z3052,Z7359,Z3052,Z3052⟩⟩,⟨⟨Z753,Z4156,Z753,Z753⟩,⟨(R Z1628 u30 30),(R Z5819 u56 56),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2570,Z6853,Z2570,Z2570⟩,⟨Z3245,(R (R Z7473 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z185,Z3465,Z7788,Z185⟩,⟨(R u82 Z1018 82),(R Z4564 u36 36),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1940 101),Z6254,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7010 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z488,Z3707,Z488,Z488⟩,⟨(R Z1251 u86 86),(R Z4783 u8 8),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨Z2222,Z6588,Z2222,Z2222⟩,⟨(R u57 Z2924 57),Z7259,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z665 u69 69),Z3886,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1476 94),(R Z5187 u56 56),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2421,Z6752,Z2421,Z2421⟩,⟨(R u57 Z3110 57),(R (R Z7378 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z784,(R Z4256 u86 86),Z784,Z784⟩,⟨Z1650,Z5962,Z1650,Z1650⟩,⟨Z2594,Z6870,Z2594,Z2594⟩,⟨Z3276,Z7647,Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3293,Z7655,(R u1 Z7 1)⟩,⟨Z796,(R Z4276 u36 36),Z796,Z796⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5991,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2616,Z6876,Z2616,Z2616⟩⟩,⟨⟨Z190,Z3477,(R (R (R Z7797 u44 44) u104 104) u108 108),Z190⟩,⟨(R u82 Z1026 82),(R Z4580 u36 36),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 Z1960 37),(R Z6264 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2771,(R (R Z7016 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z499,Z3716,Z499,Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4809 u8 8) u56 56) u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z6600,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2932 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,(R Z3984 u8 8),Z671,Z671⟩,⟨(R u85 Z1493 85),(R Z5294 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2432,Z6758,Z2432,Z2432⟩,⟨(R u57 Z3123 57),Z7383,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3312,(R Z7733 u104 104),(R u1 Z39 1)⟩,⟨Z817,(R (R Z4356 u56 56) u86 86),Z817,Z817⟩,⟨Z1761,Z6036,Z1761,Z1761⟩,⟨Z2651,Z6920,Z2651,Z2651⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3568,(R (R Z7820 u44 44) u108 108),(R (R Z298 u69 69) u86 86)⟩,⟨Z1111,Z4656,Z1111,Z1111⟩,⟨Z2064,Z6330,Z2064,Z2064⟩,⟨Z2806,Z7034,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z546 91),Z3780,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1363 27),(R Z4870 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2330,(R (R Z6629 u44 44) u108 108),Z2330,Z2330⟩,⟨(R u57 Z2949 57),Z7281,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z701,(R (R Z4033 u8 8) u56 56),Z701,Z701⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5490 u56 56) u86 86),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2464,Z6777,Z2464,Z2464⟩,⟨Z3179,Z7432,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3355,Z7754,(R u1 Z91 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u86 86),Z4436,(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨Z1854,Z6086,Z1854,Z1854⟩,⟨Z2685,Z6944,Z2685,Z2685⟩⟩,⟨⟨Z390,Z3615,Z7836,Z390⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z4712 u56 56),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨Z2845,(R Z7194 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R Z590 u44 44),Z3825,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1393 91),Z4907,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2366,Z6660,Z2366,Z2366⟩,⟨(R u121 Z2981 121),(R (R Z7336 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4108 u56 56),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1590 91),(R (R Z5764 u36 36) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z6827,Z2541,Z2541⟩,⟨(R u94 Z3204 94),(R Z7462 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3437,(R (R Z7776 u44 44) u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨Z989,Z4524,Z989,Z989⟩,⟨(R u101 Z1894 101),(R (R Z6208 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2712 37),Z6998,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z459,Z3651,Z459,Z459⟩,⟨Z1234,(R Z4761 u8 8),Z1234,Z1234⟩,⟨(R Z2169 u108 108),Z6562,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2900,Z7248,Z2900,Z2900⟩⟩,⟨⟨Z639,Z3868,Z639,Z639⟩,⟨(R u91 Z1426 91),(R Z5063 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z6722,Z2392,Z2392⟩,⟨Z3089,Z7365,Z3089,Z3089⟩⟩,⟨⟨Z760,Z4188,Z760,Z760⟩,⟨(R u94 Z1635 94),(R Z5849 u56 56),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2578,(R Z6859 u104 104),Z2578,Z2578⟩,⟨Z3259,Z7478,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3299,(R Z7665 u104 104),(R u1 Z16 1)⟩,⟨(R Z802 u8 8),Z4296,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6000 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2626,Z6901,Z2626,Z2626⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3509,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u82 Z1030 82),Z4600,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1972 37),Z6285,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7020 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z506,Z3722,Z506,Z506⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4842 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2296 37),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2937 121),(R Z7269 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z676,(R Z4000 u8 8),Z676,Z676⟩,⟨(R u94 Z1532 94),Z5333,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2437,Z6762,Z2437,Z2437⟩,⟨(R u121 Z3137 121),Z7390,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3316,Z7737,(R u65 Z62 65)⟩,⟨Z821,Z4372,Z821,Z821⟩,⟨(R Z1786 u36 36),Z6064,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6926,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z336 71),Z3574,(R (R Z7824 u44 44) u108 108),(R u71 Z336 71)⟩,⟨(R (R Z1169 u7 7) u21 21),Z4664,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u121 Z2096 121),Z6456,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2827 u56 56),Z7178,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3789,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z4882 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,(R (R Z6635 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u57 Z2953 57),Z7288,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4044 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1559 27),(R Z5545 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6785 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3186,Z7447,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,Z7759,(R u71 (R u65 Z115 65) 71)⟩,⟨Z936,Z4460,Z936,Z936⟩,⟨(R Z1867 u104 104),Z6096,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2689,(R (R Z6975 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R Z405 u104 104),Z3619,Z7846,(R Z405 u104 104)⟩,⟨(R u71 Z1194 71),Z4728,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2148,(R Z6540 u104 104),Z2148,Z2148⟩,⟨Z2855,Z7198,Z2855,Z2855⟩⟩,⟨⟨Z602,Z3839,Z602,Z602⟩,⟨(R u27 Z1398 27),(R (R Z4956 u36 36) u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z6672,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7340,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z728,Z4124,Z728,Z728⟩,⟨(R u91 Z1597 91),(R Z5778 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2553,Z6842,Z2553,Z2553⟩,⟨Z3220,(R Z7466 u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z175,Z3445,(R (R Z7781 u44 44) u108 108),Z175⟩,⟨Z1008,(R Z4540 u56 56),Z1008,Z1008⟩,⟨(R u101 Z1899 101),Z6220,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2732 101),(R (R Z7002 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z475,Z3666,Z475,Z475⟩,⟨Z1244,(R Z4766 u8 8),Z1244,Z1244⟩,⟨(R Z2194 u44 44),(R Z6571 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z2908 u104 104),Z7252,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z644,Z3875,Z644,Z644⟩,⟨(R u91 Z1430 91),Z5120,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,Z6726,Z2403,Z2403⟩,⟨(R Z3099 u108 108),(R (R (R Z7370 u44 44) u104 104) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u71 Z768 71),(R Z4216 u36 36),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u94 Z1643 94),Z5890,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u82 Z2582 82),(R (R Z6863 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3264,Z7484,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3303,(R (R Z7671 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z808,Z4312,Z808,Z808⟩,⟨Z1712,Z6016,Z1712,Z1712⟩,⟨Z2639,Z6908,Z2639,Z2639⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3538,(R Z7805 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨Z1034,Z4616,Z1034,Z1034⟩,⟨(R u101 Z1998 101),Z6312,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2793,Z7024,Z2793,Z2793⟩⟩,⟨⟨Z510,Z3749,Z510,Z510⟩,⟨(R Z1330 u30 30),(R (R Z4855 u8 8) u56 56),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2311 101),(R Z6610 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2941 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z684,(R (R Z4012 u8 8) u36 36),Z684,Z684⟩,⟨(R u94 Z1539 94),(R (R Z5378 u36 36) u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2444,Z6769,Z2444,Z2444⟩,⟨(R u121 Z3144 121),Z7397,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3326,(R Z7744 u104 104),(R u65 Z66 65)⟩,⟨Z826,Z4396,Z826,Z826⟩,⟨Z1811,(R Z6070 u104 104),Z1811,Z1811⟩,⟨Z2676,Z6934,Z2676,Z2676⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3579,(R (R Z7828 u44 44) u108 108),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z4680 u56 56),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u121 Z2109 121),(R (R Z6468 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2833,Z7182,Z2833,Z2833⟩⟩,⟨⟨Z565,Z3810,Z565,Z565⟩,⟨(R u91 Z1384 91),(R Z4888 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),(R (R Z6642 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2973 121),Z7298,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u94 Z709 94),Z4072,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1566 27),(R Z5649 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6789,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3195,Z7451,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3401,Z7763,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z951 27),(R Z4476 u36 36),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1880 37),Z6194,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2693,Z6980,Z2693,Z2693⟩⟩,⟨⟨Z429,Z3635,Z429,Z429⟩,⟨Z1206,(R Z4744 u8 8),Z1206,Z1206⟩,⟨Z2161,Z6549,Z2161,Z2161⟩,⟨Z2886,Z7228,Z2886,Z2886⟩⟩,⟨⟨Z612,Z3858,Z612,Z612⟩,⟨(R u27 Z1402 27),(R (R Z5017 u36 36) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,Z6692,Z2378,Z2378⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7356,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z749 u7 7),Z4144,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1625,(R (R Z5785 u36 36) u56 56),Z1625,Z1625⟩,⟨(R Z2563 u18 18),(R (R Z6849 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3234,(R (R Z7470 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z181,Z3460,Z7785,Z181⟩,⟨(R Z1013 u18 18),(R Z4556 u36 36),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1937 101),Z6232,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2740 101),Z7007,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z482,Z3692,Z482,Z482⟩,⟨(R Z1248 u86 86),(R Z4778 u8 8),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R Z2219 u108 108),Z6580,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2915 57),Z7256,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z650,Z3881,Z650,Z650⟩,⟨(R Z1470 u30 30),Z5173,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2414,Z6730,Z2414,Z2414⟩,⟨(R Z3103 u108 108),(R Z7375 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z778,(R Z4240 u56 56),Z778,Z778⟩,⟨(R u94 Z1647 94),Z5955,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u82 Z2586 82),(R (R Z6867 u44 44) u108 108),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3270,(R Z7644 u104 104),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3308,Z7679,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z812,(R Z4336 u86 86),Z812,Z812⟩,⟨(R Z1737 u38 38),Z6024,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2645,Z6913,Z2645,Z2645⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3550,(R Z7811 u104 104),(R (R Z294 u69 69) u86 86)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R Z4636 u56 56),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6322 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2802 u86 86),Z7030,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u27 Z522 27),Z3762,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u82 Z1348 82),(R (R Z4865 u8 8) u36 36),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u101 Z2320 101),(R Z6620 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2945 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4023 u8 8),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5468 u36 36) u86 86),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2451,Z6773,Z2451,Z2451⟩,⟨Z3160,Z7428,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3341,(R (R Z7750 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u82 Z924 82),Z4412,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1815,Z6080,Z1815,Z1815⟩,⟨Z2680,Z6940,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z382 71),Z3595,(R (R Z7832 u44 44) u108 108),(R u71 Z382 71)⟩,⟨(R u71 Z1182 71),(R Z4696 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2124,Z6481,Z2124,Z2124⟩,⟨Z2839,Z7186,Z2839,Z2839⟩⟩,⟨⟨Z579,Z3818,Z579,Z579⟩,⟨(R u91 Z1389 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2355 u38 38),(R (R Z6647 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2977 121),Z7303,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u94 Z713 94),Z4096,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1580 91),(R Z5743 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z6819,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u94 Z3200 94),Z7455,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R Z7770 u104 104),(R u65 Z130 65)⟩,⟨(R u91 Z979 91),Z4504,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1889 101),(R Z6203 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2699,(R (R Z6994 u44 44) u108 108),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z443 65),Z3642,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4755 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2165 u108 108),Z6556,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2892,Z7233,Z2892,Z2892⟩⟩,⟨⟨(R Z616 u108 108),Z3862,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),(R Z5047 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z6714,Z2382,Z2382⟩,⟨(R Z3073 u44 44),Z7360,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z754,Z4164,Z754,Z754⟩,⟨(R Z1629 u30 30),(R Z5839 u56 56),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u82 Z2571 82),Z6854,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3247,Z7474,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z186,Z3469,Z7789,Z186⟩,⟨(R u82 Z1019 82),(R Z4568 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1941 101),Z6256,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2753,(R Z7011 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z489,Z3708,Z489,Z489⟩,⟨Z1252,(R (R Z4795 u8 8) u56 56),Z1252,Z1252⟩,⟨Z2276,Z6590,Z2276,Z2276⟩,⟨(R u57 Z2928 57),Z7261,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z3934 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5188 u56 56),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2427,Z6754,Z2427,Z2427⟩,⟨(R u57 Z3111 57),(R (R Z7379 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z787,Z4260,Z787,Z787⟩,⟨Z1651,Z5963,Z1651,Z1651⟩,⟨Z2597,Z6871,Z2597,Z2597⟩,⟨Z3277,Z7648,Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37106 ok37106)
