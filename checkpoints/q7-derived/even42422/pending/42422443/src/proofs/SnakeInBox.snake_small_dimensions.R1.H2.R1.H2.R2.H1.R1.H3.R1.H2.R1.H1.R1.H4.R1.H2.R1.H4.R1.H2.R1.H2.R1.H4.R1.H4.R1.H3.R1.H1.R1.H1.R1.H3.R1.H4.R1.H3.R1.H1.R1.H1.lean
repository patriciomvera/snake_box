import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s39135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889492541) (lf 1153042459476590672) (lf 57349)) (node (lf 106113677893785) (lf 1080947483117223960) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919687724) (lf 8855446060660679245876) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010214945) (lf 129753378816036) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 96217938927759) (lf 116061638501487749844697152) (lf 96217938927759) (lf 96217938927759)) (node (lf 1044931881915957412) (lf 1080969473349779520) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 141300197728417) (lf 13288128563) (lf 141300197728417) (lf 141300197728417)) (node (lf 8121032807) (lf 6936669403027247153164) (lf 8121032807) (lf 8121032807))) (node (node (lf 3825410069) (lf 3522863) (lf 3825410069) (lf 3825410069)) (node (lf 16040452263) (lf 6198817663272125448220) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 98416626106394) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 8781650056275731136526) (lf 1957999) (lf 1957999))) (node (node (lf 121508719730829) (lf 3309933) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564851) (lf 8486313014205142695976) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861204) (lf 9395896332) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2007267) (lf 1044923081460154400) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335429) (lf 139104664527037) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 810734804009386014) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472861) (lf 9372026958916594040896) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504007331) (lf 127555966140476) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 141303956250817) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 1144046256412147824) (lf 1417261) (lf 1417261)) (node (lf 1867908) (lf 15570231400) (lf 1867908) (lf 1867908)) (node (lf 136905372803303) (lf 8117414146134136815628) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 120409073885339) (lf 3522875) (lf 120409073885339) (lf 120409073885339)) (node (lf 11216124835161333661736) (lf 9150359765465805717532) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1761367) (lf 990882084149420068) (lf 1761367) (lf 1761367)) (node (lf 140203773485231) (lf 8560081965106489327636) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52228882882575) (lf 3449251) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362543129) (lf 9150620980841263448104) (lf 4362543129) (lf 4362543129)) (node (lf 1008927827197329564) (lf 122055320911886) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389566565) (lf 8707709969688055742500) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1543626759) (lf 141304358887647) (lf 1543626759) (lf 1543626759)) (node (lf 95119098552453) (lf 1134999474738790440) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 9372063005305799114848) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 17180917840) (lf 16443580645) (lf 16443580645))) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 7084324427007554584600) (lf 12684992677) (lf 12684992677)) (node (lf 745551) (lf 806241099718197260) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 666610815545278478) (lf 16846266603) (lf 16846266603))) (node (node (lf 33537051025421) (lf 3162443) (lf 33537051025421) (lf 33537051025421)) (node (lf 8855301943827497287824) (lf 8486511165991677591580) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 712729) (lf 1112510066856788028) (lf 712729) (lf 712729)) (node (lf 62129856913457) (lf 720660608143589402) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 122608365592719) (lf 131951059927051) (lf 122608365592719) (lf 122608365592719)) (node (lf 67624059232283) (lf 8265096202707324796972) (lf 67624059232283) (lf 67624059232283)) (node (lf 123710025162911) (lf 130851816718356) (lf 123710025162911) (lf 123710025162911)) (node (lf 2040055) (lf 999895880608383024) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9887652997285959254020) (lf 70927023808577) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419427) (lf 1080959577745129518) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567457) (lf 16577101844) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608413863) (lf 6493893502061884063756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822230220957683957892) (lf 3326235) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8707709976289488437388) (lf 8855301930079440338968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 135799216144398) (lf 6375989319) (lf 6375989319)) (node (lf 13429788193594314408036) (lf 8560081961807954444302) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 121506840682651) (lf 3293533) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916265447573) (lf 7822194193255813709854) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 129750358917200) (lf 6376087579) (lf 6376087579)) (node (lf 132507192107185) (lf 999883785980477466) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10625612834976808796184) (lf 1080987063388209163) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311931) (lf 8265006131814288850990) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 103364830920736) (lf 53332690051105) (lf 53332690051105)) (node (lf 8523833435) (lf 8781695117560772362300) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 548869) (lf 114852675792889672658288700) (lf 1153043558988234832) (lf 548869)) (node (lf 106113677861009) (lf 774704907478728732) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714830349899516968988) (lf 8855301948771138011194) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345474209) (lf 108863462883376) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 927837190414786694) (lf 141304358969585) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11745468579) (lf 1080980468466057300) (lf 11745468579) (lf 11745468579)) (node (lf 141300197630113) (lf 655411) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584161893) (lf 8707556834106585333772) (lf 7584161893) (lf 7584161893))) (node (node (lf 87971199107220) (lf 3309873) (lf 87971199107220) (lf 87971199107220)) (node (lf 131403384938639) (lf 9297870667660967264284) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1062947928685772826) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 6936669407425293664276) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8117414157133615939724) (lf 3285391) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564823) (lf 8265006128515753967656) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441811996) (lf 129751768203276) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023651) (lf 8191345248612301635616) (lf 2023651) (lf 2023651)))) (node (node (node (lf 89070240841860) (lf 9445872513900345131196) (lf 89070240841860) (lf 89070240841860)) (node (lf 29140078370853) (lf 1080950781652107294) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 8265105231896812109908) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328745951333) (lf 13288210502) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 5570256915) (lf 9482770506747171700928) (lf 5570256915) (lf 5570256915)) (node (lf 33538393350157) (lf 6346382606463792283672) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821735768159698950) (lf 15972810803) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 8191246158425383026700) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 981871590655615122) (lf 3326269) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106114751783057) (lf 6862999529118679597084) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108007568553951430) (lf 1112492473865175088) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372026984762366017710) (lf 891794095449096212) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 105014166282395) (lf 3416479) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416622761) (lf 6862999537914772619308) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 140747018862606) (lf 1826911) (lf 1826911)) (node (lf 16712114389) (lf 8781541981979301953572) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 11208351879) (lf 9445881521099734106334) (lf 11208351879) (lf 11208351879)) (node (lf 125905692565637) (lf 954857688666898476) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 9150666049822886068324) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 130856648556636) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 99516071190675) (lf 3244303) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 9150359763266782461976) (lf 15906349229) (lf 15906349229)) (node (lf 876611) (lf 135799081926668) (lf 876611) (lf 876611)) (node (lf 1958123) (lf 693632413309550606) (lf 1958123) (lf 1958123))) (node (node (lf 33537319477269) (lf 3342667) (lf 33537319477269) (lf 33537319477269)) (node (lf 483379) (lf 9371954881531346681884) (lf 483379) (lf 483379)) (node (lf 6510256153) (lf 108863664291910) (lf 6510256153) (lf 6510256153)) (node (lf 70926084186217) (lf 738675006653104154) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 8191210140627843104910) (lf 1080947480969371672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105016045559963) (lf 8855401020266358947884) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612319) (lf 96767358402586) (lf 140202699612319) (lf 140202699612319)) (node (lf 8658034793) (lf 8191345257408394657840) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 85771571798148) (lf 70926889590897) (lf 85771571798148) (lf 85771571798148)) (node (lf 1384489) (lf 837768496401563700) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 12013797408) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266394278) (lf 8707502790911056789516) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10671562903) (lf 3178785) (lf 10671562903) (lf 10671562903)) (node (lf 61026049777679) (lf 8265105198911463276568) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989263) (lf 806241100255068180) (lf 6375989263) (lf 6375989263)) (node (lf 13429788193594314358828) (lf 8191246159524894654478) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 103914386186381) (lf 3318163) (lf 103914386186381) (lf 103914386186381)) (node (lf 134702859460757) (lf 8855247890182446678046) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846135515) (lf 1044957171353976926) (lf 16846135515) (lf 16846135515)) (node (lf 141303419347177) (lf 8707854079378573721626) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10625756967207516225560) (lf 711652313672171544) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 33539064438813) (lf 8855446057362144362542) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 122056528871456) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980599003) (lf 1153030364848586822) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 548871) (lf 139105067180221) (lf 1071986461069115472) (lf 548871)) (node (lf 8264866511433774596240) (lf 963856091828633628) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399665309) (lf 8265105220901695832128) (lf 103916399665309) (lf 103916399665309)) (node (lf 140752589668512) (lf 127555160834096) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 97316511015053) (lf 141304358772929) (lf 97316511015053) (lf 97316511015053)) (node (lf 15772115117) (lf 1026943870007279712) (lf 15772115117) (lf 15772115117)) (node (lf 9445602264933327044768) (lf 14764703795) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047258153) (lf 6936714439023520940044) (lf 7047258153) (lf 7047258153))) (node (node (lf 1269787) (lf 3424565) (lf 1269787) (lf 1269787)) (node (lf 35737416622125) (lf 8264898035527627112476) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241820693) (lf 135800424103968) (lf 6241820693) (lf 6241820693)) (node (lf 110621361578709332567834702) (lf 6051252713483388846100) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 18144022454287) (lf 3391859) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023575) (lf 8855401018067335692328) (lf 2023575) (lf 2023575)) (node (lf 139103053766869) (lf 84671925010446) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056403) (lf 9445732852826087604256) (lf 2056403) (lf 2056403)))) (node (node (node (lf 2483200005) (lf 9445872510601273245884) (lf 2483200005) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 810740301567524904) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808193998979228) (lf 9150593984532266614870) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638241507) (lf 129755660517446) (lf 15638241507) (lf 15638241507))) (node (node (lf 10403111059) (lf 9482761497348356702400) (lf 10403111059) (lf 10403111059)) (node (lf 59927477723173) (lf 8264843990133075312664) (lf 59927477723173) (lf 59927477723173)) (node (lf 126457663250566) (lf 17181335680) (lf 126457663250566) (lf 126457663250566)) (node (lf 1117024664621465768) (lf 1062926485121794060) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1286173) (lf 3440961) (lf 1286173) (lf 1286173)) (node (lf 106114751766673) (lf 9371756723147742019612) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 96765009854512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372022478413690945710) (lf 990873288056635412) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606352326799) (lf 3408255) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526425) (lf 8855247897879028072492) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186958) (lf 96766955749396) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980549813) (lf 8191345250811324891172) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 891803995751956615) (lf 9408965512754617893054) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8412526037914533249156) (lf 1080958478233501740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 9372081028500401651824) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 130856782774366) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3178773) (lf 99516071190661) (lf 99516071190661)) (node (lf 130304007577765) (lf 7084360455804573614104) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925327) (lf 1071955127001006092) (lf 1925327) (lf 1925327)) (node (lf 62129722712165) (lf 7305631307199385174030) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 51131384602653) (lf 3293521) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466531) (lf 9298239962830412316700) (lf 1466531) (lf 1466531)) (node (lf 991329) (lf 1112519963132674118) (lf 991329) (lf 991329)) (node (lf 70926084186161) (lf 7305757414586021543962) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18144022470681) (lf 1134992876326060043) (lf 18144022470681) (lf 18144022470681)) (node (lf 138001394393243) (lf 9371954890327439704108) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194654) (lf 120956614574106) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1153058410315284712) (lf 8781695110963702595632) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1171471) (lf 70926889525313) (lf 1171471) (lf 1171471)) (node (lf 128104447402149) (lf 1144013271063314484) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691323553) (lf 16577232932) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841))) (node (node (lf 14429642899) (lf 3326241) (lf 14429642899) (lf 14429642899)) (node (lf 12819243183) (lf 8855446045267516456984) (lf 12819243183) (lf 12819243183)) (node (lf 13893165199) (lf 135799618797588) (lf 13893165199) (lf 13893165199)) (node (lf 132507057823917) (lf 9445624756539425865742) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 103914654638229) (lf 3408231) (lf 103914654638229) (lf 103914654638229)) (node (lf 9002839869819446395028) (lf 8486511167091189219358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070875) (lf 78074720927756) (lf 14967070875) (lf 14967070875)) (node (lf 1153054011731837160) (lf 8781388857392947822624) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 106113677910173) (lf 810731505474502680) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977629) (lf 8855274923874838855732) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 140748226822176) (lf 8657838173) (lf 8657838173)) (node (lf 17114816699) (lf 8707863110767084290118) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 548899) (lf 141304224653533) (lf 8781713156148537688168) (lf 548899)) (node (lf 8265006124671490523280) (lf 1134992877669023772) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100906021021) (lf 9298167925027583557696) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 108864268189756) (lf 15504023779) (lf 15504023779))) (node (node (lf 96766755192972) (lf 141304224686305) (lf 96766755192972) (lf 96766755192972)) (node (lf 128654538801314) (lf 1144037460319125600) (lf 128654538801314) (lf 128654538801314)) (node (lf 811075) (lf 14899634270) (lf 811075) (lf 811075)) (node (lf 8121032745) (lf 6936768482219049484300) (lf 8121032745) (lf 8121032745))) (node (node (lf 85232590957989897477251082) (lf 3424567) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 62126769446953) (lf 6641602571436743295004) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443482325) (lf 806241101328810020) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735783) (lf 738671708118220820) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 34636831121423) (lf 3252619) (lf 34636831121423) (lf 34636831121423)) (node (lf 3825639465) (lf 8486529186987256873000) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 103363622961166) (lf 123709890928797) (lf 123709890928797)) (node (lf 1728691) (lf 792723699739787300) (lf 1728691) (lf 1728691)))) (node (node (node (lf 11074183301) (lf 115457138711704186634747966) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044227608580) (lf 1026913083681701928) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 9150666047623862812768) (lf 4228341807) (lf 4228341807)) (node (lf 15369789605) (lf 14898937936) (lf 15369789605) (lf 15369789605))) (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 8855148807692109463576) (lf 11879686309) (lf 11879686309)) (node (lf 7047094343) (lf 806229005090111500) (lf 7047094343) (lf 7047094343)) (node (lf 7315742819) (lf 8707863078881247084556) (lf 7315742819) (lf 7315742819))) (node (node (lf 51129505521691) (lf 3211591) (lf 51129505521691) (lf 51129505521691)) (node (lf 7084346957107568115856) (lf 8265006121918684200988) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 794711) (lf 1044933531652653104) (lf 794711) (lf 794711)) (node (lf 62129856946257) (lf 1071938082557263892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 105014032031887) (lf 3309953) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711622809) (lf 8265006130714777223212) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 120956211920916) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 991351) (lf 8707709976285125509168) (lf 991351) (lf 991351)))) (node (node (node (lf 1155085) (lf 70927023841377) (lf 1155085) (lf 1155085)) (node (lf 6912548903) (lf 810743600102408238) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 16577036300) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 140753058660456) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 6641530511650192507012) (lf 3162395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915460010125) (lf 9150395792063801491480) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 806241099852414990) (lf 5436465223) (lf 5436465223)) (node (lf 68727060930661) (lf 6936768483318561112078) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51131384569869) (lf 3178845) (lf 51131384569869) (lf 51131384569869)) (node (lf 64325524299813) (lf 9372080982320913285148) (lf 64325524299813) (lf 64325524299813)) (node (lf 12691900407449786155032) (lf 127555362160720) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 62129454063665) (lf 8191246166121964421146) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 53328528793625) (lf 1080956277062393896) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548349) (lf 9372026947921477763116) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 130852219371546) (lf 1843297) (lf 1843297)) (node (lf 1153058410315186360) (lf 8781541995173441486908) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 9961593105864873598986) (lf 70926084087873) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 128105521160357) (lf 1116994971833925690) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557171361) (lf 16577331248) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273498665) (lf 8559955859918876213260) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7895918115861830975622) (lf 3326245) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015240155279) (lf 8855473066865280729112) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770998018190) (lf 1062947928283119636) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1080994218402152620) (lf 1062927584633421838) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 121508719763613) (lf 3178861) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564857) (lf 8264916056523206393896) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (node (lf 1153054011597586608) (lf 8117414157129253093408) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 106113677910161) (lf 963853892805378072) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723839311901) (lf 8486367063997741006900) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313249) (lf 11006509092) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889607277) (lf 999920069864292432) (lf 70926889607277) (lf 70926889607277)))))) (node (node (node (node (node (lf 90117) (lf 70926889361469) (lf 1044957166320730192) (lf 90117)) (node (lf 106113677893777) (lf 1116976280136253464) (lf 106113677893777) (lf 106113677893777)) (node (lf 95509714830349899919687708) (lf 9298167918430513791028) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 141302345490653) (lf 130852890460196) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 113811198713999) (lf 141304359002361) (lf 113811198713999) (lf 113811198713999)) (node (lf 1044936279962468516) (lf 1116998270368809024) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 106115288670369) (lf 13289021510) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500754985) (lf 693631313797922828) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 88520954929301) (lf 3178801) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819226767) (lf 6641539521041959993372) (lf 12819226767) (lf 12819226767)) (node (lf 14698586323) (lf 990890334647713818) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574827) (lf 8707908115977032499214) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6936696433977169445004) (lf 3342701) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1466535) (lf 8855247895680004816936) (lf 1466535) (lf 1466535)) (node (lf 12839366271999406669852) (lf 120955675049996) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2007251) (lf 1062937480238071840) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1204359) (lf 139104664395965) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 837756401773658142) (lf 1368227) (lf 1368227)) (node (lf 103915996946589) (lf 9298276011418640646208) (lf 103915996946589) (lf 103915996946589)) (node (lf 1053968771944571042) (lf 129754989428796) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 1812111379) (lf 141303956119745) (lf 1812111379) (lf 1812111379)) (node (lf 33538393350181) (lf 1135043455203901560) (lf 33538393350181) (lf 33538393350181)) (node (lf 15302557828) (lf 16577790056) (lf 15302557828) (lf 15302557828)) (node (lf 132506789404841) (lf 8560136003903971360780) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 102815008776339) (lf 3195197) (lf 102815008776339) (lf 102815008776339)) (node (lf 97318524526737) (lf 9297933718055750565916) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376054855) (lf 990890335318802468) (lf 6376054855) (lf 6376054855)) (node (lf 140203773452463) (lf 8707655917696434176020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86441664369572614550765582) (lf 3187075) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8120705081) (lf 9150666016837537234984) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520860) (lf 127552879132686) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389566517) (lf 8781496945983028166692) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2617368583) (lf 141304358887615) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 810742500590780460) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 9372081019704308629600) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 122060555403356) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 83418980840616371656237074) (lf 3326221) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11611185293) (lf 7822194189957278826520) (lf 11611185293) (lf 11611185293)) (node (lf 876623) (lf 846775145632071692) (lf 876623) (lf 876623)) (node (lf 1941739) (lf 8707529813608332689422) (lf 1941739) (lf 1941739))) (node (node (lf 51129237069837) (lf 3195211) (lf 51129237069837) (lf 51129237069837)) (node (lf 8855301943827363070096) (lf 8855446047466539712540) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8120885273) (lf 1044938479656304700) (lf 8120885273) (lf 8120885273)) (node (lf 70926084202577) (lf 8117288053041151606810) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7010483411371519295630) (lf 131951059927107) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104751533025091634) (lf 8855392013067104190508) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862815) (lf 140747421515796) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089207) (lf 1044931877553176624) (lf 2089207) (lf 2089207)))) (node (node (node (lf 95117487743109) (lf 70927023743073) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503515811) (lf 1116988374764159022) (lf 15503515811) (lf 15503515811)) (node (lf 70922862469153) (lf 10335182874) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143526599) (lf 7305550241306580729868) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230220957885309060) (lf 3359007) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1433647) (lf 7896161310237346398232) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1044933529370951694) (lf 7449731143) (lf 7449731143)) (node (lf 13429734148749317144620) (lf 8707655914397899292686) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86322065875085) (lf 3342685) (lf 86322065875085) (lf 86322065875085)) (node (lf 101716973625493) (lf 8264916051025648255006) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961242) (lf 135805658841168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303419363561) (lf 1044919782925271066) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10625756950164884652056) (lf 1080987063388209219) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064504365) (lf 9150449847353957941294) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 108862389141536) (lf 6510338129) (lf 6510338129)) (node (lf 8523833403) (lf 990900775847329862) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 90119) (lf 141304224768237) (lf 1062977062656868432) (lf 90119)) (node (lf 123705863905425) (lf 810733704497758236) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557187765) (lf 9298023806540972556346) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589668572) (lf 11811815472) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 927837191354318991) (lf 141304358969537) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550791341) (lf 1117009265485086804) (lf 12550791341) (lf 12550791341)) (node (lf 7121298999747529801888) (lf 1466448) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129454227497) (lf 6936696424625011425292) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 101165338640532) (lf 3326257) (lf 101165338640532) (lf 101165338640532)) (node (lf 131404458745999) (lf 6346436651858344083484) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 1071955127940530202) (lf 14698569875) (lf 14698569875)) (node (lf 69826438324327) (lf 693635711844433940) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 8117414155484147122316) (lf 3309935) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2023615) (lf 8855301938875533361192) (lf 2023615) (lf 2023615)) (node (lf 123709890978005) (lf 130851279847436) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023635) (lf 8707854082677108604960) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1089541) (lf 9445872513900345000124) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 1116979578671136798) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 9150548947436481200212) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930430971941) (lf 120959567364166) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10134659219) (lf 9482770506747171569856) (lf 10134659219) (lf 10134659219)) (node (lf 59927477755949) (lf 6641530511643681980440) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023044231) (lf 15973376110) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579048063144) (lf 990868890010124300) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 981886983952629915) (lf 3350935) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 132504104607919) (lf 7084360458003596869660) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951382) (lf 891811144321777712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8855513644349823500462) (lf 8191246162823429537812) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 122606352326811) (lf 3539325) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416622745) (lf 7084360466799689891884) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 84672327663636) (lf 53332690001951) (lf 53332690001951)) (node (lf 16712114357) (lf 999889283538616356) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 13355835527) (lf 9445881521099734106302) (lf 13355835527) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 963864887921655852) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 9150666050922397696102) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 140752253354076) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108257235091) (lf 3260687) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218125) (lf 9297933715856727310360) (lf 15906218125) (lf 15906218125)) (node (lf 876635) (lf 990890333708189708) (lf 876635) (lf 876635)) (node (lf 1925347) (lf 8559982882616152113166) (lf 1925347) (lf 1925347))) (node (node (lf 51129505521685) (lf 3178833) (lf 51129505521685) (lf 51129505521685)) (node (lf 417811) (lf 8855464061865049227292) (lf 417811) (lf 417811)) (node (lf 991317) (lf 135802974240838) (lf 991317) (lf 991317)) (node (lf 62129722695761) (lf 792718202181648410) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8191210140627843072142) (lf 711654507528044572) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138001528627387) (lf 8855446056262632734764) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699579551) (lf 103364428267546) (lf 140202699579551) (lf 140202699579551)) (node (lf 113643749955258445950943288) (lf 8560289146082511536176) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 94567664820356) (lf 70926889590881) (lf 94567664820356) (lf 94567664820356)) (node (lf 26940786663461) (lf 864790094165835828) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228421268019740704) (lf 16577200160) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076843046387410583718) (lf 5682263784414951669772) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10268893319) (lf 3211553) (lf 10268893319) (lf 10268893319)) (node (lf 61027123585039) (lf 8855401009271242670104) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731087) (lf 846775146168942612) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091627) (lf 8560181040999756775438) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 121506572230797) (lf 3342687) (lf 121506572230797) (lf 121506572230797)) (node (lf 6936804533563976614036) (lf 8855274911780210950174) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853147) (lf 1062971569863491678) (lf 14832853147) (lf 14832853147)) (node (lf 132507057856689) (lf 8707863086577828479002) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10625756967207516209176) (lf 756688309945958424) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570860077) (lf 9150593962542034059310) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 127554087092256) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980598971) (lf 8191345269503022563398) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 155659) (lf 139105067049149) (lf 8781650099156684619868) (lf 155659)) (node (lf 8265006124671624773784) (lf 1008892088102420508) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100906021045) (lf 8486466149786613104704) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589652128) (lf 129754184122416) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 97317584773263) (lf 141304224751857) (lf 97317584773263) (lf 97317584773263)) (node (lf 12550791331) (lf 1035951069262037088) (lf 12550791331) (lf 12550791331)) (node (lf 9445602263833815416992) (lf 14765416540) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121098345) (lf 738667310071709708) (lf 8121098345) (lf 8121098345))) (node (node (lf 32437673631771) (lf 3522869) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416622121) (lf 8412471988117571960860) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804051) (lf 990890335050367008) (lf 14832804051) (lf 14832804051)) (node (lf 110620845065368920025317422) (lf 6936696429023057936404) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 34636831121435) (lf 3473779) (lf 34636831121435) (lf 34636831121435)) (node (lf 9076653869361316282518) (lf 8486511172588747358248) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 121510733455517) (lf 87970459942926) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056371) (lf 8781713116566119088160) (lf 2056371) (lf 2056371)))) (node (node (node (lf 10000375941) (lf 2089087) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608610) (lf 837761899331797032) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 9298167937122211463254) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425509) (lf 130855172161606) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14161207443) (lf 3162371) (lf 14161207443) (lf 14161207443)) (node (lf 59926403915789) (lf 8855139800492854706200) (lf 59926403915789) (lf 59926403915789)) (node (lf 126458200121478) (lf 806222408020246540) (lf 126458200121478) (lf 126458200121478)) (node (lf 1117024664621449384) (lf 1071933684510752780) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 18143888236565) (lf 3473729) (lf 18143888236565) (lf 18143888236565)) (node (lf 132503030833297) (lf 7084387479601361141788) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510272597) (lf 135801497845808) (lf 6510272597) (lf 6510272597)) (node (lf 1974385) (lf 999880487445594132) (lf 1974385) (lf 1974385))) (node (node (lf 122608365609119) (lf 3441023) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711688377) (lf 9297969755648862617644) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 103364025614356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16443547861) (lf 8781641061171104284708) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 106507) (lf 2105473) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 1116987275252531244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 9372081032898448162936) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 140752387571806) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117108257235077) (lf 3195157) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915728511117) (lf 7822230218754297856024) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 806225706689396750) (lf 1925339) (lf 1925339)) (node (lf 68727060930667) (lf 720654011073822734) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 33537050976269) (lf 3342673) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466515) (lf 9372026939125384740892) (lf 1466515) (lf 1466515)) (node (lf 794649) (lf 120952453726259) (lf 794649) (lf 794649)) (node (lf 62129722499121) (lf 8117414153830718210074) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 35736342749213) (lf 1134992876326379548) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325083) (lf 9371981911925203976236) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161129118) (lf 122056126218266) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445854497302812360888) (lf 8191246184813662093372) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 9961448981879698046982) (lf 70926621089889) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128104984289447) (lf 864793392700719162) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197744817) (lf 11811577904) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129454243941) (lf 6936642381429482881036) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10671546503) (lf 3195173) (lf 10671546503) (lf 10671546503)) (node (lf 11879702671) (lf 9150593950447406153752) (lf 11879702671) (lf 11879702671)) (node (lf 16040845519) (lf 990890334245060628) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091565) (lf 990869989521752078) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 121506840682645) (lf 3424615) (lf 121506840682645) (lf 121506840682645)) (node (lf 9002857884217955877012) (lf 8855446048566051340318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569883) (lf 81373255860236) (lf 14698569883) (lf 14698569883)) (node (lf 1085498367919587504) (lf 792721500716531744) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 123705863954589) (lf 837753103238774808) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311925) (lf 9297996781644673400884) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 96768029491236) (lf 6510321697) (lf 6510321697)) (node (lf 16846119099) (lf 8781650087062056714310) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224653501) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1144000076923781148) (lf 1335331) (lf 1335331)) (node (lf 106115557138589) (lf 9371954901322555981888) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772459235) (lf 12617121852) (lf 15772459235) (lf 15772459235))) (node (node (lf 792721505079378060) (lf 141304224686273) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 128655344124076) (lf 1080990364070707302) (lf 128655344124076) (lf 128655344124076)) (node (lf 15369674885) (lf 16577708126) (lf 15369674885) (lf 15369674885)) (node (lf 132506789404901) (lf 792710505600253964) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 85232590957988797898440714) (lf 3473719) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11215908654132681343016) (lf 6862963500321660567580) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832803989) (lf 846775147242684452) (lf 14832803989) (lf 14832803989)) (node (lf 132507192058031) (lf 8781388850795878055956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52229017165839) (lf 3375481) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825639449) (lf 8855464068462118993960) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 108861181181966) (lf 139103322218653) (lf 139103322218653)) (node (lf 9224480056518695862450) (lf 8707655926492527198244) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1220741) (lf 115457138711704186634616894) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 1035920282936459304) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341791) (lf 9298240000213807661152) (lf 4228341791) (lf 4228341791)) (node (lf 134706081112293) (lf 15570108496) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 29139004497941) (lf 3195149) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 8264898033328603856920) (lf 12685025453) (lf 12685025453)) (node (lf 860231) (lf 1112473779751305228) (lf 860231) (lf 860231)) (node (lf 8255283307) (lf 8781650055176219508748) (lf 8255283307) (lf 8255283307))) (node (node (lf 15944730714125) (lf 3227975) (lf 15944730714125) (lf 15944730714125)) (node (lf 8855301943827497320616) (lf 8855301932278463594524) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967255) (lf 1062947930162167856) (lf 8120967255) (lf 8120967255)) (node (lf 62129856946225) (lf 8707863083279293595668) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 122606218076303) (lf 85771571191836) (lf 122606218076303) (lf 122606218076303)) (node (lf 9150449853405299277976) (lf 8855301941074556616748) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195735) (lf 122055723565076) (lf 123710025195735) (lf 123710025195735)) (node (lf 1040503) (lf 8560181059691454447664) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1206980094170578948) (lf 70927023841345) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 6912598055) (lf 837765197866680366) (lf 6912598055) (lf 6912598055)) (node (lf 35738222010401) (lf 12013649934) (lf 35738222010401) (lf 35738222010401)) (node (lf 128108608643271) (lf 130857722298476) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7822122132367603810436) (lf 3195163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 130304812884133) (lf 9297969744653746339864) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376005711) (lf 1112485874513608718) (lf 6376005711) (lf 6376005711)) (node (lf 62129722662957) (lf 792711605111881742) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 88521223397525) (lf 3195229) (lf 88521223397525) (lf 88521223397525)) (node (lf 93091568025198314593337380) (lf 8264898036627138740254) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 135805256138832) (lf 1794139) (lf 1794139)) (node (lf 70926083956785) (lf 8560181047596826542106) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 53330676293663) (lf 1008900880973979692) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026805) (lf 9372062976718496792620) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 140747824168986) (lf 6510338141) (lf 6510338141)) (node (lf 8523849851) (lf 8707854098070271393852) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 81605370723245044522893318) (lf 116061638510497148659695712) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 128105521225897) (lf 1008911879311720512) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197728441) (lf 12616958003) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642343) (lf 8707529812508821061644) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1253401) (lf 3457325) (lf 1253401) (lf 1253401)) (node (lf 131404458762415) (lf 9150666008041444212760) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510223439) (lf 1071955127537877012) (lf 6510223439) (lf 6510223439)) (node (lf 1135039063399415980) (lf 1071934784022380558) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 103914386137229) (lf 3195245) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515687) (lf 8855211866882985787432) (lf 1515687) (lf 1515687)) (node (lf 53332555816989) (lf 96766418878476) (lf 53332555816989) (lf 53332555816989)) (node (lf 111830139851395718072385586) (lf 8781496943784004911136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123705863954577) (lf 1008889889079164952) (lf 123705863954577) (lf 123705863954577)) (node (lf 33538661785629) (lf 8855301945472603127860) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838161) (lf 120957285662756) (lf 8657838161) (lf 8657838161)) (node (lf 68727732019293) (lf 1044956066809086032) (lf 68727732019293) (lf 68727732019293)))))) (node (node (node (node (node (lf 155653) (lf 68727329366109) (lf 1062971565098647632) (lf 155653)) (node (lf 123705863938193) (lf 1143997877900525592) (lf 123705863938193) (lf 123705863938193)) (node (lf 95509714830349899919622172) (lf 9371954894725486215220) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025212065) (lf 140748495257636) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 783713206245908614) (lf 141304359002353) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1044936280432255142) (lf 1135012668878323776) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 141300197695665) (lf 13288529990) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274537) (lf 8117261023746805940236) (lf 7047274537) (lf 7047274537))) (node (node (lf 101715631349909) (lf 3211569) (lf 101715631349909) (lf 101715631349909)) (node (lf 16040583343) (lf 6862900449926877265948) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 999897533902471194) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929839) (lf 5903651739295679725588) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 8117288054694580748428) (lf 3162479) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1466519) (lf 9150395800859894513704) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861148) (lf 122055186694156) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2007219) (lf 1071944679627030560) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335431) (lf 139104127525053) (lf 1335431) (lf 1335431)) (node (lf 1859747) (lf 864777999537930270) (lf 1859747) (lf 1859747)) (node (lf 139100905971885) (lf 9372062987713613070400) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 130854501072956) (lf 1876069) (lf 1876069))) (node (node (lf 5570207763) (lf 141303419248833) (lf 5570207763) (lf 5570207763)) (node (lf 26941055082509) (lf 1144050654458658936) (lf 26941055082509) (lf 26941055082509)) (node (lf 15302557828) (lf 15839158380) (lf 15302557828) (lf 15302557828)) (node (lf 136905372803301) (lf 8781496932788888633356) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 120409073901723) (lf 3277117) (lf 120409073901723) (lf 120409073901723)) (node (lf 97318524493969) (lf 7822203199355556839452) (lf 97318524493969) (lf 97318524493969)) (node (lf 122609976631495) (lf 999897534573559844) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773255855) (lf 7305757411287486660628) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 88521357615255) (lf 3219847) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825541145) (lf 9298239969427482083368) (lf 3825541145) (lf 3825541145)) (node (lf 1135028616763703452) (lf 129751902421006) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980582645) (lf 891802891542118436) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4764852231) (lf 141304358756543) (lf 4764852231) (lf 4764852231)) (node (lf 125905424130181) (lf 837764098355052588) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575611) (lf 8855473108646722584676) (lf 12953575611) (lf 12953575611)) (node (lf 15638241445) (lf 127558113624156) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980840616371454885892) (lf 3162383) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218149) (lf 8264916047727113371672) (lf 15906218149) (lf 15906218149)) (node (lf 647179) (lf 891811141905858572) (lf 647179) (lf 647179)) (node (lf 16040943843) (lf 6493947546356924235790) (lf 16040943843) (lf 16040943843))) (node (node (lf 51131384569883) (lf 3260747) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466419) (lf 9150593952646429409308) (lf 1466419) (lf 1466419)) (node (lf 794709) (lf 1062952878165819452) (lf 794709) (lf 794709)) (node (lf 70926084202545) (lf 8707583863400931000346) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 8191075032088930599054) (lf 1008889885857349643) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94905178124558541550665754) (lf 9150539918246993887276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 87971265249306) (lf 140202699612375) (lf 140202699612375)) (node (lf 2023655) (lf 1062946276331094064) (lf 2023655) (lf 2023655)))) (node (node (node (lf 95118293082253) (lf 70927023743041) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419399) (lf 1135002773273673774) (lf 11745419399) (lf 11745419399)) (node (lf 96716463925156082222497824) (lf 12013748250) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 131407143297191) (lf 639588118269378572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5838725143) (lf 3440927) (lf 5838725143) (lf 5838725143)) (node (lf 26941189316623) (lf 8265096191712208519192) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181903) (lf 1062947927880466446) (lf 5302181903) (lf 5302181903)) (node (lf 13429788193594314407980) (lf 7305757407988951777294) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 103914386186389) (lf 3162463) (lf 103914386186389) (lf 103914386186389)) (node (lf 103915996881045) (lf 8855211861385427648542) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967087323) (lf 999920069864292403) (lf 14967087323) (lf 14967087323)) (node (lf 132507192074417) (lf 1062934181703188506) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87046201075363972919820312) (lf 1144046255204073539) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 33539064504349) (lf 8265105211006091182126) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 10738073632) (lf 8657838175) (lf 8657838175)) (node (lf 17114833147) (lf 1044943972181082182) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 155655) (lf 141304224768221) (lf 1071984262045827152) (lf 155655)) (node (lf 123708011454609) (lf 837755302262030364) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472891) (lf 8855446063959214129210) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709958095008) (lf 120958090969136) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 927837191354310790) (lf 141304358904033) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15772016813) (lf 1008923973939626070) (lf 15772016813) (lf 15772016813)) (node (lf 9445602264933595545776) (lf 974928) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032805) (lf 720652911562194956) (lf 8121032805) (lf 8121032805))) (node (node (lf 101165808427158) (lf 3375413) (lf 101165808427158) (lf 101165808427158)) (node (lf 8781505959783715618958) (lf 6641584557038233780252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 981902380739747986) (lf 891811143248035872) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69826438324271) (lf 8117261028144852451348) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8117414157133615890572) (lf 3342703) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1368215) (lf 8855392010868080934952) (lf 1368215) (lf 1368215)) (node (lf 139103322218715) (lf 140746884644876) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023603) (lf 9445723845626832846880) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1409392645) (lf 9445872513899808129212) (lf 1409392645) (lf 1409392645)) (node (lf 55528894308389) (lf 774711504548495400) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 9150593983432754987092) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604255219359170596) (lf 122059079008326) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 10403094675) (lf 9482770506746634698944) (lf 10403094675) (lf 10403094675)) (node (lf 59926672416781) (lf 7084252369413516525592) (lf 59926672416781) (lf 59926672416781)) (node (lf 126458200178887) (lf 15972884590) (lf 126458200178887) (lf 126458200178887)) (node (lf 1080992019110461608) (lf 999876089399083020) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 981886983818403986) (lf 3375425) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 132503030849681) (lf 7896017197248293535772) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108003719927611542) (lf 96762392371248) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762365821102) (lf 8560181044298291658772) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88521357582479) (lf 3359103) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622837) (lf 7822230229749414133804) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 87970862596116) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549861) (lf 1062939679261327396) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13355901063) (lf 9445881521099733975230) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113757855906) (lf 1008900884195442732) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325103) (lf 9298276037806919712880) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 127558247841886) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339626131) (lf 3293455) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915728511141) (lf 9371720692151699734552) (lf 103915728511141) (lf 103915728511141)) (node (lf 12175328519692063621130) (lf 999897532962947084) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056427) (lf 8707556835206096961550) (lf 2056427) (lf 2056427))) (node (node (lf 33537319477261) (lf 3211601) (lf 33537319477261) (lf 33537319477261)) (node (lf 1482931) (lf 9150611967044938924060) (lf 1482931) (lf 1482931)) (node (lf 696345) (lf 999907980940656710) (lf 696345) (lf 696345)) (node (lf 62129722695729) (lf 8560081968405024210970) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8191210140077751713934) (lf 774704902311346204) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685107355) (lf 9150593961442522431532) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918371161194702) (lf 108861986488346) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141303956283625) (lf 8707863098672456384560) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 94568470151309) (lf 70926889590849) (lf 94568470151309) (lf 94568470151309)) (node (lf 57727649128485) (lf 1008905282241953844) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691421873) (lf 11006271524) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266164902) (lf 5903624713299868942348) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14429659287) (lf 3244321) (lf 14429659287) (lf 14429659287)) (node (lf 11142328850567594819598) (lf 9150548914451132366872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972615) (lf 891811142442729492) (lf 14966972615) (lf 14966972615)) (node (lf 139104127639781) (lf 8707754993589701623822) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 121508719730843) (lf 3514795) (lf 121508719730843) (lf 121508719730843)) (node (lf 9002857885867424759972) (lf 8265006123018195828766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 1071984266676387944) (lf 14967070931) (lf 14967070931)) (node (lf 141303419347121) (lf 8707908122574102265882) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521357631641) (lf 774702708455473176) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570860061) (lf 7084387492795500675124) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 129753110380576) (lf 70925010329633) (lf 70925010329633)) (node (lf 17114816747) (lf 8781641079862801956934) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 286739) (lf 141304224719085) (lf 9445732885811436437596) (lf 286739)) (node (lf 8265006124671624773776) (lf 1080949682140479516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399599773) (lf 8855446067257749012544) (lf 103916399599773) (lf 103916399599773)) (node (lf 1859683) (lf 130853695766576) (lf 1859683) (lf 1859683))) (node (node (lf 97317584773261) (lf 141304224751841) (lf 97317584773261) (lf 97317584773261)) (node (lf 15772115119) (lf 1080987065535823968) (lf 15772115119) (lf 15772115119)) (node (lf 581699) (lf 16577691740) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 8191093036038052151308) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85231410240267290920763402) (lf 3359031) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 62126769446959) (lf 8855193845887406506012) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785941) (lf 999897534305124384) (lf 121510330785941) (lf 121510330785941)) (node (lf 110621361578709332567638062) (lf 720657309608706068) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 52229017165851) (lf 3506547) (lf 52229017165851) (lf 52229017165851)) (node (lf 1515577) (lf 8855446054063609479208) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 90169483231246) (lf 139103053766813) (lf 139103053766813)) (node (lf 1859795) (lf 9445795903220870905888) (lf 1859795) (lf 1859795)))) (node (node (node (lf 11074117765) (lf 70927023824991) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 864783497096069160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 9150621006130030886998) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 140750776959046) (lf 15906676963) (lf 15906676963))) (node (node (lf 14161240211) (lf 3227907) (lf 14161240211) (lf 14161240211)) (node (lf 59927477723149) (lf 6346391613663047041048) (lf 59927477723149) (lf 59927477723149)) (node (lf 1035945575865442438) (lf 806225706555179020) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925227) (lf 8191345237617185357836) (lf 1925227) (lf 1925227))) (node (node (lf 18143888236557) (lf 3547567) (lf 18143888236557) (lf 18143888236557)) (node (lf 106114751733905) (lf 8855274910680699322396) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120885333) (lf 999897535378866224) (lf 8120885333) (lf 8120885333)) (node (lf 62129856946281) (lf 1044916484390387732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421577519247) (lf 3539327) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416524441) (lf 7084387488397454164012) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186910) (lf 108861583835156) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 16443547829) (lf 8781650068370359042084) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 122891) (lf 70927023841401) (lf 122891) (lf 122891)) (node (lf 8412526040113757855876) (lf 1135001673762045996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 9395658764) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 129757942218856) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (node (lf 130304812916909) (lf 8264952076524132401176) (lf 130304812916909) (lf 130304812916909)) (node (lf 15705260238) (lf 806232303759261710) (lf 15705260238) (lf 15705260238)) (node (lf 62129722712109) (lf 738668409583337486) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 51129237020685) (lf 3227993) (lf 51129237020685) (lf 51129237020685)) (node (lf 1482805) (lf 9298275991627431346204) (lf 1482805) (lf 1482805)) (node (lf 8120967193) (lf 120954265763920) (lf 8120967193) (lf 8120967193)) (node (lf 70926084153425) (lf 8707709964190497603610) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 53328528793629) (lf 1080950779504255006) (lf 53328528793629) (lf 53328528793629)) (node (lf 16845856923) (lf 9150666019036560490540) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918370892693662) (lf 127553684439066) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1153058410315284664) (lf 8560181066288524214332) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 9961593097067773902854) (lf 70926621089857) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 101716705222821) (lf 1008908580776837178) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744801) (lf 12013928496) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500755045) (lf 666609716033650700) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14429708439) (lf 3227941) (lf 14429708439) (lf 14429708439)) (node (lf 16040468655) (lf 9298167903037351002136) (lf 16040468655) (lf 16040468655)) (node (lf 14966972559) (lf 999897533499818004) (lf 14966972559) (lf 14966972559)) (node (lf 139104127590573) (lf 999877188910710798) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 103914654638221) (lf 3457383) (lf 103914654638221) (lf 103914654638221)) (node (lf 93696104730989123072213014) (lf 9298239963929923944478) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 84671790792716) (lf 16846119067) (lf 16846119067)) (node (lf 1153054011731837104) (lf 8117360113933724549152) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88521357598865) (lf 864774701003046936) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738221912093) (lf 7896071253637961613364) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313297) (lf 103365099356196) (lf 70925010313297) (lf 70925010313297)) (node (lf 9372081034554964132026) (lf 8781695123058330501190) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 1106053) (lf 141304224522429) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 756691608480841758) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472885) (lf 9150666030031676768320) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 120958896275516) (lf 15369789603) (lf 15369789603))) (node (node (lf 96767761850510) (lf 141304224555201) (lf 96767761850510) (lf 96767761850510)) (node (lf 128655344107682) (lf 1117024658647875696) (lf 128655344107682) (lf 128655344107682)) (node (lf 1867988) (lf 15570108467) (lf 1867988) (lf 1867988)) (node (lf 136904835916005) (lf 8191147079233580695564) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 102815008792731) (lf 3359035) (lf 102815008792731) (lf 102815008792731)) (node (lf 11216124826914795126824) (lf 7084324429206577840156) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16443416725) (lf 891811143516471332) (lf 16443416725) (lf 16443416725)) (node (lf 140203907735727) (lf 792714903646765076) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52228882915343) (lf 3408249) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639541) (lf 9150611973642008690728) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 9530114062) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389599349) (lf 7305757420083579682852) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1351813) (lf 141304358985967) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 1080956279210246184) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341883) (lf 9372026976508780085344) (lf 8523341883) (lf 8523341883)) (node (lf 15906709733) (lf 15838576720) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3244301) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686285) (lf 8855193843688383250456) (lf 11879686285) (lf 11879686285)) (node (lf 860241) (lf 806232303625043980) (lf 860241) (lf 860241)) (node (lf 16040960235) (lf 6493920524759159963662) (lf 16040960235) (lf 16040960235))) (node (node (lf 33537051025429) (lf 3342663) (lf 33537051025429) (lf 33537051025429)) (node (lf 8855234388183685070992) (lf 9150449837458353291292) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510272537) (lf 1112497972228702268) (lf 6510272537) (lf 6510272537)) (node (lf 70926084202601) (lf 8707908119275567382548) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 122608365592731) (lf 123154966773771) (lf 122608365592731) (lf 122608365592731)) (node (lf 1531963) (lf 9298023798844391161900) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 127553281785876) (lf 123710025195679) (lf 123710025195679)) (node (lf 974951) (lf 8707755012281399296048) (lf 974951) (lf 974951)))) (node (node (node (lf 1206988890263601156) (lf 70927023808625) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11745435815) (lf 864786795630952494) (lf 11745435815) (lf 11745435815)) (node (lf 35738221944865) (lf 16577052686) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407277777095) (lf 140753327095916) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7822230220957885309074) (lf 3244315) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 130303739076749) (lf 8264979098121896673304) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1112497969141694478) (lf 7449747535) (lf 7449747535)) (node (lf 68727060930605) (lf 8117360104038119899150) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 88521223397517) (lf 3244381) (lf 88521223397517) (lf 88521223397517)) (node (lf 93091568025198314593337364) (lf 8855193846986918133790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376104027) (lf 129749620490291) (lf 6376104027) (lf 6376104027)) (node (lf 132507192107241) (lf 8707755000186771390490) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 35736342732825) (lf 1135001672419401772) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026797) (lf 9372080991117006307372) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 90170691190816) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389615707) (lf 8781641074365243818044) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 87420906365063) (lf 116061638510497148122693696) (lf 87420906365063) (lf 87420906365063)) (node (lf 828759099802173604) (lf 1026926277821235264) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 106115557105825) (lf 12617932860) (lf 106115557105825) (lf 106115557105825)) (node (lf 7584161895) (lf 5903651734897633214476) (lf 7584161895) (lf 7584161895))) (node (node (lf 1677910037) (lf 3359023) (lf 1677910037) (lf 1677910037)) (node (lf 131403519221903) (lf 9298239960631389061144) (lf 131403519221903) (lf 131403519221903)) (node (lf 7584096337) (lf 806241100657721370) (lf 7584096337) (lf 7584096337)) (node (lf 1135037413930598572) (lf 1152999578523009038) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 121506572181645) (lf 3244397) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515671) (lf 9150359772062875484200) (lf 1515671) (lf 1515671)) (node (lf 68725718605853) (lf 103363488743436) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023669) (lf 990879885126402080) (lf 2023669) (lf 2023669))) (node (node (lf 123708011454623) (lf 1026904287588679704) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810925) (lf 9298023803242437673012) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 122056797306916) (lf 6510223393) (lf 6510223393)) (node (lf 70926889558125) (lf 1062970465587003472) (lf 70926889558125) (lf 70926889558125)))))) (node (node (node (node (node (lf 286725) (lf 68726792364093) (lf 1071978764487606352) (lf 286725)) (node (lf 123708011454621) (lf 756690508969213980) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714816837451367415836) (lf 9298239976024551850036) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345490593) (lf 103365904662576) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 927828394321764486) (lf 141304359002305) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1044936280432255140) (lf 1144019868133081152) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 141300197695649) (lf 16577511494) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642341) (lf 8559982881516640485388) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 828750302635278484) (lf 3260721) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16040452239) (lf 8264852999531353325596) (lf 16040452239) (lf 16040452239)) (node (lf 14698602707) (lf 1044933530176258074) (lf 14698602707) (lf 14698602707)) (node (lf 69826572574823) (lf 6493947549655459119124) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 8117414157133615939732) (lf 3211631) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564839) (lf 8855274917277769089064) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043740) (lf 127552744914956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056439) (lf 1153009474127659040) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 9445872513900345131228) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1008893187614048286) (lf 1351717) (lf 1351717)) (node (lf 139100905971869) (lf 9372081002112122585152) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162520101) (lf 140750105870396) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1812127763) (lf 9482770506747171700960) (lf 1812127763) (lf 1812127763)) (node (lf 59926672416805) (lf 1144052853481914492) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 16577822828) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 891789697402585100) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 837756402579759250) (lf 3309885) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 132503030849705) (lf 8264925057125391384604) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 1062947929356861476) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762366017742) (lf 8117414150532183326740) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88521357615247) (lf 3391869) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526453) (lf 9372026945722454507560) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471708) (lf 130851414065166) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16712114405) (lf 8707755005684329529380) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 10134610055) (lf 140204578824415) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 864785696119324716) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 9150621013826612281444) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 129757136912476) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840616371656237060) (lf 3211535) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12684992653) (lf 8855211858086892765208) (lf 12684992653) (lf 12684992653)) (node (lf 745539) (lf 98415686582284) (lf 745539) (lf 745539)) (node (lf 16846282987) (lf 7305604285601620901902) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143888187405) (lf 3293515) (lf 18143888187405) (lf 18143888187405)) (node (lf 434227) (lf 9298167905236374257692) (lf 434227) (lf 434227)) (node (lf 8120967253) (lf 1071960077420576828) (lf 8120967253) (lf 8120967253)) (node (lf 62129856716849) (lf 7305649328194964455450) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8191210140627843104918) (lf 1008889885857701912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819341499) (lf 8265105209906579554348) (lf 12819341499) (lf 12819341499)) (node (lf 122610245099679) (lf 90170288537626) (lf 122610245099679) (lf 122610245099679)) (node (lf 2023639) (lf 1071953475720052784) (lf 2023639) (lf 2023639)))) (node (node (node (lf 95118293049477) (lf 70927023611969) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503581351) (lf 1144009972528431150) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 16577151002) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266394310) (lf 8559928838321111941132) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10268893331) (lf 3490079) (lf 10268893331) (lf 10268893331)) (node (lf 61026184060943) (lf 9150539907251877609496) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 806229005626982420) (lf 7449862223) (lf 7449862223)) (node (lf 13429788191944845590572) (lf 8117459183229922230286) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 121506572230805) (lf 3211615) (lf 121506572230805) (lf 121506572230805)) (node (lf 134702859460773) (lf 9150359766565317345310) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853203) (lf 999920075568562268) (lf 14832853203) (lf 14832853203)) (node (lf 141303419363505) (lf 1071941381092147226) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10625756967207516225564) (lf 702645114417414168) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860085) (lf 9150548926545760272430) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 120957017227296) (lf 6510338081) (lf 6510338081)) (node (lf 16980599019) (lf 1071965570347958342) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 286727) (lf 139105067180253) (lf 1153049056546455632) (lf 286727)) (node (lf 7084274890716363292816) (lf 864776900026302492) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399665325) (lf 9298239979323086733370) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214564941984) (lf 122057602613296) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 88520417992845) (lf 141304358904001) (lf 88520417992845) (lf 88520417992845)) (node (lf 12550774947) (lf 1080981567977685078) (lf 12550774947) (lf 12550774947)) (node (lf 9445602264933595480224) (lf 2023504) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500738601) (lf 8117288045344570212364) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 101165808427156) (lf 3391797) (lf 101165808427156) (lf 101165808427156)) (node (lf 1450033) (lf 7084306414808068325404) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 98417028759584) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 8707556838504631844884) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 2023591) (lf 8486466136592473571368) (lf 2023591) (lf 2023591)) (node (lf 123709890977949) (lf 81373390077966) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056419) (lf 8707863089876363362336) (lf 2056419) (lf 2056419)))) (node (node (node (lf 2483134469) (lf 9335178535360133824700) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 783718703803252776) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 9372026969911710318676) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307766132963) (lf 127556637229126) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 14161191059) (lf 9482770504547611443392) (lf 14161191059) (lf 14161191059)) (node (lf 33538124849165) (lf 7895909108658213191704) (lf 33538124849165) (lf 33538124849165)) (node (lf 117661570228358) (lf 16577839214) (lf 117661570228358) (lf 117661570228358)) (node (lf 1117020816129425576) (lf 1044912086343876620) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 981886983952621714) (lf 3408193) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 97318390276241) (lf 8855247889082935050268) (lf 97318390276241) (lf 97318390276241)) (node (lf 1108007568553853078) (lf 98418102501424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762097385646) (lf 8781541973183208931348) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 105014166282383) (lf 3383707) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526441) (lf 8264952087519248678956) (lf 12953526441) (lf 12953526441)) (node (lf 69825364451359) (lf 90169885884436) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980549845) (lf 1071946878650286116) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13356032135) (lf 9445881518900173848766) (lf 13356032135) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 1035922481959714860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 9372063014101892137072) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229092) (lf 129757271130206) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117108525703317) (lf 3326223) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390243469) (lf 6862999526919656341528) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794255) (lf 1044933529236733964) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 6493974567954688507918) (lf 1941613) (lf 1941613))) (node (node (lf 51129505521677) (lf 3260753) (lf 51129505521677) (lf 51129505521677)) (node (lf 1532083) (lf 9150666010240467468316) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 1071965574978715718) (lf 8120868889) (lf 8120868889)) (node (lf 70926084186193) (lf 8707655920994969059354) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1318945) (lf 1080949679992627228) (lf 1318945) (lf 1318945)) (node (lf 16845873339) (lf 9298167914032467279916) (lf 16845873339) (lf 16845873339)) (node (lf 8265145767599913156766) (lf 10335420442) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141303956185273) (lf 8707908134668730171440) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 94568470126724) (lf 70926889525345) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318121824421) (lf 1080962876280012852) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691421857) (lf 12013830180) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671546515) (lf 3277089) (lf 10671546515) (lf 10671546515)) (node (lf 11879702695) (lf 8412724187497681911832) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 98416223453204) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091621) (lf 8781541969884674048014) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88521223348365) (lf 3391845) (lf 88521223348365) (lf 88521223348365)) (node (lf 9002857885867424759956) (lf 8855301933377975222302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846151899) (lf 1071986465699643500) (lf 16846151899) (lf 16846151899)) (node (lf 141303419314353) (lf 8191093047033168429088) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88521357631633) (lf 783709907710230552) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221977645) (lf 7896044232040197341236) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321745) (lf 130852622024736) (lf 6510321745) (lf 6510321745)) (node (lf 17114816731) (lf 8560289158177139441734) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 548883) (lf 141304224719069) (lf 8707908159957497610334) (lf 548883)) (node (lf 8265006124671624741008) (lf 1116978479159509020) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100906021037) (lf 9150593972437638709312) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040483) (lf 140749300564016) (lf 6913040483) (lf 6913040483))) (node (node (lf 87970662170764) (lf 141304224751809) (lf 87970662170764) (lf 87970662170764)) (node (lf 102266259734690) (lf 1135030261064368224) (lf 102266259734690) (lf 102266259734690)) (node (lf 680003) (lf 14898937907) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 8707601870102859120652) (lf 7584161833) (lf 7584161833))) (node (node (lf 85232590831888008332066826) (lf 3408183) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35737416605737) (lf 9297915703657241051164) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916693) (lf 1071955128343183392) (lf 14295916693) (lf 14295916693)) (node (lf 110621361578709332299202606) (lf 8117288049742616723476) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18144022421519) (lf 3539315) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543157) (lf 9371954888128416448552) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 96766553096206) (lf 139103322218709) (lf 139103322218709)) (node (lf 1859763) (lf 6936768495413189017636) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1155205) (lf 70927023726687) (lf 1155205) (lf 1155205)) (node (lf 88255274414894044026257412) (lf 1008898685172187176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 9372026971011221946454) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681061) (lf 14764703824) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11068532865974057410596) (lf 8264852997332330070040) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 663623) (lf 666609718650896396) (lf 663623) (lf 663623)) (node (lf 7449976939) (lf 8560289126291302236172) (lf 7449976939) (lf 7449976939))) (node (node (lf 33537319477275) (lf 3162439) (lf 33537319477275) (lf 33537319477275)) (node (lf 132504104607889) (lf 7896071240443822080028) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167513) (lf 1112511165563125808) (lf 5839167513) (lf 5839167513)) (node (lf 70926084202605) (lf 1062930883168305172) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122606218076311) (lf 3211649) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711622825) (lf 9297996777246626889772) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 9932767252) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16443416757) (lf 8560136023695180660784) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 221195) (lf 70927023841393) (lf 221195) (lf 221195)) (node (lf 3154452519) (lf 1144008873016803372) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 12013633548) (lf 17114325151) (lf 17114325151)) (node (lf 108203214755541699262988326) (lf 130857453863016) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117110136283269) (lf 3326229) (lf 117110136283269) (lf 117110136283269)) (node (lf 130304007577741) (lf 8855247886883911794712) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 806234502782550030) (lf 1695823) (lf 1695823)) (node (lf 68726792478765) (lf 8117306060842591354894) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 51131384569877) (lf 3490139) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661720085) (lf 9372062967922403770396) (lf 33538661720085) (lf 33538661720085)) (node (lf 991257) (lf 122057803939920) (lf 991257) (lf 991257)) (node (lf 70926084153393) (lf 891797393983979546) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 35736342749209) (lf 1080956277062172683) (lf 35736342749209) (lf 35736342749209)) (node (lf 9224227824150620029082) (lf 9298239971626505338924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371950412022486253726) (lf 129752707727386) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1121531563521933496) (lf 8707755018878469062716) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9961593105863866925062) (lf 70926620958785) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 128104984289445) (lf 1080966174814896186) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115557171377) (lf 11812134960) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047274597) (lf 8117234002149041668108) (lf 7047274597) (lf 7047274597))) (node (node (lf 14429642887) (lf 3309861) (lf 14429642887) (lf 14429642887)) (node (lf 97318524477583) (lf 8855464059666025971736) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714383) (lf 1044933529773604884) (lf 16040714383) (lf 16040714383)) (node (lf 1135039063399416036) (lf 1044913185855504398) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 121506840682637) (lf 3539303) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515699) (lf 6641602578033813061672) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 87970325725196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153054011731804336) (lf 8191147090228696973344) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 123705863954585) (lf 954846693550620696) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311917) (lf 8265006135112823734324) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555735073) (lf 108862657576996) (lf 53332555735073) (lf 53332555735073)) (node (lf 2072701) (lf 8781713137456840015942) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 139104664527069) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 774706006990356510) (lf 1351843) (lf 1351843)) (node (lf 106115557073053) (lf 9298239982621621616704) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 122058407919676) (lf 15772475619) (lf 15772475619))) (node (node (lf 96767761850508) (lf 141303956250849) (lf 96767761850508) (lf 96767761850508)) (node (lf 128655344124066) (lf 1135039057157390448) (lf 128655344124066) (lf 128655344124066)) (node (lf 1736836) (lf 15570722920) (lf 1736836) (lf 1736836)) (node (lf 128108608659625) (lf 8707655913298387664908) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 120407194837147) (lf 3506491) (lf 120407194837147) (lf 120407194837147)) (node (lf 11216124835161333678124) (lf 8264916049926136627228) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098999269653364884) (lf 98417297195044) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 131407411994799) (lf 8191147083631627206676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 52231030431771) (lf 3424633) (lf 52231030431771) (lf 52231030431771)) (node (lf 4362543145) (lf 8855473075661373751336) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520916) (lf 120955809267726) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8121131061) (lf 8117414159328276348964) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1105927) (lf 141304358985951) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 1116985076229275688) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 9298276029010826690656) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132901) (lf 15972810832) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 83417800140907063963435012) (lf 3260685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906250925) (lf 6641602569237720039448) (lf 15906250925) (lf 15906250925)) (node (lf 180326886932550) (lf 806234502648332300) (lf 180326886932550) (lf 180326886932550)) (node (lf 15906726115) (lf 7305577264003856629774) (lf 15906726115) (lf 15906726115))) (node (node (lf 51129237069845) (lf 3457353) (lf 51129237069845) (lf 51129237069845)) (node (lf 8855301943827497320592) (lf 8265105201110486532124) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 991319) (lf 990895284127760444) (lf 991319) (lf 991319)) (node (lf 62129856913489) (lf 6936696432321592819738) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 122606218043535) (lf 123154966773827) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638710399003) (lf 9371810775139363586092) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862871) (lf 129752305074196) (lf 140202833862871) (lf 140202833862871)) (node (lf 974935) (lf 990888681219424304) (lf 974935) (lf 974935)))) (node (node (node (lf 1206988891270258698) (lf 70927023808609) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503532199) (lf 1008901983707070510) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 12013699092) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407277777063) (lf 140753461313646) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7822230218758660702340) (lf 3277083) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 130304812884109) (lf 8265006119719660945432) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465167) (lf 98415820800014) (lf 5436465167) (lf 5436465167)) (node (lf 68726792429613) (lf 8191147080333092323342) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 103914654638235) (lf 3277149) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916265447589) (lf 6641602572536254922782) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869851) (lf 129754385449040) (lf 6241869851) (lf 6241869851)) (node (lf 141303419363565) (lf 990876586591518746) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 53330676293661) (lf 1080969471201927232) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026781) (lf 8264952088618760306734) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 96767761055776) (lf 70925010329693) (lf 70925010329693)) (node (lf 8389615675) (lf 8707908141265799938108) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 96216999387271) (lf 116061638510494949099438144) (lf 96216999387271) (lf 96216999387271)) (node (lf 8560118009301034123428) (lf 1035933477075992640) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197728433) (lf 16577429564) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129454243881) (lf 6493947545257412608012) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2214797333) (lf 3440943) (lf 2214797333) (lf 2214797333)) (node (lf 11745419407) (lf 9372026936926361485336) (lf 11745419407) (lf 11745419407)) (node (lf 1513271053890756686) (lf 891811142845382682) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135039063399366828) (lf 8191345238716696985614) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 121508719730837) (lf 3260781) (lf 121508719730837) (lf 121508719730837)) (node (lf 2023609) (lf 8855220874082240544808) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 108861046964236) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056437) (lf 999887084515360800) (lf 2056437) (lf 2056437))) (node (node (lf 88521223381137) (lf 1035911486843437080) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723570810909) (lf 9371810779537410097204) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838113) (lf 127554355527716) (lf 8657838113) (lf 8657838113)) (node (lf 70926889492573) (lf 1071977664975962192) (lf 70926889492573) (lf 70926889492573)))))))
set_option maxRecDepth 524288 in
private def p39135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35fc0478087008e14b28b7c307011545b6047914f003a021a8b4c4df09ba3e7443e84db09ae130c2608de31c62456c37291691c5545ae2fb915ea2d317dc0a8897f20b616128b3c6c909a94596161824a89f713ec2c251638aca174a8b0c09f0115456e7168e331c6a3f5e2b288410c06174a7cecf9d1dda0aac7724f9d8542456c7eb8fd9054e26dc7ce515b85420a8c1558fa71fee26de18388818d92426243ec4c31c621b944bf898912be25ec4d289b710a6136c26e84df09ae13048ad887d1dde3ba4772845f22c63b448b08ee70bea16042a58880a2c318148b0516389be25fc4c4895f12f626944db88eb09821804440916322be3b9a8b1c55703d6052487e8ebea2c305dc2b285d30b42168c42387af105121f68ad84c31c621b944bf898912be25ec4d2890509ae386422f831f05c6022c047890509ae130422f831f05c6023400e80471bc6180443e8e2b22bf05442c2487d936e378c300887d1066321c26d8e2d09ae15942eb852d0a26127a8aec0370c8a12828adc4c31c621b944c08969118213146bf8e19228e017c88e8141005a04c47158dcd1b6a45660568830a2af1b2414f5155829a017a8a9c0ad22a315c4094514d89863fc48a68fd2a29f023c0bb8068a29b0aac372514b8dca38c28a4d10312a1451e2619122a28b1f1c3e185d6a2871f1c3e185cca283070422a808ca27f0e0c3cb8668a27b024c89dc2fd011144e60d89108a26f0f3409551358142036a899c13521f6028c86a48df9312237a898c21f05c144be3b3872ca25b087c14f512b9082174a894c26d20cd449e1609125843e093a86bc9791302268c4b488d91182435a891d11100b94486312911f8a1e128a88ec807056a056488dc6e5205e017a88cc6e5222f43cc4b0511588ea121c1c9511386a60d440145111a05e1b92887c96913021b92886d0f90489442e2f785fd1f114426183808ca20f22c438e88aaa20b0c1c044510392d22422880c1b10b9d43fe87f91010bc617bc80a5101a1fe40042ed9008a1ff17942fd85f11ff143f601d851b093d43ee029802d028e016a87cc1ad035e0e4a87bc02d00c243d681786e2a1e725a44c050f1807a128a2eac3b5021917462ea84cf0ba143be26884d30b9d43b6078852aa1531f0c22890a8909b1f0c42650eb882e1fac41450e9876e0a12873c37d06f20732872c6050b4525264a484cca1c7230c4958952935b143c2cf499b933626b2870c9a512f541263e09048a1bf0ee482443c58692044c1e250dd935e26b286dc561033a045a248c3890921081e103848ea1b3028c08b50d780b6001408b50d5822e434e81988b8a1a303d4867c5010a5943364b289a3129524464d08910923b26bc48e50cb82863712864c62f0f35431e0e4835ca14b1f041db90a4a18b1f0435487d2a1871f0485250c18f2220aa85fc4550e5542f63d883709227055c74248b7916e244a1aec34706b942ee3e187e51091266e4d7899a933f26844cf50b98f5a20aa1b9c34d06e542de3f28828933b0d341d3836e8393243c4ce41c5838a0e240e450b5827e39f2859c1e3117642c64d288ea9e133c240a18f26a15f1ec44154975931e25d2856c7c10f560eb43e950ab8c3219aa487c9a9121d42a63f8884ca14f099c38d866ca14b1e943e94f05829e3c12851c7b506e142860a181351e2d427e1a787c30fe21e6a1b6c34d06d90dc61a683708fbf1f7c1e1c349078542763f2884aa1371b0c84cc21f053142561da9094a12f039c0854ac39592151c561509581da042a577cac515e21b6c57748318ad604a21b5c34d06d520b6418877f1059424e3e380ed0a0214aa848c7c10f4e2b8a847c7ad105e42363c7864ea1171f0484549158f5e20ba235c43308d60dd448a892c95cb1f0457244938f8a098c3108668821f1dfc3c8851e8213043c1be8108891f124c1bc848ea073004400580010aba0564266806120722502845c3b70f521f5a844cc1b187a21d4620508786f20e1c1414c4d983a313442d8c4ea10b05cc28d85a0a10706ac840c0ad025141fe0bb907d806e01a2448c8910896213283dc16f20f300cc0344473890a11cc1c9507785ba41d601a806aa0e700cc0be80688fb30ecc3ec5071806e1282837c8ff13422462836c03700d52b9e167806a850f03b4086428185020dec1434ae3876e1f5a299cae315ce2bb42998af295cb0ee43eb4ae38a762ba429a8ae48a7714ec2a38ae2a0d7099c30c8668a0d31e9c3e85067805e0a9402e9065863a418e45d89a51209418617a872aa0bf161482ec8bf20b726244af50598d86135282bc6bd09a94156112879aa0a70b2c37c48f792d223da828c56d0f35413e1e481a9024d41361738076a09715c426a502d805e40b402ec05300b941263d287d4a08f0b2c035407780aa01da822c2bd00d5410e1798088932326a44c84937934624da820c73b0dc540fe1ad8375121a24564d78914a07b009481dc65d096140e64d188b8a06f011403b5035917223164d188c4a067268c46c503191b62694463502f930225a4460502d846a40ae45e88f5933223d2814c62b0dc5409e279872ea04b1f1412f8392a04711443f883d6848b13dc046423b84760914014502187620824086468ba042312c3458ba0a04319cc33c8ba2a03f097c334501d81da14aa61ac27b04e60e4a3dfc7bd0f7e30d280dc04d0969) (ReplayFast.packedGroup 6 0xe944848ff9200e401477a8f7f100e0544155845d0dca25e44bd897f134626944c488d911d62414492895f081210142c383550a1e354c0c784391d8e3e0c7994909836e24247ac4ce1908245f2484c3a522ee06dc27184e509b2130c26082ab121211746aa818f1aba3bcc77d880702a21b944bc897b12fe268c4d2898911b223ac492895f081210142c3858506aa143c2fc8efd108233847638ec11f0702f40f04ec78066058c05680e099c30ef427184e509b23bec670818f09ae13142608ec9022e41d40508ec100661b2406f8f8301d2114c0e14d5d9aaa13640dd8d5d026e05447af4d5d9aaa06ec0c782ab09b2130c6ae86e512f225ec4bf89a3134a262446c8905124a10e622e84d9063e0c8464684391b9d355622e82ab09c6139426c84d7098613047638d5519c23bcc77d88070dca25ec4bf89a513122414492895f080a16141de85d90bf23bf442085d309a646ec7c1c7310e5a0a7c3b18225044619aa763c131026e05240a88e8d9ebe454c7984d5589ae117415584e309b2130c71f8e8d0dca25fc4c489251aa93a3626c8d5d900e38da6aac4051aa70ef44c0c3070d924632484cd5d036d0e968bb81b709c2136426284c3074a3fe4756911d20090e968bb81b709ca136426284c3074a3994779911d1df10e960db84d909ca45dc746845d09c60c3c26b8909036e13648bb84e51d1a41bc22e84e3098613041558f83031e06ec0c483a5100e1b944bc897b12fe26044d189a5131225a446c88eb124a257c4608ec723990e966aa8d531d560e947af4f83836e136427191771f060c3c26b830722c1239e4b688e6a0df05340a88eaa9f0713142618fff223a3aca746c4c509863e0c7be911d1d193d6626c8e3c966f150c59b4d6185420a8c4db8fac9abb13646f249099aba358475882a91eb223044b48909063e0b8c8b0818f03760e947b2443984ae138c27284c5098210142048349073210e408b80a720dd0e9609b845d098a13041548f59118222e445d89691346269448488d911d60c7c19081170232078412b8439014e0e94837c37520de0bb28bbc1b72396138c26c856522ee38fa8e7c13702923c2a8e6c4c509823d64741813720ea045c20481e11cea02841aa80fb01b9472e26c84e11c71472627184d91c7d471e2ff81e6836f06dc70c51c58b06470e8bf894ca38312f47ea51bf8376454a8dec97b134a2532795c8ad1e561cb28ddc2e3063d234e4d288d2a3730e2424551aba356167a8dbc5190a26456a8dac457109946ce28d91aca363146c01d9170a35f00f425051ad807612928d5c5192353144c8cc51a781fe03028d2c02d1afd468e4cc88d4a343087c128519f8d9613528cec6cd21c9466e1128028a32f1354872c6cb0f3506de0db8e289de323644d188e899bb009414b41b7836e33747788e309fef0c1c8bd4ef1900e38aa773d14f011e3b9a777c56521c9337666e90d091e324ac4784cdd89ba137c0db87f709ae15947fb8eed19ba3bbc4008ef09fef13740db87f71fee06fc8cb88011c61465e26b8e33232e38d28ccd15b09a9465e2b286031082167c2e690cf8f8e433a8adc6c70d8a1e6a7fbc1b709ba456c40091791fed456e26b84dd09b6456a8cac1b12255464e22e81e6a3230074250518f82e6146c2d3518d853e009404650d189b638b2778cef10c063f5c420859f21a217327f9c4dd09b63fca85bc5651fae42dc2e9518b8ae204aa8c4c225053d44ae303912aa30f1e043c7882ea30b210439651758f4a20ba8b9c56b09a945ae01a9172a2d315948b35165858642628aac21f052d453610f824aa29705740344923934a248a86cc5df0b09435e1d7848ca0eb131426090d89fa7268c46c918502313e7628885869e570b8c774c459063d3b9e00e91049dcb007c0964ed1858641d2763c50f0b0d3afe01a821f22c906de0db8e289cc715c409748c39312249243ec64504a107a649588c2836f130c26f84dd1f3a21f47958eed1dca1b944bf898912be137c26d8ee9036e3b440d58ec703d2051409e8ee71d7e13ee3028565210907a626f84db1dd2137477784d70d9210040f48ee68803159426a41e9898213ea0dbc98112d223044bf898912be24944bd89a511d6137c66e84db1dd21374777818f09ae11748b58ee70aca3d647318fd3026204dc0a48ec71d7e06dc056803322ea04b477883bd0c0210040f4835501f603627e9c45d12f62694475818f22d13d6626291549e5721f40c784db09ba1314260914b0362069c7f98fd3229a3d644bc89a311b23cac86b8ea89e57135c26284c1011e461408c8145027a3fac8398f2aa30b0ef418386c9053e460e0128088a297452c70c5175908215940be86030b4245d42e6514b89b6452c7165173858601ba477c98911dd452e26f84dd1f3a21f40c781bb1bc6373409b84c3229611748b951819346236408c8307077a44c6364829f22620a6a86bc14121ad45fe4d2895aa2fb1d8c8bdc6c90e5945e62b2917789ae459a8bac5150a5945ce4bd89a511d645a62fe81e690fb137c26e8f9d09b6135c26184c110fa45a47778eed1dd23bc47728fd710821b94773897f1312257c8b58ed10c0e174c2b88ec7028a17bc2c251718c4a12928b5c4c122d545a670c84df09ba3e7443e84db09ae131426191691c6238b47198c871c6a456c30388411c56174c2e8911d0ada)) (q (ReplayFast.packedGroup 6 0x488e3318622a4431b9490fc4cb0b0944ae0ad912aa43b18e4326879aa43715c44cb52198f4e1a7430c864ea42f210445652158bb61612909c651095147be01c91eea41340cc2af9209022d484645a89b2a41f00ec250520d8a22160a905d0330abe046c904c0171231481e2888588a40b157c901c0a30235480627791ff8cba1caa8fec561134547ee0818105072518ce31986590c45465604982fd09ee022a8c4c4f100964412899c4f100960232895c0ad01b543de27784aea1b7159c2b486390f3543562799168a16f01740008076a1430b9c81b503b833a264c7fbc00d00e93fce35b82e70e293f5e02589349df713c402580869d1b0ef46aec4f7130126e6179808c935f13cc85b49a98f0e35724d3c0572265269602990f6934700b486a49a1857247ea4ccc4f71d19265e279912a932b13dc8ca499380ae436a3e5c13b214114ee2aa853a8caf1ef432b46558f7a19523dcc7b90f9520ee3dd883a90731eec41c44a9892a12a208ac0570229046e02b811a8233015c08c411780ae045a03cc05500f10d6e1a3835a80e70154039407b80aa01ea03ac05500e9016e029805a80bf014c02f406180a601824c7c4f71fed261627a8efa92db13647f9493589de40ea495c4f31fad248649a8920920324d448048b5934222d2494c92b125123e649588f891c324ac47048d79256235a467c92b119d25064d2894091e72694479456392da158a47dc98f11f524fe4c7893e92df26a44d34969935225ba47ec9af11f9238e4d788e292cb25a44dc492792d2249a00dc999003525564cc89549277266449d491993462462459c9a31165255e4d18984928f268c4b2477b932e1dea4a2c9950ef5250e4c9877a8ac7255c2b144cd928a13324a0c9430999246e4a384cc92332504266437592360dd245ac91906e9006e45a801a916722cc00d503789ca015481b50df8f82437a876c50921d942763e1909ca18b0edc86250a78f8a429a855c7c5215522463e18890a0d31f0483447d98f821f62571c7c115c541ae3e2906a90931f0c42448518f862142425c7c310951f5e3e087d68fa71f043e947d18f821f42427c7c3109d02de1a980b68fab1f043ea436f869a0dba335c7c50cd519be3e2866e8ccf1f14333501f8f8a407a334c7c50cd119b63e2866ca07b13bc81e501d8f8e4072294c7c70a5114c63e385308a571f1c295452f8f8e14ba89fc4f723111e363c6913ea1370b1484d50918d5242423dfc7b90f7d47ee04982f3034e022c2689098a3f3024c8fbc04b09e2410a86ac0530276028c86a8060a3eb009c147812ca3e70ae484c51f1843e00a402791ef872604141b180d8a3db0ae412751eb84ee093a8f4c03d0a32479e32684a4a3cb13bc26a51778ad245da8f1c7c915394786287849e91ab266446a80c0a3bf133c2d051dd8126069c4188215004602c42388483010a476e17b8392931725a44c551d98c6219043cd51d785720bcc10f82972132134436683d70115475641b8714a20313d42b28605220144ee27b913aa3a718ac37451d18072093a8e6c7eb0539472e3fb86250dd1472604a907ea3770584418518d8f5a20a24c8c6c905ea0a6248bc8070b0909e61ba877b1322245a12ac2790725093612a8021049946260248309011146062818576a2fb06d41c951778ace1e6a811d0231fed45d688b86e6a2df25a41de89270809454e0c48a08a25b22b48ba88ae91b7269446d511b858626da7a0d11b028a05447a0511b9efa04dc7af50b1875e122a83ac6cb231141be1c9804905fe02324add0b112b5404647581ea9fa700742524f3f8f9a22c277dc57103763bea6a0cd411d163a0409c8ea09a83350409a814f1ea535067bc81431e7d22ee4d288ba9a7f34fc6a083929f07118c7134f67869e408a7acc05100513bee0948ef58046021a779c7ef10993ba640386e49dcf418c18f4e8d90860c2c3964107876246e408343d7869e113c1eb4295852a13526b0cd61029a04dc0a88e849cfb0c1c1224d619ac205640a28e7c9ac33a3c0a08f429abb1e3c363866b0e61354e2fc8584931315bc26a497b869e0f5a4afc3070d920a62296c7c70a59236622e831e874b1b343cd41b7836e23640db83a509b213946ce49258586131610f829c874b0e940db84e309c2136426b8d53098a24940d881a7200e3d8477381451ff1249626b81b709b20e946a9808f22da138c2628087003a452c8b78fff028a3d9a262c3a51aa6023c0db84e309c2136426b84c5098613044af818f0362069c80390051ec23b9c4928ff9100e1b947e9897892bf0e946a9808f036e138c26c84d701160c1c4af4973934225ca4afc4d7011e022c171916d098613048088fff0556201c372897b12fe26944c4890512be161c2c285d91dd208540b785111e71354e1d281b709c213648e48d53031e06c40d38f61124a3ab40a0830f098a130402f918111713556364829a9aa706dc27084d91aa604c46aa8d810282054c6e791591b6d35566aa8ff902b23ab26aac1311aaa3aac0a281571d06454c73a4d55826205040a981591d19242e495890a9aa706dc26c91c9124a138426284c31b0238e471e8d53223a38da6a9c4d7098a130c7eb8e411002446a492c2ab1ac12426280879a874b06dc1d288d989b2386a21cc2e1060e1b2489643a5836e138c27284e109b2135c26184c122ee) (q (ReplayFast.packedGroup 6 0x11144bd53ed809613c404453eb8fb620e29f4c7b10fd625ec1bc844d21360db29f3c43508d14f9608e83d6a7c71af437d47e58fca213286cc55d21b14f862b293df89e613528f5c03d043e19148f553dd805e0acc02e53db8002016a9ecc76109ee1caa9ebc62b20594f5617986c909ee44f48ca84d5004a069c8eb50279082409a8ebd26522ad26864d091d6a7a70ae410f84d30ad615a484c829d05e225ea9e8c2cf00dd4f3e22b8850a79b1fdc2cf53cb8d6a1fdc37d53c98b42169c2ad87f7278f24644bc86e495cf00d457353c589a243bc2e6845710954d7e9af9080a5771d9495d51dd82c247729cfc565273d4f0e26986f8a78305842b585a0a77f011c23953bd806605f403753bb8d821afc9dcc51d24514ed63b5803705ae18f49da53b7829e016a9dac06f094a167437f53b3a0b61602841c15b21051aae3e086aaa5c71bfc37c87e725c54ec631e91b2a75f18f494253ad903218242d184d30ded4eae01e864509494ea62cf93a78d821afc28c85130f354e96467895291f323e44c153a3a1c6016a9d0d1c30b114e7e27a85cea73b1b8c817805ca737157c4a05399836246529cbc02d00b94e5618e807927272314481461d8c3a186401484b3096213b48765391a2060c829c7c6030b454e364629372a5b34b643cd538b8ae2072a9c4c6bd0e594e1e24f84af270b144c2955247806e491a969c6c925a54e0e0558392a70300cc980537f8fee1bf29bec7eb12f54dee07d80de819b00a40668252a6f306fc04353518ade4d429bbc56f0ada4d5a9bad0f312354dce02284e500e9491e0568ec7248e01ba9b8c16326994dbe2d98521095d4db61738078a09b13ac826536b82d601a29b4c7ff0bf216229b3c39d0f714d9633484b4a6c7168c2d087af0fce1e6a9b0c0a3265111463f8845110954d7e227812ca6bb0b5c03547f587aa1fd29adc5010a3d4c560cd85e126294d662ba857326ad411601b9044a6af18d4323879aa6ab45fc93e5353a4fa4c3c4678962a6a31b3426a534f82d64d32822c09120894d3615e806ea697148c2d9534986aa08c29a3c1e900c14d1607a852ea0831adc82053438eda1bea9a0c55f265217848199240a67f06544d3533d8f5a193a99dc56520b14ce62738918a3b7021c8ed808891af235c4b1533786120c2c1c95335831e0ef408a5333837e07041c951db88a6476a998c5090a5949f62f0927ca65f059c056812ca65b02bc995c5250a192486966879a8ef724843bd5329832a4c9e2b08116a64b124c25a5323808e01241c95321807a15d42b9921d094945f60dc917ca63f13c482c531da5ca135298dc55f0322045c77881e2a4c3157c0c89261022d469e28891a6a63315340f153178336179c98ad30f1197078c47788caa627013c1c9530f89d24c3a988c0a301814c3e0cd8074a61b01142728191026a4c2e03a903500b547b610f91eca6131af4825530789da1352982c64b23654c0e364904aa6030b2c03752ff8c7a41c297ec299004201ba97dc2dd006a01ba97cc66109654bde8d188dca5eb0a9402e52f3844a188a964c7ab25914bc60ce89a2a5df0bbc14c52ed89d2067403c52eb8fd60f5a882c4f722094ba630485a2a5cf088c014513d89ee44f2972c6c125c71afc3cd52e181b2036c3db836ca5bf1ed41b952dd814604ec4c952db8fee160296cc0ad25994b5e278804b0962196c31e849d0a26146496ad1770f361b0426a52d3860e0a7a968c94112cd4b3e37c86fd10321dda966c57507aa04b2965c2bf0df147fe35e84ef0eba47fa956c4e925594b261d687d4a58f02bc28652c5804e093a071c6bd23c90376071801f01b94b0e2b4856b12f5474610f91d0a5831b0c15f8298a57f069c04652bd8ae61e6a95dc093232a0bf489f81af035a43e461a848306814ae637b92b7903e45dc26a52b5834e48ca959c1a7245e48ca958c13b24bd4abe3b4882aa55b067403a52ab8d860afc93652a98d861be2953c8bb00c14a9640c86f6a5470ea41b752a187521edc1b7529f812a0b5c836529d8c7a464449a529b9172018294cc03d0c96129294bc8b1115e1f944285295811207bc046529388a21fc442850c98c764322948c6190cd125d626886f886eb25d41ba528f810e011c1c9528d8fee161a945c5010a554a2635e87610df14a1e46f84cca50b1af43ae86f8a507192c838528185e6426a93fc55f023549f62ae8582a49b1574926527b83d2016a93cc44d12f5415609085730aea415414e52778c8e1bf43d784a4a4eb1ebc4155273807a192c25052718be21622937c50f018149b63b5863d0df149ae37e859d094949a601980e0a4731d8c4cb88412471499e051813f022d49963f983d6a4c703bc0798028a4c3237c4658074a4bf028c08b525d8ffe1d44374525b857a264292cc65d0959495e3129070a09713cc825525592f641d2929c625094149461718076a49f1ecc327524d8bb6160a925c0310472448406252498ffe1d44372524781b61ed412383ab06d9491606085530b05490e047907ea48325642c1523f91ae260a91ec09524770af4836523989a61c9a91bc14300bd18ce11086329fa73f4c49a52358c8a0b82919c15b210148c632884b0a45f133c179808aa45b13c402582e30119087610e8028a457157c08c52298a2e1e6a913c4890ece0d024dac921136948960aa802d00c1) (ReplayFast.packedGroup 6 0xa414e8d430ce2134c2678d290fae0864443889b0e4e18647f84d43848209fa694c0630131341e1c584530a8514ee07c86711a0e14ec6944d3989be01e269bc4d322d6018c1b8829d08624992695c033013134a62c885650ad6439c2b384d31a5234ac3eb88ab0f86210c38c8543039a427c07980ef044a4bcc24d80289a5722c445687d710860df40e64d29860a07341be87d7220d14ee68380f90ad215ac2b2848108ea11140e683910a86133c2b2856b08ea073424385910a75342602284e500f514ee33887d70a75341e2c880f90ad615943d48d0708ea073407a80f31a1114ee29e853a9a13133c2578eec9a0f15ac2b284cf115622c44218719039a14ee07a901b1dd903e629d85a70a3203e25b5cf4d01462daa67cc26d1c01336e15682a705563a42669c4d30ebe1bda07cc53b0426122410880f90ebe4f8c16580988d271e7c9b3467d8cfa1a4c34b8ba096a339fc7308e7101462d42464ce791d0e3a8c7338f5d1d6d223e26984cf04871f143e1872681f314ec2d382130902122423a848709a6133c46480f90e661d8c447873105c60c0428d82130ad615a422284590422159426782431a92334c04c8cf70542336c18f8903118a33e46ce84b918ba366c615839299f34bb471c903709be01dc01f84b11c59336e6d88565014633e46948d371eba336a67cc4cf072630ac7764cf789a601bc010829c927733dc49d92ed118e233446d910325ba0c7c791493b9dc624ec7614cf79f9a3cec49dc93b063d338e0a0805e99a7134c04c916b19a64bcc651917699a7159479a84cf0c9e1e2401b806f07260a846158cd3096e3eea669c31f120612dc4628eeb25da3fba615c04d096124ee48288bb272d090e109856b0ad2111410884d306a21e5c14e809922d6018c32784a081f3084c464888b0a7615ac2b48481088a11d4243821109a6133c453872b0f860b8c180893b01f20a746158925048646ba582cd431a0e338c6b4903119ed091e01c80d88487084c44584d3099e1cac17188a70f8630ac150856b0ad21204222848908b2159c2b28249048e090c582921c96a33a747388f5d1d312cd67a78f231f9a3ee47ae8ee2960b134c267872b05c60d4c88980d9007e2c1425686b11a1233e45a88b3519dd2d463a98d2b19a633d45a88cea9a57028c5b581b7063e241448188bb118a4e5c03b8cb29a1334e425d8d2a98570a8445387c3042612042448475090e084426782e100c612b46154b359c36356466f8b351a012c165828d08985730ac616c38500a2444a615c27d06da084c2b58569088a11642b28393185a4b843588d491dda30ac79a80a3096e3cb2616c0a101561ac4615c5651a9235ac6168b6b9dc230ac3a58b6b16ea30a409e8e1a9dc33cd43a98ee11f963edc7ae8f20985b3bb479a84b7185a3baa776c4bb097a38a26b5c56b0aca2c247768f029a9315ac6a2cdd5097a373a49dc88b114e1f0c2b585690902111424485670aca134c6a28531070a03dc0789177044a0a743118029049224ea6a2c5670aca133c29580f7096124ee03182e09117134c267888b11421c9a464c213090e14ec2b58569090211143e285430a7a0b8c32885651e7a45dc3eb865d19fe352466f8d57206e13940228523119224ec2544cff896e320a67ccd01096e33fa672c0a318512c161a68ce51a8a35ac67c819d027a2c1279ec7c50a8614f477cc6590fad3bb677688cd22060c7c7de84b91f893bb677684b9206e3be2584c56b0aca2c247b68f4f0eb23d92584cf031612028c79e8fdf027a30a477187591df13f7e7dc87591c353cf67e6875920092c2679187591e6d2c165848b0307ce2c12781cf3d202e3f7c8188f029e6b386c77b8f35200640c60518f5d827a30a27a6cf4d0ea63d8a616cfef1faa2d460ce8b5096eb1d2c3a68eda96d71d2c3a68f1c96a32dd45b483e716d52cd6051813d185230ac5a88b2f07ce2cd2615c74b0e9a3f02614d2ed2062264a2a1d15720ea0d448bb453d8e461c6c453453b8426134c2678591102e225c443889b0e4e3d74299c5330a76150c29e85371859150e6158549186114ee2a7853b0a8630a2676d03719da353496e8cfe81f3009c012802101f209829c1c03901ba036c1a693829fe33fc4a2286970d122e72a22cff117461a446244ff18d261a643468b9a9ebb1f142b385650a560e148bb86630a513bb67f88f5d25da3bb28a7c5690ad6133c18393d51302499489891570042453a4c0c213088a2602a21c05f118222fc82d8583288343cca1fc50f22e150f62889424a8771adc26e8918a8731d4c27f54378da624628b8d1710dc550d6420912ea867063c29085b8a8630ab439d86e4a85f05c42408212a85b028ca12942b8aa60302a14cff7022d509e0a1855f022d50960aa9403284741742c154218aba136c4a0541f826a0ab402f540991762314a04805aa83b23bc0f1541b92b21612a0cc8370b6d505e0c082d300d944468888060a82b15c40d585cea4cf157c933541385965046361829ca81f1444926540d91c2258aa05d0e309fd50260008074a80f04b4a02c0270539500e016815500b5500605693ff879a04b29fec2670cd10986014911304c20e4a9fdc7e70fd213529fcc44110714fde00e802504a54fd618581af01154fce0bb85a0a7e322bc45687a515c54e76017862b27394fbe36491f2888b)))) (q (q (ReplayFast.packedGroup 6 0x40ea054c3bf014e133c269856b0ad201a40bc817302ee26042ca81310aca1e9c1e0862f22620b8c5a880a91c363b6c7e08f4b1f8a0ad46b540a98aca15ac26784d30ad201a40bc817302ee26042ca80a70f4e0f041df862f22620b8c5a88053220e080c29e80a90f6a18942c981310ab60904016805b11722314538871d0732190c26f8077001a004459a89190e961b5413546438f4e0f04317913105c62d4476c8ee316ea0ad4135cb6b0c860b841354a71805a016c45d894d117240cc46288c121e6229c3998763156a3b647628edf1dc60ad405192b10236136c37483e709fe16b45384ab589be40dc03b803f096212f47dd462f9ece111445542418ad6159475e8f1f1e0e39c43d391e9033a3c8c170828f04810f06244876711610efe05387850efa15a403485950ace4d5c669439994022a242a78a9c86b31d7c9f14279a7ca111410b426b8f6a1e9c1358baf175a152455f426b84d602f45e28555178109ae5618ac484832d9c5b0854f156902a60f893e5220e44c2053c4cf09a615ac2b4806902f205cc0bb89810b262ba457682f51a9235a4120829d058a0a842ca859302f205cc0bb813119a6352417185670ad218bc0538cb326ad029e2b585670ad2029c65c9356814f15942b58b510c4a159c2b480a7199a4d5a053c55b25da067461488c7002a00141a580a30152029c46d88f31ce632d465b8e6f023245dc11b8235077e0f0430a839906b209ac13c4b059d5a3a0c6728e748c5f334c3178b050ace15a42b585650ab64d5c6748d3525e233f2582c5670ad233649ab462f99a60b8c317863d0c4a159c2b4856b0aca33b402f93571182335c582910304da1d6418e4ced9c363b5477b8ec1005e09b41ab8061205608e2317ccd30c4a15ac6ab8ced1c363d246808f0b005e45dc1ab80610c5e23047b188f704da08e2676ccd31aae3414274875f05c615ac26984cf00be230445c9103118a40cc81b8077007e3984733856b0aca33b46a18e698c5e45da733c56b0aca133c25889350cc62c148bb4e6185c61d64795831d0e4609b42588f469a0b159c2b4856b0aca34149ab4d5799a60b8c6b58e61005a334c1718d6b1cc218942b28061118222e447b88c51cce386c7d58d5706ae45dc11c862f04da3cd2733c2e309be01dc0078dfd046e0d5c70f4e618ace15a42b28cf526ad35ae9768c29118e00149534d498f8e1f0429942499cd239ec75c8ce51d110906269806902f205dc5748d69053a2bb417a82e1048209242c9849e961303c4014424195d22bb417a806902ee05e42698d69053a0b842ca81731a92133c2b585691302090401e825092771594584893a84830bd418085670aca134c26782411ad645dc1c28377185a0a1432e852b095935ae17a83010c664bcc874853c9ad30d4411291769a9326741b783ad220d350e76590371eb52bb6683854295d315ac2b4806902f216547b3897b088a22b445583790ec61f5a4c0c307252a4f5400e80250096012414c9157069e3d9c4bd90230e620de43af876321560b84335828504a21e041b740698ad215ac2678069060e341c576914f13022064669926515d2150a576c06915da120440e82190426169c03e818f035a146416383071a0e0a842a1834f22ee350c26785670aca14ac69b8eed1861350e26984cf0ec619643954c318ad6156c87e8c309a6f198c25a4d2991be22fc0304d0789a6133c579c7c50f861cc2576c3070ace15ac26984cf05320a6c0128351044a022412281f924ca207421885a70f6e45dc84f87c1115514ee3db8370851f0ad41598f9681f303e47dc82af1f3503e615482a51f41035e1518e9680d303e42b5856501ae14ec034844f051e11d693181cc80d314ec06b80f908ea205c03485a688eb15ac2b28d07039a0e4407980ef0a860a24014406981f2035c29d859100d215ac2b287a91156210c0e680f50a7d01a62b5856503f2120423a848900d207341c880f301de00a410f828905c2150c5748cd28a77035c07c856b0aca134c29d9265053a0a6c1a88225060a07341c880f51a5114ee2b5856509022074218842f0b4e0d343db844f039a0e4407980ef233645da06bc5650ad603e487384d3004214ec4c8829d24ca120440e84310432169c06b87b71a6e026229dc02101f215ac29d82bb05ea475a29dc53b05920b04576453b95e614ec07c85650ad600844d881cd01ea0e441c284d324ca455c39192f31a5345dc40b85a70f5214fa579c56501f215ac01089b1039a0e441c28ae922ee186426785670ad2134c579872b05ea4d5c1248aec95e70924579453b8aca03e42b58021136207341c8838509a6133c29d824915d245dc30c872715e71d7c3b38aed95da00dc04c4aed84321204244907f05c12ba640b87b30b4d14ee07c85650ad600844d881cd01ea0e441c683850a76439c0c7855b09a6133c574872d0e4e4eb417a8aed0b22207440b91770cb22bcc150806305c24e0c618cdd51b7a268c6c348c99d0e23240518e7895e7086444b853295db134c26787270aca15ac87385a7114e1ea477c91769363114c227915692df1f6c9f5880912de26c2574c7671a520864450853f8a7e2bcc574855115d92bce2ab8553186114fe29c853f0a822bca29dc5650ad603e487384d30ce214ec2d3881d102e499468381cd070a0e341c880f301de45dc2a1822505ea) (ReplayFast.packedGroup 6 0x33661b2824a99a70b0484c4cb782ca46fa618c171090210c2609c143022d2fe682e805e8c930b6c3618b608c6f192431b879a97d7502ca01471789e225444a5898b128e16dc2d8818f0a42023425a82e30ca21c5a0f9c20503e63bea5f3c08d03f602225f2c5dd17c7136c27f4be1890211f43bb4bdf900e1adc888465784b2185c32b4bc189ee012c33184b0977b137439c84fe976f41dc10292fa976b0f3414d4bb3858a13125d6c6bd27c23bcc26a4bab936620ea5d4c2df00d92e4e2af8139022d2e3e0a885e116eb157448b4b6ba37a1b8a5b3c55d128e23142f0930f033600fc9b74b61843e0f3414e4b5189a61bac2d24b358fee1b8258dc2ad00b91b5623186d4960b18d432391770b3d2bb626182b30dc52ba61569146956b021c10b804700924452538c0f50a55294e31f86fe949f161493d89628a1b02d42864a49a84601824cfc7af0a3d260604781b11df525de869805a9277206c37f4901a846017a47fc4dd1b8123f602792f891c7013498948c98aca13b42e6489b866a435a445c14104811efe01b84a48e372f342a78bc08e33087c1294183a366060a36ac5ff03d5197e36491e48c870d5c555462f809613c4257461589de49622a8c0ed0a59150e19282968a7b08ac11684088a770cc424744fd87ba29aa24dc2af00c110fe2cb87af104d103e0c0806e878313f452643b18a5614ca1a3d21d21e10bb61fa83fb07d22fb212dc25b04f22c641ed8b1c84f3096c1ef83e51755095e051802d1a52046a100c34d0402095c5d983ed1631096e58d8ba907e22ed212bc20107ce0f945914201869e0d345db8ba907fe2c6a0e6c34f069a09e2072c0f91d3d035640b8f3e814f05e4217406980d22ef45d983db176d01a60348bb507ce2eaa034c3e107e62ea2031c0d50a750146321806300d2134c05385910a32014424d80e506fe0ec48bb88b111561c6497940e5814e014424d801d039a018c2c883c10a3614642c9864300d215a42b584d302160e341c880e922ee4bcc29e8543221a18bc04c848104290146053851b0a321644031806900a2441c243810b072235a40734051839a190c05385190daa018c2c8851b0aca01a484985670ad215ac26984cf10a61c0468385431ad245dc31780e7053218541ec8481021602dc150840f116222ac1bd8395076a00a438c84ad00a201c426784ad0f7e073c7768c31040210fc2a880e50a72095c12d865505da24044bb4257868e095c5c94347887e0bb447f88fd116a24b41a393e717f1154621f855105da23fc47e8973125a19549f38c128aa3095c12d8b8e840308045f2855117cd08061008be30aa22f82100c0e527ce10d4498892d133e238c0d185ab17be1a4c5f541cd814e14642c8859300c601a42b4856b006e41f40378209058e22ac883862f0f86150a053c0a70b4e05dc10040a7814e03ae01b849e81cf03ac0738028814f190c40b86d50b2a20641cc85670ad215ac2b284d3099e029c252865f27a648741c8838b111e341c44d83070132073410a46d589a61d8c05e888f22ed029e40b88190ad215ac26984cf004200f405387c50daa150c14c8f67225e0b8236ac2f5060a0b844bd829c8cbf193c1128619014f197c393872b1ece029a32fc767110a0b84398829d060a25ea100c39900c601a42b4856b0b4e0f0431782011162441c3af91308c870d4c1a6830106ee0e140858068860305cc28d803b01c1034e26f807681971c6c25840a9869a0d4c934406380d2159c2b58565099e1f041dc80a91ad2018c0b981030fae40743b186430b4e034c06580290602197c92c80508cbf134c18389990a860d3c1c9430189a6133c32f83010e55190e3b187c109a6133c44b8883131e1cb4393830105ea0c141df865d039a30b46958214877f0c041828392873305e440e85a684f305e4240881d085909261368b9a80c702a403483b90f82159c26987d70ec6018c0bc8481103a22b405e9177213e0d3421640bd8c6202f2031c0a900d20ee43eb87c11ad215a42b5824902ee042c84b8385071203a4075917712f600a432c8cf71116018c10a424987721f5c3b187c11ad215ac26984cf04921a74395872705ea3d9c14e863d2469092626980bd22ee0e1408540bd8cb24bca054c7a90f4e1272053c29d05ea0b82034c4cf09a615ac2b4806902f205cc0bb8981077e02a4187827900d205e42b58569060a25ec1718131049202a405e82ad00be2304881830f077e029c0bb85950b26134c8f482e1053a008425287b50f4e441c22c8203063e291452a8a430ea60f9c70d40bd849202a418783bf014e133c269856b0ad201a40bc817302ee26042ca859307320b8c182897b23d20b8407c829d004212943da87a70c82441c22c8203127629244f68a43017a3c3a1ccc0a9061e0efc26784d30ad615a4034817902e605dc4c08278849302a418783bf099e134c2b5856900d205e40b98177130204c42b2839904920b8c13cd131013209e21ccc0a9061e0efc05384cf09a615ac2b4806902f205cc0bb89810b2a164c2b2839923d20b8466d864322620a6431780210f4e1292321c2e306020c14464897b053a008425287a7220e14f41018487149e294c13f868314590e6618781310ec61f34458862f040644c417186430ea60e62321cb051cc909ae4a584fe815301a42c980a90939090681988c509d2)) (q (ReplayFast.packedGroup 6 0x374aa43c4dd09b238caa42c5dd0bea394a241c48304f60d0aa41c1af1869434626c90d081e7024c17e93d927ea1af427b87610e5a03cc19f879309122132a40cdf10bea379a965c6c325953e462ee85f51f2151fe3e284b4a8fb0b5479e527d829e49f2a3dc6f709a6167aa3cc76d09ea0bf435e9184a8ef36dc6e790d71c7151d626d94738ac22462529c76b14a551c62b08195023151be36182f3053551b636182f3176951ae1a9834f025940562f58601202951a636186f6a8cf063c41985b6a8cb143c48054638ad63a8aa30c0ad02ca00e41b280e0a8bf15d495e5279853a49e414c545d84a64fa437e4be38bd62f8aa2dc8bb28a5433636190cca8b3009c0934eb782e2069c75b54578d861bf2a2ac4d30df9514e4a68be48e3300e41b28718a3e306a48f85451904a1692a27d40b00b54f6627a81b101154a3e056812ea04b134437e436d8f6a0db219ed0f9251d03ce17e84f70d7a4f6489d872d067a0cfc04580f308ae0ebc812544d8f8e03d41c946ab8f8a1aaaa25c17123f6083aa24c65d27b1511e19e833f075e0a0aa22c82502f23bba8eac4e723a94c6e1b2824c97bf438c74b470d89861c32234c85908d11e2615a8bde8c3b1e2430e52618272498282ac4d320a9482e09c931aa413015c90550b780ae4822392d0bb0e49304e26f90b685db050c609427985da09e2978c56125e1095e09d8256a73b0acc9ce5247a48e1efa9a0c139268148e627992389fe71cec7f9511d80a644720e4c39d0391341609c8d049e6b181c79a4ce3856a338a147c2ad051d30b61c18c2c80a3182402849a1812626829ecc2fd27b1498e1649262a297023c8a54809886e202232bc6790cad2d861608b609a6f13bc69b40bd8d9602f21ccc609073147ae15c91eaa7d3104c9f453f589ee4fd290dc1ab2435481609f9204a28313d48a049ab883a26aa5d9c6c317654bce36592f280c70eac031542381da433a319c6c50c6543b63e390eca18b1e9c862540189a21bea1b3c79b06ce094a553caa5150e21b455353ff8ad647929f7c4ed26754fae2b581610b454f96231831ea7ab111c18653ad904a49ea9b7c73b0e254d9e36186faa6c334d4014534b8aba16ca866c3cd280a049a384c7090b6d1c362ae85dd0e0a1c345f290cd0b6d413e056904f08fa056c75183cd0576134c7dd829d08520a6c0d2802500420d84130527f85ea0cfa1a5c2f517690d261a5834924fd42fe85f8726a673186434f901e9d6f02b475b53138aca18142d04cd98072336297cc5f509fd4bd68d188eca2b317dc2c150df806e01ba0b3c16722b1225644a90dea5c315a49ab527b8ad605b42d2504f82be413a932c1ab24c949a615d83c705e20a5a932c57102be04a2931c6c3078e0a6a92cc2df00d548d62ae9424a3af00bc1598060a3a3003447588d30181419e1739066a35f0ab48cdce9721c63c7a8ccc02301b52a6e3298a9aa29f17f473351378bfa13fa898c129099e021a897c27723a103260648028a21b163426a51078aba1612874d3bd02fa00cc056856b1d8e036c2d287b107560b0c1b650d782664d8284fc2dd0df94266048913aa107058c8df506182664c4281dc7a90fa140ae289858b2331408e364876520c1407632291aea02f12542ae84e112314016312849c9fe315c48414fef8c7a12827efc55d0b0d3f369fd882a9f971b0c14c4fc58c7a12727dec12524c934ae0cd84e90bc215746954fb9806601ba4dac5010a5126a62ae93388fc71adc39a86e28e5f0a94030443d935225ea1e1c43d0fc60f0c4da88388e531cbc268872883933ee40e4869296eb1774a1d895916e93eee0568126843b013c10e4d6182aa054c70e4725909e42a4225842e8e431c8439284d49a830bd49f7491d9ac23502486c91d12193ee63cf835a93570e9c497c7b106d9243e44b83b3209122de0bc8f6c90771154427480990b61f6c41d44698fb610dc486890f116e437449789ab107611a42f088089f6f231400880749a8713ac6a14fa1a74a4bb27cdd02b046d3e5e30282129827157c60990d300bd3db640e85a29ebb1eac7ae4f479e8e045a7b2c041008622d27aec3ad0fad3d6e1d687ab06d93d3e21285a49e9b230c45f4f47898201d279fc76d10361bea79ec8250df53cee190906300bd2b963d48ae49e6b21140d985d29a5734ac2d94f2d919e25aa795c5e309fd3c8e03c9393063d3c862ae934a9e3f053c02f4f0f8bb2174a783c31d073e0c7a781c7331da93be6163840e9dd70a8c46c4ee383023a22770c16b00dd3b66154815900bd3b562f784fe9d9700bc97a4ec38ad64ffa760c8230f353ae62b5816d226d3ade1e681269d470594a004e9f809600a274ec16320f13a669c9831c80db0b1c0364e89806a3a2274bc5f709fd3a4601a82d900d53a2616c806e9d0f3bc493343b5876a09f273fc80d0f3539ee278804b1df612bc0c785210b6539e61d5836a9ce3012c27880f5095d39be36487309ccf03fc0f147178096254438b898b09961c426a1cd4300ed39961e982969cc3148425a4d6b85fa02449f64d57a38616126a4c2fd27d9065e020819700e9350e466898b0e2934d60128493096134ae4b588cf00e934a614b8d07804e04b2682c55f03220462680d06500bd01ce0c881e711d623a446d88c500f201cc2608cfd801a045a676c0b1034a04a2674c1512325) (q (ReplayFast.packedGroup 6 0x2d42ad4ccd7206e3472a8fc3532a3d569e0a38060ab4b059484055a38f8a1f0435855a1869a0d44125559f89ea06ec043557588fe55d2acec147029a36ca761c16d1d85566e0a781471b7156660a6814f1c39565e15d958aa9eb087c934812304de087c01c812304ea0e4c47194f49a0f0f345da829709a6341a80dc4932035565617a9156ab2746fc6ec5591908245ee17a917aab1f26440128244ab1b0b340b692c51061561e3b79586ab173a8c2698bb4ab130bcc8995579aaf22642ac3c47f067556163b7958388fe0cfaac0c80108c21022abfc5fd1bdd55f601284d1053d55ee0d3812eaaf30bf48ab898f05761fc41eb5577869e0d4414f4f5f82b205047af4ae3a52e4fc4571877f10a155d613b876f068547be0ad91eeaae72004a70557181260bcc9ec556f8126268423e82f3067155b632e861518561c9c85f852b0f222132ab5c4e9123155a63ff94e0a5e7198c979556785ea0aec19d556585762642ab1cdcf027636daab0cd411be9557e82d8586a50f014c2b0928725b95576209829caab7196c9794d0985c63422aaccca3193e0e4aaabc8e30a4e12d2aaac26f05de0ce2aa9c6b70e6e1b82aa8c6b70e6a1b82aa7c7c30e5155362ae8580aa97104c0965549804e00840705547869a0d3c214554589961602aa1c2bb067155062ae8e1ea3df02b48f7553f8e6e1adc400815322210d8e1b188e2a9c31cdca70553d82a601828f8c56b19da47c298dc2cd263547c60b980390ad648cc05691f0915f1f043e188aea92306ac0af83cd231503a610c80e90429210e166949088d70ba423542fb8ede13bc32e884318560bec61a553b8d6e1ce437255398d6e1ce437148438ede210aa9bd45f025d1e260ac8788a79f4f3c109484389de197449a86b11856013c3e7839305f70bec4218728a04713bc32e9022a4ff0a8493f51b5a3ca1cb49f08569236954d602584aea9af053c6a9c7ff1aa51ef6a8d819529ad1eee3dd87bd0e2152ae2b5816d0b4541d61b294aa874b0a7c83a83a4aa6704ec02d550baa1614aaa98cf671ab94a6e09d9517253553262f394c8aa5f04d40f151078bc2441aa53c161294d4cd68999335052d54b602c952b813e4622a94c1730b4d3c5e0b0856b1e2d549e0aa87ff222154962b08256a8e71384a3955238e761d348064977826a25dca8d5521844200a2a8fc34d01bd4f963a893e4aa3b15ac097551b826a4ca2a1bd4370b0941968328b1aaa1f1374a874563814a028c2b1551982f2169a7d3c2a51f4d452e3668298842f120410b5131a262452aa8bc4e728e5545627a81b10119544e5b083cd02be134c0955109834e4422a88d40d24cd543e35b8712aa1b445c37454fba3f653eaa85c50101b55426290818f269544c600e801f011e069c0ae9130aa0f0d8c06e55058f8e1f0c2e855038556201c3745501803a4412a7fc5611282261a495c1b1125553f60d88307226553ee87680daa9f3201c0a28584a27313d489c4887910e4272a7bc1a7237512362f18a94888f111c24654f5815600a2138c80725f9091e0bd836504e2009c12354f38d6e138c48c54f18d6e138c4a054ef831e3a32a58c0ff296152d671c8dcf296a51da483c8ef120d2516225884e8ac7158c4a254eda5e61e6aa33c4f7060e263ca33808c850f43b407080db07560a1aa75c2210c4553a640b859e8893015c22454e783922f52a72c5dd1bd14e3e2b2938ea9c733dc6e354e18d6e1b92892c03505864492a6fc6b522c9537615588072443054491054db82fa1692a6cc7230969535e0f180a126f539be27b87c30f8a0c1c73754d590661cc2a69c0570ac24b44a5644498abe50ea20fc449083e122a5bac55d16e93f262fb8fc8a9a300145c9423f847e0ea4211836aa99f452418e54cd91b62e4aa65c1650259532629194ac91b30aac46c4123843e5322077c08909a213d4014829f010a03bc09154c985823362a63c1952325531616089b6a9871d2c39c8fd0a0331d1c3ac9018a983063c91654bf804e092a38cc2c10e3152f60dd8eb8a32704dc8c9430b861644ca7bcc4f11ef152ee1558ee89deb13d40dd8ef5025d52de8768028a4bf04cc92f53c78abe52da97ec1eb12b61622874c6b70e764f1a494c92913053d3e0c082c725f93b1e76381630ad64ef47a790e8a233446437454b9802a0312a5bc1390b0552d602b8561250d52be10f94ae85b3015c2af8e972876252a138c2d919b1095613882549e1f3a5c85b894a8e2b1adc4a68987177a1c544198f0ea96705ac2b585a4a96305240f554af879a0b0414b54ad832a15842d95119a95a0c82772cb8f100e446267bc2c7079a05a467b8ee500dd52b68708904a95702b40b28246a95305aca53c56b025551ce02b9472a51f15c494754a5879a10baa51d36309a952861e681c6889f063c8994123889e048c0e3549f88c60c825b5cb6b17c552760a885e1171e256c8c9549b829a079aa24c6bd28914cbe2b5932e9e8717e4782c46103cd1f2e3e58f05028e05547a14f058f963c1478652c5803e4b12a4cc27506c60932a4bc14d02b23df29bcc04726f152562af81430b09524e71a85e91c5952461b28171291f11f4218548d89a61bea8edc04923b53de63e287c7009612d278bc1a702552d4637f8b510df93c4e78b815902aa3c4a78bcf7902a63c5aa45c14102a636aaa44c55f0aba) (ReplayFast.packedGroup 6 0x189e77d9133065a0ca455c81d315c1170e02584f12462156639c8bbd12a2254c478898b03c65304a8741e58bee17ac75a40a59b6e0294b1b87011b0238a471d802d028e13c402590fb1d82230445e88bf1bf243cc8d188ef007a189c08480ff03ca38dc28880c101424d820f2c0ff007a38ec39a84f11916323c35b86cf0e02159426a8559031e06ec6e780a30182143c9e684a50bb2180c2e1862503ca39043b88aff10b65542313d6371c5238e407f89b88ac7503c4e389c52c1d156602584f11df644ccb0d82f7065a0ca455e84bf15f258fc33c868315e22bdc57d860320d112fe30f8668814b58dc3388db71b0238a4016814709e243eca9a88bd117e14848d1895520b6029471b80ff0a2217cc2c180c70ab2162426388070ffe158c0e440a59b6e58dc87d88bd234622e481988c121e6051c0168c89191a19c435b901d1bf20acc07f90051c364e1c2b293111c821cdca7086e30ffa1fe43128627093a143c06080a5097e24fc4a15387ac7651da8bec8ef2c86078a0dcc76f009613c425886612a6a06e48be80f5186a1f3c242852b270e0eec4548783007a20741b95643831e5622b20c16d1c3558fe57081db1571400680085e1201126e687d88bf11de051c02584f10bce26e2b1ec22d045254e2b1dc2f31a530aec69449b983c6063c4dc5639a0ba1622b1bc4e3096e3792271d04509c612dc2538d810fba00ecb1b8fef1c7958deb1b82b3225e37e2b1bc6b721fa38dc0a78053092a483c31286451bf200bc03088c1117243cca7990170dce157c71c88071b9e32dc70d5635a3d63802897c2a10c8a44bab19c05d1e3e017c0179599263637ea734c4f509a918ee31d8e68ab2f0bccacb5631815e0382b17c03b0c7a1dac25285172b8158b6325920ea63709dc322931aac57143c0754473986a11cc1a144e3a08a138a205c40b1339138e25b84e32c5338ec2538eecac4f06ec04644e3a3d6138a9e6d1e9007a129431286390dc245dc9e656258bee2faab11c7390e7e3952b10c7f70b112f7eacd8db917be017aabac2cd2ae9587e40c947a89c7138c25b8df8966b189459a52e18ace4b8249dc76f0c7a24eab0ec2f305760f3414b561b811a0c94043492982920d5c158880112515806287849ca96b1db430944e3896e138aa55c4f52675460e2f5960099bb0f345da829709a2460a271c4a709c6337471e526f877a04ba66ed2ab0fbb3bb471d44e39bca36046db8053092a0accad388b929e6138c2b1cdb71b02379415995a71182249c45c86b7028e014c71b89a90abe38e46e784f50376158c17982bb079a337404645639c360634403835723160ef420344e38af2014c24a8db71bca0accad388b929e6156c45e91a3118243cc35b8147005e322464684e3021203fc8028e1b296a16a49888e410e6e53844d287fd0fba1894313856324de1272988c81d0c06167ca55850f2622373aa5acdb701fe125425394b51c7205b42918aaf268a43b441850058566569c45e91a3028e00bc1ab95f1018e005428790051f355866300874309fd585e5218e7913d958560dd928ea8db0b54a365613815a532a6a9c55f0272354ab08d3471305560613486b0aaa71ffcaa94929ab0224a4374560f93522562b06c1572c17201c2c44d298ad605b469456098f620dca908c147242155be15c956ea83b4b94ad85211a83a43ea22dc45b2421569e01695a69feb12f47fa560791f21b8aafcd5f921ad507645f85fd283958160aa92252c074174a0745b989c620dc2f285230b7151be15f946eac0315840ca813500a6139c4bb805b002e22e445d894728ea25342db870317c5126e017849aabff028caf855fd8f9230e2afdc76d259557e6a5688e191c225aaafbc8372a8557d685b8958abe7063c92f4b4b96962c541168b2e9d8318ac76055f1806205241ab80beabdf22ec4a69136abdb17f45de55eb88fa4302af4c357046d3e6e0a983571f360182af3d1bd2a714de627a9378997732ec65c8392abcb0bcc96055e3906e30daaa1c8db12ce16da75dc4dd09b63aea7a9c13b1ea5430617995429e1b1e0c8604f099e1205040ac8f0cabc3428c21555df81ea12d2ac1c2d50eda560aaeec7eb27d225ec20c80d8abb717042954ec185661adc39a89a49027204c76043c18782294280ac5f7202957662fc8ff8abaf0aec14c4b2387e62c8aaead40b00b956b6376859eab3b05c41b28428aa975674aa58daca91756b40a781351ba1471ea458dcb027636ca7edc461238d3d567aa814102b23da27aacf5502863f6a8f8c17323e1574e21180deaba309d413783929ccb0bc47324ff783223fdc5c951358b06509c2879134ab9f009493455cd8abe161a459c21b1165572e05a812c84c309841328392ab930f3421455c790321824a3d554bab3a054c6f052c5849a4b149e1954a9a530f3469450e5879a04ba411c56b02f20f34053812d1026208c01380b521ca0a72684c18f1a1157160a18240a39b473493c55c3857e1beaae0c2d50dfe208497155bf90064362764c1951d9124ee16a893aab7b134c2d24f0189ba3c02addc223053d56e64018588ab6f02b40ad80d8ab6b0bc493155b38ae23a8aad8c8250df956be3b586c328f956b68658de6ab571dac4ba54198d8603749f4829d004e56aa5cbc4eb0ac20674a0c4b89972a2e5c4328b88ab57008406d4b51904a))))) (q (q (q (ReplayFast.packedGroup 6 0x31d42718c69295a1332510c0372225133662d84df099a288409a8b6921f6016c62f8001000a43f49308c9296df2534a04894a96d328840c884cd026a22e426f88c500ea00fc45f88ef06a20d4c014914f0076317a510c4b71441150e26f8055069e0d4c9c5813100be22e445f88bb118a416c4a68075261e063c2a1812f16d2340a5afc7392c49288663284cd09be01541a7938b0262288445c88bf11762314477905b129a32946418b5f007e00445b7818f1726324c997914f18bd2e4e26f838307020ddc1c285f71d2e2ef43a58cab126a55625b7c34f06a6150c0978c9316d3156c2fb94371d2d2d7e1a783531acd2c0e1718296944304c487d805f18be32940b282b518f9150e1a783532a3913362a18c57099a28849c58c64944331943c2879902c6147c0754a1f806257a22a1cc57099a44bc63244cd89be06442a184cd199604e42af938d0bee23a44ac81e30a9a160a266c19109be01546528a1f0266028c64985f70abe49845c9801111be40cc4a784cd12b2288474b4a23a2fe137c02a85f70272157c74b894114431b4c2c24a1f98be064426f8033192617dc09c855f271a23a44ac81e30b0603ec287951e8a870e041c281110386315c65281912982150c50f8351069e0d3415e925b052e4ef467d8329065a33ac39c8b6516de0fbc5b44a1f869e0d348398a23144233ac1f182bd143d150e0c8854315ce0d3463e8c6f057a2d7a2a1c13303220d441a78b03059e00d42a195a096070d34581806518fa31bc5afc35705622d7a581c34d160631f41ab8c6ea9830d441a7834d282e0604169842906520a5aa5ec94b177952de1a8834f2b2952b699a8c74a71b23148198ff6999b063c1a78353196632e40cd812f0ae233329c5c381070a0d3c1a98127271651aa9c3d38d1171447e1a8834d0c96094a731c18f251d359e9878075223e3262681c34f06a6340c7318d66a66b0d441a782bf282148c6171915690fb0d441a6887c89c731a463a835106a64cd4271804b005200ec62b8c5f22fb051c87d88bf0bfa03fc8be44e3a462138a9b0c3512bc94cd68228c74a4630d441a79230a65314ac31744e39956138c641531185fa13dc35e87610e5548c617e9156a25f05ac7f240a982fa02a277ac5711de9447e0c78e6294db29d453683db14f528361a7834d141a282c1ed8a0ea1eb043406c500585be01ba7f2c56b28d527160ca8b06928731d43a38caa8ff3036c1d580e083cb0b5413b863f14a6109c12640a5ac6e02944e281e50ff235fc39c84dd0d6e43f4715814f223a3a5c70c894d129632dc45d8dcd1286016a4aad02f2a711fe60f289c5014a58dc6bf87390d6e014c7168be3129a22ec87e8e2b029e2554a1041e5938a07944dc8fe503ca012c4e280a50e0200ec88990fd2bda25344a588bb27ba189ca45805b00be002415a9005089238743fc8dfaa00b012c01d91131b8e1fe46e54fe583ca02943808f0f807615623fed5411c39156602584f12a6a34d4a5b41e5809613c44e280a521fa12c432887fd03ca189c2fe8d831aea04e439c84dd0d6e24fc16c8559031e075c77d91330ac60ca44ef493f82723c3a0f2c0a5138a1ff487e81e5127e36123fed0fd0ffa189caf6948b129a252c45d963327ba016c89780091bf63ad62248dc68ffb43f4af6894d117658cc9ee912f1bfa37ec2f5855d0ff9002e005801128752f7e7768fe495f3447c41849c5ac6e38a405286b70e023de42788d8119162be44e28cb71b9e04d455c8e370be62f7c71d87350ff237e401782b30c5643d403047f9859a1fe25efccb71b9e3de42788c8b157238dc2af803b00964c6ca9a84b11bf2149c330802f0566018446088bf21e6416cab494950b0639043fb850f0ede11fc2e184a30b7e1a7445449c595f21adc71c84e709e243f4a9a8e370a422714acb8dce95f3386c57c862721fa373c71b88070be652544b181e919c52be671c8af915f743f471b4af9856a053402986b7171e25644b189a903d2002403047f989e21fe469a8cd88ff3012c2788f7904de09d43fc4ab98a3646cc0bf8565265a13542d2861b1025271e47481e2938b17840ca94d3295a005ca668966908b02b41e894ca90630544b0547f9a666586a313c1bb2b11170e45888ad0f9e21141c945638ff23bea0dcc2b52ae50296b1b80a5037236d42b18d7e8373029439c81b9021220c46b980ff0c4e17f42e146278266189c0dd8d7490631ce426e86b71062566c2b18db917be447474b82b31b6625344a58daf11760bcca57805b1b56250e00484489063012c2788f790ac6317c2fe8bbd129a22ec46d93dd1b5e250c098954b026a36ac0dd918b2c3620c41e8958d016a48724a1c05b00be001415082b51b660bcca5e821f266a36aa2b1d0fb11762534af641b9814a1adc08489431ae617f46c280ff0372360c306814b0ac506e60528943021206e44dcc4bd1b0d06e66b98d852bda253446d90d71aea25444c580ff0bfa315c02584f11ef21ce426e86b7096219443888559106620dc31381b91b19250e35b80532bda25344a588bb21f636ec4a18db92b3626a44aac00900b5250eaf6894d117643ec6dd88db12aa552c09a894292ab016c02f8005056a4ca46d98943ac7636aa49fcd830aba2ef43fec04b09e212c432895350a421ce426e89511296262c4a3950f298216ca3fcc32d2265) (ReplayFast.packedGroup 6 0x103a9c6c2df21bd4e2eb158582a6c3236c4628ff6a6b72314826532f917232ea91ac6c30d96193a036c17500d941e60bd9078a42f1adc39d94baa37706ac8dd51b78bf613fa8b0c1bb0ba544de00e849e9a1b1af42798d0ca23f13ccac84fe580d6008493c4e9f8c4a5802740c607242d35be8db93e09adb17dc3a98e97129a45fc87094dc9acf184c2478a7a9a4b0b7c68ec81b06b1345e163906c9a2b0ab478f88c1117e43cc82d92490996535a689c5c529b134369bb84d49a171d1c26e84fe99af2c5c0328a408c4305a4744426384c618843354b3383224dca594c05f118222fc879905b10e7487c37342798f524d6a12dc25b04f221cc59483dd165521ce1f783e31665218e4398863182e21946204879854601a2431c86310f23092439c87510e6217460d4cd580720d941294cd19d4239cc09f8e80999b02242298086998b20641ac4cbd82de027265dc14300b532ce0a082a900c1329628480f1016d31a601a93d096971ea43ea4a35947a28d418a8a2e94d712f45328a2494cf0d441a782b9052d299601e827710f9298e02584f10961150e2b8834f06a6150a52fc4f32309296e047907a94b305d45d4494386a20d4c74f488982c23f92266c6bd27c111a6652846907060e041bb8385128631bc99a912f099a31d462b82e3141a22224a1c34f176522267f7955888d311a453f8ca48a8706ac09744cd8d8655da234c469007600f401b802b003a315c6528c6f18be31f4157835700ba22e446284cd266a31bc62d838307020ddc1a88385069e0d3413e8c75013228c413691572ab20b8c49a9037190513361c18381266a1b0c186957688d300ec01e80370f0a0e0c1c083770f320e141a68c57194a31bc62f936104fa31d41528ecb1182440c3618a7f03be55dc63e894305c6054c18f912908be5564658863d0ed2127437b8b4b0b3a147a0e4c5dd246902a615082f3052d01f60548ca500fa1334187809f08d20ab43a981c90a86012c9f684f10962444c171865100560174460898b2a1e077c65545439906150c535901d18dd150e25b8543039201f4266830f013e4fb46414543899a11a476588bb129a072463483072bda32aa234c07d18ad100601e825283bf0d441a792d2839301f42668351069e072417181df19660b9c8ab8cd083bf316c0e482e3015213341a8834f05ce077c3a982ad22ae345c200805d283e000400485431a15100626f95ee83bf0d441a791571add07260548ca5099a0c3c0ea82a100fa026c054838307020d3c1a687531112077c66a846909be3c1c18f831d120613fc25b8d0d08020c3468b8a5914b629841ed81c91d9640bcb1e4903929a252c45d88c5182510060ef84010bde344a200c6c903be10042f18d14880313bc20041df899a0c3c0ea82a10ea6222462d84df03be304c03c88c11176440c4a6831f03b613fa0efc8c7119a231445d91031296017c18f81df09fd2226266875300fa32f465984df111201e4462894b226d22266598191199911a648188c5120a22ec03e8cbd182633520e4c7730eea19c442981c914c6224c444889f14ca299c52f87a308d20d6a054ca7f015129f627b916094d712e4512c38307020ddc1c29558815302a463e4a0d8eb244a2337c63d0ded02a6634807d07060e041bb8385069e02a40a68149026e054465a8cbb265e332a054c4cd18d21174187838106ee122c03e866f013e02a2337ca25141a1334634845d06a21b0c1a7829f05c629745d9830f07020ddc2458b390f2e0e0c3fb86f50de629ac183866f14fa017c4609103063e0c6c3a3875904d21ab46b64a7d80fa13341878cd10e8e027c5404a6b80fa1334187834d013629ac53e8cc500be32fc659822d206e4e4c18d4cc5918222e48818927118a0c6c29e95a8944b28342668c6908ba0d44361834f053e0b8c52e8bb3061e0e041bb848b167201f41a68cc51a3a053402f88c122060c7c18d874704d2353c183809b0152359c37a8a7c941b1334634845d0d860c3c1c08377091601f4512809f09e20d3c1a680a914d629cc77d83e509aa28342ca811f0311289652e83510d860d3c14f8bb307020ddc2458383069a026c18680a914d629cc27786f507ca459c53e8a0d0b2a0624825811f04fa28946b38cd70336349259cc2a114b92a1e01e82db223d29fe1648a5d86a20d3ca0841d98586075203ec4cd061e076403e48858266453a0ecc2c7271907561c1838106a20d3c14b829d0d920c320e8c1d503b2074459c41d595be075455640a9869e0d345358a7307ce2a1203ed12f099a31a4187838106ee122c9c58c7d099a1b24269830f271a0b0c1468cab194a133422e830f00fa027452e82e718b501f63a9845d14420c3c3cb8383069e0d34025866f00fa29745358a73150229fc1f387750e1e2a144428a8680fb28840258c83092a0d3c1a9807d00ca04bc63784dd0ea611741a68c65026e0b645958c9306ae02a462f538d94420d441a7906d052e01fc04e538ba25e1334634830f07020ddc2458c7d069e2494510830f07060ddc13e8c6f08ba0d441a7829f05c600fc652875311b2241448190e1118a4e2c0698c5aa7170d3c1a8829d05420a7c1a6830700fe32ac6b39538a25f0d441a794129acf28d41168a6a9a0702747684bf187e60f845f84b93806e0b7488f4b6985960a72054c51b0151138e2658586899b)) (q (ReplayFast.packedGroup 6 0xb82889c02d2221442e01f91129eeb193c8384c9f99163dd425e8c9ea16b4e7463741d583be07527bbc51f0f7d3dd639987650eba357c3b18f751916077c63a8351069e316c65884df144200fc2fd8f7728713e2e26f8e989eef252c4628f769eeb077c6458f7518ad3dde91880d29eeb0d441a7915705c6316c65884df120646da7b4d1bd28713d4e49a801d0c2a1b1c24f84a10a0247627a2c64726393c267068d7b02aa36c25cfcf77173e3dd2742d5bd1e793346225884c8f971f2c6688e851cee04cc747478b8f16147a735c1392c35334666890b51cd933460a581391cd50996973822304ca0a5a625c86b10b22f6a53cd613108a4af2515c4e9250d285e1c791da8227285c53c811314550f1621d83c4989322742474c4790d621645ab4ba1804e0a7a5cfc5e10bba3dca5accb591c4605440a28f449733178c8854b599c463e2c09b8f689227386c0ab81451e15229e6e88d8302823872346c85f16b11a2e5a28b4710aa2d2233bc6770d163c240aa8f528d1719dc6684685986a1aca340c2b922a919f63e087c3114d19ee33d867d0d021a645cf467b8cfa312c3428ba28cef19dc33d8e6b028a39da33dc13d122519de0a98f088ceb19d433b86910d1a2e8233ac6750d021a145ce467597321a6462340ef8cea1a2c624867b188d03261d5834d11c60322024c223009203bab3fc2b5100e2ca217bc04905ee0212068c02d0f11032606880c8938f064412089c6a6ab4d54384c19b0aba137c2fb88c7129a259c03c87091d2d59f60139536ab5b405c883c6d3220d536e2f887ff292943663ff90d8a8274e9cad687bea62f2ef44a690e124af495ca9c518d8aca05f48d9851b28261684a6d860327f646328e8c7f72a75399e0cd931723a2399ab3dd19f26c52d9e2748b668fcb42fc3f256798fa241a43d286f6acef008492d4a2389be06449308075002e231c462894b144559d60cd936cace742a439448b391660a7ab38c2f51aa94d163f593e9105104be9a290ed0a52141c097566f8fda212293cc4dd0e7e3a5a8a5c03d043e47cc15c914b0d96423690e83470f361edc129505789ee415a4aac95500bd08e6365936284671b0c14d40078472001c1194f6b8fe649e2766cdfb1c8a09b47064c459ed6066c7664b9b8a3a1efa439c77f21191e563ca878f0aed1a568bf90e110e51a3eaaf897e8cf719fc5ce46758cf61a3c5cd8675173d1a3e3478683188919ee34a867b0d0e2e62255d0ed005212ac07b852e9f7305ec7dc566d870e0de413e531da6ee4c72b35d377278559a687086e8accf05eca04566589da45a29efc6bd27bd598e2879620acc304c486f565f807659769ab84a0acb700ec7f754bda87652f2b2cc2e329e5595e93388e1269543960c790e4acab1894af3d5e71779594e8ad93e0aca315d42b991d89f730b7c7dc564f804a42a48ab47238e4641aab26c69d2521592e21d87dea18f21946214bed87fa0fac5f643a587aa0e92349c79f218e1a4ab24c86110ca2e8a628c5a921fd2fce1ee83f707de2fca626cc23189a314461056478c6a4b52b22c03705964c04b1fd06d02ee0272b1dd30f274a2f8ab19c04b27da545404f558f9c4209b46fa4f27829e051c7934c239066308aa6ec86129b954ce0169532aaab0c1cac7552385725552a39c49528e5530e3a99522a0331d4c80c53f38ea6530a20fc1f1083d433616490cc9f2317dc7c8524782c6491a7f9c4eb1fe54d7e30293f2a66302b49af487d807a21f2996c56d26590d2e364834a94a70b4452940f181e24cc2687c07d1a1d357e2348d5e8e2f139c38b40cd807203329b1c4d326c54f6e3f684d49853028c09f8c28a5b317cc48052418a1e4902906c5ef241934ae28b92d896cf2d9c69588b927b544ae0d380931df507de2b5803b0a36059c84281f722554fce2b293f2aa1f13a402a88c51232004498754f38e72543a9b7c6b709ce4dbaa1ac49529e54a3e0a184eb032242dc45c93b70002001493043d389e650d20dec1bd07a64a3aa20d4411181469e0a591a6a6c325349b0894aac37064458352e98eda2064a4692e8ac1f05dc8b5560b815e4872abbc4f72aed4efe89d913f277d580e35b9375208158061538234abdf1bc483855ed8e4e42fc77954318d6e50c2af4c7412b530b9c894559589a21bdaa4fc757293d56463ca87810a3d5636834903b235955de88286c9060e009426a808b1f7a455a9b6c4eb26d9554601d849eaa8341a43e48a02a70b00740269385093d4a2e615928a86970aec1a54fa7855a3e9a262c2c10989417e0aa905f244954d60ac849a8e3b00bc02e445582e20b82147c71d08aa212a07cc28f01f1547e0aa8ec0a9c331446268c5398a2314a611cc23189a3144a704c2390ba219442b8c22aa3b114c1864c5390e2314a628c87510c23142a70c85d10aa307a628c86d18a1537642a885f183153661c287990a553a6674c80769ccf179c733531582964c52763c51b1d8d534ea0181552c054d4e38f8267097d49f693e814f26a6258c00081e9276d21162ba8844a99b00b495890d32a653bc60ca88851de2435aa65c0ff2983051c85990faa95b05ac16b90dea5d3206497454378c4a1efaa09c7bf21be1bd42d252db8a1e4b6a913c09305fa489aa08c18128130b1c86f472b89e61cc439588410ef14f4628084aea60f15c4983539385be) (q (ReplayFast.packedGroup 6 0x591a332c3790619013e027866509612ea61658fca961313dc53245038a06147a552d3b312fd29ae173875312f2260c879861712ae242c4a88ff3063e219c5de4a658b32164c2ce91aa94bb1af43b0947c944b146481549dd8e6a4e724e9c7290e5a187c33549d1807612949968f4492e34a64325851d0a2e335497282210dfa20443cd4949aa421e6a47fc4f30ebe4612449c0552ad521f60e993e68f570ecc3e9435b8f460fcc1ad43ad8f560eb41b840f781ee2c22435c41926f91f86b3790bb0df51e4e403953a8f1b13743a192f88d4302445734675a5f6192c94c93a70b3a427a2a1c50f286d10060c08ba881bf036c06f836503110d462448e808603028c90541278d6e13ac4a440a98f1a289463a812706a20d3c0548c75080229943c98127191601f40498351069e1a84632805d117252dc179829f23f24f6435a830128e63262180c46900a6019c6a78d4d0e72270ca3a412798ea19d41808c8b111210045358793024e150a3edc55d0bba293a2a1c46900b622fc82d854311120d3c1a68c93193215742ee90d9149e32c43fb8807091231f40af842c824f11a41a783530262049c0c78c5b18de324c26f93dd02aa22e462f88c50076442c03a430198ea19d42008c8b0fb60c04632814319250c061a683530602319409d8c5e8fb731d42008a6b0f260d341a9805b117a468c3ed87e119260c046328c6f18fa317c051835710b303142a680be8fb71f6c23e84690d9e324c0e6886a8fb711f41a7834d10b21fdc3ed4859880229ac3c9805b117e416c63285ef29291f862008a6b0f2611a46328c7d0abe201c3cbc5ef149d1e363c68c748f2700bc637478d8f1a29ac645478d86ee1e1433887d7296e0e0c33883770506019c3c6867a8d43024c0d3922f069e0d4cabd467580fa322a200cc8b0fc201f21c0c2f314cd0cae61194e1184d019e195840100ce0e0468c406788020cac697807d0cea34ec03382a105660ac46608e0702ea0754aa384810ee9100603382a114ba10041c080670542357c15382ab197e346c68f807d02ea437a200c38100ce0ab41528b391a4d0e061c0806705420d441a686a10d4e1002350c87d07030cac03382a107060ddc14283808ceb2ce4033438186a20d3401e824a86574cd403382a106a20d3c1c086a10f0a1e5c195864f1abe019c1508351069e0d3447f879300fa216423e876708561e3444989710cea37fa4b8c0670d42357c47f879300fa0d3c150834d08fa2164215889306561d9c3c687850f2e193c1a882b3199e19d614b83270ce90cae6af86a100ce0a843b7832b11fe216403e87939a3e0acc663432b8ede019c150832b12d201f2195cd5f0d42019c15087930f0a0d441a7834d1a3e0ac470d829706560cb42159417104d23fe47f82b3056a346a4b4c09520d923fe65f82b11985216623e88588d43019c1508351069e1a82435c2bb10b31e4c3c2834f069a10ac2148179104d1c7627a86050362458a350c03d0d41019e0338c8a8d4356841938296870341b4196829680cf019c1c086a114ca31ba350c3810d4211a435b80670e661c7423486cf00fa1e5c3c28c57012a2b9c7ba471d88d229ac85a8dfe87031a8423486b70e660e0c1c08377070a089c47f90b52ab21a8423488ff0e3a22ec4a68bbd0e6600bc35b912300ce327c3c9878507020ddc3b7884b0faa32c4435885918960ccc55248ff80fa019c3f0d23d18ad1f6e15d842a8d43327c655462d85ce13ac74c406799160e0c0338377193e11a43678773203a09f230bc4dd0d6e25e44ab87bb1306242c46282e71fe6413403c831f1e0e10dc00585af1eca1f845d5420189ba1adc3dd88c505ce3fcc8268079063e3c1c3ed8437001616bc7b28baa80cf327c645806718ea0e0c1c08201061a32ac62d862d12f222e430b939718ad18b6173846906a20d3c4628957209a4284a79803f1906194414f84d10961185e92b84688af7195c30b897112d218b2100cc9f191611a436787730eea019c63a887d1956080423486b709ba01f43998c6f18ae00c47659123118222ec3fb898b129a2ef42ec8cff14c61944350871129e620cc17188ab226607e49f6420189ba11a403e9131011e319402b9243144241b464982c70096157c63e8c83100e12548744067991601f464f84690d9e1dd43998c750ee6019c1a683530602317a033c46900fa080467d88ff19e61adc03389d1196a014c88e8ceb23b61fdca9d912312f2260c879800903d22544a1d805f0af62ef24e8c07d069e0d344e88ceb09020b1c21449d188d21adc67986cf00fa1e4c3c283d9100e52ec417897921e625444e8814519ce150c5f28cf493a311a44e889d3089250ec673855b28d5019e23486b719e61b3c03e87930f0a04c465c8cb502ba05d4673882f19d6015c2af8807297643a44bf89dd20b6019c8f08586997304c4234805f117625348aa420180fa0e0c1c08377070a080465c8ccb026205c46a38d3f198617bc02f90e31a15332e65c820110fa32ac234807d18fa476c3fb953b130607a48db8ccb1d96348a8edc34f069a120421651b788d243cc4a891558bde2ef265cc469192632ac83886250bde579a100ccab192611a435b87930f0a1b3c1ec882f00fa201ca5d8979118a447465c887d04020b845108a5b007e413462d4cb988d21b3c03e816f02b632e422489dd10fa) (ReplayFast.packedGroup 6 0xecc5a54fa18c961be2739c14b02a239ca79dc02f055e017276ad351232d1c0e2ae84df00aa17dc38494210e0a1c0c03c8f2d0b6d3a0626f936109fd319635e875d0e4d2f062fc95b895d318043aa84fe954f191438c499188ba053479d49718bea3da492e46a79f422f92349c55f028a0ac4a868584887b1b248ab95d71ece10f228ac63b20ad13662d295bd230902ae0558dce89730b6c37f4261a36642148f490da81b746cc28a921c819315a49fd85a48157029c6d580ab21fa522a055caa71ba205646e580ab059203240558aa71ba205646e580a71b5604c406d863d2355036e6338c6501b64094a2a84d5277646b2109c48101bb06c410940db98ce319441088111036376c06d80dd1b8e12e46e48d3b28320984a3744b98bea319c632875b1d9622ec4a68be509fe1e346e984d91bb237345e0932d0f3503761b295490d25036e287881b1bb61fdc6338c651a761c646e380dd1b9251bc06d8261878e47ea06ec5f50eb63b2c45f88bb20b625342c084c109fd036eaf2946f004e00841e395dc819302ac5538dd102b2372c0538dab0262364426f80dd0d4e376c2fa84ff129a22ec4b88dc7005e3b2c21f8dc905421b0c23e8c6718ca00ecb2d92771baa483c31a8261291e10bc1e783c70f3612e428b80af1b9a036c064822323f5098601d86c324ee20443cd8517015e50640708103020a4fa414d82f104c125c66338c650d530b6c4b846a781562a9c6e881591b96029c6d58131103612043538dc706ca0b6c21846a7954e37440ac8dcb015600bc35382a1054a37243618f3e8d4f2a9c6e880dd1b2215fe2f7843e81bb02ac5538dd102b2372c0538dab01ba376c3aa875b0e8637546e48dd905aa1af493640dd9036596c6ea87590e7e37244c88dd88157319c6328dd7235603746e480ab0e9e1ce46ed8dd905f648c2055caa71ba205646e580dd1b9246ac0538dab1bae4c6c6e38131015615fc6ed85f5005e10fc6c891f9246115fe5538dd102b2372c06e8dc92356029c6d58dd72636371c017813101561dbc2f782bb1796181c6e9945b00b910fe26f95d481bb46ac09880a71b562a9c6e881591b96375c055875301ba214c21f8dc706ca19c438c82c102461a9c35494e7176110fe5538dd102b2372c09880a71b5646ac06e84811bae1d4c76588bb129a2f946e9843f0fee15fc6858dd90ec63a0221fc7531d9622ec4a6802f15d23b5206ecdd70ea6376c2fa87ff01ba371c0178ae9236d03766eb875301561c6416081230d4e0d945eb8bcb14a2082c10680dd2b3a1fac21f40ab98ce319415082ad056637246e38719098a487428b80aa93230aec24087672ace482c61883611322088c141520b86ca0b0461851ab897a37526a2c7f72cd12a9e05390fd1b55029e09880b9028e04ec6e291ab238e35146e7802d014e372455387f7104a20746eb8ddb0ea60ab45749123236e1ad435b85e91bb24f846e94aa79dde374c2f184db236e375c36182c90c7a56c2053cc6718ca029c3fb8825103a375c6ed874f245e2a9c6c884df00ba448c45d86b50d6e25346ec84ff27c217a46e94aa7857611f404990c105e609cc13d833f21f21a9c10a85970939029e23e95af154e0aec0534bbf987230ec4368c14954f3bbc23e8c6718ca2a9c6ed86091eda1dbc45680d522ee02f49494aa79dde214c8548aa72592482a553cdd70e9e48bc7778dd308fa31343b28dd9106e2efc1998aa6a46312dc6e6522f856647ac6e34d45827635127b6c6091ed9482e15d948ea3c3502c76551db90a222aa8e6d069207612928dbcb1b21c650e28d5c13b02aa37428d4c8c50d6e2464008904ca30b18ec37b488185c60b0444051558d860b2479e51258a26442a085c10b0a7d442e8bb94a2a1d31f1c3e284ac98eb0b1463a50b5a5c25152858c0510b45427e289902b8f364764aad46238ace15a48ec849d0a32133c26991770cb6188c01284b09eeb3104621886d18353a663b093e29d0b198ca754bdda2ee46a25edc37d06f2072a376c6ed09a92efe5ee8bbf10da2f6a6a7c8251d093536ae980da86b3206c16483589a8f05ec7444cd585620d5c0189539247e031264cc2c3043e3264892469385b633521cec39d0d2534fe26586e09a77088c17f8fca9a5f59b48584d2785961b0c27b83071f960a6c012808d1a473ef482c486b85961b0c37e803525f6426c5d9821f224a0c0c20c886b04a6058c1d48d1f8f620dba52cc08f14b12d460c08b509a3700cc0b18e9d19ce027268cc16905a6437a67fc38706f20a12538c5c714e1247e289849c91cf239c48f4cfb812653dc0d38023010933d622f82a3063d33ce0af90cc882b1054a2b48b78aca22da675d17f12824f2c2c24ce785ae01ba4eec6b713b93366156904112f2260c46281e9209a000458d4ccf8bba2faa665c5b705c620cc3964cc3854e381a660c16f22d532fe01d92332ca2128265cc3072c6532d628385c50aed11b68e686fa8797058c9c040ab86ca00ecaa480e119aa336405780ab243a574423683cb0851199608787be84bb0974332828486cf00f490e836699634ee424f44c58d9a0f3c2624515815e145264fc5250969145601c817f06ca14540704a79879a0a741128a788c93192463a4c99a546094a63ac6c31766087c325803d28b931be66681c69897087c2554c27870e071c8994bab8a26)))) (q (q (ReplayFast.packedGroup 6 0x59b2b3ac357180156c636182c92b6159b60b68f26a9530f54a5456698d7a4a9228ac6bd0eba145427b8242ac8f4d3c6d556218542103c661561b9de2387ab0cc5990f7d584e22e94b0ac0f3e0c70b84611c0d39a62b28e68abbb216c55055db806e18f493590deabab2e3c1a58d7caba70e9c1b555b98142469a910c8070bee3a5c4a6917f21c24882ad6c94d12a645fc46988f10b12030c1f981ea9763145c42291d8965f29bc5d88065165d5676364955789e64d44aab4f2383223c8aabdc015143d3466403803701d61284287862522ea20c20b4cd1902d2027483e479385621e4a914ccc30f26381a8afc80722bd2e6e8ec87bf173648a2ab6c4f327f6555a84cc2d7213155ae3618b92aad30d5c28880ff01852f060a88bc0a86f1b0ca1b50538d86414a7c1c45d1f05557671088031cb155661838298aaaf13cc1219051a0a21352aa7c1510272372aaa4c09d208d4e6e02b939aaa8f39243a38e0caa7f1d3c2fd843eaa4f13cc9a8550d856640a2a78c2bf1989539e3a794e6a9d72864b048a0aa9cf17d4a2746af8f8a1f043574f11805e00b4788526392962f9214dc3c706060a6a8ded569237a1e321e7c2c906b21af427b9057060e498c6aa8fcb079e0894131879b0e6215b44264f8d9f223e328a9c91d22a540a63a59028a23f1d9c88f51498a3219043df4f698ea620042f48f690dd113262f48cf5229213fa00cc0190992581c11a54e1854e1e729f4c00d209944963c688030bea355a7b5cf6b0539196632c906c99a318ac13693e8976715742ee85849613234c479924a90d712dc6f146378ed24a9203fc03521362ecc10f886b010601fc82c80290fe6142c31b47f185fa13dc045913b004a26c4364829f008e1d9461a917b2af20d043f881bb277e3342512d1e909ee128424f86391612289489254c9a2760094ab295768fcb25748d180c28cb30b1cabb4115a5ee0452236c6c308d9145635e90570eba13dc26685150c76196437b92a50fca31929f1d3e326063d9aa5cc7c52a9d426684c801d012201aaa5bc2d3081d528e13195e4a8eb00cca39c17d269951ae16b93aea1b74ccc86d450d8ace144c286545da3d23b8c01b864523663262a2dc45f0641516632586fea8af446c6814f938ea61d1c7c9543785961efc28790df0dfa04c4b105425a5123a6417e84f72622415c68693fb21564d5c1c6837b070e15cc9be491782b2245a28ac6bd09ee145495c5419817a459c2b4856722ee476428c87bea80f0b2c9d753e98dd2001c1f98320a7cf025c50453e389e645ea9edc1610b494f2e056803b005126760ad8fba925f1b0c14f4425884a24ba12fc25f0d3e42aa35fc5d90d9e11a43b688190c6a191c33e91770b3e4e9cae141dba34652e20ebc7b71339074e35f84d483a307440ed81d703a62ac2484c7b31211269e2af89a6a78b023c0364693900e1a4a9ddc60d1529497ea06925e818f2fac26094248187031c00280c2a4c301142729261000a4c329d2d3a52ce94ece0a393a38bfa513a970d3a325c1427640685a29107220c84e484d9de64f6c426539d89ea45829c0c02d014e01829bec1c721b54d166c381551b794c8e72b826d1c0548ce1e6815f28b20a7a8dcc4811161330e1588cc29337053415a805e8f3b1adc53586e287471e741d1490d82f6027a404c14f24651c0e0cd87028f7339247238ff31c190e8e1d187b9133620221e2c37d23710d761ae890d07893d067a08e1aa63b05a4802500b86fe0e2c2454fcf9f9e3f0ca61900a9f9f40649f98fce81cb395471088071c89035e71180f901ae0392973c7c10f8622a295ec37d071a0a123e6c7cd0f35222601888889edb134c9e24f3f870a4b9a591c13516453c9e3618f2698a705e47b64b5185be2d421a8c76706a12e4e16a8f3e916f180c45b4675972619d2024c2ff00912fb61fb8bec90cb21946294a7189c25322324c02d25790b6e16d8648912f1e9444b48878a0e29c2027c4ef009d0756a5b81d48897112c44347bd826a1ef238ac7390e29170e45785c2a36b13bc8da4ab989da2ae294dc4ef2ad93e6e016929a85b31ce416c4889855e3e6a411c88910454be60169526a5cf0df4aab4c538e66314a970c4dd2c3102960e780a4a3e322248f852bd856a54fa951c49529e13d0e0a88f42a3bb22248ee5287833a371292ec02f087d495e212955ca47f1d84965523383364c2a918c14f2b593a063db83729cef17dc7404ce1802a08c2591c015001e40cc4628e7689230df42484b1d89e6338258ccb1916462c72906c1530935462e2b580e2a2c3159428c85131da943362af813f241910f617a843ca0cb063c6794f4782be069c8664f27879a0b24a034f138356462a750c5f52b713a3e290862e99d733ac4a64e7783223d1a739c7551c2d2b0e5618e73029a05440a48e76912f225c3d54ba1974204b2745c2f319f539b639d82ad0c5a0b9c0009064860b0c14364829f05320f1c1704bc5a1c245fc2fa87ff2a8a492230bc73b0c2e54ea561cf131ce639b40ab8e8e8aab1fac4174549958615242aa8bc49ce73a2c7938e731d413a2e7898e8aa15f15c427a916082cf1fac9a28167215d106e20d899ca45f37fc168900aa41703d4aed435b872e08b41ad51978b3a2452862d0c50dfd46162b285a29e57136c79547a98f521eaa86dd323011940962d1810e9697) (q (ReplayFast.packedGroup 6 0x55363fb954ca49b56846c3488982b2126c82e924c83b70d5c906888903b622f2294c9b50a52159c2d253df894a14749ef4a498abe050c5244b5390c22d4a95dce371bca052c6db423f847e5c1290ace370aba4852782c5ed1e0908fe955823ea50b13dc12192ba9e3300bc0168f1888130514741423f881208fa864d52721924a12943c3730f6e207c2d250f586a60d341c2837721e9102620492872e0612dc6ce953d8d7a0c1c7a78d26a50f1024b8180712c893cf616f8f3c9f3b066c9434f0b814e05047854b09961224127a6c02d2a7933c600f80b52cb9102620484b71c151026678823f096e58a4152802f0d7a1d7431e93b10cde18dc6db87f7104a390470d815308be0d5c0308f4d081133c625b92731bf133be07b852e946b33c4677879a91670c4c8d64315859256fc70d423f847e596cb824313a7f64ee211fc4b71c6e12dc7058f9d2e1e5c14b6794031172231481b82e302aa01c402c875d0d7a12dc04c823f0626089c9d7866f05921fdc70d818b2d6d0c4e016804500a61af424a909b1e924ebc15088b2847f3e74038970f00b2026425b97052d9e500c45c88c5206e055417188c1124e1d7435e9711044e0a94b798e1b06ae4ebc33787f729d6102422c8313062a28d411f8a6eae23500c45c88c5206e0b8c25b909b1bf13e76b6784b71b3a13dcb879403117e416cb82875d0d7a055433784d50fee156c7ce570fae06501cb82570d82ea386ab85c02126015c260af8f26ae0712dc6c05053a192414ab67c4b71b6d4df627b818f01025b3c2db522799764edc6e250aba5f632f483b425f8ec213dc17e93890d7a090c82b93111a1a5564b81825f21563bcc1c6837b244e4df27e6c6bd24ee1be437e875f1f995c1e2f89494a4b3401404e9258ae0b12dcb1452d9829e4b62ad0c26d1af1563e3ca84d4a9db02b40144ce191a623cc67053dfa7be3434a93856d29d955669ac84d4a7231ccc9c8545b8eae516aa12d58f1c0d28fea128e3a8d0f28f451c8687147d5096705826d1bf128ce1f38a328a1700a428580b6879f0f3c6ca45c986ee0e0c14295a081e74c4407987c528490f3e1518d9883ab415c35e84f7060e07546938e6f2ab20f3c5da802504c61e0c3bf85771cfa17243985703870e42ac85f46338eca13dc31940c981920d1aa90cdb302b236e2355c5e31b4118ce18780a9007a09dc32286ab0c6533a6056830f015200f4166836519d2548431c93f68973192c25c57018156050c45356ff856a0ab47035693828602aaab7c0ab19d218e4907433d88fa087c17992692ade548caeb827509a20cf2a30c60d142533a642293b928c10c6e0e78ce908ba063cb49831a8dc31b841fb94b08973209425c56fd807a289206dc51b0192036ab05c21f098a1c64b0580288c53201431486e0acd31d7cb34554d8bba5532a7cc55f29f15bee0af83d10255262628992988d831b044c456f98a0e14a2b7bc6c32de55bd685f884d0e4d5bce1648bb4aadb17ec60052e78d7a1d8417a82bf25963f2c74c8cc50f5a098c112956c9a9f20943b6847f1726353c97393a6a7532064304948d0cfa4ea437d556d85ea59c4ab69672addb024cb7656f18abe5332b77d0b50b495bb68ca913d27ea44fc27b81a7004a10f2b75c0a3027a0312ae3c6092b8d5ba630481610ad64f042d185132dcf203405e879aadcb1dac975c2bf25d55b8e9558d86adc33fc46b956df9b7e3a8c71156dda02e22e478f52dba68a1fdc3ed50db8bba157496d427389ea09cc13d90daadb739bc95d52eb812651bcaf282f3004a0cfc044808508fa50040d392eaad035a0495456d9a16a4162b6bc5fb1cbd282e1ab815314155b5628d8398ada70d5c0a980c2ab8f18f43b5830f01521224ae38637115e4e9ab68c0a7289d084e8fd8212ad9f20cc9c45531aa62263ab66d42128a55b2e02989a924c5195632a84a8ad9317dc0a7944ead8f201c271911cad8b22ec9db54ef8ac2095ca7791fcad8713dc24f84a10a3218c45ee56c1832a269ab5fc02505c25562b5ec74f0bd210faadfc1592b7d23fe35e88fead770a94017875b0bea10fab5cc6c914bd22ce2af825701460ef445952db8c7a19bc96d849cacef59dc9a64e7f8b46144c73f56b786ae53aa6abc55d0bba355c5f256b59c2618f470856b3855637d2b58c15d012a41f2319d1e90c6619145ee84a4a8bb0144629526b9ade4d7a805c41b17750b76771803725f64a6432582dd0cea16642ce926b0f821f0c80586ff0d7a22aca2e8776ad5f5a8471156ad8dfa206c3bb56ab86e62ddab54c4f322ce1b247b552af806e0b2c36192770c7a129482986fd021e4abab53d0451b315a961de82329d1305d4744524b8bee21aa670c03102ae0a8c1ab8ce105460d5c92556a39c0e5a860ba9408a00b05d480247b58f6a1efab4fc37906d510660478ed0882b106420a417b85a605ec86f51658586087c8b28f6b01061352b4eccd11c395a6e019930102de5522a83cd411b4d4e0ea839382ad3333b48f756978a1e491aaa2c8072a8a52eab4ad6671b31589e27a9626a04f1d9c813569385c629f2b48c6c916c156b628895acad1f34fcb46c54310615a2e37f881525c53bd61e68ef4ad1315c482c4d3f900e34fc8af4f6d8c263db20e1c3910716070c8a2568789ee459ab42c61113f55a0e27b9168ad0318ec82c566d8ad6) (ReplayFast.packedGroup 6 0xc6e01780611182440c1ac8e410eae527c8948b1505c64a546f2423181e6386c0178dcf0286018445f88ef117240cc46088f72206382c0258cb91c720c6c5d695771cfa379400a818f03f207bc118922b07b62c3a08fc0f3199628fc1408e0b1c76322c277913d05c6417c079811f1c6d2ed602586bd05420a94b2e8d1d1f7e385c8828307176a39f404f96331e9607ec0f78fc102862c462ef8b10835f13bc8999389035e2132884c3072279417e82f9108a47f200cb83513d80964fb495f809ea2131af42778f792ab2415c37b88211036517cb3c866301dd047e82b804b09de03cc70d8159023e442404f505f8e6644a208fcefb023e281a665c0f31b0213bc0798ccb061e02a43b082a1055e4a2474c8e1b0c6a191c40d913c9997332c6ce802f09de1af43b08243061e02a402e905f1c72343491f505f917e416c45c8e3720be57146e7505f9c6e13bc35e876104860c3c054955925121bdc16a87f71c36056490a4ccb861e02a43b084ef0d7a012c17e905f048a4e2422b8ccaa3ff198ca2f513dab3a42a289dc04b22792eb60258307220a091404f818f034e509c6e7431b8bc20c6a505c8031e8611840c7926f080903ce11f8a0b1bee282c6bc84ef01e61b3c23486bd175a03cc8c584ef141637fc6e391ff1be61d6489d8d9525b64cec6fe52db98e21b3c2348561033a53346d791b30c6a191c8bb9058a27744ec63886cf08d2415c26685690ace37f49ab9669236638146d785e9005a5b4289dc4db227547fe27786cf08d22974574513b899a37f2505c0f30d9e11a411f86bd227635fc8ff875d0a2a4aac04c866f0c7a4ec440f8825093a36d41b98e190b3a282a8ffc23f227635fc0798e2f23fe38247658759117625342668f2b1c5947fe8ff913b81e61b3c23486bd09de2eb44dc84ef01e61b3c23486bd175a00bc07984ef0d9e11a487492f3285244ec988882525b60a84b6c52dba1fa136c8c586cf08d2017445d894d25b61ccc3af84ff0bd2376c6d492f11b854b6e27790e90d7a4b6c37b5449859228b2988c02f2316597425e9310a85303cc266937d897a3932988c05d25ce22e2979ce6b01e54b9e6d18dd51116388296dc6470c6a45dc07152b9904a42d28ffc0f323231b3c23492e6975b1d7432e8c65217e1af43ae824309aa2eb431d9668a27718bc82b804b110e39f2825cf7909de1af497992b89cd71334735479789de1d848c5804b05fa417c89e91332712115c73881c681e703cc11f8df7253a58a21a8d3b9235903ce0798351097a4a7472245cb9b5a3a8c6f04351897a172c3cb80f309de0d4489d904b253a15742ee802f0d9e11a435e8e1119463b2c15288b9087e1ccc47f819d1baa556425086f700764b6a825d29d0bde384482582a50286157c480943d0a1e55446de43518b961e5c07984ef22760d44811855d0bba16a435e8761048600bc36784692322017445c88bf11fe416c0ce8dd52ab2127437b850f2a99464635e82af1c422e4c854435181e6172c3cb802f232217bc017929d1c9a412c0a1855f149e1fdc1a88e9905aa55728c8d13b09be46449db88b9118a40cc7fb904b23fe24d4942c2e3007e034a825c6bd1c9a412c6ea5191a53a37aa89dd29d1b45172e3cb80f30b9612f47eb802f227615742ee84db0096384476588b91176251c4a69428a2f700ec6de513b8aba177426d804b289244f489d8deb2d8a259a2e5c0f322f6172c65c8fd71c99172e277876105fa51249c491330b9639328bdc79701e619c48bd82810bde32e4707826d141a0b8c9f69133013e07ec0f781a71622050c6e9517b9ef2012c27786bd0ec20bf489e93892266063c22b905f1bd217dc01786cf08d237a49db814f117222fc81988ef03ce1354426855b1726293c70f87f707c21bdc91595591ba5332e665884ca277012c3b082fd22764df489950db8a4216c282fc4ef0d7a1d8417e91330e5a172e2e5862e99972e4c574c6bd0ec2090c8bd82bf2ce24b2caac8f6691ff137c4628947199634e23cbc0f3253a26e212fc145048103ce079823f1c5503ceb90971b01e608fc0178e091d9622fc82d88bb129a1e5c717875d0d7a5c7412f47979d9622ec4a688c122060a9464386cf08d22834136875905c62f9447f8e2d1c6a3434a4f886b23225452079c761005e08fc82f8e2d273251e44358e35276e22ec4a680f304bf38b4984879681e717dc36784690ce22ba426080f30542097a82fc6bd0ec200bc3678469047e417c717928510d64edc45f905b21b5417e98886712945097e3b0823f0d7a097c37b920f0fee417c6da5721847e35fab8dc23f2e3635fc715823f1b365aec71a88ff8ebe3b2c45d894d117e416c01786bd2e3a38b482588ff0f2e5c7e1718a0cae3b2f943ac90db1c5d5c6e11f84bd2e351e5e35e8dcd1c5e19bc0a1855f0fee1e5ab8dce092e334aac71757179c5a486c71a54f186963862637cc6f010d50a65f2873328cd39ae27794f121512d8e0c88e6b00ca2d8a98cd319278d076e017851103b523a647588e911b62314a145715801a4c2ab89c2a5087d2f7628c8bdcae23066ca60570f88ba526ab81c51123895bce0289058ad4b0b8cb524e738eb239ca854c761057e59c4854917a84d7137c2f4824104d55976157965cad6f178c21f51c58bba15748e28be4acbb0a947035629897a37faad0c50f2da5))) (q (ReplayFast.packedGroup 6 0x2efc3468c3f10ea3062346c87110de21a460b468b90ae21bc60d467388ae213227ec51509f9198e3458c470d1a2d522cac039015a08748f745159eea537461f885b182d140e3e3947e89fb08fc713440f815a517c09643e3881e0f8c27e440f94d20fbc539440997e2301c1ed8c0e86570cac70d43f388ae114c39643cb87963aac0ab8e74879705640a98f3086573d7c2048eaa85bf517c09440f390c6422461c8861182901a6079806917da2ff41f18c0a8487308c1958c4d10ca21a4612423f847e090c60183ef1831090e1fe83f717ed08fe5d78bcf07e62ee20eac94d129622ec46280d30002016c6be40f388b22fcc03440e3a02a3e32065c0f3280e075411f8bdf01e60b7c35e84ef019603cc16f82430d7a4ffc071859501e654f416f4243861e02a41214359a4ee5aaa16fc0f310f203cc01b80e30d7a0b7c16592770a050c6e33291810f7d0b7e079875f01e60c3c05482d725123a643d6876101c613bc35e82df06b22c8caab42df861e02a418d41d581e60b7ca3581d501e60b7c36784690a2a591216fc2df01e607541e591912c890b7e07981d50d7a13bc33180cb85be103c79e801d0042032c5d446638d7a03cc367846903aa090c1e580e327fe16562b482cb1ed63f94010809d02ee4c021e5c0f32a7a0752121c0e309de133435e876105ae3a641218cc5256e198caf641d5847e07546fb80f30b2a349416f86cf08d2038c339875d079519ce07985950d9e11a43398a35006e496251ac2df16720d62339c1d51bfe03cc2ca8d250d9e11a484c8e7316d237ec7dc8daf14b237740a597031bf9165611f81d51bee03cc07185950ada1b3c234952709de075463882cb006e4d5c7e6459581e61b3c234867303aa16546ca8dff1bf637f46fa80f3146a37cc3ac8be51296097c51c8dc6946b37ec2ee80e30ab613bc35e876105ae59dc74c81310fee2ecc4ac824111fe371c0cd815d1bb919ce51a8672846b183451b41d595d203cc3678469046a0b7c588875d175a00dc0ea4bad81e61b3c234823505be2ce45884b878bee52023aec6bd09e613542b6875d048643225b4c0f30d7a13cc26a856d2a4e0b7c7dc803724ee2ce492c8f7926ae3dda59cc6bd09e613542b687612512090c7a24b238cc61c9c2e284ac962303cc11a8d2505be08fc5748e2b1c5a38d458893af1c5d2c467dc8db50eaa2f9401b894d200a4c7446d886b161f435c6e64ae981e621e411a4a5da6fe16020eac1d524b121e601b82df0d7a49dc0718fb90a07140c07543cb89de1af43ae865d2bd90d662778d25215108d62ca82350d9e11a4079823f1c56321c1e584f3006e34341ac43cb847e38646cd80f31c5a21e470483cb25fe38ba1e5c26d0eb22f944a6894b006e338412f8db50796373243cc4bd28d638ba1acc2cb1f9908d62ca80f301c608d42b6835909de1b3c23480370596411c9808fcd013a08140f795051e8908d607983590b2a08d4339803701c613bc35e82cb208e4c047b5806b24ee0274101802506e6291451d90f70a0e15dc9fd87f310f1291625e8e20884b28f45bd8b8700ca2c541f283df07da2e0c5c58ba5074e109251dc4bd1c2119ce07184ef0d7a19743398c65004a3d9c5b44a3985961a1a51ac0e30ae615d427786bd0eba090c82948b382a2055c6d647978bf6385a3afc5952d3501ae019806f197a01aa339c4ef0cba319425a87ef196908d61ac823501e619ccaf78687a0da437c0ae809c8ce703cc27786cf08d21af47bc955920e1165669380f2846b13bc35e8595046a1be22cac2cb01e50d663678469063713bc57443158bee539211ac6bd04861b3c2349558823f069c73e40f381e637e4079823f023e38a2118c8530c15047e94e811e835f290c52283db148d047e0798d81023e03cc0d78a5d104a28fc14082310132038ca2482a51a6608d2118c11f035e20947bc9057046208d61508b39216908c6017805d01e6047c8c581af14ba28fc6e788c12206382c0ef90570ace15a42ad8f790096209452e80f326ae43f48258733063a0b8c9f69133013e063c0fd88871346546469b8519146906be017811f09de03cc70d82af035e08c451f82810132133407185690ace0c540a08061140e230445c85950b1e440c47b8e0b0636516c1ac875f2cd219f4b79862526ae08d466f8b231a1d0d6677e824120110c6e77b824120050c568c58dce846339ac08f41af81e6386c157802f023e1e5c51f95770f2e415c2b385691ef203cc70d918b09de027cb7982311c1606bc033935723663c2c03088c12206516c72041af89de5bcc2668307035d08c63cb90570ace15a47bc918b01e635647e18f63201e4d5c659845f20964e44460411f81e63604665828101e628fc08f809904620c6c705423184621af42778ccb050203cc51f811f013200bc70d965d191638ec6478e371c1636746e797011976281c46088b90316440c12f803b28b638e47208d0d27be1d7c33188b30ded08c635e84ef19960a040798a3f023e026426a802f2612322c71d8c8f1c6e382c71c9559054a08c402e8a2d0ebe22fc720905b06290c6e1529448846328e435e8a3d0d0e1bdc33987a523fe28ea08fcccb050203cc51f8bb51c7638dc08f8dcf028608c401780611182440c705804b09de0c6c399875f22520c8472082e308c64fb489996331bca07ec0f78b111c71) (q (ReplayFast.packedGroup 6 0xde437b875f06da1fbc10283ed10ce13c47ec4395849a17a442980cb072a0ecc308833b90a630ec0b382b710aa0cec61c43b3897209342f4885301960cd40bc839f0486213c949966f128a0de437b842d21fa428a1cac24d0bd2214c065860b0669090e121820d10dd0cd64298c3b02ce0adc42a87d91871093607980cb0eb61d0c70a41dd8d8619ba079d2ab01e617a442980cb0a9e077441b861102cd08a601792e083bb153c079839510a6032c1d990bb0c2217a454a81dd077230e442f8331066a2f2c5ca824d1356300411487c91bfd09363259299260a075c12643b9903e214c3e841dd8bd22a543fb86cf08d2214c0ee885f06620cd45e587e7172a26ac60082291f463ecc1fd8d5683bb1e0478687f70f8242b43d290c3112e1e6c60083b9182a1fac5788c0d07b63dec0ee8fdc8767032c079854f0bd2214c308832990a6059c15b88330ec20ecc194885a8a9f032c5f8447790ae217461f433b8f521eac323947a81e74aac07988370bd20cea1b6c64b06d90e7e429903b20d212720b3c853187a251485d816686771d0c42980cb06760e7c85d8aa104162bfc11883e9903e165c3e88c2f0a9e313a1cfc0cb0e860cec42983e907ea2e1c1cf43f5954640ecb3c8aa1040a56f21f4c0cb04620cea1cfcaa1041a090a19dc85306762d4c19442b790a60ada079c0f30ce211da079c2bf01e50ca64298a9506620ade432816795461a32079ca87253e0e542f4885301961f8423b9367056e207c93980f30b361f448f1820d0e362c4419481fb02cd0ca675283f50f9230720b3c8530fc2083438d8b111c4a0abc0a983e907ea0fec78d816717f503ce42987e126ce207c5e58c3d152a03cc23889ab0406226c6008b43172a0fec11488fa81e7214c3e880f2856f032c2f48395150e214c3f09367039e182c18788530d9e2f2c54a92cb21721fac606823306520c9460a80f3172a0f741cf90ad056d2a1e3aa847690c759bc85d866e8fa71a2c1988a9910ae2a5a345c68b218e306223bd2ab0196395a1cac5e910a6032c16a8bf3072a11dc41b8611067511de1ca8bf310a6032c16a87e10bd211dc3088b4a88ef0e545f9885301960b543f085e90c1e27844f1847724da1ad4b668e4888ef17a454a82d51796214c3e984770652216c3b0840d0465216e3d590c30c8e1bfa3e9c5e9187a214c60a886501e6216c4108a87214a42b43e98b9518020ee41148af11ee23ecc0eec1dd1aad1c6e429886317650e5695580cb16ce2fcc42982d50fc217a438d860b104211f40e782d507b20c3c42986cf01e6429485687d3072a0ada5f9c0cb25562fc63aa87431cad2e7e0178a4e96970b54412948d10a6167c3b08b4b10c90cee4298b9f187a116485d883b0d1a431419d4bed9ef235423f7d66f10921fbc26a4bdf9ce231ba5ddc48f2c0e305238bc4f1009620dc26d85e912962eec38b894705c61944899943309692f5604d8a94977f13045274bbb89e2012c3a185e909ce20dc4a8894b0e2e262c4a3865123aa12d426590da976b12dc7044bb38fc22f625d6c83b15412ea679d906319e92e7e61e894518292e260179712970f0afc3f04b69857e5a025b3c853104a51f40bc82d508fa523cb3792c9048520ae401882a96ab4a4c41d823296a742ec61e4b4f9e764174adf4b3d9e5a2e5a499d0651ae923ee70f88371f451196017944e886f2e2cb248ba6856f30545e58c3d18022e2421b8465045224cc47d82b6955b026443bc281147e28f2433c0990ebd1d5e5568757167a3f0a38dc2d526cd15262a4871a8fcf4a647d087e724e9218e5ea886117750f965a18c0d07ca300242fc86301e6217c43b8867189d217e07988631842217c60e43e987ea0fa46044b3d8e8a403259dc2c50c964aa259cc15f2b952cde1bf85031a3e4fda591cfff0bbe401a588cb4f16a62cea204c17725f50fb620483ec94ef29dc54f83e714dd2ba616894588eaf1cf43ab8fc6955b1d6c73987431fa12a8e427884906f21dfc3e94a87a0764a62542c579170d2a0e02c970095033584a904871a6065aa203fd12f00fd1fc673787f0874b1e441d24509803e1422345c8710d1529ee8fc96ec8d532a1c35449098f8e242253ac4d31ed50e8e43083a2882715ac9ed41678826059a50bc383142d29ce2768f3e94d315b499542018e760802533c03d21191c5626e8714932301548d440df8072037a4bdc2a91321105620a897a8f0f134ca0943a58f0e0e92395c0cb0e550b6626e82d89483032c9674035806a32620b3c7b102cd049e02a8126942f0e3450b4a3794ce452a44ac20f112a0852415c159149d1e063c0878f10550a161bf838f0509032e93980ca8a63166c30743ed983e2cec1f68c088a13142407b8530946b080c10685a2946739842d8471b8e362b12300ca350c0228ccaec8f7e90eb3e747648ed28ec330e43b08c3a862f30545e5831717291d7e3af8a3710e221d45514a37950621a45424a3581c640047c34a338bda177c7be46018c023e442f48f88946314845b348a99eba22a243ccb9f0bd63f22437ca9d1542215454f4865987a30ec42d8c1484b7096c70d484d9502577454f47ad803e52fa3b0c85518790f2e1e58e1a8ebf2a7c54e886d15011d7653a8a7b07c22a5a1f1ca31146629020d7c3e3035d1cb665280288d7b2ab459b8b3c87e713bc1f9830a8d1b) (ReplayFast.packedGroup 6 0x7346298481115e188a23dce3904aa096425b8e2d1ef2407431794d90c46394c3a984778c12314c66d82e1179611dc2a28bc288ef182462982e119b62f2c2a98539158e424c5e4425984b2393a1dfd0ed2a1509661df82551c7211dc23d82588b1b540c47c80068a9f1d4c64b8da11bfa5384728447ba0e21894075901d0ea614c423d8d651dfe404ca708fb088f741c4312847a8a631974277928b0c2911ee3a98da109be17bc27f894d2d424384a818e1e88ef296c12c8421806e250c83880eb0c5e18c40878908877f393c2108e3908f61d4c6d08d8508ee0ab4728865d09de24d430a8c2b21d200fca6c8f532536480417183bf1f161f3cac0447b9fae18bc53184b91b0a11ec72844b9807a312a23dc4dd08f617bc721447b8ea647846fe44779cda09a417382ad19b21894356865129e6261c4c688bb119e304a100c9510402252a1fdc5ef23c1095670782551c9d0fa677589072c2509566f48e3907f60fa412a809d20e61d4c0848a0101fe36ea21bd01d1bf9108612c8e38883b0b9ca7943fb9c720fa41fd8e4e881b02741fa43fb813a1d4c1fac60d17322a521f4c2551c720fa403e914904b23de4278862301d60fb626a851323390fa671c825500fa096472983c589e203ac838804b0962196c317890927f614043308fd72c9a1834087852b1162599c1e243b3854e579a12ace0f1ca6095472742018c2e440c4c5820084ab38e412a83b30136407487e8753021228046d08d851bfa1d4c01785532e250ee649a93850c290ece3a9807d013e12dc716901d1ef213c49f6862309aa0a3452882a7055a3a521bad19d09a9096625b8e2c84ab38e43a983b31c7212dc04f875300fa09641dc8f7909e2012c3178a631df6333433080f5289a1f3c1f483750c8a095435943e9844e0a9c52882e108f6183494b43b98ea625b44358feb235e3aa212ccfd72a0209621d9c60d17322f521bac7531f6a3dbc7d88e9509ba46ba12cc75310d612dc7f58ea924960ab40a78f1f2336230426084c321e650fc4804041855a1cec35b82e709d63364736904d1fe642849b68f070e26096432b804108860dd21cfc1770c12452405e941900a239fc8ef427f84fe53e21cdc0c511ae161a1cac62f1896298a128c81d23d200f42408c53073218242b4856722ee22c490e82211eba422c128435d89de0cee0289166849b02641264335aa064484b634329905e24548f342b7a30e1b24492821f058615543f5878314cd09fe2a28586849b0b0452841dd858e2dea079c30f01520b448f482b681df02ec42980cb01de218c079824d106e179461e87451c1503ce95580ef90a6032c077875701e620dc0ee40f384fe03bc05d85e5019640347e388530eae0cec4128e1b08be305444b95fc81df03bc194929f006e339c079859d01d503ce05d885301961804079883702ce1cf471d432981de02ec13f80f3106e179406588532176059c39e8eaf104a386c9398dff055e0afc5e842b78c962624971427f8196214c1268837056e1cf413f42b7817638ea126c0bb01e7032c71f40ef861e02a405d8853019603bc16b929f0df603cc2f686011a221e1a079c6ff0c8e214c3f080f3056e1eac3b040f38dfe191c42987e1049a1a2c3d5847681df032c079883701de07762f2816681df03bc079830f015202ec42980cb0e7a356c0ee40ef81e620dc42980cb01de09fe87f816681df03cc41b80bb01961b3c39e8ffb1d5e15742ef824d05aa48bc0778e1a849b214c3f086ff0d16310c32388690f563102079c0f30bca032c19440f3819602ec6b1830f0152214c07981dd83ba4e9c81d86fb0bca1a344a287d283bb2c14a3d40f38176032c7598fff164615749b382d505a2386c7d780ef805e20aa05dc1dd017603bc07985971f8903ce429860b017709342f480ef01e62a5405d92ff013d02ee2f4824d152a032c42981dd217630f441b80ef01e602ec97f84b70d9e11a4065809917da4b5c71940bb819617a461e88371c2a2a5441a885301763c34121d65b133e3f1205dc8530176243c82483b705920c5a104cfa91fb20d5c79740ef83ba214c10480ef04861bd483690df040a14c2121c037094a165c30540ef8412214c30882090196214c0ee90bb049a03bc41b8aa104162bfc1f4860a81df03bc10480cb10a6077412680f30462207c2cb87d12532478c1408fd1264628f2077c20903f6083425b80cb10a6077485d824d01e60264305881f0b2e16343e8929905023fd421b913309e24c8c88686ed1fa24d4c07742098196093407985e902ce20dc0658b3b05022e549918e1481770f6461c885f0842107420681f904122d0c6008c0d16e62bc405d839b0f3e0d720eec1dd019617a41268335106e059c0798853096e0e541cf861110a6032c12183f50c15090e5db88530486213c949966f128a1f841c383790dee0ecc032836d04fe0fb4a128b8b174621b45d2439f90a6184442980cb04620fd4121884f252659bc4a2838706f21bdc1d9929106da192c10287ef10ce09fc1f684f10cf63f5219ac24d0bd2214c0658335073e18421d9c8530ebe2a8c426439f819617a4079824d072a0cd4429839f006e2edc118907f02ee473410682810486213c949966f109243f41c386f70efe0dcc94883ed0cf63f821cfc0cb0bd203cc1268395066a12dc429839f0486213c949966f128a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146cab1448b955a012c27884391c6e2ab41408a3f16f63604b0285db1b6e122c01d817117ce2c54144814329da373a29ad08f100e2e92255c5550849108e0ac8bf9122d091e304881d2371032600987571bca004c21182470a6a032428d81090a9612ac7718e1b05560b0c56344ab850228fc2554535a0e604242a58a008193108c3df824700261f7401b809d1ef213c44a1853523d23b8c31c8e1b22ee0aac22e80c90212152c5638ae100ca14ec2d2889d0b4103268f487bf0c7245dc01b817d050e4b1c0644535809613c41408a3f171a12ac0be8287096a2e4490c8535174512ae084854b1579091e12a801308461f7430685e70476091a245c281147e2e5211dc03720e208ec0754247813a1e0211dc7b3009618bc531861d21da424c280852b0956493c11d851f06fa0e2411e824709160c5a124c62b04911e7e0cd949c8f0318343c08a948847004c12a809f0eae1e7c211851b021228042a58de48f3f027c20788768f0f13549a984b48847108c3c0c5e70bb63df23abc74d1c751ae600987dc881f00f424f43058996519a12dc42904b5004e12a8305002641c4075840f0a621ae40bb85131c82323c64586db8c12188c84e91d88d7303ac28790710c4a407435c46d194b6108235ccdf91c7e38dc153873b0d6e1b8c4bf905b019e5a8470d46999ef213c44a186438c460dd225cc03712860f12207d0710c4a03ac80e80371bf2379415385311c7e179c39d840f21fa04246db80ff15e2166425c440f89ce1cec6f285e70c1a38dc4f189e10aba580a009c30522ba004a067c55d0bb6201c2c04013860a095400980ce85cb0f5420740138ce239046478e291bf2322c15380131c6e490c3048d9d008a0e7c71f873b0d6e428417388c7119a350c870910310660c7c22c88ad239641c2009c5db0aba5a8470d8807002636dc52d8d9d00aa0b944ac94f90b025a5c6e74013806214440ab8357281e25644ae82e52346004c06240cf860a033c12a45b38292190a25ccab302923be470d40cf9bf2033c87e8de50bce38a429184e1006e04246db80ff2bf2373c9b5809d1916323c01b80eb2d8626d471f873b15d5033e6f285e71c52148c153860d1c6e12e46458c8f20e203ac4da8bc7151a01940678b3f1c3604e45d88dce897337940848db7257603fc4fd8ac500ca2ac2227c2a105565c3486f4305a03a0c12211c09f27750c6631784b914c50c166c08423063209547208c8f19160c1471b862308ee1cec32a8e3e860b37e476588bf20b622e44a388c11316322c647805308721574b0285db1b6e245c01d8e1b02e2113c04c84431c7e1854027903d0a620c14a7d444f8c5e298c7eb85210ca238fc9b784e705c6113c9a5442384aa360404f842321fa3c6458d88b9117e40cc47785b28cab24d429891368b6704246f28db728ee179c07f81472c2659044f344238872183404f8df91c6e379476585e70aba58140a792d9117222fc5268a131b6e143c81988ef05c2108c0b2803b0f7a373a221c73b0d6e270c4d44319a03a0c621a8c7f727d50c6618c82550d3210e43388e411b0238a46fc80531d9622e41728e3706a246ca172c947126e231429184e10aba176c80b94350b6216cc35d86b91c7e20cc2218839131e26cc6ce8973008a40dc17286548d33390418c8255087236047148df91b6e3b2cb0288b91c6e0d4434c8519136a144c6fc8d811d9622e446285231916323c21c84a10da202646ce8a4b25e240dc9b982e1233a373c171818f24651b4600e801f00a653dc6e7856123fa50d40c78e7d1c7d1a663048d8100a612949e083990042373c170856125e250d46ce895f1c7d0d4676588b9118243cc6458c8f0c4a18c4320904122ee38fc62996e922ce386c6e784f71116367218cc255013e379418c864506a243f430685e7137a2a5454886db0da238dc6c096dd1c510d4608483508a9703fc6db43518c8a00f425289b51c5236dc29180ff13f10c6612a8de5013e10e418c85e10af218345268a9505c21a643ab80bd0a9600ec3b081651d46211487a888f2ca20d423b0c1c510ea289a2a5c1091b6e03fc4fd431995f6027c12a81091bca36dc07f8319136a27e42918e288633027c12a8de51b6e04243b0849d1c82152c84885e701fe27ec4f588a3063227d22a5c7811b6e03fc2a58a028f032a2c2ab89f68ec30424544854d140118063008a948eaf1d5c882898f060e593a34cc73b0d323aca3abc6c90eae5afc88247578d9244141838999004a011c53e94a122ad033e403845d02a230cc6088b3f121e033c29f4699855a1cec7ff86991e3e3e1238dc51f093d1c4e3638cb08ddb00548164699917e416c45c80531f0a3f9c9188ffe8d1728042a08a8e8cf726d424f4509804e142221cc2a7055a3a4a1f9c05123c90f5e278804b0d92263c1eb916707e63bca1ebc9b7298a263c1838e7d087220f495f83d68caf456c742425584aa4df471c464f8322464a2a7d07101d6298c30c924e88f73de4025803700fa41c4075862f14c618743d990ed09561404295864f0476124c1be8a250fae18345cc8c390d322e5221bc2ad04da4f5a12ace0f04aa393a12cc5a30a2620348ec42559c7212dc12c8255086e490c716901d20e203ac31285310a9d10de71c825904aa11ec04c8753096e38b480e8437054e36846c28a5117120b842ec8e530bbf) (ReplayFast.packedGroup 6 0x38e3a980f68167073401b80130ea6095407182510166452407585130d32027483e8599091902ce12880e30166073401b801304aa3be414682a72d650a3601b8ef90bc601f43a984db287225344a890e111e6440c2a09425060a0274146936b1f3a0714514430589b650e44a690e10ea63de4278804b060a18943df843517962a540328554860b136ca1c894b128e253487087532bce1b8c18293228aab00dc77c8b430a86146c2898519233a0dcc26a8c010b220ffc61d45438f7e472c2d34541850228f42a7809c886b144c28c83758b160dd2128c1cd01c602cc009875304aa05dc86f82a104a243f48a4907101d6189429896a106e6178caf38e251c06397c6e086092ce909460e680e30166004c12a82810bc610d412845099fe616bc9b6443582ee437c150907101d6189428c924f2bce48d430c932309de0d74b7a428d9b4633446ca4251ad421d4c5ca86091c4e05dc86f82a120e203ac87e86250a320dcc12840e380261d4c071840d01c602cc0e6825500265a84146907101d6189429885e30a1210d4153850babce3922284c0eb0a1e41c4312875317ca47144a6813122fe438486f81f10542579c71244358ea63b5c6908fb31f3e0aac3ce4311992237eca708e48851b5a843a984db0502178c1468ecd28722e5451e894d12a2081487088f32206437c1508dfb2d3a3912146c55d05025a843a984db17ca25344a5917f21c2251c0f8942513b2275c5ca8a3d123250ec102820b03f6083435d8b15157a2d745c583a1086a21f449690dd107215042d842899b4618ac6ca40e38166073401b80130ea6250c11d854f078a038c307907101d6298c31792192126142211dc04b09e200dc047913114b641b49f68efb051a06b4144850b09a902ce0e680b31a06073474480b3203a004c3a982550bc60b0c8b5823d043e41b43438203179629d460a831705560c4467f8e2717d22b8c39093f083e3540c2a19544816707340f8823b23d23b8c02584f1006e250c7bc901d28ae0b0c10f906d277a3b84014803522ca329431c919d096a19a40599353184d08ee00981cd03e22e6480e87530c1a08ea0f8c1cd00261d4c12a808f20fa07cc921901d152a07c4628453b84da18acb00450995e2155c61c41cd80260734284853a8a9743f4084453b8ea6027c1fa90fd0a6b35dc0848d7301fe2802284c013039a1d4c04f83f5055a294412a84db0bc64784a1c91b7129a001401688db0a120b846ee8daf28c6546c6e34509855a136c2f19439129a22ec02f90fd0582552a245c56b0cbd110e87e84bd1b7907360e68d8d0886004c0e6875304aa136c70284778bc64782227cf532535110e00981cd203a12f472c41cd802609540e68753096e113c2458c5718b235fc2f18f2b12a2252c4c584431b06188c23b4443928e231425b8d7f0ea6157428480991ae2270c4e084431126362c35a8935250a4802284c4db1fae298c2558d8b0ca25962255c62f2a1244ca245c4b70ea60a049268a3d0132361c6bc8d7f054e18ac2f184f10096579c5ca8d8b060e2f9a227c4db089e122c1568053096e1d4c26d85e323c250e48db8df71bf62534004855d284252f435a8e031fae48046ca82e31205122e2f18609055a1d4c8f091b7179600b417096d51b5d113e3a984db0bc64784b1441cda03a073221cd3312d31073600981cd07cf12dc1caceed1c5d07360098255072a26e40e6860923d200f43a982ad0bc63cac54a894d013222ec7bc84f10096250c10f805f04c200a409891c7016a15ac8cf910a872b004c12a83950bb226e41eb84db2872253445d82ad00be2c6c00480531db2050ca1080ab0d6a2d845224395807a004c12a875307ae177454a839501310f5e25e8e448637201c0ab8d56856f2fac6da42598c4641c412c80ea849b071450e40c9ac2600b495388ea802738f4009875701910926161821f22ce1a1c53a40c984920324126960f056d03de744803d058645ac10f823d20da2f2c0ae81ef011e2d942d585ad17922f6428480f71ece09947ac42b7849203241268e891c36113c12a8e37056e25fc82d831b198236da18dc157281d0ade70d8e37100e322c64792171c7e0adc1618bd684a32e0c58a83f107fe446211ec2c322d6081483641f19d1200f4047913114b613c4025907d20da4fb477d8ccd03e607c40d68251047a00a487680b7096a1e44391912c84a3199418d912d0e422142126c013049a1f720e6c1cd090218244578250849b360412a80130192092412684391c360aac7208c8f191a322c644860904c236dc016815300c2230445c9103131623141eb835d1b3a010471f43d7843e322c64782611b6e054c155802d00c222f48d188c121e600f402583d7005238fc05086b728624f343fb850f27d603146e783e72a4910e67208c8f19160942126c24904aa1ae41268e1b0556360471b880702b2017c45f905b242909366c08c8f191638dc156824d009658146db8425807a582a126cd81055a0932124c0130eae09221f9c01d1cf9092600980c9147e0a0435c84390492490c2278b7b2d42386c212829105162dfc7208d9d05ce0fcc71f424980260a0451f80c90872122cb508e1b1bf238dc29a82488917113c7fd96a11c36201c5d2908f0f7e1ebc25544398d72004c51f82810192095421c8b7b05c2122c0bc8b151c82360462983990ad6)) (q (ReplayFast.packedGroup 6 0x4d8a23dc5f125f2132ca1e447997f2536a063c5110bde031a237c47908de0e4a235c14305da0014b8a412783d2049a22dc4af1a6a1cb2220c65b0f9909fe40384950abe24644ac827e883f056402f88bf20b64474b6384cb0a8a108a1d0c2e70e760aa446388cd21c2440ca1883f9063d091e017872e841b137c78041a1a70e017a08ec11d0026384a08ec247006e004c08e820d1c162ed412a81a1023a091c0098e0b176a38443a5847a84ab452407585130d31083608e82470342004c70b8539176a12e451d411d848e00dc0d0801304aa0474705820d1d9e02749b590731d8a3bc475e420d806e377c0cd809d26d641cc0e28109091a27a208ec0131b2e068430682550026091c1068ddf10f2066c04e907d20da289c0e28bdb083e05a474e811d1c0e29b468f875c8417579c10591c4841b0684123801304aa34c46968f731f7e3b6c2f0855d0086066c70d860d19ee3d2c0e2876102722d8c1208b730dba506a03cccf71c0d010e27485e10aba2e3c02189590d6e543a021c19b0aba2e3c0a8895912c623144a3950f11e24c3c0cb80790b6e1aec0f3804327f2110422d41a1848e004c70b82551c1606845da8e0d0bc618240bb924321be365c150805506ba38545de83bf129a156c87091d10b45068612a8013048e382c2d6823b0341082e1509660834331cc63b85dd0aba136c0e78d9700aa1c8c70a8739077e52f45de80111386252c10681fb041623144ef89d5139201dc0d083a108d51c8e25e80eb0a6238422d6cbb51c150f068ba80ce848f004c6bd824704aa14e4009809f0bc62ed46ef83c11df6063c2d683f50e721d2c2efce151fae38421e0c3c10bc6365c0cd85ada1fa532c6d843c187ea1ce43a58e0d1b2e384470a814f09de28c430a43bf8e7216b218cc14f0bd6136c8cd944f1aae1b5c0014247802635ec39183c10026385c18c881d090218244568247073205e42ef8c5315ca15a4a2e93ce86331c8c29c82550782004c70683bf0bba12f47088fd7063238546f98757977a438c9ee43bf8bba15740548099077e1036a1e8db0877f00ec0b8805318f2365c25e8e11081a1ce470a84ef1ea6197402783bf217e47ea206c5dd0aba2f944e1894b297a23144a3840d1c291c8e29c801317691bb67ae87d72b6e439a36dc2b324b91ae636e94948cab0acc37682ec8a73004c70543c18026385c12a86551c160f0404f8d7b2dfe28ec80e90fd05c204244f68ddf091b03fc6d843c18caa382c6bd86092dfe2ed4246901d05c20f0404c8fd70a721ce470a448d81522ed430484db091a02647bc85e30d721d2c70846b9adfe2f2c27f82e1129a098445d93971b611236304835d27e61232259c7c50965084630481f702c2069ca7b8211042a121c84b46559af61ae470386551c191ae674d96ff1c0e3efc2ae85db0845199639a87888cab5bfc310c55d0bba108a30cc8071aad16be3288a628b5b278ca5e4041a206262c46280408b570ab49cb4557a6da16bc4c84555911622e467145098bd614222a1c74d064115063a681cc8a732f2c2a985390a8a2b1c5e49093178514269d28d0a886b065449f440d8aba177426d86c92402197427782e30e4e034c419803f14650ffe364830724010f168b78d5c877f12b461583be874b457c88b9502860b143c6a641dd85c612aa059c5091321004e0ee80b30026082625b8e3083bb082401b80b31abe004c12a81dd060a452407585130a621a641d285e3013a41f49b58599038a2a545138f93032a31121d2d07101d6144c0bb8ca70db639720eec2090166004c18280eb0a62077412a80130166357c1048305074a178c206860d1abe0f142108f952cce2eea1d2c0eb0a62077407585310da2391c28790710c6219048e28131074a145c6538da51cb6476417386a705ca375a1d2ce4701d6143c8e28dbf02ae5aba1a7cdbf01fe37b2104c0b3002609541828d890412407426d85e323c23802182c01301660a3625e8e5484131d1c32a8e5a83bb1d1c72d41cd8556334207bc77d0f15038e8fa83a48167073401b80130ea6095405980e303ba03dc43585eb17c612dc4a988f11df23864a6396131b9a3b1c6da40f78ea6136c0bb90df054212dc2f19439129a438471a86090a86146cb5080f71c324524b508373096e05dc86f82a1168630041f283ff069e0a2ca9d8c3b041243aca5c839e83bb00dc3a990710c4a07744358be3096e25344a890e111e6440c7178ef91c320aac46c8cd116d60b8ca6f8df683bb18943a984db02ee437c15084b70bc650e4af3894d21c21ba43fb8e351c66182485840e381660734009825501c6077425b8e2b10d61d4c5f1894d21c245fc2f5807d2d1e41c407586410c622f8c4a6917f096e17ac287828d238a4f1c69e813102963d446958f24851b143c8e281312811077612a8013039a02cc25b85e31c56136ca1c894d21c245fc25b875303e25a8470c40e384aa004c0e680b301c60a043a984b7051a21ac2f58be3129a45fc8708e2f1c5637dcb4782a704da077470c428d802612dc12a81cd01661d4cb5082510bba2f944a6917f21c207c48e04251896e38aa071c75301c621ac2f58be3096e2534870945720e2189414682510609000e00180092d990c1625b95e70dd23fb44038fd8851b1d4c5f1894d11b612dc3108d47161e36d2071ce89096e038c128c2ab2381) (q (ReplayFast.packedGroup 6 0x231416f459589da41621fac15909ba15e418a860d137e0fd46d28ded1c9e066c3818b6f1e550fd618a85790c1a26fc26e965b07ea1cfc6f58da30e0639321fac31502b215e427f83f5289e25343b6802f22fe165444d8dfc8b2b05648e295bf0a1e4a6470241bd89ba31646be8d770bee05440d28d890e72201c5de92211aae253415082b11b0a06f48bf90e11af234fc10f862508a64f2a1b6cd75068717bca7c896121e61e4c25e8d7923d6361a05dc0bb0af20d0c1b6838b1506372c2af853f8bde10e6029873909ba52f4004944e86db35f46ba85ef177a470ca7c434381761ce435b84dd1fe2056c1a180530716387c6cc85ef2d9a3cac0018011129610fc46282b300ea01dc6fa818f05c6420426991f28687056c0568ff10e7200ec62c8d7d1b0a3cac4a6917f21c2033c3c9850f1af24c8410e843883531b0cae140bb817615e40d48d891c46375c7aa82e58abe17bc14695510a1e2404157963485bf38041dd8076835300ecb2d849f0942143c28b81a5035213b48748f44835315e4541948926fa17748e285830e7e4b9c4ac41a5acb626e205dcff109ba02ec6d28d891c46329c7278159051a32fc0c781a503521654700802f1e760abc98588b920722314141c70d1a7102ee0ad80ad1fe200ecb2d80e10a3a145c250863505ca0b7c0d2852b068602ec0fd81f50dda14fa05dc03b0942056c7f8836d050602ea1a1d0e90e1d0a0e2449273007612840ad80ad01c2145c3fc86f510160cfc1a1965f05de0dfc14147f9857e500205dc579290a182c05d815914250b7e056908105be158e26790e886db15e43b686ef290a182c54b84bd2ab90b9631a80ad01c2145c28e8c5905ca4d5a070c03b235a1fe41b680e085f313c40258f790ac644cc17c88cc90f31b044e885172cbd03d6278804b01ee21e4ac480f52b6a071a43cc2d51ef2059443c90810ac64d649e148e389e2012c77d8bdf10f305940da8286843310a41d58218850f46fc143862e8e1f191c43c445789e2012c3808b990c1a284c0408b2701ea071c1c3845716921c3c4718b4081eb0e3407a84b511c719a425f958e91b3348ca3748d79f8a18f413c86b2919b59ac26a88cd26a6184c25a85251e8a5a2a466c6c10b9e13542e9852525ca212c7a288150dfd0496092905883a71b044e881d327710a1e01d82870a2e14aa3c7c78f24a922c649f81930fbd1f4616b84ed0d82274428e851725ca4d5c37cc6fd0df21db493a44858c8e1b0c37d83730eda0cdc19687d104664a4c27e404d89da01321ddc2e3146d013625784ad260e00940269219267239941c983bb090a3db2457c5171735140e01b86c324ee13b426a93510ada29d401282250a061e6a451c5172659226e15f86c3007a192c84d8fa1064e47b244bc50f05422402220c1ab0881224e2768fef003a12bc25885270a4a198412185c28ee3184c3b88a94911f057ca52488b8ede182a07bc76b1f8a3fbcb2d863d05aa03dc00e95ab27a2570243ed1fb156901b604a806c90f34b94aac485b8e7e2faa369c8b9128e053c2fb80530af216a426d855d063212ac3ed885b0c1a1b74369832313b6246243bc2f3095521d615a87a890db35046ff48698ffe1d3c6ab48679fae032c14644ab8bba136c45c89470955219604982f305763372431c2f32bca2176012808490b7136c2ee855d1cf5215e9fd9197211e1efa356d6db14f5110630384ed0ede15c4a0a8f350ba6149c2928c35107e476435984410d5921569ac94548177389c05d8e1e908f0a3417dc44f09de43a417d444f8eca13cc30a865d21d2149c2928f530e4e42fc4238c3523b21ab217dc76505f6113a426c2b5084521262fa87ff177e539a41ec807106244845944839a0e218c407586150a62549c4844835857a1b24b389677024247923f2c14b0fca20c2417c94d100b45fc870968e8ff7177477d818f1d1e595a3efc6b70abe13745de94bd129a252c24c849722fe48242c2877b8fbe20143fd877a90571574a874821844e0d5c0ab94ea903f1b0c98343bf8ede181c1df47e782be0aec683447389da0b8c17780d3007e12bc29384728aff0acc2bf463fa7ba22ec4a688c121e61d2c3158aed1d2d114ea4c88e287171adc39c911c861b53b4732804d0b290b3639c878884ef2d842698ea283cb07941668a530ed618fc13b92c4804f29fc16486c32dee0f3414e80270446089418693d507160de422995371042578437e47e185925bdc1e680ad02ca3eec132951c8c031cbc30786008fb31cec90b82e71306242c46c47d385520aac75847cf84da18ac88c47cd8bde342a3e2c5e3289d1ef60a188b9117e40cc82d91348f5f067423547ab89da4d4219ac1590552017c46088bf21e6416c19a47a9a23a132c21147a5854609b41ab8b090639138e40388c1117e43cc82d84e329750cd60ac8334841b136c10643a785520ab4711436b86e63d6c1b583a70efe476a3cec35702a602fa3c8c16107aa1e2ea0292cc8f03201c55294ba8efb137c5f2855d1322252a3bcc2ad0e5a01723b0c2ab06ae09b4315858c8ebb2cf4976472f8ef2032c3bb472d9182010445c472385523b9c02f46bb8ffe00bc15993dd228e502a34cc2b3005e4f7421f88bb1dba514c76f45398bd250e2246c1550ffe489497c88bf0996557a0fec2c102f215aca8983cd16722d8441186cb03fa) (ReplayFast.packedGroup 6 0x407407b847d06da1ccc3a187391bae380472e855f028600bc15d8607287a293c6df87f7114630c44568369107e40aa192c003017652441929623075a17bc241c4dd07ea13fc5f58009129636ac2248dbe875b588c2f784dd09fe0db44a6884322fe1fdca4a8c6729e90db626e83f509fe0024017894b1d6a3802192d491041e09ae2f7826589ba1b0c44d8b930e1a00bc1fa87430e7e3962107c5ef09da137444d887918ce328c63881430e7e1192005c2d509aa3d14ae092e5094a1bac3db8430800702ec2bc8003062a002c07b82652636083c2ca948929161a8c21c8e4e84cb0c54192855d04ca09ac0aa84391b490c9626e8de91b762d7c727426b8aba09940aa9403087222ec3848dec84cb36b46df87390631083e01d88451d46133c2b984a121d24762005c20f01761604005420f80060c5404b80bb09ba1c04107826504d637a46dd8e4d0e7e5892135c4dd0aba1f9c39f8beb0f260c646d64265879a0aec18a84dd0e0215e436196f717260a7441d860f092626fc54c8a930e0e1c2c5f596cb1b75083e1e682bb00760594056958b1d463eec13282f1099e134c5ed81cb289a406c14e41bd82be11f415d83cd111e10a43d8820e8017522415d81bd0bba36ec6d08e4d1ba6500c13584831172393c6fe88c52066002c10f920501a60ef458141bda9121374096826b0fce1cfc5f584b11b7504b626e8d8f10b6368a001c0bb06da15e42f7800301ee40742ca812d29121a8c7278dbb02aa10e2096c2bb08fa057c1e68d07111e06f42148325065a0eb435995a32ca204b459c801f133e127a001c5ef01760db426e937d0aba1bfc3c580030e7e2fac2588d8e8f174df42f784dd04d61e343c547e7a68a10e472a478d8e7e2fac6c7478ba9a636f237fc15f0bde11f438082bb079a341c447842905e20bbc3fb856306be1c3437f855d1c9e2774726435f879a057c5b0951306be13442699353289a04b43abc02309691c3626e8dff10b636ba37fc02f149e4d140aa86cd93ba36fa2b1c3cd0d865c24679829d099e221c012932486db15e42f7836d01ee40742ca856329121a8c7278dd3028610e2351c4b10e72375c70095c50d0b00bc99745959b4a1d5c6ca4563a09e158c751436d86da160626e85811b2231742f78da3028653d439f944f005e36522c0d48904d6000c39f84830962326ca7a8dfc8963014c26e85dd17ca0fd44a580092b8a50ec6eb44838e7e137401789dd07ea11c62ee8e4e8007137472a8e4d0d6e1ce42f7800307e909ae26e86c311362e4ca42826b0e7e13fc4a588c507ea000401780751bfa06746e343f589fe253445d8cbb0156513a135cdd51c9a39640a1874304d50efe16a881b0eda22a4218436da09e0cbe25e8ca285cb0aec19c833f0d4630ac25895cf1869086645184ed0d8627447a2850f14b9083e41386cd0f1506f60af847d05760f344478429217a120c4458218836735c402a80a9017606cc6c486b70e7206f46c2820f1aea157c73b8d770bde2ef44a6917f21c243346b9803b097a361c1df8d8d0ffe554c8908580841f02a405d8d710366362435b8739037a361426e95b31372083c04b8d771d2e25348bf8d731aee052c29a85110ede4da46c6420f8366362435b8739037a52446c241bd80aa5b345f28011129658ec4628d77255a034c6ba82e30fcd06ce2bc80f7137102ee05d8579037a19dc0c581b3012e1c343fa8739041e37b43c68dd71b4a06444d3420f817606cc3868579037a19dc0c580970fea1cfc1fa9403117e416c955880a836715e405d81bd031619dc1b685950e661d0c39f873903661e346eb9403117e416c86641b38af20b9427687f9280622fc82d880b1fde3f1431e90e9003a12bc292852704f2235c1218685212a1bfc23881b3065e083a405d0cd1ba91fe66e18dbd0912181c44945958b2a031c3c6cdbf071636ca2cac0c709ba17bc44d944f005e36ba1b6c1bd1afa0db46c492ab137106f605d8579037a025c561818d0e1a1fd439c878d1bda16546df478d837a207c05d80970af22b0c0c6878c8feb1374387879307163784b128db28f2737b4b128dbe8f1b15e418a94608e1f28542bc876d150a52d4509470d817615e45618097031a35dc6b98595821203fc4f341bd817606f42ca873907161c3a2cac5950e191c3e0638db28e1b329c6df9403117625343c68e5d018e1cfc72a844129a6393a2cac81f05cb15e454084dd05ca1cfc2ca92ab1c991656a6983f5a55636f2172c1d5018e36ea0eac5dd238a2faca27850f005e4a646d741bd817635f46b98157037a362440385ef0a224e845de41bd9afa35cc0de881f1b0906f62888157238a1cfcb7140bb8af202ec04b81bd031224740ea82e50d6e0e2c6cc8dcb251e3782172c2e5077713747118d991b963784b2d936124f23882172c3f507760b946eb43bb914613b426e965b0b2a1b042ad912505b2285439f8ca32cbd0b663b68f031bb637c49b08da883ab15e448e8097031226ec6ba81a51aee0b646c441bd817613742bc81bd0e1a1ce41c58c7f1b323784acc83192d923a5c70f802f03aa228c1dd8df48e1b02ec04b81bd09ba15e43868e231bc2596c2fb95991c421cfca27802f113637d2386c3f50ae2165465388a30ae213b401d849f0a3a3b5237ac83f0fe91bb624d963485bf17dc653815909fe513c4a58001005e)))) (q (q (ReplayFast.packedGroup 6 0x242c0d495246e1b5c9cd448589be32bc2ee8be517d625344a58dc1117657149ee84839bb233a470144678152000c6c5844f85f626e216fc34b1ae904b6005812d012e0b7c20f8369089e1d2c3a7846705f60eb488f8e5888cf056415a805f117e416c40385791bde395c2fb8b291062189428793ab0946380c01d818d10423702227c8471cb50b7e16f8d7d1b3238946f084df2d9200bcab042df889e119c16f911d056a130c8cd86210f5237a488f8a8485bf36946f684df05be5b243c98001114658ec72744679b4e396c6f784df056a4882227cd8b1ae236246bb84df24420ac4224cd411af10eee6d2874b1b4504b6005812d083e0eec1b4844905f60a340ac82b50e961d3c02f8e59117e486c2f7905b29f23752224ccaf1cb61d2c3a785ef1cae397c42684410abe37621b4cd8b05f60da21ddc00b0775107e7118e250e960bec71043bb82b60bec1b48847075b0ad43a586211c990da66c4874b1b0d04b6005812d1ae236641d68da4825b04b41b48e25089e29121b4c369075a396c227828c875b0ad420f4397818e36fa1b4cd8b089e26e218dc15b063605641b482b5100e188402f88c1204643cc72686e90c5635046fe43699b7e333c727431b9b12361418d8d72825b137c2f784ff129a22ec0968d7d1c4638949ee9560825b137c2f784ff129a438445d812d1a82056e6c58e5b1ca20ad4310412d81860bec09681591e76017c15a8e00825b36246bc8d87100e0ac48e940c39b163cec701400b8af2032c6578da71b16137c06180f71cae04b40058def2c4a056cb64412d81961d54ab58e5e801715e407b82d509be032c657812d1ca213b400585ef018e0fd40adcdc1005e1aa4701412d81962f944a595c50ac63762061c4df0196362c712812d1bde030c0ad8e51103e37640c8846b24e60abc701415b89be032c93e850f1f8a4a6472b8e030d121a5c01782af205a003c40440c38196030cb64412d8196056c6ec855f0bde50f40968dc082b7032c7128159195e056c7f88dc10a22500c45f84bd20b6395c75084411cbd056e0658e5102b6083ea698dc082b7032c096d65b01c312f472b40c3805e226c701404d83aa47140ad80ad0a1e0382001c00309ba01341ec806d05a605a40bd90df0262083c2f780c30e7237b46d28dd70322157c474834f03c5030e2f784dd032e13fc4a6917f06d217bc26e86b709fe25444c587bb12a623c44a588c5129a234c8bf812d1cee318c0618daa841f0b4c86f813102f601b40b484dd25fe17bc107873f1bd6368c6ea8dbd0abe064407f88e903c5083e27f894d22fe04b410783699b2243346c7420f9cee46aa096cdc5219a36b2026c003006e13742bc80a9025a083c276804d247a17bc19287392c46329c83880eb0c624d349a888af030d0c960cb8325050713fc4a6917f21c20a0a192d6a71bc239dc6e54197832e3692141d68f0649065e6f68e771bad013600180a9025a083c01b84dd0af25ac49b885ef0332013427f8197129a36646d288051b25013601b93712d621c0439c96231c4636fc80e907101d63804320863106ae0dcc6538109069e043c55589f11212019447e804c833322cc6f0814b1b65065e98386b509ba13fc4a689511296254c8bf88d31316231447887bb050631ec6f08db31c46030e26e819701fe14448a780c303d64da40cc839708ce24c47b288b505d2034a141c4dd09fe2534870917f05065a3c6df834f2b590a0e6d68ded100e481a107c20f050636646d08d911b4a201c0a287391aad0a0e1078579247a0a0c39c8ded1bae393c5ac870903221c0c46d8017264d0a0e18a84dd0af213fc4a6917f0506553c5ac8de1064b53e46e24283862a52249c5420fad62083c6cc8d931b4236940a887390c31083eb5884dd041e03ac28782830e72388c6f68e4f1b7e055c9aa4283862a15e427f894d22fe0a0c16c8de10ffa052c8ac42d982ae47142c488071c9d0a0e6d98dbb1b5a2e3c6df420f806e4dc2096c0370af24bfc94f8ce7025a083c0c3832f0fa1083e40f812d806e339c09882d7253e4bfc36784dd0af20c541079489038a061c1dd91250c1a0b640968d931b4636846c881950e7e2dca096c31509ba0154096873f09fe278c675420fa53e4bfc68d820f04cb12f46d1420fa53e00dc673813125fe04b439f9273041d04b618a8e4d025a15744ac938a841f4a7c18a84dd0e0213fc4a6917f03674a7c18a803719ce04c416b935d25fe50dc18a85790c1a12143fb8d570b1214446dd412d918a37ac72680b583360a0c41540038152000c0d9400b88fa15c4932815f003e02d400540bb805e0accb08950c800702ec2bc8003064a025c096820f01ee40742f7836d0b2a1ce46f68dd71c020644947802f0e0a489c81a8d38841f02ec0018325012e04b410796230bde15e4a4584dd06da120ca2784ff000200244a588c504ca36442248da484cb034c17184ed29ea47cc26981c2841f15e419280bb0006025c096948b041e0614132870f0bee1cfc6f5412d8bde15e4096901d01ee56cc2b883d909ba16541b487330e861ce472e84ed21d215c41ec82bb2dbe5614a0182f111722314239436997d60da46d7412d903e17bcb1184dd09fe2fac4a588c52b6636fc0968dbd1b5a2774b64870d295e00049284369805e5b245f585ca864b000c05d83250bde524427690e90af2) (q (ReplayFast.packedGroup 6 0x3d42bc948b0bde012c17e8245031e04b42af80f711d6078c25e854d12020acc436412d9baa18fc30740f79176236ca6893b681eb12f46f54029800602a41a5870101960bf489d804b048a06ec014812d1fae15e407a84c10ffa157418d83ad1c9d03d689d831505fa032c38080f501ee393c6df84ab21f504b66c28d731aee0da40a597028053012c17e824503763f5c89d80cb0e024f2c014834b0af204b426587fd0aba393c1d6911c825b0c5407a812d01ef213420f83191c3d03d66f0884d1bd900a618a80cb0e0236146c48d7706d2136c27f894d22fe5752002c003015247e40cb80050bde00a417885ef0af21f2c06883430abe10e4a1e8dbe805303d401491f90af20b5407b82f9031e056c6c58dd92de237020adc26b137103d68fc948901ea056c6c58dd91bde370499f8e5082b752242bc87cb030a034418a85790c1a04245588439069d03d601491f90af203dc107815b0af21834a4483150f9606144dc8457072e27149be40058152000c01491f909e23de42bc80051b1637646f7948b0abe17dc07a81bf1cb63de41799589057653d40e08e03005e18fc4248e571cbe09ccac341bf9146074c35482d51e8a515470187f7173d03d66f780030af202a407a8e511cb60c643a58e572636380c01786d327b9001601491f909e23de42bc80050bde21e4068948b0686157c0df43439b8a02946eb41bf88723de4278887905e6562415d94f5038206fc1b687432c46397461a9586800b00a48fc857901ea03442bc948b29120c5421c8e4f1bae37b40ca9183000a00bca138e0111be4c6c4a792791ca903466c480a51aed00a68fc85ef00520344178cd8b1bb20d0c6e040d18bde034416982f11bae0d0c6df4397a87a36aa1a1c55f28790b4e27888d92b1100a68fc80290bde13c47bc88a30686362c6ec8e250abe21341698e5a868717bc2bc891d031213c47bc887905e23de42788879114600ec17991f72b1228dc0c781bf06da1ccc3a187392c4639746eb8e231c021bb42af802f14c618bc3de8a4f0cc2170481087f70b850bc66ba8d7d06863622169c6c12cbd00a68fc802905a6362c6ec8def1ca25b046e042d381a20bc20adcd771bd2534c6d64029862a15e448e818909e200a46ec8e251bde39440ca815b0c1a236458340298af224741cb80290e7202946f08d771bd21e2402982d2805300ec0258f791bae393c6c48ded23060bcc096802f005238040578a36872f00ecb2d8558832f000c0cb86270006565c1cb820f9b16083c7284397a3f2565c1cb44679b7e36246f6834f29810eee2bc959b02aa36b21cbc4dd062a0bcc15d946d2c3a087c683839702621ce40528d771e22513a1cbce4f1b1237b4700802f10ee4eda0cbd1f90af2065c6c58def072e06346e0802d21f622f48d183bb037656e48a843bb9b16534c72843978c4e012c9e58e2502b61b3c0964197a3f2065c0688627072d034639c80a51bc235dc0688dac872f065c178c4f105e6562446c8e4f1b7e36242559402832f189c8fc81970e7202946f08d771bd2014c0ac878905a700245ba419780964f2c096c4f105e6562446c821f1c4636247278e0109563cea005c98b12a22ef2001c0a90006002c09682fb032e09920d9c2fb04c9065e91e85ef025a065c17d81b305a605a40bd90df02620bc43a58dd51bd636f42af83258322499c075903324810bc617d82e5897a0bc20d9c4df247a17bc096819705f6032c0d983250e661d2c3a7841f193a32846f580431c9a0b7e15e93e32ce106ce41a812c832f032c423412d9b4e04b40cb874b0e9e395c8ae907101d6380c32086310a1e48f46f785f7036638940b4817b1bb237042af819124be4f1a0d9cca9195e32b402182b11ca2346427693510d6a41420cbce5b25fe0382096cda709be04b40cb8e2500da05a46f78e771bb1065e91e8def0bee20bc74b412d9b4e137c72d929f1bde39dc74b8dd9129a05a468d917f0d86226c98381b2801702a4001812d00160e5c04b82df05ca0bec0cb83bb0e9637ac6d185f7029e137c1a58dd50abe288c0c8800108d61b7452743bb8e660bec6d28ded1caa137c3aa8e5d08fe0d2c6eb819124fe11aa0cbc1970776364c6d1863f0afd0eee26f834b05ea3504ab282bb0446511c3b38a8509fe0fd44a6802f22fe371c6ee8d531c090bc66f58e771ba9065e1a5819685cb0b7c04b812d001632bc6d38e5b1bde053c1dd87330e961d3c72b8e5f2aea380c9ee88b9117e231482d84671ca213b423f82bb05ca0bc42394467a20e20aa1ddc4df195e5894b648e771b8200bc24142df825a002c6c58d7106d235dc73b82de872f02a4001812d00160e5c1b4846705f60eec17d88470e961d3c72c8621223e3932310c74b09be17741a586211ba9119e0058369025a32bc6d38e5b0e961d3c72b8e5f08ce40742208e031bb217bc159855f02862404a1e850f2aa23702233c4df1ca217742338dd90c430674ae2848588d6256435c44679ca232bca69904f1b810e5e0548003025a002c233848505f60e5c132457faa0e36521cbc2fb072e15fc6a096288aff00bc2bf461997ca25344a588bb2b8a4f741a5860f9a82371a1cbc4df0c1e0e5c7f885ef07ea00bc6a08e008c1f393c5f2894b2b8a0d2c6eb4485825a002c6d38e5b09be121472885ef018e13fc6e0894d1fe222ec8bf83f51bb2) (ReplayFast.packedGroup 6 0x45fc870968f00f1070605484b71c1213c463c82cc802338546cb81c11b92004470987391cee377c2f782311779004625b8e090022383c01b80a924b207920e0c4b71c1238540088e0f09ba1a1c15081c11c2608a439c8ddf02d2488470341c1896e38242768c79075900460e08e130aba17746cb8055297a2ef4008894d1296438446292ad1b9233dc3439229058637ca0e0c03724b2381c6cb8fef1c221cfc5f2894b04be28e46e44027800638546bd81c91c26070470a8739004e35ec1c58e0703aa383c65b80c71b6107560138e151af60e2c70387390af217742ae83190872377c75b8f088393000c0138d7b0af2072470785ef081a12dc704804b2b3e027c18d8a3a839338542018d7b09ba15e47848db103aa072439f850f1f8a3842013cd7b1c2a13740138e130e720e2c703841f085607060e08dc8885715c4a488ea31bbe58946d8441f9c260e2c7038d970e7213742bc8e0f0bba15742588beb0d3201366d882771be5009e0138e0f0bde0134206cdc90abe1034201d65b1475013625b881f1c11009e6cb8e15009a009c6ef927d016a143c4a58fc524f23842026cdc918ea57143428df2804f12dc7048e15009a381c164856305b6596c013404d8aba177426e83d902b2013439f8e112cb61032141c283027222c21d6c0a905990e5e26d87fa86db0d1c90e851d0cae4ee21a1c42101d6145c53190710d361a74317860d0a5612e408e84910d190c4e30391152aa20c4c2e1432580761a6c250431b81523de40d38cbf0c5e3fbc7e2863d003e043c2808279048633cc278804b257e069ca3487691c2e1e5c147831522a207cc85743158a56182c1be84470a290be677d93ed09e2012c2de920b0f0d0bc60a881451b890a4e278804b05250b3601b930105961b0c82c927720a90b1636182c920b259ac9bb96ac856f3c3c278804b18ea1b0c16490591a761e5433484b50a0e14ac2bb837d0efe20443f983710df62f842154293a26641647de8887264a24ba139cefb27da13c4025905905fe1e544439364825343b42958573025109ae14993ca846325348bf94f92d4508a60ae930705223c4a0f2c2cb0a05074e2d4812d2c75056e2908094825b1ccc3a7811c812b23144a380770b620b8ca6a406d84622a52002c03d2136192c162821f04ba093a001c003000a411425b8005015235fc03686ad10d6492c0a780951c3253c46e6815b21a2032c7188d41223e04b46fb86bb1c69056e04a94f11b9a38640a782f1025b032c718874f1c6a11fc39982fd1a820aecab396b91bee55541348e2d005e063c32a86d90fb502560658e31056a09aa036cd7f000a521c719806d1b9a050c04a886b249602940968e30812b050c00280a9012a056c71887390d6e11f40498c8705e60aec860833f03a637dc669952304ea134487c808a83a700bc15980bb222238bc3ff876f1c69056e04a81430126157c179946f10c6560c9ec83bd031e38d4a428e2d2bee046204ace19134202546fb8e31005e0b3204ac09305e64bac94093d90eda37dc7168b4f1c6901b67198d7f00da2194435924b029e029471880951276079471a82291bed01b67198d7f00a638640ac806d1c620294166886b001200b45ba8db51fe238b2036cd7f1c320564036924b025b4aac04ace33290e38bc0ad873f056d01b604981a710c500160028095096e366c0968dcd0abe074c70c806d02f621ac9258db502720c920e9c55f019638c415e967112d20ef4435924b1a0a50348af412d9b36032c7188c8519025ac40b4886b1c3204b49818e2c825b05444348042812b12dc09680051c66366c6e6923b012a492c0e98e310e722ef473b894d10d645fc03694f91c31074e94f92ff10d638bc39f8e76825b001405484b72d62492c43581691c6638640968e310e7220bc5de412dad6221ac0b4924b25fe346c7179279129a254c8bf892311e236d416b8e1902a2321c01b86c3113650dc93b8df70c6a0d5c0968e3508c23d0c4018403031e0ef4b3e829c825b1db437d87f7240d02d646280b4800b001409684b71afe366c0e985f50bba09cc71a41d39b9a157c26f80cb1c62213470c81d31c5a0bc43a7911f1c690bc66e68143289e00bc122cd411bed074e26f819d2b8a121430c412d896e001409685f524961774b8b412d800a032c7188d9b005204b43a78e3503a621ac1228273a23e38b2135cf1f117e416c0a7880710622ca428785110c4a46b46da42459c623214640804329e1074e0658e31025a1d3c71a921b1c5a157442694f0825b032c718887529e100160028029037e04b425b8dcd1c6207062af81430a7d06fe25b8e32825b00a4a43812c832f00bc9a3412d896e37340a185ef096e04b46da803b1fde056e25b8e2f2c5a1cfc2328df6800b521c05480050ae200a40ad886b249612dc71981971c620e2c39c8e192c4a3a8c6da4197896e04b46da92ab11363a8c7178df71c321cfc157919a82b7001425b8e3302b638c41c594911c31056e25b8e331fe236d4a4385ef025b12dc5f5873f2e3100a625b8d7e800b521c27c802910d6492c25b8e331afe38b40a7855d000a10e4718402989f2521c25b8e331afe321c71685dd0aba0014718838b087238640aa904f1b69001695585dd096e321c717873f17d636d4b16920f0c8e48d4aac400380064114002802900063f5c4dc88672276))) (q (ReplayFast.packedGroup 6 0x21ec3fb86fd0496104a197cca7065d0906221805ba03a4aac1cb8e01194e36fc727802f065e016c45c88bb048225346eb85771cba1d0c795432f814e054c23241cb9b1243f46c581cb1371097e051819d022e23845cb424b8a264d5a0e5cd7318b24074ad7863d1f8a1dacae38d791afa14649d386f71b1a0d5c1b985970e8655b2058c0710152000c06690fd04be025c1c783ad01c21ce41d684df00e2092c221802d08a6168ca2785150afe552c055821f1d863ae493480b10395092e1d684ed0b7a0f4415c832f04950f462b2919f0e721b3c2bf85d907a116f66de8c6113ba36bc15c824a875b0e5c1d68def1b8239440cd85eb29950eb680e84df0e720eb42bf85a38bc6114a2bfc02d09be513c21f814705663772229c02d276637a21d6cdbb1b5e36b42f586da871f362c39c825f015243f44dc8d7700e2025c1cb8d850bd635dc6b981090a6a03fc3b7968484bf02a487e84530afe03842bf84df0d6e1ce41d685a30b5e16f49be81fd007a1ce47958a45129a0ad445d90e11e9a170a0fec21f057239940b081fd08fa52bc1e6838f04bd170e10f82b91cca15ac0b08ced1b7a318418c95d11b6647b415a86250fc516f66d785bd1bf9168e39c84df26fa14540558dab005a1f121d6c6cf09da159430283ad233e0f468a1916107a115fe80e83970afe32bc7288e031b8200bc15996bd25e2397c2bb8dd88aff407426f86b70e7215fc2d185af1b5e16f6638802d0bc60c64a2781531be916be01782b3087e448c2ec83508b470e5c80e8c9b1b7637f42bb802d056654fc729457f872e407439c84df0afe168c28a8dc68b4700bc2c0c2b32d6d15fe39c8dd31b76028c09d802d2a66513c45e85538aa6151446a4453937240746bc80a908a636146c58c590bc614546ba8161063235f41589655003d15de0b0801f0c821824141401f923e1274aad84a10a32007c490453f814600c41ab813d132623748d188588a2b06742b085e30e72137c02a8f2b297a3edc4a5445398b20e2c4dc44419cae368c0528dea86e302e422140cd819a06f617d83d6819b033472392ab07ad03367248d83019a0dc46dc802d1c921ce426e81bd1bce566c9d141bd9c9236e428a802d0e721b3c4ee93dd0566391446088bd087e43cc8d18453088206f472581b91c39110664a84410a67178c7214453805a374405380a30a8a50aa066ce49019a0dc66cf80a523f2379a066cc951b0601c41b880971bce14cc6fd82b929ea087c70e9599056a25549f391530c4a033473284528a67379c295c739005e0acc2fe843e86e3360c1b885159bf647ac1eb437180761ce435b8c95005e27749ee82b31c8a230421f912321e617643fb95390c4a128caad85e3277254fc72183711c95141e0be9676876300dca5b91c909de0af417a925b0d9259dc8b39671277a4f845798a650ace35a42c792c302121efc3d383890761140ea9388a306d9134e1b985190f6912e6276918c89670ac4af344b1856240a2255c357157d12462b59686838f13c402595892bca51b4ada84932bbe071a242c76b16d1120ea41821488e720643b681a888cb388c18cc47d0631115e31587390d6e40a400c951712f11146531906b0939111e7bc84f120b20b4c15f92b888730b5441281792ddd10d6289932888574fbc14641838aca14942e093630b3e204c99e818288530d1c9fd859e883f23044c585af29e50eb615c91e9072e1594276919f09f618148a191610496102c98981ef27fa0eb2125d1e9203a00f42b284ed233e092c205440da2864582205c56509da458476a83398a4a1d5c534424b843e407c9fe824b0672102c14b44038c4a458424e43d18b3e4cf424e43ad89da47cc34084d3228a28dc29290ef0bae181c22841ed8c0a1594276916126a23b54989859f0a4a05e441485cf11923cd40f688830a650e5e27690e9071713b48b09351093e127400f8a6923b10dc6244876f107e22b21afc51b23662cd42d2431b86a2448a18cc2bb10450a0e31185a30b42203484f425f86be10a2118c7c7096503ce98282d10c9603cc5748975166d013641282d51a9e184402641f783ee4eb41e885190a260dc41bf9357283908a69498725103610ba0eac5d910321db435f92a50cfa4e9cb0f41c98c7a3f14337959521d24e9a0e0c6091032463a096c5e30bfa3e3a026c5a3099e43a485a40278eda4ea2008c6c3057e1be2001c003002201340134079897a177a026c4b71c1202a441c8a3a804f000c008804d004e35ec0658e130e0212dc70485df0e9601e465c8e0e80f337242af80cb1c26136c2ee884d07ea381c01794c51be501366bd80271b92050c0658e1318f202a46cb84b71c1213bc02681c109be37242f783f509fe00244a688bb22fe1602026ce131c1e04b41209262804f009c27b84b722123822013cd7b0196384c63c80a91b2e137c25b8e0909de009c0268ddf00f20706399874f0e96385c70888410cba3d4c39340798bee21d42158e06809b032c6bd80271c2615e47f8921b1e1236c470b802d1091009e6cb84df1c2615e4707812d0bba21d45f58699009a381a008c003004e004470a84dd18ee31cc25b8e0900f2372402b81c91c261adc39c81c11c1e26046ef85ef0505070625b8e09038210d46ef41c9806e3fbc51d41c194b6023c1cb8db080f344c46ef85ef0382384c39c8bbd129a) (q (ReplayFast.packedGroup 6 0x6ce02584f1203a58cc2b284d526a612d42928f790a3613ec214809f05f106b621a845083534fb4899809f035a07ec0f784350b4103d627884a1093e190428980d081e7027408489f281c3102416e40d1a1d2190a066d16b058658fa05dc4ed059a079201ac9350c2a00743e3849f1ade14c2014c1792625009e8fc82d327de071a00ac003002a09440138029006a12dc8388625019638bc718874b0a0e032c71891c910d6350401b94b71c3236d40a484d31bee0ac41ab89291c6a1d9c597403581961d9487e84b7239204244358e311b6a17f407f8035059e1914634961915dd00d68e4886b1b6a03fc01b94b71c32134c6fb82b106ae0af455f402987ce41149da91c9006e52dc25b886b1c66366c7188e190bfa43f45de8db50212254c0a480ff11e2453c0f5819b032211642308e2d1b9a38d40b5860303a1009e001801504a202a401384b7005202ec01a886b019635fc7188e2f0e9643f46da90fb117625345f196831c5900a606584b71c6202ec319803510d600a425b8df727ba22e481990fd1b6a033471690d709223732066d683017700d443584b71afe366c25b90d51c5a17ac0cd90fd299636d201ac6ad096e0e5425b80cb041235fc6cd90fd1b6a435471680350566091201ac02d190e1d9497896bd1b9a38d4304848901aa5ba2013c003002a09440549487004e00d443581bf2c6e029405d8d7f1c6238bc939873f1bee00bc87e8db5028e4b84a2781d51c6902ee4359637014a35fc7189273276218f4ad78df71b6a386487d80ff117a468cad0849c806b00540df8003002a00d41288027290e12dc04982f327b23a2c6bf8e2d1c62373443192eb0ac2063c3b690fd1c6a524c6da88372a864ac201ac251004e02a425b809305e64f647458c871afe38cc6e68e2d0d6e00d4717804d1bee00bc15980bb08ae050413495eb1c310136049833d134100d67458dcd01260bcc9ec8e2d0ac247ac87e8df71b6a0acc8fe8257031e0ef4045957d0109009e0df802710d612dc01a84b71b3635fc2958df723d60e52013c027096e00d610492ab0729009e1f381bf23d61adc39c84b71afe366c6fb85af005e0acc9ee8dcd087e230445e90fd21e6468c6da9539014e028c312849d0a1e50aa00ac0030152009c02683b1004e00dc0548003009a52dc8e480cd002a40748f482cf15ce31a401a828d0cea03cc94c837f0f821f0c635876d066e16742cc836f0bfa13f201ac015203a03848e48037296e00548f48035203a110c522862501a21adc39c85fd177a579c4a6895321c223c437040d1a03a03d200ac0d10366005401b94b709a647240848443006e0af477094b70bfa03fc0de81a91c02371c9f78ef11bf906f67118dcb27de586a0d4c037057a3b849a6923b296e0d5c56a8abf0b32166c3df8adb07ee0fac5688acf066e11140d488728367005401b94b7208a0af49a68ee1026203840d986b70bfa03fc5de894d12a6438446988f103c606f40c880a32d4e57c46ca41bd9b8e37542588dca836736f46d78db30bfa18ac25940d1802a00dca5b84d3239204249da80eb01a238046df834f1c4605241ab85fd15aa166455540d1a0e218940759045002a00dca5b84d32392042415e8397269a3b840e2859d0b3203440de81b31b223bc46d041bd9ca23bc46ec41b38bfa03fcaf38ad5156e2bd41fe819b1c3d0346b238dc11b1e14546dd4015806e52dc8e48def1b5a37746f080151bda4bfc07a401585621adc39c803720e203ac312850f0dc625f447a8a1f002a4d340988cd4819b009c01b80a9000651cc026c1bd009a40741eb404da08a39246fd923d01a203346dc8dfb1c92379c6cf85fd009a2ef470e895302d223c46e88191110903466f385fd02f6387402680cd9c8e4bfc1eb404d85624c5a013c00301520334013804d0152113c17e9133031e44ec05482fb01a212f46f58dbd01fe4842026c2fb019a06cc04b81cb04ca350417d80cb051a0bec1b884ef09be032c026874b088615fc8b485a2809b04246f58dbd009a03fc2fe94c113f6066c301937c8397025c17d80cb0e020da422480cb1b12361c31583711ae635dc6c381090a6a03fc3b389fd2a8236320d9c1b3019a113c17d8d4101960d7425e804c81a30bec1b8404d9caa37fc72c802f056654fa013c0a900060334013804d088e0134955826480b7029c5ab404da1fa016c0268da51bda17f4b218466809b016c02684bd0881013602d804d21fa407406881cb1bde45f46e041cba1fa137439c80a51b5a18bc1cb832f21da552c76180a681a3369c6c985fd0b29016e02d91f904c902c615a8f4c80b701348fc8da7203a31742ca85e307163682026cd71009a111c6c4404d9b161b3c8fc80d0804f02a400180cd0162009c0e590fd00b6137c120828d27de226c125804d065e1ccc3a1873f0352206472c432f805a168ca27404d82620134aa5424b9b5a36bc6de8dbb0bfa00bc39f9183289e36ac098954b0ad63c9a120d2ab072e36fc7278ded069e04b4b8841cb80e2025c87e8d891b1635dc95593ef1b0e361439f85eb1aee35cc084853501fe1db4b424027804e016e72d92ab01c1009e0e590fd00b60904013842b0495009e3a1873f2c46396415f802684974df401684df0bc63caca27843f12a204c40538153054225942b5832f0d864ba479387911c4e388463f87c9106e) (ReplayFast.packedGroup 6 0x696001830f006e496407ac6c3260e079205ac0cb00f2000c18780b50187407400240b5819601e42348003018606945cc80f5051e04b405a81ea825b08ec00140b581960a3c0d6894b041a083c6b88d77016a361207ac46900f2030c0d28b990196000cb2d80f5025a07ae6cf8d83171237ea096c079041a000c09681ad1b1635c46bb82511b09069623480790186032c001830f03d60a3c0d280cb051e000c10c85dd1ca236846c28e4d2b5237f210cc0cb051e000c10c823b9b4e362c5c48e028433032c1068003041e35c46bc8d871b0a0b9c19b826d1afa0a8c1d8420f81960a3c0d6894b118a253445d8003061e478476c8d950e1a37d4826803b0fc200041fa41eb88d201e4061800301ea07ac6cf8d831bf60b745c441eb88d201e406180f52cb601e4065820d000617bc0d6894d22fe04b46b88d731b0a503c0ab8d7d066e362a096d1e117d636ba07ad65b0196000c1878747041e551a061c0cb00060c3c07a812d018606966cf8d831bf63b348338e488187032c07a8003025a17bc0f5830f035a25348bf88bb09da0b1406184dd034a26e48f0870c8187030c71241eb8006317462c8b8918e106963619307094e07ac2768003061e032c162821913a206945418896825b03d409641ad800613fc685818b89be369a096c4ed1fde0074257852504863f14b2d82790c7a1b0c82c83690dfa17143b482c90316102207ac0cb0e660da41474079835a01e4096846901ea0a32096c003035a0c3c03c823b025a0a320d6c07908d2032c97f803700060c3c1b7855880f306b423480790527407414641ad88d201e4700846900f236240018ecb117625340d682739c9e0d3c79541ad88d201e46c480031d9622ec4a681ad1c8e0c3c1cb96332e3e39520d6c00308d201e402585ef1a16396c49a828c821f000c187842080f3032c2788f7900060c3c3619059021e4fbc96b85690ace4d5cad88a4105260a8417f830310a20b8c065828f00060c3c53184510ab206b428c85910b1600ac1be80790fae1ddc4558459063e241445d805d1371043e065810f051e13c482c8f7900060c3c197841305920adc04f860104e6206c42a44138826043c065829305fe298c9fe92912b221272210c09f11c5104e19780cb021e3c3a197c0cb021e13c482c8f7900060c3c162832f26ee104c531849d2b224ff214ec6c3053a1bf4010899f0949104e7bc84f110f10c563d5965e851f000c3a387591cad043e27890590d86012c001830f2cb618f47e2862f021e09e4280899f110e19bca2a808d0e661da414782c90812062c16e831483174c1c2dd86770316198a204cd8d1c96031c6e143fd9a261c821f3c7cb030a279a1e8c8a30ade0db21d8c747299e342a1d6c21f09da1eaca8285cf233e1494533438f86ba1cba1b8c003061e13b42b291670ee6406451e809d0c0a10349af40f5806e03d2096c42120e2012c2788f7908d200cc24f861d115e1eac9fd812d06850dbe2788f7901960b1405d432589e2000c187963322c215943d586050e3a07b4181859f102e212a0dec003061e06f215bc0cb1e8e0ada189c32506250da636184ed20b2596c7e2866f0ada267a070c4f301c10d3e18787330eb6004a19ecd8918aa360c6be82ab100e29aca9d41cb9ae635f46ba81cb19c90cde3a38be512962314173936d0d4e24ca197c4f12c6644cc16590591f7a08ca196c1bb1df50be67f88db485e311c472342d389be0b4a16ec5ef0a650b4e26d8da0859b26c421e4251816a252a125c18f0e290916178954f1bc10906960832d08d907ae2ad855f09aa13b46e641d1828202aa0e5d1c71aea04f46b9415b926a185432e803f02b5038642087630e4d01e694893530ded005604993d88007072c1228079223600545da8015000638340e5807901c2384c70a87391dc609149218ddf006e13c480e82410ee617f425c8db1021203fc578860303d501e600a8bb5002a074403c824483a300541258e13176a00540018e0d039609140548c7909e20742125c015000638340e580371be6588412292431bbe17f498b4245802a072c0018e0d019a00540018e0d096e3824054824b002a072c0018e0d048a59147094245802a38546f980031c1a072c01b84b71c12365c63c80a90d9e1ce487e8db12c423be470384d306ae091470785150bc63724af3816b0c4a18ac00f8e10848b13b41cb91610ee64d7c04e8a6e8397091400a80031c1a12dc70481cb002a094480e8a3a84a3005412284b71c1231e40018e0d015237cc1288e1325ae28ea128c0151c2a12dc7048d7b00063834054873913ba4f7470888bb072e25347958e0e848b09441224265a3d213bc364821f22ce15a42b39177243a488a128c0150152000c70684b71c12092e01a8a3a848b005470a8245203a005451d4245802a365c6bd8df3048a383c1258e1304ca178c1284265802a384c0018e0d0e661d0c39f8e172d6a2064a344251805e137c00a80031c1a513c21f965d21fa59b40538db0849700541228e0f005e1ce42c04245802a12dc7048c7900063834054838b147501fe03f907684831dcc08e8853239a1fbc308848f10bd07ae247960715c1075616595da83a300dc9c986c305960b3482c92771ad229d20e5cfd70379071e7bc804b09ee4f84b1996530e3e327a0dec04b0d920c1c88296871cfa027c028872f2369))))) (q (q (q (ReplayFast.packedGroup 6 0xf5a0f5d573040104ae07296a1003e000c3a990710c4a04ac2f783111b3d04ae00f80030ea606b44a690e102560aaca81850a8257000c00f8e25076637d2072c03709da007c0018753061e1b3c03e809d20da03942b2839726d6070c3b982c30aca135483e818120e641b414084d322c2467c1488a3d0f7e509499e8a7681cb000c187809d20da0b0c00f86cf00060c3c07286710ee6027483682a10ea60a0451e8ecd264609b42f791bd1b2a31b410081ac81cb000c187809d20da0b0c001830f013a41f483684ed003e1d4c36787ab058e04ac3b980e510ae2a7a095c07d003e000c3a9907101d643a43188909115e04aa0eec5e30bfa37a20e5c01f00061d4c6fd81f103960772005c4bd0015077600f80030ea60c3c0f894571b5e37d486694e28397599c6fa41c98bde17f46f3419389ba1adc02b83490fbe064c85b406b800607ac00f400b803e1b3c0058fd71b0e446c2a7400b94c63de4278801f00060c3c367800b0392361c6c58c571b0a3aec035811d0d36072c6c18623123e127426a85192339072e5318651003e000c3a98be50bba25444a5898b128e0774a7941c9806e15640e481ca8017298c3288003061e007c1188d871b16315cb19839705c6360ca7985ef001508c631784f1009600dc510907101d618749a8890880db01b408e4219861e54aa107c6c9060e1cac131895e841b0cec397420b9d1202747484209813a345a101cacd07462b220f5c2a72051079601b84f1009641c4531845b20d6589a0eac0eb0a1e41c4312801f00061d4c2ee820a839700dc001830f003e1b3c02584f11ef21b444a184af173241c4075850106864fec8ec41c9806e095206cc65d00060c3c01b8839093e0d4c1a6879906ee0e0c3c2806700fa147c13e907b02de036435881f524721f520d2c2a70b1904ae08484ad0d361a2a03cc01f00061d4ca1c894d22fe43840f8406b89ba1d4c38b8538803f007c10484b702564a0c00f812b006e000c0658e330e8e0c3c6fb81a51c5e0a04136806b1c5643f49c990711b6a3864269835705462e0c3788b7680d7007c0d28e2f025600dc00180cb1c661d1c18782cb260204c403c8d9b00d6496434382e71b6a38646e680a30f4901e6095801f006e4c040988003019638cc3a38c8708d201e4716962b2389069697f812b803e04ac9398df68257007c1ca801f0006032c7198d7f0d861d1ca4391e10c7a04ac71586370bf638d2095c01f1afe032c71980030e8e521c1fd40b58d86075203cc4f520b24ddc838401f80060c3c03c80b5034a033400f80b508d2072400f800303960d3c72780791b4a0c3c38082e702563954140877319f2004c5bf8853106e20ec5d3412b88d202d400f81a5229203ac2898ca720e218c43cd90fd1b7e188c03c8da500060b9c38080370396393c2f1834f1c020c3c77c8e2325be0d5c1f490311bda375c0bb907f07aa15dc095877503f630020e5c1a5016a000c03c801f08d20c3c1cb8e55050233e41b841a5816a000c03c801f1b4a329c234830f013236240d2901d1caa1d641328e5b0ee60b9c0e5811d14c2393c42988371759072e05a856509da000c00f8d89034a407472a875923d20c3c03c80991b4a329c234870105ce1dcc530840b26a613520d2c003003e380476588bb129a09cc00f80b508d206940e4ce5b006a0a320d2c01f1c0202d403c8da50006329c23487472b520e2c72a40b5803e0a4c00f81a51cb602d423488390519069605a801f1c8e01e46d28003194e11a4187874705ce069472782f117ca1424353894d129637b46eb917f118a1a1c9b682a1058e063c1d88e2319f2395465f80eb1b7e143c16c41a5803e13b43d5828d003e02d4723800300f23694234907101d618c448485ef095e342c01f935b129502d600f80b51c02007c14940b5803e362472380791b4a000c6538469061e5aec7658e5d016a396c14680c38cba3d4c3b180e1023902d645d894d003e391c3e68002803f01e405a801f00060c3cb22401f819601e4001830f018611a405a93ef0006032c00f8d8b1c06394476588bb129a3cac399875b051e072440c8e5e803f11a403c80b500061d1c0d282e701964fbc106830f003e0a040f59155059259b43bb81cb1af237f46e390fd0ac20674a668dae8397209400182e727de0c3c04c81cb03ca31646c38d75216a09b40ce8c53049907ae001830f05021d1c0d282e727de080c6bc8dfd1bea0aa40f5420380060b9c3a393ef061e02640e581e51b0e35f413682a3063a28b451e8a2f0c5a2414379828b001e0004479934907c5079600187470bc62e220e5c0031b0a2834726401f8d86000c9d88fef0c7a3f1400e891f0c6e556cad8851904621e6c40786fd054207946bc8d731b0a35f40e585e307d2007c6bb41e583d607946fe41cb8396361200fc161003d079600181e503d636342648d7c83d7240c79541e59b0a387c5d48e52834b032c9f7820d000636546d084771ae102d6065807900060c3c05a81a525fe00120d2c0b5019601e42348003061e0694106803725fe496414781e51b3e37ec7668e491c86387417382a305964e54343819d1ba1079606592ff051e000c1878281006e496436182cb2602411c343806b24ee04c40c3820504060dcc001830f0d0e5224035803724b2032c16e81ad20e20c5c4a686ef22fe08fc2c185111b65) (ReplayFast.packedGroup 6 0x1c02c8003061e027c4c2862f021e43b4761959a816704c4055948b283e0d7c6d640799c66380c6e08e4903663942006c003000e016400f8753061e1b3c006806b09ba136c0db8e251bde3944b19814d08ba0b8c391406b8006014c00f91b7287200244a694bd117638944cd8dee801b000c00384b700b2014c00f800d0b52136c8db8009005a52f46e0810f1c650036003805900060c3c04f800d0006007c03591b709ba521c728832d1bb101ae029801f001200b4a5e8dc11ca232dc6ec400d80fa001c02c8003061e027c00f82ad00161374a438caf1ca237bc77d8135283e063c45f89a311de37040f18ab90a9a2404724400b8006014c00f91b7287200244a694bd1176507c6f74007800e12dc6bf8c83190e002c0068e2b00d617f4435926b016501ae25b800d1c56002c01b8c871906007c0018753061e01ac71690d1287225344a8895321c223cc491910311e2039403c8e19055603346fb85411c5e506405e9149099e042c0bb839f21be38d42648f691002117c171862506421efc8d9853d0a2636d409e879b01c63732085c30f1bc60274a63936b1b99039600f800300d64344a1c89512206253447990e1096e0034715800b006e321c641875309ee3be4a0c911b1c3238bc0e68df680d712dc0068e2b21aa002a006c5ef001a01ac03cc003061e0362035c00d001612dc9e28de3058e599c67b911b060e35546da8dcd1bee0ef401880a3240a4bdc8d3400d896e007c00187530d9e38640db8078801712dc640801f00061d4c71986b7001638ac00685d900d621ac92181771b36437c1508a6b0dca1fdc8c280b38bc638b2035c5fd001b12dc719801f001638ac87e8db5290e00dc6408003287225344a990e111e23be470c82ab2ae608046cd92432c26378a005c5ef096e38cca438c850006007ca1c8079129a252c70c88db2d4233dc6f18dcd0272064a003c00b001a01ac6c280e51b0602cc00385e90bd636341ae8d76800f002c006806b01ca360c05983b91b0e13bc3808003061e02646c28c571ae23164169801f0ea650e44a68951129643844799103128e09948b38d790502156c2b582a70a8218ac1368d750dd2001c190831d147a06743d184330e5e16dc429896e8167002c006806b1b0a35c400182d3003e1d4c6c58f2b12a2252c4c580b281cb002c006806b05a6000c6b88d850aba177400f87530efa362c5f2894b0d9226e4277815a80d701ac001830f003e1b3c07283b9021607742fd838f0239042e03580e5077213bc0e5803705a6007c0018753061e50e44a689511296254c87088f3220623c40668ef922ce1b242ad856b021629140ea85411baa0674a6388ff071e37aa0eac4ef22ce15ac2ad86c900060c3c6e3819d298e23fc1c78ddc8217387c6fe81cd1c9903960358003061e007c36780e50bb207740bb85fb023a019c3b9877521fa452483886a505061f1c1c8837f021503960e5803700d60b4c001830f003e50e44a689511296254c87088f32206262c47880cd1df207540598caf1956380c71282a70a82395c87e914920e2370431296131ed237bc0728e5e8167231405941d5929a438400f8003192e394470f82ab03d5072e01b806b003e000c3a9830f18b6368479585e3129a25444a990e111e6440c47881cb1b4e00d46d180cd1df236542a08d98839700dc62e8c5b00060c3c00f90fd1b1e033477c8d951b320f3c2a095732c26368c6d48d93229203963048177050501ae16e806b09de0b4c001830f003e50e44a6895121c223cc88180d9049203946498e1d1bf620e411840e580f231f441c8a4480d70b741698003061e007c367943912a2252c4c588c500d603640728e431c92155c3dc40e5803e000c3a980791c3e1df471240d9ad420822035cda71b4207546cf400d89da00342b291670016036400685650006315c6b88c5918aa13b400f8d8b00d617642fe85fb1aee363445b8d7d0556185c3fb91610b3d01ae00f86b7001a002c06c8d7109be315c62c8003287225344a8838b21c2262c6c3841d00d619446bc91e90815034e1e69156801b003400f8003001603646b884df1b0617bca1c894b118a2534870917f0ea603946bc80d31afa35b4a7c95451aee35d428896e081a71b2462b8c5919a65a441718d7501a6433401f84251ae5039600580d9003e35c40018d830bde003436484df2872253415384bd1b0e19740708d8d12e22f14312850f1fa5003600580d91b0617bc6b88003003e1b3c6c5833d001603646c58d7109be000c00f8753035a25344a588d3118a2644826936d0ab6157c000800d031e35d4ad294911ae6469c6bb40d981ca13b48b480e509da000c18780d90416092206cc0e501b207c4072930301b2007c001875303965a840ec84df287225344a890e111e6440c52280791bf608c62a08e4483b3367c6ca82891b221a4c6cc41cb89da03948b3855b2606036400f80030ea60c3c04e906d20fa0b1c0c381d909be50e44a6895122fe43844799103039608c472281cd1c3908c600f80030ea60b920eccd931b3e0a241d29694825717bc6cf40e589da007c001875301ca04ac2b281770c0a4d7c777914309aa437c28c85130fee1ad415086e503b2442c30d907083b3000c00f834518b629ac655412b81ca000c187812b04160764161916b047a087c836868703de29d41d641f18bde)) (q (ReplayFast.packedGroup 6 0xc187801f0d9e13bc015805d00ce01e42fd83b9041a047203cc07900cf00ac00584ef00060c3c00f86cf21d2019c64985fb097a392c0618e4480cf17bc015405d8056002c27781dd22d20722015c00b09de001c02c8003061e003404c801f0ea61b3c8db802b00ba019c8b483b906761b248b3872f239a15a408e8a95221a21bc448875e80cf0174001801f000e0ab4a1c894d1176017c098894b118a46dc01680010ea6478402c830f001a026400586cf015601f40368067016632546cf8dfb1b7201d40c780da8167007c0018007236e0ab4a1c894d1176017c3a991e1015604c44a588c50002002c27787a90d9202cc481807505c6063c57992331bea2a0406dc0ad259a42042b9836c81673654b488d988157000c00f8007055a253445d805f00162a0c05592371b3e37ec440890280fb3fc4a488a8080bb000c00f8007236e00b4000875323c20034005807d00ba01e40598c6b04ca3772059c003003e0c3c36790fd1b1e074c6dd4079acca002a02ec003003e001c1569439129a22ec02f91b700020c3c367948b00ba15c42ba857300f2367c6f381d31c8501e603e8003003e001c1569439129a22ec02f875323c2002c8cd83bb18d60db46ee405d8006007c1569439129a22ec02f948b236e00b402e8de71b723a8cacc405d8006007c8db802d055a1d4c8cd87a90b95003600584b7001a01742f185ef0bfa17ec7168e2b10d624ac71a405d8006001c25b800d190e320c00f82ad0ea646dc8f09439005a37dc4a680e51b6a22ec3d4805f246e55bc70c400d8016001c02c8fd7037a003402e800b009644e416e405d8bb2002c7eb8f79009613dc003805900060c3c00f86cf013e01f40ee81c927da3bec19685651ade4f840e383fd0d8a47a40c185cc801b002c7eb800700b206f40068003003e001c1569439129a22ec02f91b70056250c016875323c23de4025800b00822a0c05592371b7210946fd40418096047a006c003000e002c02c82188017003400584dd0315002e006800b0006001c25b801f055a01046408c85037e366c39685ef272e0392020c041000e0164001830f001a0264005801f055a1d4c36780790d6e042c05985fb023a019c3b9877521fa40743558e6d19b20b9c13486250d5e127425086230a3200ac629805d22460b841b988c10f42290c8799103131658f407140b3801a002c2ec8003000e007c156875309da159405991430262017c4aa80db0c4a127462d91608217000c00f82ad05ba04ac2768e6d19b20b9c134862501b64f7402e805f182600ac2f783a11bf6449c70e40db80060b9c00f88b9117623144c8936d0ab6092a03cc0410016176400f86cf195e32acb6b85e30bde394472481ed0aca1464a744041801a002c2ec8003000e12dc00f82ad0ea655fc0ee81c9016604c402f8079118222e46408c850082366a059c5650d6e0ab48c285a10fee146ca18912312f2000401688c5209a363a03cc00b0bb2077427681c90aca450cabf807d000e000c00f82ad08062552035c14302aa0be4055400d801a002c0018007096e007c02c807900d6178c2f78e2d1c56440427d80f11b6a53dc8d285ab014e373445e80a30aa501ae005800d00f2001c02c8003061e007c367804b09e23de405982dd0bf6047403387730eea12bc87e862318a643b4a7b91c703520b8c03540b38006001c278807900b20c3c00f81b12c660b8c03580b30b56029c45d85710e2902ce00385ef02620164001830f2c663de427885d9016644042b284fb09aa149462f8238816704c42ec8db9192617ec8df82ff0606392c10988a680f3176425b81dd00f217f46f1407989ea01f4003805900060c3c04f8f7927da3bec317832d05c6171c292806b0262522cb3d84d480d7000c00f82ad083e017a006c00b000e12dc02c801f0d9e32bc7198cab001a178c2f78e51064a3922006d57f001700340018007003e0ab40298753035a25344a588bb21c223149cb805d00be0004004806b297a369c26f801f00061d4c0d682ad00a6253445d805d001252f46d3890305c64e5c6e08059025a12dc7198caf00be250400586b519a6389421181d123e23922035c1310996156c372857d00d641346c7835f1b3d01ae6e0835f1c91002e001801f055a1d4c0d6894d11760174004939700b2014c005806b297a376409682771b8100360018007096e007c1568059061e003405984dd09b632ac72880db27ba4e5c02f8dc100f204c40a1959281b7001c02c948700060c3c26e84db1ca258cc6558caf09ae130c00f82ad0ea6230487984bd0c5e298c72b852704ce196c1cb8e49018e49246e083131cbd02ce0068003000e12dc00f82ad0ea60c3c8db91e1287200ac016894d12a222ec87091031316017c09880b309961b8c37287a10fee15f407284f11ef2250c08582e3063e038c1fc80db1c49042e278804b00b258cc5f3810b227a1584055410b9c86463c6dd40e3800612dc00f82ad0ea60c74a7986790af5036e7018dc101b63922059c003003e001c1569439129a22ec02f91b7005a00ac004875323c212dc02994bd195e38cc6558e031b82012c10f842529da0744712400d8006001c25b801f055a01643a9830f013e003426084cb0ab646dca1c802d129a22ec870805f0dca04c42be80b301ca3bec0da82871b5a038caa540e59b6a43f471540e38262) (q (ReplayFast.packedGroup 6 0x4aac2bc806b061e02a402d810b003602fa0fbc2dd1d3e5b4a00dc23d003607dc11442ddaaf60b920fbc2b304aa08040fb92f10aee06fa114c70109f24f7445c82b300aa09540d48201045207dca1a92f10c1212242ad81bf278203541f642298ede07da00dc287072e4f7445c88bd118a06a48d18055092a011481b825505c60b7400d821b0452094401495d709a24582114c15304510b7605080a3237606fa114c35705ca153406241f785660954100813d25e219240df831904a1016e0da805b0af201ac0fb8daf2bd236c20fbc57900d6016c14080990512003c0d9c10b025a0b9c3a082a5063a28b448282c911764834128400f8512003a02dc1e1036a06cc085830f015215e403580bf1dda095438082dd02f2209423e843905aa51141148725086210bc81d8201027a07dc41b87c900b50b760178251055e054c03088c11172259481993ef08e60afc100813d106e179496e873d0f9221ec43f81bf0fee11642b58161250e2c620d9c10b036636f42bc86cd00d506ce085857900d60b746f689dd03650b7616e81b485cb00bc3ce42dd85ba094411e82551d820c6405342dd82a63b0411e42bd86ae22f48d196ea838f0ad4030416b82d609440e385b280f3096405980790229071e1b987b10f6e52ca0e1c0ff03c1019603282d280f300dc0e78079013a41f4836936b03020a84128812d08ba070cb22823c83870b9c275873b1e4606fa03cc037269e00dca5b82512292073c15e934d277a04c4084837300f2042a0bec19b038d045608a80c702fa0c3c066417d81520334634817d02d604c40e7829105b213b4634816b1dc64f4c0e1916101d50b660f081bf040203fc2f389c6822b0454b228281039e1c041448773013a28f47e7873504790b5e25d8192822b0b6406381cf05ae4ef40848037295a52dc08584d304a2437c0988079837e07840c880ff00620d5c05182d300f257c41ee811485b300dca5b8251039e0af49de810909a6042c11e82b103c20b4e07f84aa856f29cc1c9410d9eba42448a640e781ce0432149ceb91a1234a2114c82508fe4e3c11483be84b3050c035c0bf00d602cc97f829321fa03ac83880c70c62144c8e4907f0e020954131812d047a47641cb82e70e76080412c85d90c1207ec09e875d295206fa12cc26304aa188c289915d239205dc12c9025027a1dd440987eb0bca094426983e48527031c0bb803723924524075907121be30b415090fd0b5a0b9c11e81a905261adc39d80450c0a18246a18201106e04f2149c6310c4a144c12a823d035247648bb873b214240946a288c684b305dc12c400380061f4a148c0030fb9096e001825a851f000c195428d80060f2a144c003147d0a1e0018f188507000c8e7427980063d02139c003122509b6001949684cf000ca3b426580063222131c003191509560018c8e84a3000c70d424d8006331a125c0031d6509260018eb08487000c7c2423f80063a0a11ec0031c7908ee0018fac8473000c79b423180063aaa110c0031ff908660018ffa8427000c7fc420d80063ab2104c003201108060018e3883e3000c79941eb80063ce20f0c0031b6d07760018e7483b3000c78a41d580063c720e9c0031c7d07360018fc08397000c7b941c980063d220e3c0031ec106fe0018dce837b000c7ab41b780063f0a0dac0031c7506ce0018f80835b000c79441a9800638a20c9c0031f49062e0018ea68307000c7f1415f8006352a0adc0031fd1050e0018e36827b000c720412d8006382a095c0031919047e0018faa821f000c7cc410b800637e2072c0031f5d038e0018e9a81b7000c66440c780063672035c0031c6e01ac05fc0031bc901ae87e8003016638ec0bb916b0006367400191c9147e5914007c0031c1637e471e82a70006382c6db8df91c7a0b9c3a080310c5a0c74007806b120902ce0018d808157421c571408784424b5203ec7c9106e2d5a03cc1e125ea02fa035c8f30a75019e288960c80bb0d5c2af804181460e6a015c21f058621c200fc1912a5d0036288835701fe1f92005c7f72685001e0af95c8800700ac25b800d21a2002c00191791c55000e2f78007096e003426f802b1b3643440058003036201ac1f9805c8007000c00384b7001a137c0158d9b21a2135c260801f055a0164187809f1bc63c7c0a788b900ba40cc00e803b2b3e021c6da95f31b9900ae015800d09b6002c02083b926f90106015800d09ae45a4005402b801a137c005802b05ba0724a7e812a8057003426d800b0006001c00f87530056019c1698e43018e36ec01d805d00825a4a033c02b001a137c005806729fa367a033c00d09be000c003801f0ea6019c0638d8f00763fc4b49805c80cf53f4005405d801a130c2608003000e007c1568753288500ae006800b0006001c02c830f013e00ac8c482d28057001c02c8003061e027c00684df001600ac8c48d9e8057001c001801f0ea6031c00684df098613040018007003e0ab43a9802b1b26363c78f92d900765102015c00700b2000c187809f001a130c260800b003e0ab43a9804b1fae58ccacf82e32916340402f89011182143c87986e322e21a448bd400d8016000c00384b7003e00ac364800d0af24f8471685e3236e00b4072400d8006001c25b802b003e003415687531c5617bc06391e128721ea46da8df7015609dc70c402b8016) (ReplayFast.packedGroup 6 0x2ac2498b5b16e219fc5b941158c561cd434940f581ea045400380b3017e07840e185f301d647ac1288007017e070c0f081b5024e226c11e4127829614442f986b7100e019c3f2873525fa25841f7910e822b01c412c80b3028647ac08a40f580f2001c084810b016602fc0f081c3006e17cc288814b01d6094414b800d234608f4476895d0d860b2c2c4927706e652c41fb82d281d702fc0388169060206fa03cc07100f2050a003c1cf00e2001c0b3812701d603d403880b3040204b4173817525f642ac0ae81e1185206fa0bac0eb00e25a6c096810b006e401412880b5854607841ab80370d860b2c05a828905020d620b3c0eb253e02ca093c1cf00e20964003c059000d03ae0758071039e0ba402c825901ea080411e855d0bb60be439d86b72c561e02075c2e905de01c40e7805904b215e407a8701039a384c2ed80eb203a1dcc0db811d0e6a214c41b860b02cd03ae1778071039e0ba402c825901ea0734b50810f1c261adc1288cc3100e03ac838850f0c4a0f0207ac12705d205d417f830f05d2049c038969b04c603d4181c0b5052105d60ba938c85ff0ba4093929f02590bc690b88070d1d049e17882e9024e0be6b508250824f01c40e782e900b2096411e921712f225fc462895720b63fcc419812703c206ac27690a10351049e7f881bf0abe049a0d5c8070a22055c03385870bb2156c2af85d3035606fa178c2eb05d10bbe91e82e885d748f409642e9839e01c4003409589d20252120c2bf04810b9615387ce853b00f4194429782ae55a2013c0cb004d09fe99a8484849f1d343b0422389c23c8205ac0b5255d01361c0804c80270c3c00940ef8b5203ba0efc1df0fe1087611192ee83fb0dec50b41ed82a2282a093c4eb132101562b2840c801f093c9508252800f02cc007800700aa02de939812d024e08f401686b719b21cec0f08625223a1c641284055a03a1c040a18005001304b4093823d005a33648d881e0800f003c8f5800f11360a7418780a90166003c0f6823d061e02a42758055016e002400341018aba176c4264009843e0ae401e825503520c34004400785721adc2758055036a07841008735005a14440aa855d281e1e244ac895d04a240cc48c91a308fa4b7400b80c5037e0d5400340b7861e02a42758055016e3fc4004c6b704aa06d40d481bf29ea157c128866504fe00249ba40b7861e02a42d4821f057200f411387010256095413281b503520784016851102aa19941289491043204040fe838d043a09bc17780b70f5a0a5c2828411164907f6262857903fa13b4878834725220ce20fec4c5043e13b415c959106ce19a429284ac8203028c28887350d6e13ac17182e905d60a5c1de920912f2234431480c1018a040407e903e83db08f40f6814321fa0a440f0821f0d6e00f4172825103fa05e49348475014e08040df8a2b033a272a172c64902a60ad401686b7036a04f410087350c124bc48888351037d07b6380814323d21594302829109da450c0f6429d801e47acb82427f8d6e1cd415a8ee884bf176c3c0422f8aea5bea112d5f529f1046645184ed0f560d1c8cf93b88033002400c401b8c8e14748d6400f817e003c08580b300360464112422bad262822112c1e9005e049e096812b04ca1de411e4119abd204b202dd5cd037d006e059805b061e02a4085800f0036089408c812703d3596c0da4127824e095411e822f056605c415d904f2d262732093c02f04a20abca9a88c1117e43cc82d8159007608f435b88070dce1894251850f1fbe161c10084c71fe2049a08cc00b03d21c0412a82d502e219c42b186c32d262e4c09e958d0f9217c45a28b210c16228c27681191e8a08ac5a641e9805e095411e82b30c561f8c4c181e900c2413cb49400b805e09440ac86652a6a22fc82d8255047a0afc00886c3040215742ed8b4f0b0a002c09e4225861e02a477682250352097c0da82552c5d097e24a822f805e095411e82b3209e049e0df96930abe049c03042259dda06a41289535117205640da92ab092a13ac02a823d0d6e09fc4d481bf1fe2080208cc03b05aa1b0c93b88a30f564d5c3cd92cb0dfa08947e59257064e2e145ce822f16f901ee462903300f65a9408c4011914613b43d59357002227420edd3b90945003e05f801b0166003c0f08287028605542889403117222f446291a30216076ca699403117a468c28881550432157ca1641db84a20d5c06293e90259003e0f080b3050e003c00d810b00b64aac0358155047a0accb029225117a22fc8d1905b03b608661009491037d076e288855f01464912035c51102aa09440ed82af06ae230445e9605124e468cb7580c5037e028411e82010ae2201c0d5926f080d016e00d8142801f016c04c80b3036a0a04144800f0366078202dc01b061e02a4059810b00b6050c03581e083b70a3424d825080d71c040aa85110522095436182bf00d609442b18b93037e04f42af85f10b06097c4ac8201206613b490284d5077a15b49bb829c80d70afc361851102aa076c9068625117e1bf4afd905b0fee49c409e405b8216016c11e81b52a3e1b3202dc22113ba086200dd0fd0036016c2bc806b050e0784085812b04ca04b43bc82e7047a18f411495b104a108a690688c122061b0c31b813d0e8a33d20fbc2af241a230445e88f7234607da00dc1e100b6)))) (q (q (ReplayFast.packedGroup 6 0x210450288530a22052c4f38185001a094400283c3079a03ca075c01301fe000418780710212027403dc60d13f6179c2f982128027042486a8001061e01c404e80ff00f615ac11e80130cbe0a443b1861101ee27ea03dc07100f607144f4401380261d44500400d88ba09c2003c4630ffe4bf2000c12d013600040039475000e04240548001006e52dc12880eb001a0a0c16c40f78bce17fc104400d806e52dc12881c31dc24dac1678323066652e407b800d022a13bc01a93ff0d8a2f743df933d296500360cd85e7038600340a496ce822b06b40b5819281ef07c40b5811e81d743540004007800e02ca000c0010259037e9fd829c80871b1c36281da8067094441682b108c22f3c1988c18801b232c9b94001847a026c00380010066050c05982910be61d9402181c303c203ac12891eb001a042a021c17b05bd00ce00080a9000e00cc0a181b5016617cc02181c303c203ac128800d016f3504085404384aa05ec28182512606042c0df862b0d261ccc16f4001800e08040a180b304ca04ac0cd800103c205ec1288151171e010c4ad8f04813700140e94097a606375a03cc0a1060901ce3158654807342cc02f403381520bea00fc29304a100461a582508017064407b88eb003d001e0058007002204b411e81c3021201c402c809703c206d408590fb0c560acc46088bd13da23dc8d182dd0065004600380a9025a0a1c00281d3047a078408582fb028e0acc0d4930d034206fc0cd93030401001e003800b825a00146a081d2800f001c096823d036a042c31582b3001643f40a1400b800a074c17a86c900e2016404b85790be6053c594967f0ffe094409e834b07a6039a003c0a9025a43f40a180050be6001c0d484e5008a49840e9823d037e042c1a580ad005e0acc9ee82511012230445f884d0402249c477855b223e07b409e4007800a0bec0e94005800e001405f4009ab661832000c511029603fc98a8001001100160398005006e002c00380712a9201cc01c800500b2002c0038071047a027476880d9002201e2004c0ff1ccd0016005800700e200e41738009016e01c404d8701016606d408481c303c227bc12e8005051206ca05bc09b0c7a02cc08481c303c2051c4f3927302160a944f682c904a208a40c64073822a00e405b82e71f72094422e8fb90016001c0388d1b024e06fc12285f300e502de08a8039001601c4003809b016e02cc0a1930523664ec40858289036a0a041528741147a1bc451640b7801602cc05b810b2bd207a2057c03b04ee0b040918719098a172495e82850c7248742ea93b9015e037a08ac0090072002c0038071022a049e04e907302850456005800702290466b338250822b01c411e809d0fb241e412840098072002c004410d8272053c11f40f5a2fe22ec2f980f503224c6207ac1c9048e08fa073c0710c1a0714513807b832205f2004c23d0166099409582ad0e5a002478f81428073002c09640118fb20942005c00b24e608f400880f50d6e1b3c005803d061e02a402c800700e21c0412a80970572087c8f581b50e6a0a4403d81430be64a3c88e8771037e094401c8b61098a33a43658367038604343c18a0113f647b48a6889f022901ee8f5821f00e2016404b803d061e02a403d827501ce43f4086c27504de0ae412a81e1038643ec50089ed11720c9c15a90330d0247cc12883c7079a12fc15b826680f747a48f582b900e2016404b8255007a0c3c05491ed229a18e40869177022a048c03d811904a206fc2aa8200822b06d408481e10386051c4f589e71406106c3419523252227fa005c1150016042c0a18127255608f2093c01101ea00bc9db88b9118a13ac8198ff7037e22fc82d88ef117a468c2f9814f0d6e0acc41582010ae2049c0f0803b02bd002e00581b482bf3a8c41e8250824f17cc07f8067234e078c12880a121c904560058115255606d208ac01101ea042c00390fd00b201c411e809703c204240e182b303ee27b4019c2bb04a1002e18780a9022a004407a84eb024e006c019815f021609540a1802f00164edc16a88b9118a40cc3618ff714f206fa0afd0fd024d00ce093811521fa00cc00d803b061e02a400880f500e21c0416b802f0976057c0c1814f0be64edc45f905b0d860afc53c8251093e1284287851726b255642c48bc126ae13e43fb86f502b500ce00880f509d60b5c01784bb037a060c09c81910abe32ec23588b9054200ca093c115002203d402c800700e23bb409381432b3604240e1809703c2534c4f38201103e0612093c01101ea016400380710212042c0e1809703c2051c4f3812702da094415782bf13d9049e00880f503c2051c9f782d8822b004411e89dd021503d600380be81572b14565861311322b1a01cc1090072087c03d827501cd01ee01c82b9043e4534a768e6506c500ce8198cfd00f5004600891eb002203d400384eb016602fc0da82cf277a05ec86f814304a204c40b181bf0abe064447484bb1e8606a412882550256099418780a9043e226c53a823d0232010c100401180f203d400384eb016602fc019817b0be609440a8934d0022058c95581bf047a064435b8224802306d400380bf02f609440a885f300660954085830f015215e427580710e0248ec9a68163037e157c0c888e903ce3d0c22c813d097606a408a823d002209043b6860d038a) (q (ReplayFast.packedGroup 6 0x2b141d783b7075203fc5dc8bcd175e118c22e839c813309440c6845d141e041c4f340958556150a03bc2ad00eb0274096406f825a01bc11e4071829e432a037c0bf0286345409e404f84a2330c155810e8063447c09e402b8bda118c5b6400b855a002a003c5f9000d004e22e88070809002e3a8848c8003026c065823d002613cc005800100de0c3c12a826324d6549c0a1804f04a200ac01881e11fe205bc0df90df028a459c2b68041017a2e6a020c10b028609444038281051206d466b862b211e2c4a018c0010016004c015810b04aa098c9358143009e094440384f3006214440ab83572606459c0df855b008100ae027802a80df002c175800080bb00c4288805c80db1444067404fad420002022c7330ea20472009c00b009e080413184e9107206a4291806d0286176c02281bf033a4d2c009896a808b0004274923d025a176c2ae8523008a5a84128806f12c2256487988c5126e251c03b84a90b620b8c328883320e21ca431287332a0501be12885db019e019c287924703c101b6000820104c620e40d4852304aa05dc83f914901b202e4036810b2d4202f412884d306ae01bc29f81be80df15ac676852f0a1a1e6c1ea8b2d294e2fbc1ef81f917e901b600091c900e20332027c00b000208040da804f0286176c03681bf247a04b43a6806f021618ac34982f880df48f40ce8071041645ac128816f29f254440f0406d828606d40ae96b1025a1d348b582810512042c31596a104a2093c40381a503c20b94056924707e24b3448a8b16809f13a40da8037000247240bb806f025a0a843a680b7037e06748b5828105124e5417182910d920d7439791b516b9007e15696930ffe17c402f88c1117e43cc82d921f2491002e11e801f00e2002c036809901664354000812d02860ab402781a9004206fcb49805f117222fc462905b206e536c1718b1d02790086156921b00421d4409e404f855a098c12a8615126a19747a9804f0a4e0074070813d0ea21ffc2f88021066a00d40df969304a20784237817109e6283c5098a190b7e17043988a1b28962254430844d022501b6005801f000202cc04e90d50286447c09e87ff0be200d40f08ff1037e5a4ca6d91eb12c6065c085403582aa1444b1c922480170a4400f84f3000201c4059800b025a026412a8263036a0ab43a690d5028600840df969300be22f445f91a320b6536c09e8841006a0784036818f132e0f441408289145a1154503406d836a04b43a682ad08d6130c88e80d304a100d6a6d813d0c0e157c01685110146268c0d580c1031e094407d821680433fc490d81e108f604f2005c001003e02cc86a800b223e050c04e81bf2d2611e409e400b9fe2486c0da809d0286078409e85110015007e11e820109d202cc00f812d055a00d40008071013206a402285230d9201b40858ecb1172231403a8077255a063c17181bf24660b8414c8a4b004219ea036c1a90a4600f410f8cef14960b041288555037e01b4080814280db000406c816102a6284201ac0b3003e00d410085310c2a536427790e91ea64eac49a803f0a4219741dc812d0286042c2ae85db1d96025445c40358402007c096801f01aa1cbc08e85e500e2026405982ad0ea201b40da80c30f9200d40f040d590a6000400f80b300e2047404c873301aa534c2ae85db109a094409680d3855a06d40f0817101ce042c1448281225210dc50382e30436034cb4940e7ad220b0411540d5800213bc19d8142803f080400f80b3013a13a406a87af037d03562ed855d002321340084035ab1a2a7200fc14301b2000405980e70eca0c3c054803503520954100809d09ca011429192f1037e15ac0b08ced0a5e035400f84a90ca21b2417a96731741007e49c893d1176233c058801e81ab14343b2830f0152122430480d52dce4faa073c09d0186036687e81e08187080405b92f1037d02de2458290813b0acc05b4097a2e61b145ee4013919e4dca006d53520ba245a005c7490919000605f809b01960002004c30f0ee6530c500400582a217cc07f85110019000604d801300020c3c0388097013a001412880091d3a41b413c82a1028617cc00588eb047a01ce8bf88072d1a1a52005c5f30c9e06fa004c23d000a09440008097028605442f9845d061e01c404e8807001206245098a0f143222743094009800a00041878071013a094422e8003012e050c2f9880701d61b243cf8151002600240598d150f5204f43a681a9036a08040d080d91cc5002618785f304a2000c0598d150f5204f43a6826304aa030c0da400580020c3c038809d002641e411e80010026025c0a185f3061e01c404e800901ce00ec07a8073000a002c0df4073861e06fc0c880b31a2a04f413182550216030c0da828900e503d60008013012e0c3c057caa7015d00260008013012e050c2f9830f00e20024079c14f016500260b2809d0012284a050c74d05c9002e272810d0322157c59988e901ea231a002c5f307b200140c581bd1f4e345478f800b0322157c0ad88b901f60bb496c8841206602842878d051a9a0f0c52b40eb948e29346248a5481b31d8c1458a5e812f43f4009c1e101b203ac00980ff044217cc180809681b3004c07f8001061e01c404e80f320fa04c40a185f30a22003406c825081e7000407f8109061e01c404e80eb0026050c2f989fb0c26) (ReplayFast.packedGroup 6 0xce00080c7060e050c09e85f1019608f43ff84f5273202746a080bf0c26042c0a7802f00c222fc82d8d5329ae06fc2ad81bb1d4600cc04540a98196000a02ec1850f960172041c2ad010502960008002813302645bb409b905a3062039c6b700e50266b0492df0df901ae01e806a8107017c817943080ff4f74085407b8ee60472039c73723a9015e4868250801b485c88b915e8007031c0a18003208a000c02b8071001a000a038c23d014a074a006c00d017d015e006806700ae13c4a3781252b11015e059800d00ae019e0e996370351015e00681bf00e24a04a37958902160ef40c7802f244e434c915400d801a015cab880b303c208f412a8201009a5814159810a802b0ad4b02400d81260c3c0548057001a11f400a81a7133a0f2417b82552895005602b80b303a65a4c02982f3002a52248fc823d04aa06a4a1a804d1172475c085400d81264accab880b3291209444d0823d0402042c2ed800c80af47e495582908007000c0a1401b9a2e0942001c12d0036015c11e80030e76074a001c00300e6042405f81c300ae08f403382c70be601ec153810b00ae042400182c700f6437c01b821f015a2bc4306807f0c8a0794148407f95ee094c36f842715f901ee5628ac70156184c3068773114a223444f85a90ce2080c5604067813e01ec77a806680e7000cb33809f000602fc2f980af00e632dc0b2860d01e6284a039c1d30166043404f80570be6014c039823d021606fc15682470abe00e445c818f286a3bec0d440738be608f408581bf055a00bc2a68a4880af02fc2f980570006070c08486c3059201cc27a90590ae215b403d803724ee1c6a03dc09f07cd01ce16d860d00ce01cc31e828905022aea039c2c921be345c67b86c305361bf440887bf2302105482c80830465019e04f807a80af000c05f85f300ae596c148405794fe0b6c7dc809f09e23de4b2d828905020b1411a4003800604b2009c0df168d000e03f805704a2000c05f85f3002609440e1823d08ba05442f982ab00e64042009c2490496077490b911700cd000e128805700fe02fc2f9800304a2074c2f980b5047a25fc15586b70e763b9482d820129f2420c0df400382a209241258003242e1adc39d897f1dca230c82d820d002653e41de9615047d01fe096807f017e09440a881c30132042422e85f306060b2c897825109e23de482c809b0ae218345588adf158a4154090848f102a2b741f58af481370b2c0c3970b14e9026604f809880ff02fc2f98057016609541318251059634ec03f810b0546026c0d492ff2e09026e165965b01760a24306809a80af09441368057018202c40e58e1303aa17cc40396ff006902c612883a7016217cc22e805f118222fc87988ef296207ac90b82388163090c0ec8ded0a2202c439d84e28183094406081cb1c265bfc01d85f300be59fc45f862520b62be2060c3a704a2017c46090f3016b08f490b81d280af094402c8057031a09b402ec09f0212279c0e180be80af04b402b825104da0aa402f88bf20b6016405f809f0be611746b386c301860a4202bc25104da0aa402f88bf11de016405f809f0be63bec0c7970e8037050c00d8057278a02ca02bc0570036073c02e823d025a074c0f082ad2c0a08040d88219055a489445e91a3117240cc46091032c0a1adc0aa873b134a00b4888851100a6157c051825724ce50d406080c5087606a407e913303460b8c472831d063e24441ad405d82e201741b2803b098a1c6409182c10c8a193431c85c9050a1e6c9dc963080bb08f4085812d03a63adc156803b2d26091c46090f324a6410202bc01b00ae2964059405780360b6c096801b07b2073c02b828702160784152851102aa4894b0288b9117a22fc81991a320b608642af80a304ae499c2c380c10876592c07e88e70345015e0b880571e8e5a4a02bc10b054a0b24b2d828905022c2a00dc01b00ba015c0a1405b8282046c08b83e1031e48b43914057816a015c20c824a80af02d402b805b0832038a02dc251019a201c90b897f20b602cc0f091310a22055c02d40cd8832092202bc25114b6092412680db01c61adc39d8057047e4ad47f8855b26420834287825e80af296c0718251242e25e402b855f286a03340c540b583a604b4128823d0d6e1cec88e406b8c8a468202ec0b500d6050c12880b3226209cc11e810b03c206fc403805c80d701641438143019e039403581ea819f0164146828701f2094403088c121e6033c90b810f00d60752067c28700b208e4035823a816b02d406740cd94b608c412880e3242e25fc82d80cd047e0a3c2af94f90a8a0bc205ac25103a6050c11e810b025a1cec0178788803749cc00d810b04a2033c05980b50259033e52d80b2818718f43b491ad2cc619ba00dc0c30216050c0178251055e54d445e91a30036078428883572c0a5bac10081bf09ea5a2200dc26304aa54d445f905b02b21b0c00d82910c7a46b428785171112080427a8ff11daa06fc2ad923f027a18f48d687690a1e4a3433740c382161b0c12882af0186033c0a181bf03c24c1cb028200819f00bc128814303c254d428882bc819b13c402581a7227a09ac4ce40c38076250cb2d8f792aa2145c18a855881730244a0b4087a556009a007c087001d02de16180ad277a04240e18ac6815b45743b9409b96f20a041da827d0ce2))) (q (ReplayFast.packedGroup 6 0x5404f82c322d63afc9de900a802b06d40e9800100924fb43368a9b0351002609681d3047a1cec15580130216000c0e780b7039e000c28d8109038604b40e9823d0e761174009810b07b202cc04f897b13ea002413481d700d5004e0018013025a005411e801b00221cec86a81d28037009c010801b004a0d5c06c4027a1fa070a012d0fd039e005411e82b1044e0f6408481e109a605240328aaa8037073c0008013004200dc096845d04aa098c11383d920e64dac0e1810903c2134c0df835700362b4456b88d1091e2294450903315aa2b641338547273a2b4a010c1cf00020054009812d08ba08f4158822707b202cc04f82e1029a00bc0309577148e23040e98d2f21e641045168625045a46cc0e196168027005411e8001208a01c427b86c90026007e8b981be8027000482280b3029a00bc0e388bf11de22e44a39033118223dc15883d90222004c0c78fdb027a447c3b382012af2179ca388a710436526c1ed81a9046e0ffc31581b48027004ca9883332aa9004e27b82f303fa47dc82181df0026022a00dc1c32bfe078200ac001039e032c00a856b00364c7c033401b802a000411383d9039e04b4a55820121fa070c08481e102d6052400380b2802b002c0df81370196074c000822707b252ac10085e709ce00540d485232bf2036200ac1bf000252ac10081950bce13c482c801505020a2400b88870c5d005e580858f16b5005600084f120b252ac10086c3025a095413181cf0c7618dc317813d0c22123c443802a8017032c12a8001039e019c278800a8027009416640118d9e0112006d0330ac2545c00b805a801709fc01340018002031a003c2a90bce0322002c56528a1000e0008003015208f2001c00102860014100855d018e1b3c001800b000e411404980b3017e17840088070800f002c0018143000e07840028201025a0034a6980b2801b00042ae80c7011e33dc05f825103321784403949d22be117400682ab031e25841e281d2801700040018143000e07840028201018e06fc051800b025a004c059808f017e58ac9a04013800204fc367855d025609940639403055a47f412b88c11172063c0cf83bd21e635740e980b50d6e545c0418499092e1dea005c0010146031c0488093016602fc0168976800700141008143000e078400580b30006005412840038002001c0f08143000a002c059802d02aa08042ae8255018e000c0df80131172018415682b3025a042c04e91f7009a019a009c00100a6031c81992b12406063c1de8efb1aba06a4a1a81d2800700040a18005000e002c059805303c208042ae80c7079a000c0d48013244a22e4a1a81d3220a009496940138002031c15082ad19ba0bcc09640038002031c8c480028017078400d820100da1b3c4b090f300020f6406390452aee02d409640078002001406381430006001c8c4800b01660464000800b0166050c00282010006032c11e80c714b6001c6b5801f21be183405f804b126a176c27b83d902a2201c0098040803f04b405f805702c652740ca81be8017000400180cb047a01dc00080c7028600140018007009624d40da80cb047a08042ed855d0016063c00f80bf0c1a053ca96803900be240429b88b9117e251c477905b0b6a079c2c290d9106611643fb813d0ece22b200fc001018e032c11e803b034e06fcb499189031e07ec0f781f5109a0bb44808b1f00f20942005c00100b2032c11e82010aba095406382631df644cc18582e305fa0c24426812d008a027c128912902e247ec085907527065a4ca324007840206a400080cb047a176c2ae80c7000e256400580b314b6599c05f915f04a1002e00080c7000e22e44ac80cb047a176c2ae891704a2531403f4007860e1b2427085230bb613dc2ae8937128e088c2d8818f10660234398803f2425001600080030002031c0a180cb047a007c0f08511001641140968005027a008404780bf0386052c003402180020082002c01f0016050c0028001003e002c010c659018d001600081e1018e023c05f85f30386052c002818f0376078c74381be800b000409680cb047a001412880c7060e5ae416391330ec6083a005c00102860784065823d018e02cc005813d006600c4096809f055a06c40108995037e156c746825680630784018800b8a22032c11e87ff0be2002c03a803480670004063825504c600cc18384f501164f640dd805c806744fc27a82fd0ece409c6a493bf01160f4c30f8341266609ec335401f800209540638263028600ec00f803300de028489f809b01120bf43b390271a924efc1e9861f0682010c34f866a8113000405f85f3018e44fc65b81bf0abe02ccb4980cb047a0954131812d055a4b64287830709ea022c044818f2666008c01c836126f50286000806f1082095406382630142027c0d88607132a50bc2e8856d020a040c2a893372c65028600080c70076095413182fd0ece409c52f861f0e2501be01d806f04a1026e89f84f50362181c9fa887c80df000405980cb047a031c183911f2d7204b439983348067000400f80cb047a031c0a18a5b017e0c1c88f911b2cce5ae4096810b04a21d8c403845d014206d200fc0010196031c0a1813d0be2007c0598a5b0c2600040638a5b017e050c11e813d0ffe4114b33812d091e3e0c04d401f827a032c11e8143006604b40378021003d) (q (ReplayFast.packedGroup 6 0x1fbc1ba8c3c8037000c00580070002144c28c801309e2098c06887728027004c000801704c60954001800f09ee5bf404b851b0a32144c5ee8a6503c2456c05384d5017a001c11e800900160044001828905022c54028872e801f04b4005c007047a000c00082f3002600040498cfb27da000404981bf0352002ca6481d28017002410084e1092a158400a80b300a6002c09e800101261adc41b9435254625e44b381b904a205e423e85b9031e08542ec800e8017002c000876f000a06d405f809300364fb4776401b85e60002005c0010012001410080bf0126002c1088489037e006c0e986b705e6001405f8093002a02cc9f6833f03520a8424a8f9b01b1006e04994c88017001405f80010126098c004800b09ee5b6c89d919505fa44fc33989d2801704f400a80b3000a02fc000809300a6002410081d30d6e139c41b8737001606a427893ed22561fbc17181bf13ca53fc039400b827a074c39b8009040220dc27386b70002001405f8093002a02cc029826304aa125400591dd037e1584a8b891b12f2262c0dc80730e220944171865302f211f40da80e909060d02005c495027a074c39b8009040220dc27386b7000a02fc00a80b300a600042ec85230016156c2b081bf02c2069c67d8ced025220ec61b400f8a46002a004c00f0025001e00392730215001e00d812d000a02fc00782010196074c1318255002a02cc0018001000e089c9d8863d03c200743b4813d106e179436195b104a2054c1ab845f0042008c0048945040e3012004c00f17ee2ffc10292931076213c1bc80088047089c0038003276218f4ad88e811f8900869d88021250e574c7ad8e790c465be435e402196622514595401d8c7a4ec40078201003a20940bc866f274e136200ec22704a251a40a98357103242ecb04813d01de20dc2cd8b308037001405f80012dca001e00380150002000c0598255000a098c12880bf21fa078400d80a7034e53dc1178cf08037001405f800704a2000c06581d3036a098c12a82c9001e08044128179019642d462985a5027a1c9481d807c800f001c00780cb0006000400b82af07b2089c00d801d0c1220640e0876d27d60784140828903a20d5c36180990de20084586802309e241642c9849c8047074c0da81a90ca62e0485386670cda0e1c3c74021ad3e0daa00ec01b000e003c10080cb03a606d40018001002e0abc397813d106e1b0c04382bf043a06a45aa866d0ca62f4a00dc0070196074c0da8001044e006c09e873d0f921b0c975967905020a245d1401b800e032c0e98003036a00041ec8227038207841ab86c325d64a94096828105124b7c3a08b82802f02cc00ac0010006490c009c005017d003e00080170026003c27a80150aca440426a87ed10960e248a0801d0096433c24f4017801e1c74052401384c6005c0d886072a0a003c27a8013014a15948b68f352ae2008499d82e10036009c0118f5b004a03742a481731d01009607683ab20dd008e013801709ea06c400780a522da55c4010933b00360b8412885651e6a181c8b180251ece53dc01182952a2900960528025035d009e27a81b1001e02942b28f350c0e458ca828487089641bc51a9378804b096c03481ff110616742a440218362003c0528013002e05e440e848107323e5c0319423086210b414591328037013c06b40178026103c0d886072a0a13d401e801522c647a441f80171286015200bc50101e2433c1c280471291005600780a4802706c4303800f273e0292007c0032202181426685652272011c02581b10a5a433c3c18029135e167a005d2d10b610026add829f21f22172003c007017d001600190fd00020024002800704a2000c05c807105fa002c0079133031e08042f3823d016602740f081c3028e00e2007c1a90006073c0008005047a00240038251017202cc038809d21fa07840e18109028e569c45c903300160804133852302da2abc554812f082e14a2005c00704a2000c000800901720014b418070801304b4007813d08c6001411e800901660ab40e7809f0002000c0038251001617fc02f88c1117e440c47793e50daa079c17180fb0386063c042817f0a3600ec8cc400f839e000c005854b004e001c1288003103a04b4002823d001202cc15681cf013e279c02f817f02da22e445e81e1037e40cc8d1802d04ce41842b286031359002e00480b30006051c06c40098006001ca088250800b095400082630006001c12888250012002c93d81bf001e3b8c0c084011f722d442d385a52b7a00140f085d90c7608040998281051206547a78081002d003e001800704a22094005927b037e073c004812d000202cc04f8135059252ac1008195001e042c1528a0923fa05fc0f0400f800e0b6c128400b800e094400195b1001618f4148400b8f66000412a8263000613c45d540098016000a003c26304aa0004009810b000e5bf400140078026042c01e800323d2000412a826307b2073c00386a100ce01c4278929913124c1432582d1001d001e0018013021609540008263025a002494c8675274e4c140598e6903c205340038200801304b422e81d30026042c01e800323d2095413181cf047a0aac39d8009275612943b986250c7245dc00a890521c21ba43fb88010b3e04f4301807a802b06d409681d30e760aac01e800323d20c7c04a82e304d2) (ReplayFast.packedGroup 4 0x12002c00380150002000c059823d040204b4156800503a613dc00681e10d9253bc00f400da1fa000a002c0030016001c0008015016604b411e82ad000a02fc00480110402003c35b8013278206fc00b81e11f3604ec9c08495117206a488987f72a32003412840178026002410084e7000e08f435b800300160054059812d055a001405f80530022098c12a800f2a5246b40b98261210a1fa431293c90216159c8ec82890031004e004820109ce1c04001800b000e000400a80b3025a08f41568005017e014c008800f0c121dd409e8837002606fc2b0801703c246b43129603092a27940d484f10fdd005e00981bf0016001c3808003000a02fc3048775047a1adc00a80b3025a0ab40048011040200047cd813b092a273c0f981a8802700241008003000e001405f8609027a20dc00587010eea000400a80b3025a08f41568011001e43f42b58f1702c2078494985a50c922f6420b8250801f002400580070026003c00180170036129c24a8001000a08f410081d3002202fc15686b7136a148c28d81e1005a3e6c0df8f1725260c6c30487752bc604f200dc1a90006003c00980090016001c000825504c608f410081d3002213c428c85130036047442988370bca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39135 : (runProg 6 (evenMask 217) (s39135,get4 s39135 0) p39135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h36 h38 h44 h68 h85 h98 h102 h104 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3173,(R Z7807 u104 104),(R u1 Z3 1)⟩,⟨Z815,(R Z4747 u8 8),Z815,Z815⟩,⟨Z1522,Z5634,Z1522,Z1522⟩,⟨Z2455,(R (R Z6803 u4 4) u68 68),Z2455,Z2455⟩⟩,⟨⟨Z334,Z3290,Z334,Z334⟩,⟨(R Z1038 u68 68),(R Z4855 u8 8),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1648,(R (R Z5993 u4 4) u68 68),Z1648,Z1648⟩,⟨(R u36 Z2655 36),Z6921,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u44 Z581 44),Z3543,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u85 Z1187 85),Z5057,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2093 121),(R Z6262 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,Z7165,Z2806,Z2806⟩⟩,⟨⟨Z717,Z3816,Z717,Z717⟩,⟨(R u91 Z1383 91),Z5347,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2350 u38 38),(R (R (R Z6723 u4 4) u68 68) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2932 121),(R Z7464 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3202,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z866 65),(R Z4771 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1542,Z5749,Z1542,Z1542⟩,⟨(R u121 Z2529 121),(R (R Z6835 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z406,Z3308,Z406,Z406⟩,⟨Z1095,(R Z4900 u8 8),Z1095,Z1095⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R Z6015 u4 4) u68 68),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2678,Z6986,Z2678,Z2678⟩⟩,⟨⟨Z654,Z3596,Z654,Z654⟩,⟨(R Z1227 u8 8),Z5099,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2170,Z6377,Z2170,Z2170⟩,⟨Z2847,Z7234,Z2847,Z2847⟩⟩,⟨⟨Z742,Z3861,Z742,Z742⟩,⟨(R u27 Z1400 27),Z5409,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2377 u102 102),(R (R Z6743 u4 4) u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2951 57),Z7519,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3245,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z921,(R Z4797 u8 8),Z921,Z921⟩,⟨(R u27 Z1571 27),Z5851,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u98 Z2581 98),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨Z481,Z3378,Z481,Z481⟩,⟨(R u85 Z1126 85),Z4955,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1879 37),Z6054,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),(R Z7045 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z679,Z3661,Z679,Z679⟩,⟨Z1252,Z5173,Z1252,Z1252⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6512,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z2866,(R Z7299 u104 104),Z2866,Z2866⟩⟩,⟨⟨Z770,(R Z4033 u8 8),Z770,Z770⟩,⟨Z1457,Z5474,Z1457,Z1457⟩,⟨Z2415,(R (R Z6762 u4 4) u68 68),Z2415,Z2415⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7662 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3271,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z973 91),(R Z4822 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1622,(R (R Z5964 u4 4) u68 68),Z1622,Z1622⟩,⟨Z2630,Z6889,Z2630,Z2630⟩⟩,⟨⟨Z510,Z3449,Z510,Z510⟩,⟨Z1147,Z5008,Z1147,Z1147⟩,⟨(R u37 Z1969 37),(R Z6140 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2774 u38 38),Z7114,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z701,Z3747,Z701,Z701⟩,⟨Z1345,Z5213,Z1345,Z1345⟩,⟨(R u37 Z2291 37),(R Z6619 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2889,(R Z7372 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R Z798 u8 8),Z4657,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1504,Z5535,Z1504,Z1504⟩,⟨Z2439,(R (R Z6782 u4 4) u68 68),Z2439,Z2439⟩,⟨(R u57 Z3117 57),Z7728,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3181,(R Z7811 u104 104),(R u1 Z7 1)⟩,⟨Z820,(R Z4753 u8 8),Z820,Z820⟩,⟨Z1526,Z5659,Z1526,Z1526⟩,⟨Z2477,(R (R Z6820 u4 4) u68 68),Z2477,Z2477⟩⟩,⟨⟨(R Z349 u69 69),Z3295,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1069 85),(R Z4872 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1652,(R (R (R Z5997 u4 4) u68 68) u104 104),Z1652,Z1652⟩,⟨(R u36 Z2659 36),Z6929,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3550,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1193,Z5071,Z1193,Z1193⟩,⟨(R u121 Z2106 121),Z6282,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2815,Z7177,Z2815,Z2815⟩⟩,⟨⟨Z721,Z3823,Z721,Z721⟩,⟨(R u91 Z1388 91),Z5366,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2355 u38 38),(R (R Z6728 u4 4) u68 68),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2936 121),Z7474,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3206,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z894,(R Z4780 u8 8),Z894,Z894⟩,⟨Z1547,Z5789,Z1547,Z1547⟩,⟨Z2552,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2552,Z2552⟩⟩,⟨⟨(R u1 Z424 1),Z3312,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1109,Z4906,Z1109,Z1109⟩,⟨Z1791,(R (R Z6021 u4 4) u68 68),Z1791,Z1791⟩,⟨Z2688,Z7004,Z2688,Z2688⟩⟩,⟨⟨(R Z666 u69 69),Z3604,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1235,Z5115,Z1235,Z1235⟩,⟨(R Z2217 u108 108),Z6452,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2854,(R Z7257 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z753,Z3875,Z753,Z753⟩,⟨(R u91 Z1422 91),Z5431,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R (R Z6747 u4 4) u68 68),Z2382,Z2382⟩,⟨(R u121 Z2975 121),Z7537,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3258,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z928,(R Z4804 u8 8),Z928,Z928⟩,⟨(R u91 Z1585 91),Z5857,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,(R (R Z6872 u4 4) u68 68),Z2585,Z2585⟩⟩,⟨⟨Z488,Z3385,Z488,Z488⟩,⟨(R u85 Z1130 85),Z4963,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1883 37),(R Z6072 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7060 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z683,Z3670,Z683,Z683⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5177,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2236 44),(R Z6570 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2870,(R Z7312 u104 104),Z2870,Z2870⟩⟩,⟨⟨Z774,Z4107,Z774,Z774⟩,⟨Z1476,Z5484,Z1476,Z1476⟩,⟨Z2424,(R (R Z6767 u4 4) u68 68),Z2424,Z2424⟩,⟨(R u44 Z3069 44),Z7673,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z3275,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z989,(R Z4826 u8 8),Z989,Z989⟩,⟨Z1629,(R (R Z5970 u4 4) u68 68),Z1629,Z1629⟩,⟨Z2642,Z6898,Z2642,Z2642⟩⟩,⟨⟨(R u91 Z544 91),Z3469,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1167,Z5029,Z1167,Z1167⟩,⟨(R u37 Z1973 37),Z6186,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2779 u38 38),Z7140,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z705,Z3756,Z705,Z705⟩,⟨Z1352,Z5243,Z1352,Z1352⟩,⟨(R u101 Z2310 101),Z6674,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2896,Z7385,Z2896,Z2896⟩⟩,⟨⟨(R Z802 u8 8),(R Z4734 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1508,Z5568,Z1508,Z1508⟩,⟨Z2443,(R (R Z6788 u4 4) u68 68),Z2443,Z2443⟩,⟨(R u121 Z3137 121),(R Z7775 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3193,(R Z7815 u104 104),(R u1 Z11 1)⟩,⟨Z825,(R Z4760 u8 8),Z825,Z825⟩,⟨Z1532,Z5725,Z1532,Z1532⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6825 u4 4) u68 68),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z382,Z3300,Z382,Z382⟩,⟨(R u85 Z1077 85),(R Z4883 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1657,(R (R Z6005 u4 4) u68 68),Z1657,Z1657⟩,⟨(R u36 Z2663 36),Z6948,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z618,Z3566,Z618,Z618⟩,⟨Z1203,Z5081,Z1203,Z1203⟩,⟨(R u44 Z2130 44),(R Z6320 u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2827,Z7188,Z2827,Z2827⟩⟩,⟨⟨Z726,Z3835,Z726,Z726⟩,⟨(R u91 Z1392 91),Z5393,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2361,(R (R Z6732 u4 4) u68 68),Z2361,Z2361⟩,⟨(R u121 Z2940 121),Z7482,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3210,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z904,(R Z4786 u8 8),Z904,Z904⟩,⟨Z1552,Z5820,Z1552,Z1552⟩,⟨(R u98 Z2570 98),(R (R Z6853 u4 4) u68 68),(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨(R u65 Z443 65),Z3316,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1113,Z4914,Z1113,Z1113⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z6026 u4 4) u68 68),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2698 u100 100),(R Z7013 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z671,Z3616,Z671,Z671⟩,⟨Z1241,Z5126,Z1241,Z1241⟩,⟨Z2222,(R Z6463 u104 104),Z2222,Z2222⟩,⟨Z2858,(R Z7266 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z759,Z3882,Z759,Z759⟩,⟨(R u91 Z1426 91),Z5439,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2403,(R (R Z6752 u4 4) u68 68),Z2403,Z2403⟩,⟨(R u121 Z2979 121),Z7552,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3263,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z933,(R Z4809 u8 8),Z933,Z933⟩,⟨(R u91 Z1592 91),Z5871,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,(R (R Z6876 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨Z499,Z3412,Z499,Z499⟩,⟨Z1134,Z4980,Z1134,Z1134⟩,⟨(R u101 Z1896 101),Z6094,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2754,Z7073,Z2754,Z2754⟩⟩,⟨⟨Z687,Z3694,Z687,Z687⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5188,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6596,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z2874,Z7344,Z2874,Z2874⟩⟩,⟨⟨Z778,Z4181,Z778,Z778⟩,⟨Z1483,Z5493,Z1483,Z1483⟩,⟨Z2431,(R (R Z6773 u4 4) u68 68),Z2431,Z2431⟩,⟨(R Z3099 u108 108),Z7683,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨Z300,Z3279,Z300,Z300⟩,⟨Z1019,(R Z4837 u8 8),Z1019,Z1019⟩,⟨Z1640,(R (R Z5976 u4 4) u68 68),Z1640,Z1640⟩,⟨Z2647,Z6905,Z2647,Z2647⟩⟩,⟨⟨(R u91 Z554 91),Z3475,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1176 85),Z5038,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1997 101),(R Z6204 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2792,Z7144,Z2792,Z2792⟩⟩,⟨⟨Z709,Z3786,Z709,Z709⟩,⟨Z1357,Z5293,Z1357,Z1357⟩,⟨(R u101 Z2317 101),(R (R Z6713 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z2906 u104 104),Z7409,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z806,(R Z4738 u8 8),Z806,Z806⟩,⟨Z1512,Z5594,Z1512,Z1512⟩,⟨(R u44 Z2447 44),(R (R Z6792 u4 4) u68 68),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u121 Z3144 121),Z7788,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3198,Z7849,(R u1 Z17 1)⟩,⟨Z829,(R Z4766 u8 8),Z829,Z829⟩,⟨Z1536,Z5736,Z1536,Z1536⟩,⟨(R u121 Z2516 121),(R (R Z6830 u4 4) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z3304,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4888 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6010 u4 4) u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u36 Z2667 36),Z6971,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z642,Z3575,Z642,Z642⟩,⟨Z1219,Z5089,Z1219,Z1219⟩,⟨(R u98 Z2160 98),Z6354,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2837,(R Z7207 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z732,Z3854,Z732,Z732⟩,⟨(R u27 Z1396 27),Z5403,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,(R (R Z6737 u4 4) u68 68),Z2368,Z2368⟩,⟨(R u121 Z2944 121),(R Z7504 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3233,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R Z4793 u8 8),Z909,Z909⟩,⟨(R u27 Z1564 27),Z5847,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2577 98),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z459,Z3372,Z459,Z459⟩,⟨(R u85 Z1122 85),Z4933,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u36 Z1824 36),Z6038,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u37 Z2706 37),Z7028,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z675,Z3644,Z675,Z675⟩,⟨Z1248,Z5141,Z1248,Z1248⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6478,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2862,(R Z7270 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z764,Z3891,Z764,Z764⟩,⟨(R u91 Z1430 91),Z5457,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,(R (R Z6758 u4 4) u68 68),Z2407,Z2407⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7640,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨Z247,Z3267,Z247,Z247⟩,⟨(R u27 Z945 27),(R Z4813 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,(R (R Z5956 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2621,(R (R Z6880 u4 4) u68 68),Z2621,Z2621⟩⟩,⟨⟨Z506,Z3441,Z506,Z506⟩,⟨Z1138,Z4988,Z1138,Z1138⟩,⟨(R u37 Z1959 37),Z6122,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2764,Z7107,Z2764,Z2764⟩⟩,⟨⟨Z691,Z3742,Z691,Z691⟩,⟨Z1325,Z5192,Z1325,Z1325⟩,⟨(R u44 Z2246 44),(R Z6614 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2878,Z7365,Z2878,Z2878⟩⟩,⟨⟨Z784,Z4299,Z784,Z784⟩,⟨Z1500,Z5505,Z1500,Z1500⟩,⟨Z2435,(R (R Z6777 u4 4) u68 68),Z2435,Z2435⟩,⟨(R Z3103 u108 108),Z7703,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3284,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1030,(R Z4846 u8 8),Z1030,Z1030⟩,⟨Z1644,(R (R Z5984 u4 4) u68 68),Z1644,Z1644⟩,⟨Z2651,Z6913,Z2651,Z2651⟩⟩,⟨⟨Z560,Z3496,Z560,Z560⟩,⟨Z1182,Z5047,Z1182,Z1182⟩,⟨(R Z2009 u104 104),Z6222,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z2802 u102 102),(R Z7149 u104 104),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z713,Z3810,Z713,Z713⟩,⟨(R u91 Z1379 91),Z5320,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,(R (R Z6717 u4 4) u68 68),Z2329,Z2329⟩,⟨(R Z2911 u104 104),Z7438,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z811,(R Z4743 u8 8),Z811,Z811⟩,⟨Z1516,Z5603,Z1516,Z1516⟩,⟨Z2451,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2451,Z2451⟩,⟨Z3160,(R Z7803 u104 104),Z3160,Z3160⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3174,(R Z7808 u104 104),(R u1 Z4 1)⟩,⟨Z817,(R Z4748 u8 8),Z817,Z817⟩,⟨Z1523,Z5636,Z1523,Z1523⟩,⟨Z2464,(R (R Z6804 u4 4) u68 68),Z2464,Z2464⟩⟩,⟨⟨Z336,Z3291,Z336,Z336⟩,⟨(R Z1039 u68 68),(R Z4856 u8 8),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1649,(R (R Z5994 u4 4) u68 68),Z1649,Z1649⟩,⟨Z2656,(R Z6924 u104 104),Z2656,Z2656⟩⟩,⟨⟨Z592,Z3545,Z592,Z592⟩,⟨(R u85 Z1188 85),Z5060,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2096 121),Z6270,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2808,Z7167,Z2808,Z2808⟩⟩,⟨⟨Z718,Z3817,Z718,Z718⟩,⟨(R u91 Z1384 91),Z5348,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2351 u38 38),(R (R Z6725 u4 4) u68 68),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2933 121),(R Z7465 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3203,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4772 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1543,Z5750,Z1543,Z1543⟩,⟨(R Z2537 u97 97),(R (R Z6836 u4 4) u68 68),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u1 Z411 1),Z3309,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1106,(R Z4901 u8 8),Z1106,Z1106⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R Z6016 u4 4) u68 68),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2680,Z6988,Z2680,Z2680⟩⟩,⟨⟨Z656,Z3599,Z656,Z656⟩,⟨Z1230,Z5100,Z1230,Z1230⟩,⟨(R u44 Z2175 44),Z6378,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2850,Z7235,Z2850,Z2850⟩⟩,⟨⟨Z749,Z3866,Z749,Z749⟩,⟨(R u27 Z1401 27),Z5412,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2379 u102 102),(R (R Z6744 u4 4) u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z2953 57),Z7520,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3246,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,(R Z4800 u8 8),Z922,Z922⟩,⟨(R u27 Z1572 27),Z5852,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2582,(R (R Z6869 u4 4) u68 68),Z2582,Z2582⟩⟩,⟨⟨Z482,Z3380,Z482,Z482⟩,⟨(R u85 Z1127 85),Z4957,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1880 37),Z6058,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7050,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z680,Z3663,Z680,Z680⟩,⟨Z1253,Z5174,Z1253,Z1253⟩,⟨(R u44 Z2233 44),Z6518,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2867,Z7301,Z2867,Z2867⟩⟩,⟨⟨Z771,(R Z4035 u8 8),Z771,Z771⟩,⟨(R Z1469 u21 21),Z5477,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2418,(R (R Z6763 u4 4) u68 68),Z2418,Z2418⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7663 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z285,Z3272,Z285,Z285⟩,⟨(R u91 Z977 91),(R Z4823 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1626,(R (R Z5965 u4 4) u68 68),Z1626,Z1626⟩,⟨Z2632,Z6892,Z2632,Z2632⟩⟩,⟨⟨Z511,Z3460,Z511,Z511⟩,⟨Z1148,Z5021,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z6154,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2776 u38 38),Z7115,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z702,Z3749,Z702,Z702⟩,⟨Z1347,Z5215,Z1347,Z1347⟩,⟨Z2299,(R Z6624 u104 104),Z2299,Z2299⟩,⟨Z2890,(R Z7373 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R Z799 u8 8),Z4659,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1505,Z5539,Z1505,Z1505⟩,⟨(R u44 Z2440 44),(R (R Z6784 u4 4) u68 68),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u57 Z3118 57),(R Z7770 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3186,(R Z7812 u104 104),(R u1 Z8 1)⟩,⟨Z821,(R Z4755 u8 8),Z821,Z821⟩,⟨Z1527,Z5661,Z1527,Z1527⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z6821 u4 4) u68 68) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R Z350 u69 69),Z3297,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1070 85),(R Z4873 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1653,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1653,Z1653⟩,⟨Z2660,Z6935,Z2660,Z2660⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3551,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1194,Z5073,Z1194,Z1194⟩,⟨(R u121 Z2109 121),Z6286,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2817,(R Z7180 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z722,Z3824,Z722,Z722⟩,⟨(R u91 Z1389 91),Z5369,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2356,(R (R Z6729 u4 4) u68 68),Z2356,Z2356⟩,⟨(R u121 Z2937 121),Z7476,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨Z35,Z3207,Z35,Z35⟩,⟨Z896,(R Z4781 u8 8),Z896,Z896⟩,⟨Z1548,Z5793,Z1548,Z1548⟩,⟨Z2554,(R (R Z6850 u4 4) u68 68),Z2554,Z2554⟩⟩,⟨⟨(R u65 Z434 65),Z3313,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1110,Z4908,Z1110,Z1110⟩,⟨Z1811,(R (R Z6022 u4 4) u68 68),Z1811,Z1811⟩,⟨Z2695,(R Z7010 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R Z668 u69 69),Z3613,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1236,Z5116,Z1236,Z1236⟩,⟨(R Z2219 u108 108),Z6458,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2855,Z7260,Z2855,Z2855⟩⟩,⟨⟨Z754,Z3879,Z754,Z754⟩,⟨(R u91 Z1423 91),Z5432,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,(R (R Z6748 u4 4) u68 68),Z2389,Z2389⟩,⟨(R u121 Z2976 121),(R Z7541 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3259,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z930,(R Z4805 u8 8),Z930,Z930⟩,⟨(R u91 Z1586 91),Z5863,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2586 98),(R (R Z6873 u4 4) u68 68),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z489,Z3386,Z489,Z489⟩,⟨(R u85 Z1131 85),Z4964,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1885 37),Z6078,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7064,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z684,Z3689,Z684,Z684⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5179,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6572 u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2871,(R Z7335 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z775,Z4123,Z775,Z775⟩,⟨Z1477,Z5490,Z1477,Z1477⟩,⟨Z2427,(R (R Z6768 u4 4) u68 68),Z2427,Z2427⟩,⟨Z3074,Z7678,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z3276,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z990,(R Z4827 u8 8),Z990,Z990⟩,⟨Z1631,(R (R Z5972 u4 4) u68 68),Z1631,Z1631⟩,⟨Z2644,Z6901,Z2644,Z2644⟩⟩,⟨⟨(R u91 Z546 91),Z3470,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1168,Z5032,Z1168,Z1168⟩,⟨(R u37 Z1974 37),Z6190,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2781,Z7141,Z2781,Z2781⟩⟩,⟨⟨Z706,Z3757,Z706,Z706⟩,⟨Z1354,Z5254,Z1354,Z1354⟩,⟨(R u101 Z2311 101),Z6678,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2898,Z7389,Z2898,Z2898⟩⟩,⟨⟨(R Z803 u8 8),(R Z4735 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1509,Z5569,Z1509,Z1509⟩,⟨Z2444,(R (R Z6789 u4 4) u68 68),Z2444,Z2444⟩,⟨(R u121 Z3138 121),Z7782,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3194,Z7835,(R u1 Z12 1)⟩,⟨Z826,(R Z4761 u8 8),Z826,Z826⟩,⟨Z1533,Z5727,Z1533,Z1533⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6826 u4 4) u68 68),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z387,Z3301,Z387,Z387⟩,⟨(R u85 Z1079 85),(R Z4884 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1658,(R (R Z6006 u4 4) u68 68),Z1658,Z1658⟩,⟨(R u36 Z2664 36),(R Z6951 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z621,Z3570,Z621,Z621⟩,⟨Z1206,Z5082,Z1206,Z1206⟩,⟨(R u98 Z2148 98),Z6326,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2829,Z7191,Z2829,Z2829⟩⟩,⟨⟨Z727,Z3839,Z727,Z727⟩,⟨(R u91 Z1393 91),Z5398,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2362,(R (R Z6733 u4 4) u68 68),Z2362,Z2362⟩,⟨(R u121 Z2941 121),Z7486,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3211,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z905,(R Z4787 u8 8),Z905,Z905⟩,⟨(R u27 Z1558 27),Z5821,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2571,(R (R Z6854 u4 4) u68 68),Z2571,Z2571⟩⟩,⟨⟨(R u65 Z447 65),Z3317,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1114,Z4917,Z1114,Z1114⟩,⟨(R (R Z1815 u97 97) u100 100),Z6030,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2699 u100 100),(R Z7014 u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z672,Z3617,Z672,Z672⟩,⟨Z1243,Z5127,Z1243,Z1243⟩,⟨(R u44 Z2224 44),(R Z6464 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2859,(R Z7267 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z760,Z3883,Z760,Z760⟩,⟨(R u91 Z1427 91),Z5441,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,(R (R Z6753 u4 4) u68 68),Z2404,Z2404⟩,⟨(R u121 Z2980 121),Z7555,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3264,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z934,(R Z4810 u8 8),Z934,Z934⟩,⟨(R u91 Z1596 91),Z5872,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,(R (R Z6877 u4 4) u68 68),Z2600,Z2600⟩⟩,⟨⟨Z500,Z3413,Z500,Z500⟩,⟨Z1135,Z4982,Z1135,Z1135⟩,⟨(R u101 Z1901 101),Z6102,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2755,(R Z7074 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z688,Z3696,Z688,Z688⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5189,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6605 u104 104),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z2875,Z7347,Z2875,Z2875⟩⟩,⟨⟨Z780,Z4183,Z780,Z780⟩,⟨(R u85 Z1487 85),Z5502,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2432,(R (R Z6774 u4 4) u68 68),Z2432,Z2432⟩,⟨Z3100,Z7700,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3281,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1022,(R Z4838 u8 8),Z1022,Z1022⟩,⟨Z1641,(R (R Z5981 u4 4) u68 68),Z1641,Z1641⟩,⟨Z2648,Z6906,Z2648,Z2648⟩⟩,⟨⟨(R u91 Z555 91),Z3489,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1177 85),Z5039,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1998 101),Z6210,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2794,(R Z7146 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z710,Z3787,Z710,Z710⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨(R u101 Z2320 101),(R (R Z6714 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z2908 u104 104),(R Z7426 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z807,(R Z4739 u8 8),Z807,Z807⟩,⟨Z1513,Z5596,Z1513,Z1513⟩,⟨(R u44 Z2448 44),(R (R Z6794 u4 4) u68 68),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u121 Z3150 121),Z7789,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3199,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z830,(R Z4767 u8 8),Z830,Z830⟩,⟨Z1538,Z5737,Z1538,Z1538⟩,⟨(R u121 Z2519 121),(R (R (R Z6831 u4 4) u68 68) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z403 u104 104),Z3305,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4894 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u98 Z1758 98),(R (R Z6012 u4 4) u68 68),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2674,(R Z6974 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z643,Z3577,Z643,Z643⟩,⟨(R Z1222 u8 8),Z5090,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u98 Z2161 98),Z6358,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2839,Z7213,Z2839,Z2839⟩⟩,⟨⟨Z733,Z3858,Z733,Z733⟩,⟨(R u27 Z1397 27),Z5404,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2371,(R (R Z6739 u4 4) u68 68),Z2371,Z2371⟩,⟨(R u121 Z2945 121),Z7509,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3234,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z913,(R Z4794 u8 8),Z913,Z913⟩,⟨(R u27 Z1565 27),Z5848,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2578,(R (R (R Z6859 u4 4) u68 68) u104 104),Z2578,Z2578⟩⟩,⟨⟨Z471,Z3373,Z471,Z471⟩,⟨(R u85 Z1123 85),Z4945,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6040,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u37 Z2708 37),Z7029,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z676,Z3645,Z676,Z676⟩,⟨Z1249,Z5144,Z1249,Z1249⟩,⟨(R u44 Z2229 44),Z6482,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2863,Z7284,Z2863,Z2863⟩⟩,⟨⟨Z765,(R Z3979 u8 8),Z765,Z765⟩,⟨Z1446,Z5460,Z1446,Z1446⟩,⟨Z2409,(R (R Z6759 u4 4) u68 68),Z2409,Z2409⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7656,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3268,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z954 27),(R Z4814 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1618,(R (R Z5958 u4 4) u68 68),Z1618,Z1618⟩,⟨Z2623,(R (R Z6881 u4 4) u68 68),Z2623,Z2623⟩⟩,⟨⟨Z507,Z3443,Z507,Z507⟩,⟨Z1139,Z4989,Z1139,Z1139⟩,⟨(R u37 Z1960 37),Z6124,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2766,(R Z7110 u104 104),Z2766,Z2766⟩⟩,⟨⟨Z698,Z3743,Z698,Z698⟩,⟨Z1329,Z5201,Z1329,Z1329⟩,⟨Z2276,(R Z6616 u104 104),Z2276,Z2276⟩,⟨Z2879,Z7366,Z2879,Z2879⟩⟩,⟨⟨Z787,Z4343,Z787,Z787⟩,⟨Z1501,Z5507,Z1501,Z1501⟩,⟨(R u44 Z2436 44),(R (R Z6778 u4 4) u68 68),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u57 Z3106 57),Z7720,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z326,Z3285,Z326,Z326⟩,⟨Z1033,(R Z4852 u8 8),Z1033,Z1033⟩,⟨Z1645,(R (R Z5985 u4 4) u68 68),Z1645,Z1645⟩,⟨Z2652,Z6914,Z2652,Z2652⟩⟩,⟨⟨Z565,Z3531,Z565,Z565⟩,⟨Z1183,Z5051,Z1183,Z1183⟩,⟨(R u36 Z2016 36),Z6226,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R Z2803 u102 102),(R Z7150 u104 104),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z714,Z3811,Z714,Z714⟩,⟨(R u91 Z1380 91),Z5323,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2333,(R (R Z6719 u4 4) u68 68),Z2333,Z2333⟩,⟨(R u57 Z2929 57),Z7442,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z812,(R Z4744 u8 8),Z812,Z812⟩,⟨Z1517,Z5604,Z1517,Z1517⟩,⟨(R u44 Z2452 44),(R (R Z6800 u4 4) u68 68),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3166,(R Z7804 u104 104),Z3166,Z3166⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3175,(R Z7809 u104 104),(R u1 Z5 1)⟩,⟨Z818,(R Z4750 u8 8),Z818,Z818⟩,⟨Z1524,Z5637,Z1524,Z1524⟩,⟨Z2465,(R (R Z6805 u4 4) u68 68),Z2465,Z2465⟩⟩,⟨⟨(R Z347 u69 69),Z3292,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1040 u68 68),(R Z4857 u8 8),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1650,(R (R Z5995 u4 4) u68 68),Z1650,Z1650⟩,⟨(R u36 Z2657 36),Z6926,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z603,Z3546,Z603,Z603⟩,⟨(R u85 Z1189 85),Z5061,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2100 121),Z6274,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2810,Z7173,Z2810,Z2810⟩⟩,⟨⟨Z719,Z3818,Z719,Z719⟩,⟨(R u91 Z1385 91),Z5349,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2353 u38 38),(R (R Z6726 u4 4) u68 68),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2934 121),(R Z7466 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4773 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1544,Z5751,Z1544,Z1544⟩,⟨Z2541,(R (R Z6837 u4 4) u68 68),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z415 1),Z3310,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1107,(R Z4902 u8 8),Z1107,Z1107⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6018 u4 4) u68 68),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2684,Z6990,Z2684,Z2684⟩⟩,⟨⟨Z660,Z3602,Z660,Z660⟩,⟨Z1233,Z5106,Z1233,Z1233⟩,⟨Z2207,Z6382,Z2207,Z2207⟩,⟨Z2852,Z7239,Z2852,Z2852⟩⟩,⟨⟨Z751,Z3868,Z751,Z751⟩,⟨(R u27 Z1402 27),Z5413,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2380 u102 102),(R (R Z6745 u4 4) u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2973 121),(R Z7531 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3247,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z925,(R Z4801 u8 8),Z925,Z925⟩,⟨(R u91 Z1580 91),Z5853,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u98 Z2583 98),(R (R Z6870 u4 4) u68 68),(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨Z484,Z3382,Z484,Z484⟩,⟨(R u85 Z1128 85),Z4959,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1881 37),Z6066,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2738 101),Z7056,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z681,Z3666,Z681,Z681⟩,⟨Z1254,Z5175,Z1254,Z1254⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6522,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z2868,Z7304,Z2868,Z2868⟩⟩,⟨⟨Z772,Z4093,Z772,Z772⟩,⟨Z1470,Z5478,Z1470,Z1470⟩,⟨Z2420,(R (R Z6764 u4 4) u68 68),Z2420,Z2420⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7664 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨Z287,Z3273,Z287,Z287⟩,⟨(R u91 Z979 91),(R Z4824 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1627,(R (R Z5966 u4 4) u68 68),Z1627,Z1627⟩,⟨Z2639,(R Z6893 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u27 Z531 27),Z3463,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1154,Z5022,Z1154,Z1154⟩,⟨(R u37 Z1971 37),Z6158,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2777 u38 38),Z7119,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z703,Z3750,Z703,Z703⟩,⟨Z1350,Z5218,Z1350,Z1350⟩,⟨(R u101 Z2304 101),Z6653,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2892,(R Z7374 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z800,Z4719,Z800,Z800⟩,⟨Z1506,Z5559,Z1506,Z1506⟩,⟨(R u44 Z2441 44),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u121 Z3132 121),(R Z7772 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3187,(R Z7813 u104 104),(R u1 Z9 1)⟩,⟨Z823,(R Z4756 u8 8),Z823,Z823⟩,⟨Z1530,Z5689,Z1530,Z1530⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6823 u4 4) u68 68),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R Z352 u69 69),Z3298,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1072 85),(R Z4876 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1654,(R (R (R Z5999 u4 4) u68 68) u104 104),Z1654,Z1654⟩,⟨(R u36 Z2661 36),(R Z6938 u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3563,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1199,Z5075,Z1199,Z1199⟩,⟨(R Z2112 u97 97),Z6314,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2821,Z7182,Z2821,Z2821⟩⟩,⟨⟨Z723,Z3825,Z723,Z723⟩,⟨(R u91 Z1390 91),Z5386,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2358,(R (R Z6730 u4 4) u68 68),Z2358,Z2358⟩,⟨(R u121 Z2938 121),Z7478,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3208,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z898,(R Z4784 u8 8),Z898,Z898⟩,⟨Z1549,Z5799,Z1549,Z1549⟩,⟨(R Z2565 u34 34),(R (R Z6851 u4 4) u68 68),(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R u65 Z437 65),Z3314,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1111,Z4910,Z1111,Z1111⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6023 u4 4) u68 68),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R Z2696 u100 100),(R Z7011 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z669 u69 69),Z3614,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1237,Z5119,Z1237,Z1237⟩,⟨(R Z2220 u108 108),(R Z6461 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2856,Z7261,Z2856,Z2856⟩⟩,⟨⟨Z755,Z3880,Z755,Z755⟩,⟨(R u91 Z1424 91),Z5434,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R (R Z6749 u4 4) u68 68),Z2392,Z2392⟩,⟨(R u121 Z2977 121),(R Z7543 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3260,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z931,(R Z4806 u8 8),Z931,Z931⟩,⟨(R u91 Z1590 91),Z5869,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2587 98),(R (R Z6874 u4 4) u68 68),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z491,Z3388,Z491,Z491⟩,⟨Z1132,Z4965,Z1132,Z1132⟩,⟨(R (R u37 Z1888 37) u38 38),Z6082,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7065,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z685,Z3690,Z685,Z685⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5180,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6582,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2872,Z7339,Z2872,Z2872⟩⟩,⟨⟨Z776,Z4131,Z776,Z776⟩,⟨(R u85 Z1481 85),Z5491,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2429,(R (R Z6770 u4 4) u68 68),Z2429,Z2429⟩,⟨Z3089,Z7679,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z3277,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1002,(R Z4831 u8 8),Z1002,Z1002⟩,⟨Z1634,(R (R Z5973 u4 4) u68 68),Z1634,Z1634⟩,⟨Z2645,Z6902,Z2645,Z2645⟩⟩,⟨⟨(R u91 Z548 91),Z3471,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1174 u21 21),Z5033,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1995 101),Z6198,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2784,Z7142,Z2784,Z2784⟩⟩,⟨⟨Z707,Z3763,Z707,Z707⟩,⟨Z1355,Z5261,Z1355,Z1355⟩,⟨(R u101 Z2313 101),Z6694,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2900,Z7392,Z2900,Z2900⟩⟩,⟨⟨Z804,(R Z4736 u8 8),Z804,Z804⟩,⟨Z1510,Z5587,Z1510,Z1510⟩,⟨Z2445,(R (R Z6790 u4 4) u68 68),Z2445,Z2445⟩,⟨(R u121 Z3142 121),Z7785,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3195,Z7836,(R u1 Z15 1)⟩,⟨Z827,(R Z4764 u8 8),Z827,Z827⟩,⟨Z1534,Z5734,Z1534,Z1534⟩,⟨Z2488,(R (R Z6827 u4 4) u68 68),Z2488,Z2488⟩⟩,⟨⟨Z393,Z3302,Z393,Z393⟩,⟨(R u85 Z1083 85),(R Z4885 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6008 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2665,Z6954,Z2665,Z2665⟩⟩,⟨⟨Z639,Z3572,Z639,Z639⟩,⟨Z1210,Z5084,Z1210,Z1210⟩,⟨Z2150,Z6330,Z2150,Z2150⟩,⟨Z2830,(R Z7194 u104 104),Z2830,Z2830⟩⟩,⟨⟨Z728,Z3840,Z728,Z728⟩,⟨Z1394,Z5399,Z1394,Z1394⟩,⟨Z2365,(R (R Z6734 u4 4) u68 68),Z2365,Z2365⟩,⟨(R u121 Z2942 121),Z7487,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3214,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z906,(R Z4788 u8 8),Z906,Z906⟩,⟨(R u27 Z1559 27),Z5829,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2573 98),(R (R Z6855 u4 4) u68 68),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u65 Z450 65),Z3321,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1115,Z4922,Z1115,Z1115⟩,⟨(R Z1817 u97 97),Z6034,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2700,Z7022,Z2700,Z2700⟩⟩,⟨⟨Z673,Z3620,Z673,Z673⟩,⟨Z1244,Z5134,Z1244,Z1244⟩,⟨(R u44 Z2226 44),Z6474,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2860,(R Z7268 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z761,Z3886,Z761,Z761⟩,⟨(R u91 Z1428 91),Z5443,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2405,(R (R Z6755 u4 4) u68 68),Z2405,Z2405⟩,⟨(R u121 Z2981 121),Z7559,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3265,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z935,(R Z4811 u8 8),Z935,Z935⟩,⟨(R u91 Z1597 91),(R (R Z5953 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2616,(R (R Z6878 u4 4) u68 68),Z2616,Z2616⟩⟩,⟨⟨Z501,Z3415,Z501,Z501⟩,⟨Z1136,Z4984,Z1136,Z1136⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6110,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2757,(R Z7087 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z689,Z3727,Z689,Z689⟩,⟨Z1307,Z5190,Z1307,Z1307⟩,⟨(R u44 Z2242 44),(R Z6607 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2876,Z7350,Z2876,Z2876⟩⟩,⟨⟨Z781,Z4239,Z781,Z781⟩,⟨(R u85 Z1493 85),Z5503,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2433,(R (R Z6775 u4 4) u68 68),Z2433,Z2433⟩,⟨(R Z3101 u108 108),Z7701,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3282,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1026,(R Z4842 u8 8),Z1026,Z1026⟩,⟨Z1642,(R (R Z5982 u4 4) u68 68),Z1642,Z1642⟩,⟨Z2649,(R Z6909 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z557 91),Z3491,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1178 85),Z5040,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1999 101),Z6214,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2797,(R Z7147 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z711,Z3789,Z711,Z711⟩,⟨(R u27 Z1377 27),Z5308,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),(R (R Z6715 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z2909 u104 104),Z7428,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z808,(R Z4740 u8 8),Z808,Z808⟩,⟨Z1514,Z5600,Z1514,Z1514⟩,⟨Z2449,(R (R Z6795 u4 4) u68 68),Z2449,Z2449⟩,⟨Z3155,Z7792,Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3200,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z859 65),(R Z4768 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1539,Z5747,Z1539,Z1539⟩,⟨(R u121 Z2523 121),(R (R Z6833 u4 4) u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z3306,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4898 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R Z6013 u4 4) u68 68),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2675,Z6977,Z2675,Z2675⟩⟩,⟨⟨Z647,Z3589,Z647,Z647⟩,⟨(R Z1224 u8 8),Z5091,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u98 Z2163 98),Z6366,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2841,(R Z7230 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z739,Z3859,Z739,Z739⟩,⟨(R u27 Z1398 27),Z5405,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2374,Z2374⟩,⟨(R u57 Z2947 57),Z7513,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3239,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z916,(R Z4795 u8 8),Z916,Z916⟩,⟨(R u27 Z1566 27),Z5849,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2579 98),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u98 Z2579 98),(R u98 Z2579 98)⟩⟩,⟨⟨Z475,Z3375,Z475,Z475⟩,⟨(R u85 Z1124 85),Z4948,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6042,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u101 Z2729 101),Z7041,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z677,Z3651,Z677,Z677⟩,⟨Z1250,Z5145,Z1250,Z1250⟩,⟨(R u44 Z2230 44),Z6500,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2864,Z7287,Z2864,Z2864⟩⟩,⟨⟨Z766,(R Z4021 u8 8),Z766,Z766⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨Z2412,(R (R Z6760 u4 4) u68 68),Z2412,Z2412⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7657,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3269,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z967 91),(R Z4815 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1620,(R (R Z5960 u4 4) u68 68),Z1620,Z1620⟩,⟨Z2626,(R (R Z6882 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨Z508,Z3445,Z508,Z508⟩,⟨Z1140,Z4995,Z1140,Z1140⟩,⟨(R u37 Z1961 37),Z6136,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2768,Z7112,Z2768,Z2768⟩⟩,⟨⟨Z699,Z3745,Z699,Z699⟩,⟨Z1330,Z5204,Z1330,Z1330⟩,⟨(R u37 Z2278 37),(R Z6617 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2886,Z7367,Z2886,Z2886⟩⟩,⟨⟨Z789,Z4363,Z789,Z789⟩,⟨Z1502,Z5508,Z1502,Z1502⟩,⟨Z2437,(R (R Z6779 u4 4) u68 68),Z2437,Z2437⟩,⟨(R u57 Z3111 57),Z7721,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨Z331,Z3288,Z331,Z331⟩,⟨(R Z1036 u68 68),(R Z4853 u8 8),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1646,(R (R Z5986 u4 4) u68 68),Z1646,Z1646⟩,⟨(R u36 Z2653 36),Z6917,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u44 Z569 44),Z3536,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1184,Z5052,Z1184,Z1184⟩,⟨(R u36 Z2028 36),Z6246,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R Z2804 u102 102),(R Z7151 u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z715,Z3813,Z715,Z715⟩,⟨(R u91 Z1381 91),Z5324,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2339,(R (R Z6720 u4 4) u68 68),Z2339,Z2339⟩,⟨(R u121 Z2930 121),(R Z7462 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z813,(R Z4745 u8 8),Z813,Z813⟩,⟨Z1518,Z5606,Z1518,Z1518⟩,⟨(R u44 Z2453 44),(R (R Z6801 u4 4) u68 68),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3169,(R Z7805 u104 104),Z3169,Z3169⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3178,(R Z7810 u104 104),(R u1 Z6 1)⟩,⟨Z819,(R Z4752 u8 8),Z819,Z819⟩,⟨Z1525,Z5648,Z1525,Z1525⟩,⟨Z2471,(R (R Z6818 u4 4) u68 68),Z2471,Z2471⟩⟩,⟨⟨(R Z348 u69 69),Z3294,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1041 u68 68),(R Z4858 u8 8),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1651,(R (R Z5996 u4 4) u68 68),Z1651,Z1651⟩,⟨Z2658,Z6928,Z2658,Z2658⟩⟩,⟨⟨(R Z612 u68 68),Z3548,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u85 Z1190 85),Z5066,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2102 121),Z6278,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2811,Z7176,Z2811,Z2811⟩⟩,⟨⟨Z720,Z3820,Z720,Z720⟩,⟨(R u91 Z1387 91),Z5359,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u38 38),(R (R Z6727 u4 4) u68 68),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2935 121),(R Z7467 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3205,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R Z4777 u8 8),Z883,Z883⟩,⟨Z1545,Z5752,Z1545,Z1545⟩,⟨Z2548,(R (R Z6838 u4 4) u68 68),Z2548,Z2548⟩⟩,⟨⟨(R u1 Z417 1),Z3311,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1108,(R Z4903 u8 8),Z1108,Z1108⟩,⟨Z1765,(R (R Z6020 u4 4) u68 68),Z1765,Z1765⟩,⟨Z2686,(R Z7001 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R Z665 u69 69),Z3603,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1234,Z5108,Z1234,Z1234⟩,⟨Z2214,Z6390,Z2214,Z2214⟩,⟨Z2853,Z7242,Z2853,Z2853⟩⟩,⟨⟨Z752,Z3874,Z752,Z752⟩,⟨(R u91 Z1421 91),Z5414,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u102 102),(R (R Z6746 u4 4) u68 68),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2974 121),Z7536,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3251,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,(R Z4802 u8 8),Z927,Z927⟩,⟨(R u91 Z1584 91),Z5854,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u98 Z2584 98),(R (R Z6871 u4 4) u68 68),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z485,Z3384,Z485,Z485⟩,⟨(R u85 Z1129 85),Z4962,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1882 37),(R Z6070 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2740 101),Z7059,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z682,Z3668,Z682,Z682⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5176,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2235 44),Z6526,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2869,Z7311,Z2869,Z2869⟩⟩,⟨⟨Z773,Z4095,Z773,Z773⟩,⟨(R u85 Z1475 85),Z5481,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2421,(R (R Z6765 u4 4) u68 68),Z2421,Z2421⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7665 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨Z290,Z3274,Z290,Z290⟩,⟨(R u91 Z980 91),(R Z4825 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1628,(R (R Z5968 u4 4) u68 68),Z1628,Z1628⟩,⟨Z2641,Z6897,Z2641,Z2641⟩⟩,⟨⟨(R u91 Z541 91),Z3465,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1158,Z5026,Z1158,Z1158⟩,⟨(R u37 Z1972 37),Z6170,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2778 u38 38),Z7139,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z704,Z3752,Z704,Z704⟩,⟨Z1351,Z5219,Z1351,Z1351⟩,⟨(R u101 Z2307 101),Z6654,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2894,(R Z7375 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R Z801 u8 8),(R Z4733 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1507,Z5563,Z1507,Z1507⟩,⟨(R u44 Z2442 44),(R (R Z6787 u4 4) u68 68),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u121 Z3136 121),(R Z7774 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3192,(R Z7814 u104 104),(R u1 Z10 1)⟩,⟨Z824,(R Z4757 u8 8),Z824,Z824⟩,⟨Z1531,Z5703,Z1531,Z1531⟩,⟨(R Z2485 u104 104),(R (R Z6824 u4 4) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z381,Z3299,Z381,Z381⟩,⟨(R u85 Z1073 85),(R Z4879 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1656,(R (R (R Z6000 u4 4) u68 68) u104 104),Z1656,Z1656⟩,⟨Z2662,Z6940,Z2662,Z2662⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3564,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1201,Z5077,Z1201,Z1201⟩,⟨Z2117,(R Z6318 u104 104),Z2117,Z2117⟩,⟨Z2824,Z7185,Z2824,Z2824⟩⟩,⟨⟨Z724,Z3830,Z724,Z724⟩,⟨(R u91 Z1391 91),Z5392,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2359,(R (R Z6731 u4 4) u68 68),Z2359,Z2359⟩,⟨(R u121 Z2939 121),Z7480,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3209,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z901,(R Z4785 u8 8),Z901,Z901⟩,⟨Z1550,Z5813,Z1550,Z1550⟩,⟨Z2568,(R (R Z6852 u4 4) u68 68),Z2568,Z2568⟩⟩,⟨⟨(R u65 Z441 65),Z3315,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1112,Z4913,Z1112,Z1112⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6024 u4 4) u68 68),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2697 u100 100),(R Z7012 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z670 u69 69),Z3615,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1239,Z5123,Z1239,Z1239⟩,⟨(R Z2221 u108 108),(R Z6462 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2857,Z7263,Z2857,Z2857⟩⟩,⟨⟨Z758,Z3881,Z758,Z758⟩,⟨(R u91 Z1425 91),Z5436,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2398,(R (R Z6750 u4 4) u68 68),Z2398,Z2398⟩,⟨(R u121 Z2978 121),(R Z7544 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3262,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z932,(R Z4808 u8 8),Z932,Z932⟩,⟨(R u91 Z1591 91),Z5870,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2589,(R (R Z6875 u4 4) u68 68),Z2589,Z2589⟩⟩,⟨⟨Z498,Z3390,Z498,Z498⟩,⟨Z1133,Z4979,Z1133,Z1133⟩,⟨(R u101 Z1895 101),Z6086,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,Z7070,Z2753,Z2753⟩⟩,⟨⟨Z686,Z3692,Z686,Z686⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5187,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2239 44),Z6594,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2873,Z7340,Z2873,Z2873⟩⟩,⟨⟨Z777,Z4175,Z777,Z777⟩,⟨(R u85 Z1482 85),Z5492,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2430,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2430,Z2430⟩,⟨Z3096,Z7682,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3278,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1016,(R Z4834 u8 8),Z1016,Z1016⟩,⟨Z1635,(R (R Z5974 u4 4) u68 68),Z1635,Z1635⟩,⟨Z2646,Z6903,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z550 91),Z3472,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1175 85),Z5036,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1996 101),(R Z6202 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2790,Z7143,Z2790,Z2790⟩⟩,⟨⟨Z708,Z3776,Z708,Z708⟩,⟨Z1356,Z5264,Z1356,Z1356⟩,⟨(R u101 Z2316 101),Z6702,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2903,Z7406,Z2903,Z2903⟩⟩,⟨⟨Z805,(R Z4737 u8 8),Z805,Z805⟩,⟨Z1511,Z5590,Z1511,Z1511⟩,⟨(R u44 Z2446 44),(R (R Z6791 u4 4) u68 68),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u121 Z3143 121),Z7787,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3196,Z7843,(R u1 Z16 1)⟩,⟨Z828,(R Z4765 u8 8),Z828,Z828⟩,⟨Z1535,Z5735,Z1535,Z1535⟩,⟨(R u57 Z2490 57),(R (R Z6828 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3303,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4887 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6009 u4 4) u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u36 Z2666 36),Z6956,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z640,Z3574,Z640,Z640⟩,⟨Z1212,Z5086,Z1212,Z1212⟩,⟨(R u98 Z2152 98),Z6342,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2831,Z7196,Z2831,Z2831⟩⟩,⟨⟨Z729,Z3841,Z729,Z729⟩,⟨(R u27 Z1395 27),Z5402,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,(R (R Z6736 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u121 Z2943 121),Z7501,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3219,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z908,(R Z4792 u8 8),Z908,Z908⟩,⟨(R u27 Z1560 27),Z5834,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2574,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2574,Z2574⟩⟩,⟨⟨Z455,Z3339,Z455,Z455⟩,⟨(R Z1117 u21 21),Z4930,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6035,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u37 Z2703 37),Z7027,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z674,Z3642,Z674,Z674⟩,⟨Z1247,Z5140,Z1247,Z1247⟩,⟨(R u44 Z2227 44),Z6476,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2861,(R Z7269 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z763,Z3888,Z763,Z763⟩,⟨(R u91 Z1429 91),Z5452,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2406,Z2406⟩,⟨(R u121 Z2982 121),Z7639,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3266,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z941 27),(R Z4812 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),(R (R Z5954 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2618,(R (R Z6879 u4 4) u68 68),Z2618,Z2618⟩⟩,⟨⟨Z505,Z3420,Z505,Z505⟩,⟨Z1137,Z4987,Z1137,Z1137⟩,⟨Z1958,Z6114,Z1958,Z1958⟩,⟨Z2762,Z7089,Z2762,Z2762⟩⟩,⟨⟨Z690,Z3739,Z690,Z690⟩,⟨Z1324,Z5191,Z1324,Z1324⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z6610 u104 104),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z2877,(R Z7362 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z783,Z4297,Z783,Z783⟩,⟨Z1496,Z5504,Z1496,Z1496⟩,⟨Z2434,(R (R Z6776 u4 4) u68 68),Z2434,Z2434⟩,⟨(R Z3102 u108 108),Z7702,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3283,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1028,(R Z4845 u8 8),Z1028,Z1028⟩,⟨Z1643,(R (R Z5983 u4 4) u68 68),Z1643,Z1643⟩,⟨(R u36 Z2650 36),Z6911,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u91 Z558 91),Z3495,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1180,Z5043,Z1180,Z1180⟩,⟨(R u101 Z2000 101),Z6218,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2800 u102 102),(R Z7148 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z712,Z3792,Z712,Z712⟩,⟨(R u91 Z1378 91),Z5314,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,(R (R Z6716 u4 4) u68 68),Z2325,Z2325⟩,⟨(R Z2910 u104 104),Z7429,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z810,(R Z4742 u8 8),Z810,Z810⟩,⟨Z1515,Z5601,Z1515,Z1515⟩,⟨Z2450,(R (R Z6797 u4 4) u68 68),Z2450,Z2450⟩,⟨Z3158,Z7794,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3201,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4769 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1540,Z5748,Z1540,Z1540⟩,⟨(R u121 Z2525 121),(R (R Z6834 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z3307,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4899 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R Z6014 u4 4) u68 68),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2677,Z6979,Z2677,Z2677⟩⟩,⟨⟨Z648,Z3595,Z648,Z648⟩,⟨(R Z1225 u8 8),Z5095,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2166 u108 108),(R Z6370 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2845,Z7233,Z2845,Z2845⟩⟩,⟨⟨Z740,Z3860,Z740,Z740⟩,⟨(R u27 Z1399 27),Z5408,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2376 u102 102),(R (R Z6742 u4 4) u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2950 57),Z7516,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z88,Z3240,Z88,Z88⟩,⟨Z920,(R Z4796 u8 8),Z920,Z920⟩,⟨(R u27 Z1570 27),Z5850,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2580,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2580,Z2580⟩⟩,⟨⟨Z480,Z3376,Z480,Z480⟩,⟨(R u85 Z1125 85),Z4953,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u36 (R (R Z1841 u4 4) u34 34) 36),Z6046,(R u36 (R (R Z1841 u4 4) u34 34) 36),(R u36 (R (R Z1841 u4 4) u34 34) 36)⟩,⟨(R u101 Z2732 101),Z7044,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z678,Z3656,Z678,Z678⟩,⟨Z1251,Z5165,Z1251,Z1251⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6510,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2865,Z7296,Z2865,Z2865⟩⟩,⟨⟨Z768,(R Z4023 u8 8),Z768,Z768⟩,⟨Z1450,Z5463,Z1450,Z1450⟩,⟨Z2414,(R (R Z6761 u4 4) u68 68),Z2414,Z2414⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7661 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3270,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z971 91),(R Z4819 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,(R (R Z5962 u4 4) u68 68),Z1621,Z1621⟩,⟨Z2627,(R (R Z6883 u4 4) u68 68),Z2627,Z2627⟩⟩,⟨⟨Z509,Z3446,Z509,Z509⟩,⟨Z1141,Z5005,Z1141,Z1141⟩,⟨(R u37 Z1962 37),(R Z6138 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2771,Z7113,Z2771,Z2771⟩⟩,⟨⟨Z700,Z3746,Z700,Z700⟩,⟨Z1344,Z5209,Z1344,Z1344⟩,⟨(R u37 Z2285 37),(R Z6618 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2887,(R Z7371 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z793,Z4539,Z793,Z793⟩,⟨Z1503,Z5514,Z1503,Z1503⟩,⟨Z2438,(R (R Z6781 u4 4) u68 68),Z2438,Z2438⟩,⟨(R u57 Z3112 57),Z7727,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z332,Z3289,Z332,Z332⟩,⟨Z1037,(R Z4854 u8 8),Z1037,Z1037⟩,⟨Z1647,(R (R Z5988 u4 4) u68 68),Z1647,Z1647⟩,⟨Z2654,Z6920,Z2654,Z2654⟩⟩,⟨⟨(R u44 Z578 44),Z3539,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u85 Z1186 85),Z5053,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6258,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2805 u102 102),Z7158,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z716,Z3814,Z716,Z716⟩,⟨(R u91 Z1382 91),Z5336,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,(R (R Z6722 u4 4) u68 68),Z2345,Z2345⟩,⟨(R u121 Z2931 121),(R Z7463 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z814,(R Z4746 u8 8),Z814,Z814⟩,⟨Z1519,Z5607,Z1519,Z1519⟩,⟨(R u44 Z2454 44),(R (R Z6802 u4 4) u68 68),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3172,(R Z7806 u104 104),Z3172,Z3172⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39135 ok39135)
