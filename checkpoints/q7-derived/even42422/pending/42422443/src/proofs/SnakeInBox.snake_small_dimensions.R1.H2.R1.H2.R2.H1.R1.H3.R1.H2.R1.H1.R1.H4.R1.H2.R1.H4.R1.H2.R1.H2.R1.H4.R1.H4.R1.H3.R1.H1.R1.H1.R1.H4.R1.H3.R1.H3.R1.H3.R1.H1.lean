import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s38410 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105000128700) (lf 57349) (lf 57349)) (node (lf 122606218076311) (lf 1116999921246863400) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362543129) (lf 9371954901322555981888) (lf 4362543129) (lf 4362543129)) (node (lf 16711950537) (lf 108861046964236) (lf 16711950537) (lf 16711950537))) (node (node (lf 9740205152083657170948) (lf 3358995) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 29140078370853) (lf 711654512695427100) (lf 29140078370853) (lf 29140078370853)) (node (lf 103915996946589) (lf 1071955127001006092) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862875) (lf 96767358402586) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (node (lf 12550791341) (lf 8264898033328603856920) (lf 12550791341) (lf 12550791341)) (node (lf 8412634141899923931268) (lf 108863664291910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999657) (lf 107763145932836) (lf 16711999657) (lf 16711999657))) (node (node (lf 85232590957989897410068490) (lf 3375481) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97318524493969) (lf 7895981169550786134046) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040714439) (lf 8117414143935113560072) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 1071965570347958342) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597575) (lf 1148555360443547838) (lf 1597575) (lf 1597575)) (node (lf 35736342749209) (lf 1135014320159031342) (lf 35736342749209) (lf 35736342749209)) (node (lf 94905178124558541550665754) (lf 9372063005305799114848) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087579) (lf 1071933685718958092) (lf 6376087579) (lf 6376087579))) (node (node (lf 1155085) (lf 3359007) (lf 1155085) (lf 1155085)) (node (lf 125906229502117) (lf 864777999537930270) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 10335739930) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051105) (lf 84670985928730) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 954862087519273092) (lf 3342673) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12685025453) (lf 6862945485923151052828) (lf 12685025453) (lf 12685025453)) (node (lf 1646665) (lf 1466448) (lf 1646665) (lf 1646665)) (node (lf 16040943843) (lf 11006902308) (lf 16040943843) (lf 16040943843))) (node (node (lf 51131384602653) (lf 3473791) (lf 51131384602653) (lf 51131384602653)) (node (lf 417811) (lf 6641611587432091074604) (lf 417811) (lf 417811)) (node (lf 64327672045637) (lf 120955406614536) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549861) (lf 122054381387856) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1155205) (lf 8658067521) (lf 1155205) (lf 1155205)) (node (lf 106113677910161) (lf 954870336271843392) (lf 106113677910161) (lf 106113677910161)) (node (lf 33539064504365) (lf 1112497968739041288) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441861204) (lf 8781442890692871716878) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 9961593105864873598986) (lf 3457321) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15503515811) (lf 1026915282704957484) (lf 15503515811) (lf 15503515811)) (node (lf 70922862469153) (lf 135800692539428) (lf 70922862469153) (lf 70922862469153)) (node (lf 7181492323) (lf 7231970441589584003104) (lf 7181492323) (lf 7181492323))) (node (node (lf 7895918115861830975622) (lf 3342685) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91277957943850287122137102) (lf 9297942725255005323292) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 647235) (lf 16577708126) (lf 647235) (lf 647235)) (node (lf 140203773452463) (lf 8781641067768174051376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914654638221) (lf 126456924602470) (lf 103914654638221) (lf 103914654638221)) (node (lf 16443187381) (lf 8265096202707324796972) (lf 16443187381) (lf 16443187381)) (node (lf 2007253) (lf 7305604284502109274124) (lf 2007253) (lf 2007253)) (lf 1693423836756623476))) (node (node (node (lf 11208302727) (lf 3211529) (lf 11208302727) (lf 11208302727)) (node (lf 8265006124671624773776) (lf 1008923977362178134) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714830349899516968988) (lf 792710503654096908) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103053652125) (lf 8781641049076476379150) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 88520417976457) (lf 3506487) (lf 88520417976457) (lf 88520417976457)) (node (lf 11342766245) (lf 1117002668415320136) (lf 11342766245) (lf 11342766245)) (node (lf 581699) (lf 891816085010481203) (lf 581699) (lf 581699)) (node (lf 1099004218327990436) (lf 120957017227296) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 12416458905) (lf 3506535) (lf 12416458905) (lf 12416458905)) (node (lf 131404458745999) (lf 9371846795140289593372) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738501) (lf 78074452492296) (lf 14832738501) (lf 14832738501)) (node (lf 1007735) (lf 891820486949388356) (lf 1007735) (lf 1007735))) (node (node (lf 34636696870927) (lf 1135014318951071772) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 6493992581253686394892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980598971)))) (node (node (node (node (lf 155655) (lf 2089087) (lf 155655) (lf 155655)) (node (lf 122606218043535) (lf 878304193461829676) (lf 122606218043535) (lf 122606218043535)) (node (lf 8120639513) (lf 9371900862525073948744) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253227720) (lf 9395896332) (lf 1117015867253227720) (lf 1117015867253227720))) (node (node (lf 92919001391241) (lf 3408153) (lf 92919001391241) (lf 92919001391241)) (node (lf 88253503491431971867082756) (lf 810733704497758236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7084401006900703232156) (lf 9529876494) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699612375) (lf 882790194729222170) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10537345157) (lf 3342663) (lf 10537345157) (lf 10537345157)) (node (lf 102266259734690) (lf 8264952076524132401176) (lf 102266259734690) (lf 102266259734690)) (node (lf 56630687899719) (lf 1112510067527876678) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369576617) (lf 891802894763343908) (lf 15369576617) (lf 15369576617))) (node (node (lf 981886983952629915) (lf 3506553) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106114751766673) (lf 9150449838557864919070) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714383) (lf 107761266884616) (lf 16040714383) (lf 16040714383)) (node (lf 8121131093) (lf 122059079008326) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 873787397950718084) (lf 8658083965) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53330676293657) (lf 954870335466537012) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107355) (lf 16576544819) (lf 12685107355) (lf 12685107355)) (node (lf 14832853147) (lf 6493974567954688507918) (lf 14832853147) (lf 14832853147))) (node (node (lf 9887652997285959254020) (lf 3211553) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8412490009117514285188) (lf 1008893187614048286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 87966299349024) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313297) (lf 990876589007536154) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 5838675991) (lf 3473749) (lf 5838675991) (lf 5838675991)) (node (lf 12684992653) (lf 8264898035527627112476) (lf 12684992653) (lf 12684992653)) (node (lf 44535120437257) (lf 8590590003) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056427) (lf 882802289357127728) (lf 2056427) (lf 2056427))) (node (node (lf 88521223397517) (lf 107212988088350) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466515) (lf 8264952087519248678956) (lf 1466515) (lf 1466515)) (node (lf 1531287650685304900) (lf 999873892657643528) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443547829) (lf 122060555403356) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1613957) (lf 70926620958785) (lf 1613957) (lf 1613957)) (node (lf 106113677893785) (lf 1035935129564659776) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860077) (lf 990890333439754248) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441811996) (lf 882783597659455502) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 113811198697607) (lf 3408175) (lf 113811198697607) (lf 113811198697607)) (node (lf 8486285992611741450374) (lf 900815592649981998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691323553) (lf 11006828580) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 882793493264105504) (lf 1876069) (lf 1876069))) (node (node (lf 1261025489527685128) (lf 3342687) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16040468655) (lf 9150395794262824747036) (lf 16040468655) (lf 16040468655)) (node (lf 12175328519692063621130) (lf 16577839214) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1144045712696787118) (lf 8117450201319434911804) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14832345229) (lf 878287699444989976) (lf 14832345229) (lf 14832345229)) (node (lf 9002857885867424759972) (lf 8412724198492798189612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 84671790792716) (lf 1761367) (lf 1761367)) (lf 2040053))) (node (node (node (lf 13355835527) (lf 3326217) (lf 13355835527) (lf 13355835527)) (node (lf 2617548835) (lf 1117015865977405536) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472891) (lf 882803942651101196) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811278492) (lf 9530507278) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 720655664502898824) (lf 3440955) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716705222821) (lf 1117009265485086804) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630403) (lf 12616958003) (lf 1630403) (lf 1630403)) (node (lf 13208400242012121219110) (lf 8781650066171335786528) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1515673) (lf 3441003) (lf 1515673) (lf 1515673)) (node (lf 3288719405) (lf 9298113862040845713436) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 6493974564656153624584) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 107760730112068) (lf 811059) (lf 811059))) (node (node (lf 86441664369572614550798358) (lf 963877533244899358) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564823) (lf 8265006138411358617658) (lf 1564823) (lf 1564823)) (node (lf 14430150809) (lf 7231916387398939181068) (lf 14430150809) (lf 14430150809)) (lf 16846119099)))) (node (node (node (node (lf 548883) (lf 115457138711704186634747966) (lf 548883) (lf 548883)) (node (lf 8191210140627843104918) (lf 1026927928967725100) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622837) (lf 9371981927318366765128) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253129368) (lf 120955675049996) (lf 1117015867253129368) (lf 1117015867253129368))) (node (node (lf 7379382255801213173892) (lf 3162395) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88255274414894044026257412) (lf 954848892573876252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 792718200235491354) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 882790197950447642) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 14295441541) (lf 3244363) (lf 14295441541) (lf 14295441541)) (node (lf 128655344124066) (lf 9150593950447406153752) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217821732469624815622) (lf 16577511494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 126459139653800) (lf 1071946878650286116) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 18143888236557) (lf 3219847) (lf 18143888236557) (lf 18143888236557)) (node (lf 797232803100295312) (lf 9297996775047603634216) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839167571) (lf 108860778528776) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 13288603718) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630585349) (lf 70927023808577) (lf 4630585349) (lf 4630585349)) (node (lf 10625756967207516225560) (lf 1135014320561684532) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16845889723) (lf 720650710592782344) (lf 16845889723) (lf 16845889723)) (node (lf 14698569883) (lf 90169483231246) (lf 14698569883) (lf 14698569883))) (node (node (lf 918820095555379332) (lf 3391779) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3154452519) (lf 900812294115098664) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 12013797408) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450596896) (lf 10335813658) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 10268893331) (lf 3408215) (lf 10268893331) (lf 10268893331)) (node (lf 103915460010125) (lf 6862963500321660567580) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 14764703795) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960495) (lf 891809488611885104) (lf 7449960495) (lf 7449960495))) (node (node (lf 12684861595) (lf 107214867136570) (lf 12684861595) (lf 12684861595)) (node (lf 93091568025198314593337380) (lf 9150422824656682041388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745107) (lf 8117206980551277395980) (lf 1745107) (lf 1745107)) (node (lf 1040503) (lf 14764998748) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1543577607) (lf 3195139) (lf 1543577607) (lf 1543577607)) (node (lf 123708011454621) (lf 1008916280780783688) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221912093) (lf 16577003528) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890928845) (lf 882783600880680974) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 927837191354318991) (lf 3391797) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 26940786647049) (lf 900822189719748666) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115288670369) (lf 98418102501424) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603345245796859940) (lf 108862389141536) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1261038684137005064) (lf 3391845) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 131404458762415) (lf 9150422815860589019164) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925325) (lf 2023552) (lf 1925325) (lf 1925325)) (node (lf 8657952817) (lf 8781541995173441486908) (lf 8657952817) (lf 8657952817))) (node (node (lf 1302559) (lf 1144021517937393688) (lf 1302559) (lf 1302559)) (node (lf 516119) (lf 9298276000423524368428) (lf 516119) (lf 516119)) (node (lf 12618104419007622332438) (lf 6936696424625011425292) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523849851))) (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 1351843) (lf 1135032463510175844) (lf 1351843) (lf 1351843)) (node (lf 103916399599773) (lf 98415686582284) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701911) (lf 87971265249306) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 792721505079361672) (lf 3309885) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416524453) (lf 1144031962760986710) (lf 12416524453) (lf 12416524453)) (node (lf 55531042054213) (lf 891820490371940420) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 1071944680835235872) (lf 16040911047) (lf 16040911047))) (node (node (lf 12416393353) (lf 3482023) (lf 12416393353) (lf 12416393353)) (node (lf 3288703017) (lf 9150593952646429409308) (lf 3288703017) (lf 3288703017)) (node (lf 5436465167) (lf 8781370829800298774536) (lf 5436465167) (lf 5436465167)) (node (lf 2007251) (lf 122058944790596) (lf 2007251) (lf 2007251))) (node (node (lf 105014166282395) (lf 1144021518340046878) (lf 105014166282395) (lf 105014166282395)) (node (lf 2023575) (lf 7896107289032050409536) (lf 2023575) (lf 2023575)) (node (lf 16711868617) (lf 7231970430594467725324) (lf 16711868617) (lf 16711868617)) (lf 68727731888189)))) (node (node (node (node (lf 1335429) (lf 140204578693311) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 900827139535339566) (lf 1318945) (lf 1318945)) (node (lf 12416524441) (lf 9298185950421209350228) (lf 12416524441) (lf 12416524441)) (node (lf 6241869907) (lf 8781650055176219508748) (lf 6241869907) (lf 6241869907))) (node (node (lf 7379454317793767399556) (lf 3293467) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 125906229436579) (lf 1134992877669023772) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341791) (lf 84667764465690) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 990876586591518746) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 954848893111255172) (lf 3211601) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 33538393350157) (lf 7895918118056491204636) (lf 33538393350157) (lf 33538393350157)) (node (lf 7896134315035445444742) (lf 135804450734160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 990882086565675044) (lf 1925227) (lf 1925227))) (node (node (lf 51129237069837) (lf 3539325) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466419) (lf 8265096200508301541416) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 999873890375827464) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 1071977664975962192) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 9463472261) (lf 8658067577) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910173) (lf 1116999922454822970) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026805) (lf 1112492471180820488) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 7305703364793423233038) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1171471) (lf 3326245) (lf 1171471) (lf 1171471)) (node (lf 11745435815) (lf 900814493138354220) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567481) (lf 792723702357032996) (lf 70922862567481) (lf 70922862567481)) (node (lf 15101304993) (lf 7231916398394055458848) (lf 15101304993) (lf 15101304993))) (node (node (lf 14429642899) (lf 3539287) (lf 14429642899) (lf 14429642899)) (node (lf 61026184060943) (lf 8264916049926136627228) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646789) (lf 1071977669606621276) (lf 1646789) (lf 1646789)) (node (lf 69826438324327) (lf 999895880608383024) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 121508719730843) (lf 116561319952468) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916265447589) (lf 9298023798844391161900) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482325) (lf 639588121490604044) (lf 16443482325) (lf 16443482325)) (node (lf 2089207) (lf 15972958318) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 123708011454609) (lf 1008922877850550356) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723570745373) (lf 135798813884424) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890863261) (lf 108861181181966) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 97316511015053) (lf 3359031) (lf 97316511015053) (lf 97316511015053)) (node (lf 10920724715757726105608) (lf 1135012668878323776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 869299194305052832) (lf 11812134960) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443547845) (lf 10738073632) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520954929289) (lf 3359079) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819226767) (lf 8412580074508629049372) (lf 12819226767) (lf 12819226767)) (node (lf 1794243) (lf 76974940848136) (lf 1794243) (lf 1794243)) (node (lf 974965) (lf 130854501072956) (lf 974965) (lf 974965))) (node (node (lf 34636831121423) (lf 954870333855924252) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564857) (lf 9371846805035894243374) (lf 1564857) (lf 1564857)) (node (lf 14967038151) (lf 8191075021639542636556) (lf 14967038151) (lf 14967038151)) (lf 114248139091603012690067514))) (node (node (node (lf 9740061028098481635332) (lf 3211535) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1351717) (lf 1144040762276560998) (lf 1351717) (lf 1351717)) (node (lf 139101174472885) (lf 9395658764) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364418591) (lf 90170288537626) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 10109185075051814371347) (lf 3178821) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11879653513) (lf 1135030261064368224) (lf 11879653513) (lf 11879653513)) (node (lf 11953940565910645915652) (lf 13154803780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870067985174806694) (lf 7231970443788607258660) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 50029725442067) (lf 3473779) (lf 50029725442067) (lf 50029725442067)) (node (lf 97318524526761) (lf 9298185919634883772444) (lf 97318524526761) (lf 97318524526761)) (node (lf 7449862223) (lf 7231916385199915925512) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1071964472044535876) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282383) (lf 900827139132686376) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825639465) (lf 8265105220901695832128) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 8191237151226128269324) (lf 16711950549) (lf 16711950549)) (lf 14020088513050675216444))))) (node (node (node (node (node (lf 155653) (lf 139104999932092) (lf 155653) (lf 155653)) (node (lf 105014032031887) (lf 1135014319756378152) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120705081) (lf 9298276011418640646208) (lf 8120705081) (lf 8120705081)) (node (lf 15101141145) (lf 8781541968785162420236) (lf 15101141145) (lf 15101141145))) (node (node (lf 84122371432583) (lf 3391763) (lf 84122371432583) (lf 84122371432583)) (node (lf 55528357437477) (lf 756690508969213980) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971885) (lf 1112519959240359948) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862871) (lf 7231970438291049119770) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 14161240211) (lf 3162439) (lf 14161240211) (lf 14161240211)) (node (lf 15772016813) (lf 7379472332187444281368) (lf 15772016813) (lf 15772016813)) (node (lf 8412670170696942895236) (lf 108859637760070) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503794345) (lf 882795695508586532) (lf 15503794345) (lf 15503794345))) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751783057) (lf 8264916051025648255006) (lf 106114751783057) (lf 106114751783057)) (node (lf 13893165199) (lf 103363220307976) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 108860241739846) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335443) (lf 1148553160883421374) (lf 1335443) (lf 1335443)) (node (lf 53328528793625) (lf 878304193998700596) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104751532957909018) (lf 9372081019704308629600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967087323) (lf 6493947546356924235790) (lf 14967087323) (lf 14967087323))) (node (node (lf 1206980094170578948) (lf 3408159) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 125906229436549) (lf 900806796556959774) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 16577151002) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329681) (lf 8191345245313766752282) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 11879686285) (lf 7084306414808068325404) (lf 11879686285) (lf 11879686285)) (node (lf 44535120453701) (lf 974928) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846282987) (lf 7231970450385677025328) (lf 16846282987) (lf 16846282987))) (node (node (lf 51131384569869) (lf 3309953) (lf 51131384569869) (lf 51131384569869)) (node (lf 1482931) (lf 8264925065921484406828) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879364) (lf 8781641045777941495816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549845) (lf 15972810832) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11074117765) (lf 70926889394241) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954577) (lf 963877535526600768) (lf 123705863954577) (lf 123705863954577)) (node (lf 33539064504349) (lf 74772159815688) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839366271999406669852) (lf 7231970431693979353102) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 87420906365063) (lf 3391789) (lf 87420906365063) (lf 87420906365063)) (node (lf 11745419399) (lf 1116987275252531244) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268019740704) (lf 990890335318802468) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504023779) (lf 7305757417884556427296) (lf 15504023779) (lf 15504023779))) (node (node (lf 1253401) (lf 3162463) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 9371729701549977747484) (lf 11879702695) (lf 11879702695)) (node (lf 745551) (lf 1071978769118249054) (lf 745551) (lf 745551)) (node (lf 1144045712696983758) (lf 122057602613296) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 121506840682637) (lf 136352529252472) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685058213) (lf 9298113870836938735660) (lf 12685058213) (lf 12685058213)) (node (lf 134705007206597) (lf 693631313797922828) (lf 134705007206597) (lf 134705007206597)) (lf 13872528070710259515448))) (node (node (node (lf 13355786375) (lf 3227913) (lf 13355786375) (lf 13355786375)) (node (lf 8265006124671624741008) (lf 1135024766928781398) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557187765) (lf 792710508217499660) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811344076) (lf 990869991937769486) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 97316510998665) (lf 3522871) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318121824393) (lf 1135017066924834888) (lf 97318121824393) (lf 97318121824393)) (node (lf 680003) (lf 103359462211635) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 8781641058972081029152) (lf 1892455) (lf 1892455))) (node (node (lf 1319065) (lf 3539303) (lf 1319065) (lf 1319065)) (node (lf 8781505959783715618958) (lf 8265096193911231774748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758931085) (lf 6051225685288554807304) (lf 13758931085) (lf 13758931085)) (node (lf 1007699) (lf 990899676335702084) (lf 1007699) (lf 1007699))) (node (node (lf 52228882915343) (lf 1144021518205829148) (lf 52228882915343) (lf 52228882915343)) (node (lf 1466535) (lf 9150449850652492824628) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 7231862344203410636812) (lf 15101255893) (lf 15101255893)) (lf 17114816747)))) (node (node (node (node (lf 286727) (lf 70927023824959) (lf 286727) (lf 286727)) (node (lf 122608365592719) (lf 878307491996762156) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526453) (lf 9371909869724328706120) (lf 12953526453) (lf 12953526453)) (node (lf 1008923978503880856) (lf 1071933684510752780) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 110511187435657) (lf 3473689) (lf 110511187435657) (lf 110511187435657)) (node (lf 88255274414894044227608610) (lf 837755302262030364) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401697948) (lf 12013649934) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699612319) (lf 8117450182627737239578) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 12147990681) (lf 3375433) (lf 12147990681) (lf 12147990681)) (node (lf 128654538801314) (lf 8265006119719660945432) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217821735768226848834) (lf 999907975236206643) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711753897) (lf 990882084149657636) (lf 16711753897) (lf 16711753897))) (node (node (lf 981886983818403986) (lf 3539321) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106114751733905) (lf 9371846796239801221150) (lf 106114751733905) (lf 106114751733905)) (node (lf 1071978770998018190) (lf 8781532959386884407304) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121131061) (lf 8781650087062056714310) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1089541) (lf 70927023841377) (lf 1089541) (lf 1089541)) (node (lf 10625612834976808796184) (lf 1008913530995081268) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16845873339) (lf 806221308240166920) (lf 16845873339) (lf 16845873339)) (node (lf 14967070931) (lf 87970459942926) (lf 14967070931) (lf 14967070931))) (node (node (lf 95118293082253) (lf 3244321) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526037914533249156) (lf 1116979578671136798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 135800424103968) (lf 17114325179) (lf 17114325179)) (node (lf 53332555735073) (lf 122056126218266) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 2080563219) (lf 3490133) (lf 2080563219) (lf 2080563219)) (node (lf 103915728511141) (lf 9150341751067296202780) (lf 103915728511141) (lf 103915728511141)) (node (lf 1477220814650114056) (lf 12013535312) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1957999) (lf 8117450194722365145136) (lf 1957999) (lf 1957999))) (node (node (lf 103914654638235) (lf 107213659177000) (lf 103914654638235) (lf 103914654638235)) (node (lf 1482805) (lf 9150395803058917769260) (lf 1482805) (lf 1482805)) (node (lf 1531287651155091524) (lf 130851011411976) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16443416757) (lf 8781650099156684619868) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221798021) (lf 8657838145) (lf 13221798021) (lf 13221798021)) (node (lf 123705863938201) (lf 1116999922857476160) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860061) (lf 999873890375589896) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890978005) (lf 8117450176030667472910) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 783713206245908614) (lf 3440943) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1384489) (lf 864790094165835828) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 16577232932) (lf 106115557171377) (lf 106115557171377)) (node (lf 55531981545509) (lf 107762877497376) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1261038684137005078) (lf 3490145) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 97318524477583) (lf 7822257242551085383708) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695949) (lf 1048627) (lf 1695949) (lf 1695949)) (node (lf 1144045712428351662) (lf 107764756545596) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14832607389) (lf 878307490654584856) (lf 14832607389) (lf 14832607389)) (node (lf 466967) (lf 9150593961442522431532) (lf 466967) (lf 466967)) (node (lf 52232641470535) (lf 8781343810401557757964) (lf 52232641470535) (lf 52232641470535)) (lf 16712114361))) (node (node (node (lf 13355901063) (lf 3178765) (lf 13355901063) (lf 13355901063)) (node (lf 6644080675) (lf 1135030264486920288) (lf 6644080675) (lf 6644080675)) (node (lf 103916399665325) (lf 1112496869495832588) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298154428528259072156) (lf 6936696432321592819738) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 792713258540826760) (lf 3506491) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318121808009) (lf 1135023663994601556) (lf 97318121808009) (lf 97318121808009)) (node (lf 1728707) (lf 12617932860) (lf 1728707) (lf 1728707)) (node (lf 13208400242012120989734) (lf 999887086797176864) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 101715631349897) (lf 3285391) (lf 101715631349897) (lf 101715631349897)) (node (lf 3288719401) (lf 8265105201110486532124) (lf 3288719401) (lf 3288719401)) (node (lf 5436465223) (lf 7231844327605877866504) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 120959433146436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86441664369572614550765582) (lf 1008913529518686238) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2023615) (lf 9150449853951027707962) (lf 2023615) (lf 2023615)) (node (lf 15101255881) (lf 8117360102938608271372) (lf 15101255881) (lf 15101255881)) (lf 9372081034554964132026)))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186634616894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 1116999921515298860) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526441) (lf 9372081006510169096264) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867118911640) (lf 8781641047976964751372) (lf 1117015867118911640) (lf 1117015867118911640))) (node (node (lf 7379454313395251101828) (lf 3195163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88255274414894044227608580) (lf 1008892088102420508) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592315) (lf 882803943590625306) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 891797393983979546) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 14295670937) (lf 3260747) (lf 14295670937) (lf 14295670937)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 1071965574978715718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117019166727536808) (lf 90168544067620) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 33537319477275) (lf 3375485) (lf 33537319477275) (lf 33537319477275)) (node (lf 864788446912544912) (lf 8265006128515753967656) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933395) (lf 8781541966586139164680) (lf 5704933395) (lf 5704933395)) (node (lf 7852564565) (lf 1071965571556163654) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2483134469) (lf 8658083937) (lf 2483134469) (lf 2483134469)) (node (lf 10625756967207516209176) (lf 1144021519816441908) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16845856923) (lf 1112477078017802248) (lf 16845856923) (lf 16845856923)) (node (lf 16846119067) (lf 8781388847497343172622) (lf 16846119067) (lf 16846119067))) (node (node (lf 918828891648401540) (lf 3195173) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6912548903) (lf 810742500590780460) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 10738393120) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 1071941382300352538) (lf 15101321437) (lf 15101321437))) (node (node (lf 10671562903) (lf 3424599) (lf 10671562903) (lf 10671562903)) (node (lf 846773498580074636) (lf 7084324429206577840156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646791) (lf 14765416540) (lf 1646791) (lf 1646791)) (node (lf 8523735143) (lf 8117459201921619902512) (lf 8523735143) (lf 8523735143))) (node (node (lf 14832345243) (lf 107215269789760) (lf 14832345243) (lf 14832345243)) (node (lf 11363716799950966136882) (lf 7379562415175108132908) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510330785989) (lf 8190993956846249820172) (lf 121510330785989) (lf 121510330785989)) (node (lf 974951) (lf 1071977666184069212) (lf 974951) (lf 974951)))) (node (node (node (lf 2617319431) (lf 3227907) (lf 2617319431) (lf 2617319431)) (node (lf 106113677861009) (lf 1117002671837872200) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723839311917) (lf 1071955126732570632) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218709) (lf 891790796914212878) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 927837191354310790) (lf 3473717) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 31338833158153) (lf 954865385248292922) (lf 31338833158153) (lf 31338833158153)) (node (lf 7121298999747529801888) (lf 135801497845808) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369789637) (lf 891800695740088352) (lf 15369789637) (lf 15369789637))) (node (node (lf 10805780631) (lf 3424613) (lf 10805780631) (lf 10805780631)) (node (lf 131403519221903) (lf 7379562406379015110684) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695939) (lf 135805658988654) (lf 1695939) (lf 1695939)) (node (lf 7449747505) (lf 12617121852) (lf 7449747505) (lf 7449747505))) (node (node (lf 18144022454287) (lf 878288799225069596) (lf 18144022454287) (lf 18144022454287)) (node (lf 319511) (lf 9372062976718496792620) (lf 319511) (lf 319511)) (node (lf 12618104422856248573974) (lf 7231844329804901122060) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389615675))) (node (node (node (lf 40133852209159) (lf 3293453) (lf 40133852209159) (lf 40133852209159)) (node (lf 15235063971) (lf 1144039662764933220) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021021) (lf 135799081926668) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690001951) (lf 720660611364814874) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 11342749833) (lf 1026943870007279712) (lf 11342749833) (lf 11342749833)) (node (lf 11953940565910847266882) (lf 107764152664132) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040911015) (lf 792723699739787300) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (node (lf 4362477613) (lf 9298167905236374257692) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 720650715760164872) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 999906878006476868) (lf 2007219) (lf 2007219))) (node (node (lf 122606352326811) (lf 878296496611885096) (lf 122606352326811) (lf 122606352326811)) (node (lf 9076653869361316282518) (lf 8265042170506912530496) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 8117414146134136815628) (lf 14430052505) (lf 14430052505)) (lf 70926889361469)))) (node (node (node (node (lf 1597573) (lf 140203773386943) (lf 1597573) (lf 1597573)) (node (lf 18144022470681) (lf 954870335063883822) (lf 18144022470681) (lf 18144022470681)) (node (lf 9150449853405299277976) (lf 9298276022413756923988) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8255152219) (lf 999876091680899084) (lf 8255152219) (lf 8255152219))) (node (node (lf 106507) (lf 3375389) (lf 106507) (lf 106507)) (node (lf 99517413531813) (lf 774706006990356510) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 1112510064575086618) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 999883785980477466) (lf 1843297) (lf 1843297))) (node (node (lf 954862087519273106) (lf 3244369) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 33538124849165) (lf 8264852999531353325596) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 122052099571763) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960547) (lf 122056797306916) (lf 7449960547) (lf 7449960547))) (node (node (lf 51131384569883) (lf 3359103) (lf 51131384569883) (lf 51131384569883)) (node (lf 434227) (lf 9298113868637915480104) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 9127460872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 120954869743696) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1122437) (lf 70926889590881) (lf 1122437) (lf 1122437)) (node (lf 88521357598865) (lf 1135014320964337722) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026797) (lf 882803942382665736) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 8117360104038119899150) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 9961448981879698046982) (lf 3375401) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11342766215) (lf 954857688666898476) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 882803944261713956) (lf 35738221944865) (lf 35738221944865)) (node (lf 123709958095008) (lf 792721500716531744) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10671546503) (lf 3178845) (lf 10671546503) (lf 10671546503)) (node (lf 61026049777679) (lf 8412490002516081475612) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490495625) (lf 1112519964609069148) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 11811815472) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805813389) (lf 117660831580246) (lf 10805813389) (lf 10805813389)) (node (lf 12685090997) (lf 9371810775139363586092) (lf 12685090997) (lf 12685090997)) (node (lf 1810645) (lf 5903651734897633214476) (lf 1810645) (lf 1810645)) (lf 2023655))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 7084274890716363292816) (lf 1117009268907638868) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 95507501207548606221221916) (lf 806229005090111500) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103322218653) (lf 891790800135438350) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 88520417992841) (lf 3408183) (lf 88520417992841) (lf 88520417992841)) (node (lf 10920724719606218145800) (lf 954873081829687368) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 869299194036617376) (lf 16577331248) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443547813) (lf 1071944679627030560) (lf 16443547813) (lf 16443547813))) (node (node (lf 10805780631) (lf 3408231) (lf 10805780631) (lf 10805780631)) (node (lf 16040583343) (lf 9150449837458353291292) (lf 16040583343) (lf 16040583343)) (node (lf 1925315) (lf 630578723212591112) (lf 1925315) (lf 1925315)) (node (lf 1007733) (lf 12617515068) (lf 1007733) (lf 1007733))) (node (node (lf 52229017165839) (lf 963877533110681628) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515687) (lf 8264979113515059462196) (lf 1515687) (lf 1515687)) (node (lf 14967038103) (lf 87970325725196) (lf 14967038103) (lf 14967038103)) (lf 17114833147))) (node (node (node (lf 9740205143286557491204) (lf 3244303) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741763391523) (lf 1135043458626453624) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557073053) (lf 12013633548) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664186958) (lf 7231916395095520575514) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 1237139) (lf 3195205) (lf 1237139) (lf 1237139)) (node (lf 12416524425) (lf 1144037460319125600) (lf 12416524425) (lf 12416524425)) (node (lf 125908377247941) (lf 16577495108) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999717) (lf 103365099356196) (lf 16711999717) (lf 16711999717))) (node (node (lf 85232590831888008332066826) (lf 3506547) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751783085) (lf 9298194926834138529820) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989263) (lf 8117360100739585015816) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 990900775847329862) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326799) (lf 954870334661230632) (lf 122606352326799) (lf 122606352326799)) (node (lf 3825639449) (lf 8412724209487914467392) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 107761535320076) (lf 15101239449) (lf 15101239449)) (lf 139105067049149))))) (node (node (node (node (node (lf 286725) (lf 1139548161054572732) (lf 286725) (lf 286725)) (node (lf 122606218076303) (lf 1144021519011135528) (lf 122606218076303) (lf 122606218076303)) (node (lf 3825541145) (lf 9372062987713613070400) (lf 3825541145) (lf 3825541145)) (node (lf 16711950489) (lf 891789700623810572) (lf 16711950489) (lf 16711950489))) (node (node (lf 110511187370119) (lf 3522835) (lf 110511187370119) (lf 110511187370119)) (node (lf 55528894308389) (lf 774704907478728732) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971869) (lf 98415686975500) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025162911) (lf 8117414153830718210074) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 12147957907) (lf 3211591) (lf 12147957907) (lf 12147957907)) (node (lf 12550774947) (lf 8264916047727113371672) (lf 12550774947) (lf 12550774947)) (node (lf 8412670172895966150788) (lf 135802974240838) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 891802891542118436) (lf 16711983305) (lf 16711983305))) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106114751766697) (lf 9371720695450234617886) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040845519) (lf 7305793433487435923464) (lf 16040845519) (lf 16040845519)) (node (lf 8389599349) (lf 120959567364166) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 1597587) (lf 1597587)) (node (lf 53330676293663) (lf 878307492533633076) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819341499) (lf 9372081032898448162936) (lf 12819341499) (lf 12819341499)) (node (lf 14832853203) (lf 7231817309306648477710) (lf 14832853203) (lf 14832853203))) (node (node (lf 1206988890263601156) (lf 3440927) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6641602578041397330052) (lf 954849992085504030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 1112492472791433248) (lf 17114341567) (lf 17114341567)) (node (lf 53332689952801) (lf 120956614574106) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1677910035) (lf 3391829) (lf 1677910035) (lf 1677910035)) (node (lf 12684992677) (lf 7379454319987958022172) (lf 12684992677) (lf 12684992677)) (node (lf 40136939708425) (lf 2023504) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958123) (lf 7305757426680649449520) (lf 1958123) (lf 1958123))) (node (node (lf 10478164998020239958042) (lf 107212585435160) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1532083) (lf 6862999537914772619308) (lf 1532083) (lf 1532083)) (node (lf 1531274456545771588) (lf 990866693402886152) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16980549813) (lf 1048656) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221601413) (lf 8658034785) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454623) (lf 1008913531800387648) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860085) (lf 98415418146824) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441861148) (lf 7305757407988951777294) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 96217938927759) (lf 3440941) (lf 96217938927759) (lf 96217938927759)) (node (lf 15503581351) (lf 1135001673762045996) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421873) (lf 11006271524) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 8117414157129253093408) (lf 15504007331) (lf 15504007331))) (node (node (lf 18143619768329) (lf 3211615) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243183) (lf 7084360458003596869660) (lf 12819243183) (lf 12819243183)) (node (lf 647179) (lf 15972810803) (lf 647179) (lf 647179)) (node (lf 1144045712696983726) (lf 130853695766576) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 121508719763613) (lf 138551552508028) (lf 121508719763613) (lf 121508719763613)) (node (lf 16443220149) (lf 8265105209906579554348) (lf 16443220149) (lf 16443220149)) (node (lf 14832804037) (lf 8117261023746805940236) (lf 14832804037) (lf 14832804037)) (lf 1693419988264583224))) (node (node (node (lf 10134610055) (lf 3260681) (lf 10134610055) (lf 10134610055)) (node (lf 8265006124671490523280) (lf 1144031966183538774) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557187757) (lf 1112485874379390988) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265136760400524181660) (lf 122055320911886) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 97317584773261) (lf 3359035) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879653543) (lf 1144024266179592264) (lf 11879653543) (lf 11879653543)) (node (lf 811075) (lf 1112510066856788028) (lf 811075) (lf 811075)) (node (lf 61029808365639) (lf 990879887542419488) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 12416393353) (lf 3359083) (lf 12416393353) (lf 12416393353)) (node (lf 1450033) (lf 8412670146501176623132) (lf 1450033) (lf 1450033)) (node (lf 14832738445) (lf 84671522357256) (lf 14832738445) (lf 14832738445)) (node (lf 1007667) (lf 999906875724660804) (lf 1007667) (lf 1007667))) (node (node (lf 52228882882575) (lf 878296495940796446) (lf 52228882882575) (lf 52228882882575)) (node (lf 1466519) (lf 9371846808334429126708) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 90169349013516) (lf 14430150857) (lf 14430150857)) (lf 17114816731)))) (node (node (node (node (lf 548871) (lf 70927023726687) (lf 548871) (lf 548871)) (node (lf 7010483411371519295630) (lf 900827139401121836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416622761) (lf 9371954905720602493000) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227672) (lf 76974404534284) (lf 1117015867253227672) (lf 1117015867253227672))) (node (node (lf 110512261177481) (lf 3490073) (lf 110512261177481) (lf 110512261177481)) (node (lf 88255274378863047984037892) (lf 864776900026302492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401632412) (lf 9530433550) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699579551) (lf 8191237158922709663770) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 14295474329) (lf 3162443) (lf 14295474329) (lf 14295474329)) (node (lf 128655344124076) (lf 9298023787849274884120) (lf 128655344124076) (lf 128655344124076)) (node (lf 98530627489893313900199942) (lf 999907980940656710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136354878750920) (lf 999889283538616356) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 981886983952621714) (lf 3187075) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7084346957107568115856) (lf 8264916056523206393896) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6510223433) (lf 882780302345797640) (lf 6510223433) (lf 6510223433)) (node (lf 8389566565) (lf 999907977518104646) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 872488965) (lf 8658083961) (lf 872488965) (lf 872488965)) (node (lf 10625756950164884652056) (lf 1026927929504596020) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 138001394393243) (lf 693629112828510216) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846151899) (lf 720654014295048206) (lf 16846151899) (lf 16846151899))) (node (node (lf 112711552868493) (lf 3277089) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412526040113556504708) (lf 1134993977180651550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 1112510064977739808) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313249) (lf 8781650062872800903194) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 5838659603) (lf 3539285) (lf 5838659603) (lf 5838659603)) (node (lf 97318390243469) (lf 9297915703657241051164) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 8590909520) (lf 13490512069) (lf 13490512069)) (node (lf 7449960551) (lf 8191237171017337569328) (lf 7449960551) (lf 7449960551))) (node (node (lf 121506840682651) (lf 107214061830190) (lf 121506840682651) (lf 121506840682651)) (node (lf 33538930286629) (lf 7084387488397454164012) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832804051) (lf 9127854088) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040562678857908) (lf 999920072146010204) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1105927) (lf 116061638510497148659564608) (lf 1105927) (lf 1105927)) (node (lf 106113677893777) (lf 1135014321366990912) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221977645) (lf 999897532694511624) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766869) (lf 107761669537806) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 927828394321764486) (lf 3309873) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 22542605918217) (lf 900818891184865332) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171361) (lf 891809487940640816) (lf 106115557171361) (lf 106115557171361)) (node (lf 64328208785445) (lf 882793496485330976) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1261038683667218440) (lf 3514795) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 131403519221927) (lf 8264979100320919928860) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679555) (lf 1466496) (lf 1679555) (lf 1679555)) (node (lf 9372022478413690945710) (lf 8191246184813662093372) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121508719730829) (lf 1116999920173121560) (lf 121508719730829) (lf 121508719730829)) (node (lf 516147) (lf 9298167914032467279916) (lf 516147) (lf 516147)) (node (lf 52232641372183) (lf 693631317019148300) (lf 52232641372183) (lf 52232641372183)) (lf 2039993))) (node (node (node (lf 13356032135) (lf 3195149) (lf 13356032135) (lf 13356032135)) (node (lf 10699552943005363372067) (lf 1144037463741677664) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 103916399665309) (lf 891811141905858572) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976408625308) (lf 7231844337501482516506) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 792721505079378060) (lf 3178813) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879653541) (lf 1144030863249358932) (lf 11879653541) (lf 11879653541)) (node (lf 1859779) (lf 12617441340) (lf 1859779) (lf 1859779)) (node (lf 16040911075) (lf 130852622024736) (lf 16040911075) (lf 16040911075))) (node (node (lf 10805780617) (lf 3441009) (lf 10805780617) (lf 10805780617)) (node (lf 4362477615) (lf 9371909845535072895004) (lf 4362477615) (lf 4362477615)) (node (lf 6376005711) (lf 7305631303900850290696) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 8781641078763290329156) (lf 2023669) (lf 2023669))) (node (node (lf 88521357615255) (lf 1116999920575774750) (lf 88521357615255) (lf 88521357615255)) (node (lf 1368215) (lf 9371846811632964010042) (lf 1368215) (lf 1368215)) (node (lf 16711950551) (lf 8191147079233580695564) (lf 16711950551) (lf 16711950551)) (lf 2072701)))) (node (node (node (node (lf 1106053) (lf 140204578824415) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843072142) (lf 1135014320024813612) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526425) (lf 8412724220483030745172) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 990868892426141708) (lf 1794139) (lf 1794139))) (node (node (lf 7379454317793297612932) (lf 3244315) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 99517145063587) (lf 1026906486611935260) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592303) (lf 891797393312735258) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 108861986488346) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 14295670941) (lf 3342667) (lf 14295670941) (lf 14295670941)) (node (lf 33538393350181) (lf 7084261378811794538524) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023060679) (lf 108863664685126) (lf 127008023060679) (lf 127008023060679)) (node (lf 136354878521512) (lf 120957285662756) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 51129505521691) (lf 3391869) (lf 51129505521691) (lf 51129505521691)) (node (lf 864788446912512144) (lf 9298023796645367906344) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6107619411) (lf 891787501600555016) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 999920069864292432) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630618117) (lf 8658083905) (lf 4630618117) (lf 4630618117)) (node (lf 88521357631641) (lf 878307492936286266) (lf 88521357631641) (lf 88521357631641)) (node (lf 9224227824150620029082) (lf 792708304630841352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 738668412804562958) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453732493) (lf 3227941) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 6912598055) (lf 837764098355052588) (lf 6912598055) (lf 6912598055)) (node (lf 70922862583869) (lf 16577200160) (lf 70922862583869) (lf 70922862583869)) (node (lf 123710025212065) (lf 738678305187987488) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10268893319) (lf 3473751) (lf 10268893319) (lf 10268893319)) (node (lf 1433647) (lf 7379472334386467536924) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 14764925020) (lf 13490512009) (lf 13490512009)) (node (lf 7449927727) (lf 108863462883376) (lf 7449927727) (lf 7449927727))) (node (node (lf 103914386186381) (lf 109960827043851) (lf 103914386186381) (lf 103914386186381)) (node (lf 11363716797751741530148) (lf 8265006130714777223212) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832804051) (lf 78074720927756) (lf 14832804051) (lf 14832804051)) (node (lf 974935) (lf 130856782774366) (lf 974935) (lf 974935)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 123705863905425) (lf 1135017070347386952) (lf 123705863905425) (lf 123705863905425)) (node (lf 33538661785629) (lf 74775381041160) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890928797) (lf 8117459183229922230286) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 79724190736521) (lf 3506485) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339370061833) (lf 1116994971833925690) (lf 31339370061833) (lf 31339370061833)) (node (lf 869299194305118384) (lf 11811577904) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789605) (lf 990879885126402080) (lf 15369789605) (lf 15369789605))) (node (node (lf 10268893321) (lf 3457381) (lf 10268893321) (lf 10268893321)) (node (lf 11745419407) (lf 7822284264148849655836) (lf 11745419407) (lf 11745419407)) (node (lf 1794255) (lf 5903588682303826657288) (lf 1794255) (lf 1794255)) (node (lf 8657707057) (lf 120958896275516) (lf 8657707057) (lf 8657707057))) (node (node (lf 52229017165851) (lf 878300893853155356) (lf 52229017165851) (lf 52229017165851)) (node (lf 93696104730989123072213014) (lf 9372080991117006307372) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038163) (lf 720652911562194956) (lf 14967038163) (lf 14967038163)) (lf 8523833403))) (node (node (node (lf 40133852209157) (lf 3326221) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368227) (lf 1117019164512288870) (lf 1368227) (lf 1368227)) (node (lf 106115557138605) (lf 1112510063635562508) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701855) (lf 7231862351899992031258) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1812127763) (lf 3375425) (lf 1812127763) (lf 1812127763)) (node (lf 101716705222793) (lf 1035951069262037088) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953868501719538221060) (lf 990899682174271556) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15503777959) (lf 8117360116132747804708) (lf 15503777959) (lf 15503777959))) (node (node (lf 17044376608787) (lf 3391859) (lf 17044376608787) (lf 17044376608787)) (node (lf 4362477609) (lf 9371954881531346681884) (lf 4362477609) (lf 4362477609)) (node (lf 7449731143) (lf 8191093033839028895752) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 130855037943876) (lf 2056439) (lf 2056439))) (node (node (lf 88521357582479) (lf 878300894658461736) (lf 88521357582479) (lf 88521357582479)) (node (lf 1515577) (lf 9150485886046581620800) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 103363488743436) (lf 16711868569) (lf 16711868569)) (lf 14020102025499227619388)))) (node (node (node (node (lf 1204359) (lf 1148555360443678942) (lf 1204359) (lf 1204359)) (node (lf 35736342749213) (lf 1026927929101942830) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 9298185957018279116896) (lf 1531963) (lf 1531963)) (node (lf 6241869851) (lf 130851279847436) (lf 6241869851) (lf 6241869851))) (node (node (lf 122891) (lf 3391773) (lf 122891) (lf 122891)) (node (lf 125905692598437) (lf 810734804009386014) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 10335182874) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051153) (lf 10335420442) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 954862087250788484) (lf 3260753) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1351112876781576228) (lf 9371657643955939688476) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 8486466154191170060422) (lf 135804584968272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255299691) (lf 999889285820432420) (lf 8255299691) (lf 8255299691))) (node (node (lf 33537319477261) (lf 3383707) (lf 33537319477261) (lf 33537319477261)) (node (lf 483379) (lf 9150593959243499175976) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 74775381278728) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 14898937936) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 11074084997) (lf 70926889590849) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910169) (lf 1144021520219095098) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026781) (lf 891787497708085256) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 8191147080333092323342) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 9961593097067773902854) (lf 3408169) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15503532199) (lf 963864887921655852) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 891802890870874148) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913040483) (lf 8117360113933724549152) (lf 6913040483) (lf 6913040483))) (node (node (lf 14429708439) (lf 3195229) (lf 14429708439) (lf 14429708439)) (node (lf 61027123585039) (lf 9150359765465805717532) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490495625) (lf 135804451029084) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 8191345257408394657840) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12684894365) (lf 123158389719136) (lf 12684894365) (lf 12684894365)) (node (lf 12416622757) (lf 7896107278036934131756) (lf 12416622757) (lf 12416622757)) (node (lf 16443416773) (lf 6936669403027247153164) (lf 16443416773) (lf 16443416773)) (lf 2023639))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 8264866511433774596240) (lf 1135023667417153620) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 95509714830349899919687708) (lf 1112473779751305228) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 121510330736797) (lf 9530114062) (lf 121510330736797) (lf 121510330736797))) (node (node (lf 97316511015049) (lf 3424567) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318121824421) (lf 963880281084444744) (lf 97318121824421) (lf 97318121824421)) (node (lf 869298094524989600) (lf 882808885621522483) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369543845) (lf 87969520812064) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268893321) (lf 3424615) (lf 10268893321) (lf 10268893321)) (node (lf 16040452239) (lf 9298023790048298139676) (lf 16040452239) (lf 16040452239)) (node (lf 1925339) (lf 6051171642093026263048) (lf 1925339) (lf 1925339)) (node (lf 958547) (lf 891820483728162884) (lf 958547) (lf 958547))) (node (node (lf 52231030448159) (lf 1008913529384468508) (lf 52231030448159) (lf 52231030448159)) (node (lf 1515671) (lf 9150422829054728552500) (lf 1515671) (lf 1515671)) (node (lf 14430036119) (lf 8781370831999322030092) (lf 14430036119) (lf 14430036119)) (lf 16980599019))) (node (node (node (lf 9740205152082650513412) (lf 3260687) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 55528088969251) (lf 1144050657881211000) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472877) (lf 9396215820) (lf 139101174472877) (lf 139101174472877)) (node (lf 105784551419033653416149022) (lf 792718202181648410) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1269907) (lf 3227973) (lf 1269907) (lf 1269907)) (node (lf 6789194545579406164104) (lf 1135032460087623780) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172896167502018) (lf 107764153057348) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023721) (lf 882795692287361060) (lf 15504023721) (lf 15504023721))) (node (node (lf 85232590957989897477251082) (lf 3539315) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97318524526737) (lf 9371981903129110954012) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449731087) (lf 96766150443016) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 999907975236288582) (lf 2056371) (lf 2056371))) (node (node (lf 122608365609119) (lf 1008913530189774888) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639541) (lf 9150593972437638709312) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 882782501369053196) (lf 16711852233) (lf 16711852233)) (lf 139104664395965))))) (node (node (node (node (node (lf 90119) (lf 139104597278908) (lf 90119) (lf 90119)) (node (lf 122608365592731) (lf 878300894926897196) (lf 122608365592731) (lf 122608365592731)) (node (lf 8120639529) (lf 9372081002112122585152) (lf 8120639529) (lf 8120639529)) (node (lf 16711753881) (lf 990868890010124300) (lf 16711753881) (lf 16711753881))) (node (node (lf 92918464454789) (lf 3375385) (lf 92918464454789) (lf 92918464454789)) (node (lf 55528894341157) (lf 783712106733486108) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905906333) (lf 135799082319884) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202833862815) (lf 103364428267546) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 14295441555) (lf 3227975) (lf 14295441555) (lf 14295441555)) (node (lf 12550791331) (lf 8264925054926368129048) (lf 12550791331) (lf 12550791331)) (node (lf 1630279) (lf 990900781685899334) (lf 1630279) (lf 1630279)) (node (lf 16711983273) (lf 108862657576996) (lf 16711983273) (lf 16711983273))) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 97318390276241) (lf 8265006123018195828766) (lf 97318390276241) (lf 97318390276241)) (node (lf 14966972559) (lf 882780299124572168) (lf 14966972559) (lf 14966972559)) (node (lf 8121131109) (lf 990900778263347270) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597603) (lf 70927023841401) (lf 1597603) (lf 1597603)) (node (lf 53328528777241) (lf 900827139937992756) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 135798813253640) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846135515) (lf 84671925010446) (lf 16846135515) (lf 16846135515))) (node (node (lf 1206988891270258698) (lf 3178785) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8412526040113757855906) (lf 963857191340261406) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325103) (lf 891800691847618592) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329633) (lf 8781641055673546145818) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 2080579607) (lf 3424597) (lf 2080579607) (lf 2080579607)) (node (lf 11611185293) (lf 7822176177757792567324) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453641) (lf 135805658841168) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925347) (lf 103365904662576) (lf 1925347) (lf 1925347))) (node (node (lf 10805813403) (lf 107212853870620) (lf 10805813403) (lf 10805813403)) (node (lf 1466531) (lf 7084360466799689891884) (lf 1466531) (lf 1466531)) (node (lf 1531287651155091538) (lf 122054918258696) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16443547861) (lf 130850474541136) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1351813) (lf 8658034753) (lf 1351813) (lf 1351813)) (node (lf 88521223381137) (lf 1026927930309902400) (lf 88521223381137) (lf 88521223381137)) (node (lf 33539064438813) (lf 135798813491208) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492372788973043740) (lf 103363622961166) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 96217938911367) (lf 3359023) (lf 96217938911367) (lf 96217938911367)) (node (lf 15503515783) (lf 1144008873016803372) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421857) (lf 12013830180) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 103364830920736) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 31338296188937) (lf 3318163) (lf 31338296188937) (lf 31338296188937)) (node (lf 11879702671) (lf 8264952078723155656732) (lf 11879702671) (lf 11879702671)) (node (lf 876635) (lf 15973376110) (lf 876635) (lf 876635)) (node (lf 1076488969238724782) (lf 11812208688) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12684861581) (lf 139651064135806) (lf 12684861581) (lf 12684861581)) (node (lf 16443154597) (lf 9371909854331165917228) (lf 16443154597) (lf 16443154597)) (node (lf 16443482325) (lf 8191048000041778364428) (lf 16443482325) (lf 16443482325)) (lf 1693423836756623416))) (node (node (node (lf 11208351879) (lf 3293449) (lf 11208351879) (lf 11208351879)) (node (lf 1335331) (lf 1026943873429831776) (lf 1335331) (lf 1335331)) (node (lf 106115557187741) (lf 1112492471449255948) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811344028) (lf 130851414065166) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 97317584773257) (lf 3391803) (lf 97317584773257) (lf 97317584773257)) (node (lf 11342766217) (lf 1008922874427998292) (lf 11342766217) (lf 11342766217)) (node (lf 1614019) (lf 999902477677985843) (lf 1614019) (lf 1614019)) (node (lf 61029808136231) (lf 122056528871456) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1253513) (lf 3391851) (lf 1253513) (lf 1253513)) (node (lf 26941189365801) (lf 8486457122796149047324) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960037978252) (lf 693629117995892744) (lf 120960037978252) (lf 120960037978252)) (node (lf 811091) (lf 13153992772) (lf 811091) (lf 811091))) (node (node (lf 52231030431759) (lf 878307491057238046) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564839) (lf 9150593965840568942644) (lf 1564839) (lf 1564839)) (node (lf 16711868629) (lf 738667313292935180) (lf 16711868629) (lf 16711868629)) (lf 17114816699)))) (node (node (node (node (lf 286739) (lf 69827243532351) (lf 286739) (lf 286739)) (node (lf 8191075032088930599054) (lf 954870334929666092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12416622745) (lf 9371972920119112007752) (lf 12416622745) (lf 12416622745)) (node (lf 1117010369560772760) (lf 8191345237617185357836) (lf 1117010369560772760) (lf 1117010369560772760))) (node (node (lf 6198790635083801870468) (lf 3522841) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88255274414891845003001860) (lf 900805697045331996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9298023808193998979228) (lf 16577052686) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161194702) (lf 107762474844186) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 12147957893) (lf 3195211) (lf 12147957893) (lf 12147957893)) (node (lf 128655344107682) (lf 9371846792941266337816) (lf 128655344107682) (lf 128655344107682)) (node (lf 98531217785703672605851654) (lf 13289021510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136354878750888) (lf 11006509092) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1286173) (lf 3195259) (lf 1286173) (lf 1286173)) (node (lf 864788446912544936) (lf 7379508369780556333096) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513262256791076936) (lf 8191246156226359771144) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566549) (lf 130855172161606) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2483101701) (lf 70927023808609) (lf 2483101701) (lf 2483101701)) (node (lf 10625756967207516225564) (lf 1116999922052169780) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325083) (lf 806229004821676040) (lf 12819325083) (lf 12819325083)) (node (lf 14967070875) (lf 738668409583337486) (lf 14967070875) (lf 14967070875))) (node (node (lf 774704907479523460) (lf 3326241) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8412526040113757855876) (lf 1144001176435408926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 10737836064) (lf 17114325167) (lf 17114325167)) (node (lf 70925010214945) (lf 130852219371546) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 5838725143) (lf 3359063) (lf 5838725143) (lf 5838725143)) (node (lf 103915728511117) (lf 6641602571436743295004) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 16576938064) (lf 13490512069) (lf 13490512069)) (node (lf 8523735147) (lf 107763951239216) (lf 8523735147) (lf 8523735147))) (node (node (lf 10537361549) (lf 107214464483380) (lf 10537361549) (lf 10537361549)) (node (lf 11363464596172608782372) (lf 8264979109117012951084) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14295916741) (lf 6493893502061884063756) (lf 14295916741) (lf 14295916741)) (node (lf 991351) (lf 130856648556636) (lf 991351) (lf 991351)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 1006706695) (lf 1006706695)) (node (lf 123705863938193) (lf 1144021520621748288) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738221977629) (lf 12013600776) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 8781532962685419290638) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 927837190414786694) (lf 3375413) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26940786663433) (lf 1008905282241953844) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557105825) (lf 96762392371248) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603345245797105700) (lf 891800692518862880) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 10330428900450345598984) (lf 3375461) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105015240155279) (lf 8412553052910864777244) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794253) (lf 1048695) (lf 1794253) (lf 1794253)) (node (lf 8657952849) (lf 108864268189756) (lf 8657952849) (lf 8657952849))) (node (node (lf 8117414157133615939724) (lf 1135014318682636312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 417831) (lf 9371954890327439704108) (lf 417831) (lf 417831)) (node (lf 12618104422856248672278) (lf 6493974566855176880140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056315))) (node (node (node (lf 7305658333200028598407) (lf 3244301) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11208532131) (lf 1117018065000661092) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 1112497969007476748) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 8117288053041151606810) (lf 1826911) (lf 1826911))) (node (node (lf 792721505079378056) (lf 3277117) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 101716168319113) (lf 1008923973939626070) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613893) (lf 16577429564) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 10738466848) (lf 15504007367) (lf 15504007367))) (node (node (lf 12416458905) (lf 3457393) (lf 12416458905) (lf 12416458905)) (node (lf 35737416605737) (lf 8412724189696705167388) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449747535) (lf 87970057289736) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 990899678751719492) (lf 2056437) (lf 2056437))) (node (node (lf 88521357615247) (lf 1135014319085289502) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023591) (lf 7822320312737077985344) (lf 2023591) (lf 2023591)) (node (lf 15101255833) (lf 96766418878476) (lf 15101255833) (lf 15101255833)) (lf 70926889607261)))) (node (node (node (node (lf 1204357) (lf 140204578824383) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 878307492130979886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16711688377) (lf 9150593983432754987092) (lf 16711688377) (lf 16711688377)) (node (lf 6376104027) (lf 122055186694156) (lf 6376104027) (lf 6376104027))) (node (node (lf 7379454317793767399558) (lf 3277083) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 99517413499043) (lf 1116978479159509020) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341807) (lf 891811142845382682) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918370892693662) (lf 891797397205205018) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 810733705035399300) (lf 3178833) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 26941055082509) (lf 7822131141761518780444) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489772093634) (lf 135802974634054) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136354744303784) (lf 8781641061171104284708) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 33537051025421) (lf 3416479) (lf 33537051025421) (lf 33537051025421)) (node (lf 864788446778294416) (lf 9371846801737359360040) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430150867) (lf 990866690986868744) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 14764703824) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630814725) (lf 70927023611969) (lf 4630814725) (lf 4630814725)) (node (lf 88521357631633) (lf 1008913531397734458) (lf 88521357631633) (lf 88521357631633)) (node (lf 1548349) (lf 846751500763291656) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 7231916388498450808846) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 918828892453707908) (lf 3309861) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11342766243) (lf 864785696119324716) (lf 11342766243) (lf 11342766243)) (node (lf 70922862583841) (lf 135800424497184) (lf 70922862583841) (lf 70922862583841)) (node (lf 15101321377) (lf 90170691190816) (lf 15101321377) (lf 15101321377))) (node (node (lf 10671546515) (lf 3490135) (lf 10671546515) (lf 10671546515)) (node (lf 26941189316623) (lf 7822194192156302082076) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512009) (lf 16577691740) (lf 13490512009) (lf 13490512009)) (node (lf 8523735087) (lf 990888681219424304) (lf 8523735087) (lf 8523735087))) (node (node (lf 121506572230797) (lf 109964250185800) (lf 121506572230797) (lf 121506572230797)) (node (lf 11363716799950764785700) (lf 9150449846254446313516) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14832804037) (lf 8781289767206029213708) (lf 14832804037) (lf 14832804037)) (node (lf 2040055) (lf 14899216478) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1543626759) (lf 3326211) (lf 1543626759) (lf 1543626759)) (node (lf 123708011454617) (lf 1144024269602144328) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570810909) (lf 98415418540040) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218701) (lf 8191246159524894654478) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 88520417992845) (lf 3522869) (lf 88520417992845) (lf 88520417992845)) (node (lf 10920724719606218145828) (lf 1135009370343440442) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 869299194305118368) (lf 12013928496) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 125909316706469) (lf 999887084515360800) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1253527) (lf 3506533) (lf 1253527) (lf 1253527)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 1925327) (lf 6493884492663606050824) (lf 1925327) (lf 1925327)) (node (lf 202318730346544) (lf 122058407919676) (lf 202318730346544) (lf 202318730346544))) (node (node (lf 18144022421519) (lf 878307490923020316) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515699) (lf 8265006131814288850990) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 8117288045344570212364) (lf 14430134471) (lf 14430134471)) (lf 8255266875))) (node (node (node (lf 40134926082057) (lf 3162383) (lf 40134926082057) (lf 40134926082057)) (node (lf 1859747) (lf 1135033563021803622) (lf 1859747) (lf 1859747)) (node (lf 106115557138589) (lf 1112511163147206668) (lf 106115557138589) (lf 106115557138589)) (node (lf 52232909938719) (lf 738675006653104154) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 12416589993) (lf 1117015862554853472) (lf 12416589993) (lf 12416589993)) (node (lf 11953940559313576148996) (lf 999906881429028932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 96768029491236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 32437673631771) (lf 3424627) (lf 32437673631771) (lf 32437673631771)) (node (lf 11215908654132681343016) (lf 9150611967044938924060) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5302181903) (lf 90169080578056) (lf 5302181903) (lf 5302181903)) (node (lf 2023651) (lf 13154385988) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326807) (lf 878307491728326696) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543157) (lf 8265096213702441074752) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 882782498147827724) (lf 15101239497) (lf 15101239497)) (lf 114852675792889672658288700)))) (node (node (node (node (lf 1335431) (lf 1148555360443678910) (lf 1335431) (lf 1335431)) (node (lf 53328528793629) (lf 1116999921649516590) (lf 53328528793629) (lf 53328528793629)) (node (lf 11585104751533025091634) (lf 9298276029010826690656) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8255168603) (lf 9396289548) (lf 8255168603) (lf 8255168603))) (node (node (lf 221195) (lf 3490077) (lf 221195) (lf 221195)) (node (lf 125906229469349) (lf 837756401773658142) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575611) (lf 12013748250) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329693) (lf 1071941381092147226) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 954862087519223940) (lf 3293521) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11879686309) (lf 6346436651858344083484) (lf 11879686309) (lf 11879686309)) (node (lf 8486466157489704943750) (lf 655411) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630370142700265570) (lf 130852890460196) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 51129505521677) (lf 3441023) (lf 51129505521677) (lf 51129505521677)) (node (lf 417827) (lf 9298167911833444024360) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 8191345235418162102280) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114357) (lf 1071978764487606352) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 13221568645) (lf 8658067553) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954585) (lf 900827140743299136) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311931) (lf 891811141637423112) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 96766553096206) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 9961593105863866925062) (lf 3424553) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11745419427) (lf 1008900884195442732) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567457) (lf 90165322604580) (lf 70922862567457) (lf 70922862567457)) (node (lf 6778806307) (lf 96767761055776) (lf 6778806307) (lf 6778806307))) (node (node (lf 14429642887) (lf 3277149) (lf 14429642887) (lf 14429642887)) (node (lf 11142328850567662002214) (lf 9297933718055750565916) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1646729) (lf 14899634270) (lf 1646729) (lf 1646729)) (node (lf 140203773485231) (lf 120958090969136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14832378013) (lf 125357412974692) (lf 14832378013) (lf 14832378013)) (node (lf 134702591025317) (lf 9371846803936382615596) (lf 134702591025317) (lf 134702591025317)) (node (lf 1745093) (lf 7231817308207136849932) (lf 1745093) (lf 1745093)) (lf 2039929))) (node (node (node (lf 10134560903) (lf 3178761) (lf 10134560903) (lf 10134560903)) (node (lf 8265006124671624773784) (lf 1144030866671910996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95509714830349899919622172) (lf 1112477078286237708) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103053717661) (lf 120955809267726) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 97317584773263) (lf 3473719) (lf 97317584773263) (lf 97317584773263)) (node (lf 92919941079177) (lf 1008916277358231624) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 882808889044140092) (lf 565315) (lf 565315)) (node (lf 134705543946405) (lf 8191345248612301635616) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10805780617) (lf 3457383) (lf 10805780617) (lf 10805780617)) (node (lf 131403384938639) (lf 8265042150715703230492) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053962173398220994) (lf 7231763262812585050120) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 958515) (lf 108864805060676) (lf 958515) (lf 958515))) (node (node (lf 17044242358287) (lf 1116999920441557020) (lf 17044242358287) (lf 17044242358287)) (node (lf 2023609) (lf 7379562419573154644020) (lf 2023609) (lf 2023609)) (node (lf 122609976631495) (lf 720652914783420428) (lf 122609976631495) (lf 122609976631495)) (lf 16980599003))) (node (node (node (lf 9740205152083657170950) (lf 3326223) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 55528357404707) (lf 1144052856904466556) (lf 55528357404707) (lf 55528357404707)) (node (lf 139101174472861) (lf 16577036300) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424664121374) (lf 8117360110635189665818) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1728659) (lf 3260741) (lf 1728659) (lf 1728659)) (node (lf 11745468579) (lf 7379400274593406222360) (lf 11745468579) (lf 11745468579)) (node (lf 7822338331541218279556) (lf 108857020432435) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999689) (lf 8191237164420267802660) (lf 16711999689) (lf 16711999689))) (node (node (lf 85232590957988797898440714) (lf 3252619) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106114751783081) (lf 9298275991627431346204) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972615) (lf 7231970428395444469768) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 13288210502) (lf 1859795) (lf 1859795))) (node (node (lf 87421577519247) (lf 1026927928699289640) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362543145) (lf 9298167925027583557696) (lf 4362543145) (lf 4362543145)) (node (lf 16711852185) (lf 8117459182130410602508) (lf 16711852185) (lf 16711852185)) (lf 139105000128732))))))
set_option maxRecDepth 524288 in
private def p38410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e028b0c35d220d457e4b58864a2bb443448c5149840a43a2040c561229101fe040800100fd452627391490cc5456e4389159a21e08ca8a4c5c30b664522499c9851265455e13882aaa2ab13b4393855ea2a71ca43938780a2a3007c184514f80ba0354067514d86ba442a8a5c05d0072035404948af91e622ba8a4c55f228f1c8c3908780a28b12ec11751438622007c0695141883a0c4289fc4e7007e14ec280513d877a0fca7c5c9731f0215e47be49738ade15b47c5492592e6249289dc1c9222144e6311904f0d2944de31687230abd44d60a18118a26718bc0c4513184ee0c42897c81b0d2944460219110a25b13b43c0512b8e4a449a894c023022d449e19388f4a24b09c4184512384e20a9288dc1a9223602c2890c69f0c89447e1d58292a23b104c26a511b8a9e061a88cc0170315445e2ae8310a203010c1389100a22b18bc0c6511391e621d2888c327016d443e4b588ac91af1c9418888d7061944364c8893ca2171c943a451098b761992883c7250622009c2af510586ba0342881c7250abd440619382a4a1ff188c34a50fd81a2034c02e80f0a1f70d7439288f4a1f31ad42b281c30c461a543328669102a1e8c40050f780ba035406650f389ce158c02290f2a1eb04bc49750f38dba1402878c0fd100d43be02e80db019943b62dd8118a1d71c9418850e981fa18bc0c350e7977202ac56c50e58aca035c0e180b0a1c700b405250e18f7a1ee434c50df8a9e152c86ec7bd0f721a3a86dc55106aa09d418550d9841612bc06950d784e200a286ac6f10e8d434e004807ca1a3071413250cf81be43361a980cea19707ec85850c98a721f3430984fb0e19431e016807ca18b046423b811c912f25ac44b48d784e20cca0f5c8d703d5430e1388310a18300fc04a50bf864a42f613882a8a177058c85cc5bf023142de2df80fd0092046285ac3a9074e00a2859c6f10a5e146a858c35d01a542be1ae80ce919b251c46650ad83de061a855c9211282163c2a18642a0e700d483950a9a14e0b9c1f950a785f6059404a50778092158483b50a583ea07e41f94fbb85663eea851c563016d1a5e02585028d271a5c2aa8692a143155c2ae8690a06b1ee4255903490431ee4410509f8fc2200284ec03f0a76140a84dc5bb0cd5426603d887790ee263442f50979b9e066475e509587ba0f6410b4915922a1522849c8fb1231424601a908f814a163c846c87511e62482845c4a509a94226052886f00fa218e4bf8862a10f067c73f4421873a05dc2105085873a1082841c3dd07b208324cdc99d1335420631081e302f541fe1f484daa0fb093426c507ba0e2029283cc87911f7264447d50778b6e13fa83ac89110d541ce05184f520e321d4479890087db0fb4106506f920e25fc43d506d8f663eea835c167012123964ce88e4a06f40dc1d950698d321aea833c12f0b221742824d049076540ee81d83b2a0cb1d543a88fa2a0c705b404850618bb21a4282fc16d04bd41762d68780a0971ebc1fe904aa0a7058c08b5005895e1d1a497c7af0f123f343e29053125d3f7616b83d51fba22ea46bc3d5200a229242dc85b11ad0ece1cd83b2a0b71ee43ed881ca0b3169c82bc98320ab265c4925051a0a20532829c99d130123064b888c0a0a322344c4504f8fb620024c3c8c112e2261a826c4070f5e0e6c3c5828120971f141d8904991a2260a823c4b10419084e2dd811e841f083c1f4821290b3164442c892b0b4d4116116904390da41064c888a8a07f129426d503d926a257e4b8895ea07740dc0a54973932e222242ec85d12e61daa81cd01f110d40de44488d1932e234281ac7e71041236642e88d907a922fe4c288be92b326744ac503382960f547ee888692df25c44b750318efa0fca0a7c40505b6053c445c8c112e2222a817c7b9095e2084411877d069a0fca816c523187d40ae15286e0911b21644465029874a1ee43f3878087930e8c1e4502782ce0252812c4970fa6107e1ce841ea04714fc04a502192b2267445d501f933a24ba80ec7db103d406e35c8163037e099247ac2710615201e31481869007201c3b7880289bb1e8c40244c3892a130c1ea8fdd11e9136626e83d909b140662e28664a02f07cc80ac0fd030d404e02280b0a0232ed44188bcea01f1294410500d8376402e02080b0a013176428c48fd92fe23f22e9c7b50ba5401e2b28041039202c27e1c0451f850d061a083d5119640164c288dc8a3713a428d5003808a158c0595001865a02ca7ffc3490e8d2156052886f10aa23f427b4ffd8816135a7fdc8711ff325ac49f4ff78f421e027fac15f022d22de4a388b69fe718ac3c04427884e07c40c24ff186723fa27f7c62f0abd0a36019828d014b026c0524fed806e0b442928feb80aa01f27f4c09d017d3f9e1a380ce9fcb007c00c82f901253f8e20a84da9fc3173c7efc76b1262265c4ba4903931a240a7eec99d11b13f6e013801f0de2146a7ecc05b017d3f5e17980929fab12c43ed8fca9fa721ac7e8c98d10ed05660ac83f2912326344484fcf9126264443c428d851a21bc45ac97f1169252e4a6894a9f9b16442e74fcb8f721a1c4104fc98f760af41f94fc789561f9c21a4fc18f263f027e2c58901a53f0e2b185008e831ee43a082c50df13f0635e86ce9f7f02ac1994fbd85ee0b941f94fbb8d7a1ba23e0c7af0f81) (ReplayFast.packedGroup 6 0x241e4bf890691b7263446d484f931a213a4a1c98d12851f664c787d88ed725f43b5491392f61daa488c9770ed5243e4bc876a8e3f259438f490d92d21c7a470c9670e3d1526489854891bf24442a448dd921e152246dc90d0a910f5647083d49163237c1ea488591ba0f52440c8db07a909b6458826c81f3220407c4883910a03e2428c88301f1004e428801290af215c009485390a6004a427c84f00253f662bb809d1fb14276273909ca03b1ee480e469789ce1a5a807c7b9201d147e274851e8a2f13a428b481d8f722072412c7b91049207e3dc881e8b3713ac2cd44ff89ce13fa411c7b910451be63dd86f88a3b13a428e451989d21462363c4ed0d8d13f627384fc8a0b139c282450389ce140a280c4e70a013f6e2c08fda8bc31ef42f0435f8b120d7a7e1c4e71f85472e06f834703de03442ab88f4a393167433251c781be471603485831fcd0c1601183050315470e18f88f4a383018c0af803b0a6a02428dfc3f302c20ef408b51bd91f621828ddc31f055146e617682a88c4f1ae480c46258c4e189283bc4e90a5a41da86bc03d21ad40662b09018a20b039c29a9104a36f15fc83051b581be1ae480d81630b76134412e90a500ce0d2c06791b38a96155433251b186960fca8d7c6d30db21e028d6c4e70b6e14128d5c31f068e09c418488f50aae1ca421a80d0a35316248d3c3530e8d4696273853920ed43362c490cca2cb057c8b251a389a245ca8d0c0e70a7e44128cfc047055102fe02d809d09c2218443c890500f601f405e80bf0a1a04a424e82b11fb946763f0830ea3370274430887900f602f40a181d104b945ce02f9172a30b13241a88394a2f31384286807b0b92050c35c85b70c1545860709160a2e701841f95165a2ca04627eed0c700f610147ee516d87aa23744c288cb067d45a62c286230d6a1a428b2c01d011d408681082d6a2c315940e18039016121a64798868a2bf17240a1860aa273139c83b5131835a201a882c16d01330be404bc097002a0262820c4e70ac216dc02584fe9d0b1c941a4830a92d70154863408181023d4c2b58f4e810302044b58e850ae63e72157c2f107e50a9e1578019054d0d7e033835f019d3e2e205811689a7134c2058ea3882a045a6e2c40d022d2eee0ff83f28c4b18943c04b5d9f1615cc2ba8f9e92d715ac2b68f88810315a44b581fb1d0a15ac04080d10aea0d745dd496b81023a142b58ed912d606740d08e09200e3e5a4b5ce850ad615d45dd808112d62d742b4914c96bb15ac2ba8bbb1db212ec1b284d916ba200c56c4b5d902a45b476c84bb06ca13642b48623220a0744102843522c215946e2496b9d0a02044b585690ad615d48a68bba92d715ac8bf8f970c4615d45dd916d1db212ec1b284d90ad2205488282050d0e10d48b48dc491df14fc04848e385f60fca2a2c3d511ee238a040c3650a8a02045ae81fb01ae200c742856b0aea3e5c8bc8bbb22fe45b47518bb92186107422f88ef12d621c40538e0897732cfc1268bb89d4715ac25e8fa496bb02041b285691d0a15ac2ba8ed9177612ec8b68f9722fe068426c880317723a8c0558b5c9d4713648b78205039e2ccc8618fc72299224e4c88892915b08cc03f915f115937ce19390fa976f010c155493d8046047243ac727226121b61f9806706aa034a39fd0411279150638b87150d861be2040c5690a8a188c5db81fb01ae036c35a90e10d2a1a44742856b0aea2eec8b68d211c1246146cd80a7005a21d443688f3132224044848861010215ac6cd80550b9215046f98f668103139c2b080810abe44e439f87a30f42034c00a85049be7149427b851100fa1b2437182cb0e1e17c43884bb7976e0d9426c8e850ad63b64359856b0aea2eec8b684bb0aca188c2b48df30fda3a8c0e8820522c2064c74e5161a2da15a48b08e9c9d471594311912f0d2a44e440a87730f4619940db91649be715948b49172977741947d34bb79d0a15ac76c8bb7033a38225dbc36509b237cc742856b22da15a42a28ed91c123e9425d80a710e621b44a3899111e222a47518833107e211422f841d21862ee45dd8bb7102a3b163cc88009d470d948a281d122dd3a167bf8e6b8eaa3e426f9d0651be615ac2ba8fa69be73dfc2b78f8e9ba318bc1028ea29b7b39ac6e88dbd032a37ca735ce6b0322067c7424e6b9d8a0664735519990c2465e4c8886c9f8f0e947e3493f927e25ac47f4ea3830e00740664dc79d46383c0cd8dc69d47065c0d18ea2a32b1f94410519386b20fca737c05d0076023a6e2d0c3156d10d61d284a9086936ee6dd819d032606846e24dd786ba3f126ddcdd70346066c6dd4dd79bae065c7375173a2e619a28b5c3a5086945868b0916aa3230d74392830aa31f0eac08e518d8e521e028c5c327231309c4187495d930a25728c3c725061945e60c791791c0e066c8748dc2a2f3063c0cb81a322f146160c78e09032e43c474e5183877a0a92884c6b32211430e199835d0e4a430a4bac9750ed545ae2a2854322d5439e8738b5ca3031ab47d2517f8fe63e928bec041035e45ee07e811ea2f343a474c5177803a06328bac01f055145ce0558bb8a2870d743929142a2e312f476e516f86ba43f28b6c313062a43ec787516b88be05f444888eca2c310748b051698aca1fb40e48668a2cf139c29e9076a2cb10d48b05163a2aa)) (q (ReplayFast.packedGroup 6 0x1fd2979c6e30e294bc61f987cd0e2d4bbe14c8028a5db15e433e52eb8dba1a5a974c22d25cf03cc89a52e583aa4b8e310817aa5c30d8487e52df80ca019c1f94bbb84062eea4aac5910d7a169c367895512514b76159902112e124c62c885cf0b4e415449852db81224b5404a52d98a8a24e42e787c70c32190a96bc61d03a6488c0bd52d585f203b2969c16522e54b4613a83f2a59f007c1554fefa28e3fba966c42f0866207a965c1692593055c1f952c7828e151449c52c5808e0f22961d2b5258308b495fd10f10f9419e0b39066a04f00ec81352bd8366419a95dc03d0122025417580eca57305541f952b780da0fca95ac57b03b602f2959c0fd256300ec957c5bb02ce0462956c5d50b354aae02d857703a60644954c0bd1fa6028a8ddc27123754a9e2da859aa54b013c03d52a3a506028a950c7251fdd4a7e185830f0572129c1b1529d81ae403294dc03901c202c294cc6f10e214a5e37a851ca52b0c5c052529384ee1b1a948d2811fb102660738098a51f0d0c185429581fa045c14a8028a51b045c3d58118a517128426a50ef83f6161c877528981b616241af90a521dd42be2c490aea50f16ec08d5285881a0f22867c589219d4a0e83884f6a50321e48cb80a4a4ff045c08c87ab079149f6287927b866a1b8c3a3511f8b3a13c488f811a82430484144527986ba0c4293bc6c909ed49d63198433031542e602490b8a49f15ec927527381fe166a92bc31705a2495c4b552718a1e41bc7ec41218756046e0908017023549be18b82d124db438c8cc90c6a4d709c48cf526986260292933c6310f01499606f90b306a60d7c0fc81f5214a3ef42688394a4c70154016886b10de240c43188fd0a1e25ac27b84f524c31af415986e90f26497e4ad89510d9d49760f791eea4b7011c15480230231494692880a2a4b30c5c7f69257a332438a92ac87910f6465c929c8fb10c648e691c90e2a177012485d525190de218c03d524f83c602f2926c5811f75492e2e4860a9223244448652499fa63f62923d197014d491643580a8904b12ac3f38824921f1b3c4aa890e9163257c4585243819a01941f951f58afa47d22dec5870d2916be2d785bd0f01490630e817e82d7185c321415982d6056291fd113014548f62909062a477143427a890311f148e601a852512d648de14184f6a46b129c8b5520f807e16fc9075233920a48c68cb80a2a45f240c42f522d8082047a915c043065a02ba914cfc712d1489e3f4843482770fcc09bc137027600a2912cfd10179488e44b887d01794886378870ca43f03941919219003202ba90ec01d0121486e070900ca4330c8c74252178de2145a90ac50109fe16bc3d386d30f013fbe2c28feea407480c0bf52138b7e13fa908c3351fd1483e29d84fea41b14f4048520b80c600a2904c4ff012217a428c52078bb2145a902c30b061a099c20e8853112a05fa901c267228148068de84f6a1f3161487c51ff8a9602c28fdc04323f547f68b9808ea3f70c9c05751f9864602ba809c563202547de1919002a3eb013c7f850d786920e52139c27321ad47ce1a48748a3e314fc30951ef834e40528f6c6b70d2147ae3e49146a3d3039c17c8394a3cf1b8c2e48512a3cb0d1c06851e384de00a28f0c61d02f9477e3798746a3bb00ec0af91db8b3a04628ecc1a720cd1b7e00c830a8daf1b5c36f8780a3af1bec3a351d58a7213f28dfc047237d474e29e8096a34713248d151d1805a028a858c069216146b62b080492359473e39290d58b0243528e6c04f0179472e1a980d0a29b054c0b083f2a25f160428c50d78daa1bb436350b381be0d4c2c480d0a153013c7f450a78aae0c2a840c58300d242ba839c58300d2034a833c0fd02310b2637982c8a0c30bcc04a504b86723f62804c1e312e63f7600480bc9f9b14cc28d4fbb8de2146a17ac06911ed0b8e17182f507e537462c1806901992d7602789a390d63f447f4498f8afe263a4cec06309d2435a4cbc92b0b45265620e89918b12450a4c7c62320c126360168fdc930b00ec854497f813641ca42ac03510a925f63c5904a92f70c7c8e549798076429a4bbc585225d25d63da906692e7027c84049718f663eea409c57f20111bae3d986ea8dd31ecc37444f589be13d227cc4df09f113ce26f84f289ef137c27b4423873a108a2e7c7b50b9d1f1e3da8fcc8f5f1ebc3e347c38f5e1f0a3e2c7af0f8917463da85d08f631ec440948118f622042289c4e10a25060604f818082ff027c0bf417d813e05f2285c4e10a15144627085108a1f1384287417b813e05ea060c09d01810ede1cd83b6875f0e6c1d743b187360ec21dac39b076902ee04e80ba817b027405e450d89c21432051c09b0145029e04d80a68153026c054494d929a2d724b4c5892299254e2c38dd0929b15ac4b948f78b0242ca441c8f71105223e47b888e922326144884885930a2212493c98512a523ce4c2892690af23cc42b48b991e622e243fc8f310fd1f664c887d891bb264446e40139322004a459c991116524de4a6893692572534495489f929a227a4aac97112a9259e4cb897491c3265c470426d932e09b2428c99710a125964cb899492a3265c4a848e7932e239a461c997118522764cb889c8e3f267438f40f9933a03e2463c99d118d22864ce88a0928f251c4d148f1928e23c2429c97f10a5) (q (ReplayFast.packedGroup 6 0x148403f8861232e46b47bb80310ee61db48038e1f01460674052818f032e3bbc18c845508a20c6c75881531e8e2b2c79080fd05ba13248df5455863602a2a28d4511eee514e2b084fca8a33e946d68143059614a403f8861232e058c77790071c3e06749ef544f951e2a442788a9495e72b7c57384f115e502d62b281c3016951360e5811aa897194c3d187fea8931a1c2588822822315940e680b6820f04440838028975b2afc2c68ab8974f1b5c025850496632cc45d38b2f08722cca5d3cb31087a110c5d34ba5809e4e5c03e421387460ea41094b3196622e942278baca88f50bc6f7544582da03aaa21cfc70e9151060189201287904c609a8131005150fe849858ea87b14a4018807aa87700d405254398ae23fa284cc571009e42647f4522d87460ea4916543786ae0d6c1f954358da61bb4949500991223f442bd9008916b22d444a54338f7a1edc30652a3806a4a8a09cc139005150c63768746a85f50bc793831b1ded50be18c83171df550b618a8de48177013c05d542b895a12a487554298b7218923e1c78b0f8541ee01a907b09e9509e2ae8555284b1eec3dc8742a84700bca10c04f00f9507e2ae854f016e0064187541d808e045aa0dc0fb022d215626f8854a8333f447ec49739f9e25caa0bcc8b1fb2343a9b1c047023604641d19362a82b45cc04a45158bc214543095413809e4896912886aa82306ac9f3540f83a21a42a06c0691025502e7ee817aa81300e40708090a80f3fec32150b183f642c2a02c6170ada2372a01c86f232e23f448c84f50b1e167434d8666a803016c287466da7e2438a333c6670a9e19b29f4d1971fa24fa405153ff8aa20c429fec03527354fee048809305724ae29fcc80d0cfd4fde1a384cf07254fd602d850ca41300fc90453f39f8e43aa49fc4f5127e190a9f8c02d009e42a405e90c700f612740938367056226329f7c52326fd4fb60b293eb8776045a9f4c00101794f9e2a8854f0852062c9f2c023061d4f8e02a850ca7c306649efc035014547fe01c91ff229d4f7607e93db8852062a9ecc589229d1f063c387c0a7af1f6c9eac683201d0afe01490b5057e0fca3eec7dd0fbe157a9e9c36103f203429e8c53700c649329e7c5230b1d4f362b281c30cc94f2e39291c2a7931f6c3ff53c78f161f128b5c49f22d54f16128847709ad4f0e0348583019d1f463e88810a783049c0a553bf8fb62082890c61722414da604e81e30c424da405e48c385ae0c7446188bca77b495485453bb8c4616142af51b9809609c436e91b8a773000405151ab92f646aa9dbc32d016d4ed60cf8f4d26fd40060219000a7671d5c4b693b192ba24cc37487670b9d4ebe431934ca693015430b9348a75b2304469532fa65e40524a8c2d712a21b3a9d5c0550062137c4308905123201ec286858f028a1a9411380a312fe21bc49888fd0f2613da131c0df03f6098a8dac1bf23693c963118f24a75318a4332495192a222f29d3c55d0cc94e9602081c9016d4e8e31793a1835e40529cfd39d211a4dfa9cec02d2737067c0515399a6fa163a9cbd22510bd4e5630e8642a02f069c80b53938f6e1c3a9c8c6dd23594e3e429886ea71b161c0fd80cca71707ec1305389a44a245a9c3c6ab03a615c49c1858ea70b21fc4905383922e3f448e6538183a602f29bfc6ab0b1d4df64348920a31f004c4288880851f22cc009828f01e6463a9bdce871c8e45247ab4e458ae239127a8c90712353d3684680a29e4b161c3484ec38c3a2372722c56b0ada15bc7618f511e4a39147a6937983f642ca2dec1fb0b794dde9468780a6eb15ec0ed80c0a6e7007404a53718c5e08529b7c563241d4db643c936b91f613d29b4c87f12294d9e01885770a4a473483c84f6a68b1ea49a252798e4a49e29b2c60320314d8e07d83f2a6c305a408c48ef82ce23ba9afc7e122d54d760a1811ca6b303649ac535b85960e429acc323068e02cc0678551003e0c2a9abc8fb09ed4ca63169328a6ab01042b19342a6a718b42af535180b615dc05e534f8bba14629a6c03109ea4d2c03d53498c36186401885250a1a01ec0949348a697167489a534989ea13dc286850f0b421af47f053478a7e025a884c623039244229a2c2a107914d0e29c9212a64716fc99150f7a1ee12b48a753418cfa172428c533f8672030299dd33b09e94cf603184e90a6a204a98ec03926393fc62be8ff0a67724fc0b547c387fa1f0a99cc94312754cde33486650f461f743c053358a664932999c069266313a4299881289571f9c255881ea59b06349668698a65f12a40c5520980ba14c42c1920895eb2b7c577850915e94cb639485aea587076c35092c2a39703648e5532b82d64ad443f8940a6531ca42af532783a64732992c5b7264714b427f5321864602da98fc0450ac64c76071931b864602ca98cc0450ac616dc29c84fea62f00ec2e291ad0232047c3d4816507914c5633d872f11b54c4e3598662a623082c87e530f8c2a236a986c3ab05114c2e984814301294c2617388e2a57305c495c53078af2236a8d8c0cd2362033a941d28301514c162788a46a3270d548c953038412082c1f951b1895a46c2980c69721820a7c08d52ff8b3a05ae350816aa5fb06cc07e818aa5f7218497cd19723a1177e2ef859aa5db1a8430b92eca5ef03cc007811f25eb0eac14847f59326) (ReplayFast.packedGroup 6 0x1abc9ef8b7110e2443c4238232966312fc5988193033a3722282c7a50f46196c282811a97bf12f475f4b559d8e13047934b458ada163a10ec4c1043a3c9c06c8e471597013c2b891cd10ee50f2282c6570cb608943d287a30f421ff43cc87830c6a09540b38acb0a0a2f7c7a584bf0c062fbc8bd8b4516b62d541fe93c720ae16aa8bdc19d032637ec8be8e8e97bf180c5ef514383224f7a5efc7990ffa1e843d282250cae1e8c0b38255159614140a1869b0c6a1acc2f78bdf097e3d4c6c18f570e2e14a42b682cb0b1e4df403f4bdf82862f7c7a98d9b1f3a00c48a1917b114e22ac7e88863256a01ec72e85251efe41660349058a2f708c411981d5033a3a748be8e08a287013402780551cba3dfc82cc5830a312fd633c812f12612fc62c0921697bf1e0c5ef85290a46364438686f10e9e36aa5efcbdf17df13641c5871697bf2fc45fa8bdf17de16441fe8b59a0b24f1a598cb5316aa13c45ac4b23882a135a282c2551d96141476c4acb8c0613f2282c2551ade180c294825502861a6c38b82cb00fe218c48d858f0e9e15ac77692211da111460c8917b1d0d0db6141828508c10896228822502ce36b2112cb310cae114411287fd1eb61e943d187a10f322b2c70f836d1f4a141434d8143014a21bc8cb8863123251cc02a8f9116463ddc29684fc964714a42c7856f1f721bc43874acb8a0a196c5658fa48a0b00ac01885051eed2b2e34d814328b239a456586b91ddd2b2e7ad82191596450c06c8f4709b212ec5a28b5916460a14a315459809e15c4a398863123646b47bb92cf8a52163a8a1d461152a2a2454182851e412cc622882250ffa1e943d187a10f3251ac598946728d636b47d287a10f461e943fe8f5b044a11440a187991662450c777836d005a0674a3a80a91cd221bc4388863221e51cc02680551f2237440e8822d0d4a4cc47db5143a59e15942b08e1f1eee0db40169475014a39a4435886f1122218c8a1943ca59f401c70f836d005a51d40528e6910d621bc4488863228601eca1e852128b1450e00480551f2237440f78eb1032e5172861c015259d2cc66d6814328da2cc47ad8e1f1dde06746d6802d06da02a4437886322863e9470f8dad21861484294945989fa3dda861c02d218601ea8a1cdad0ac23e947bb943d218701547c885330e2d2cc670f802d1eb60db40a1824704a608eca3b8e6901be3e947a380a510d621bc7e8886328b22cc4332854b0ac23ddc294943d00fe013416880d31e420a9c180914328c92cc670f8f5b06da3e947a39471083a2cc48619464a8e318a47588615005a0294437886310d622440bf800928e151de7d29475809e00b4052886f10c651cea1e807b1eee1484a29546d9b5a050ca368eef01ae4f347348fa50c4618a402785711f6e3ac40f191cd10f6218ca38d1ad287a3ddaa36c14328da3d6aa37c6a51f6d51b65658565008207248be8665023e3ac431180f31f6e4b940ea8891114e08b43528fa4a8d7059c22845058ac21412228c7a50f46114408d502387121362228c2250ffa3d6c3d287a30f421e640c7865b28d63c848d681c91eee387c01b836d015221ac448890308a236b401d811d003a408aa35c2250f4a1e8c3d09469808e047401182aaa8cf401c70f54639e42518619382a6a8bb013c02a8e691f2237440e881fb02f618847db445188a2184c30685330a4217247c88fa50ad61432a2dc54302f50db6189831b054e3c82112c7fd0f4a1e8c3d08799044a516c1b69006a8b71e643d187a5044a387ca2d8dad005a518416580a310d621bc448886328ba148422890c6a8b71e8c3d287fd044a1e643d0836d0076047400e88eea8a315dc9fa436d8fda51446d6808d010e140c7bb945b06da51860c7811a86db387c01a82cb014621cc46688f128c23bbc07380db1f4a3d1c734946306da51963a98fb886db00d4051886b1fa20db47ec93d11f21518e70f8f5b1e8e0c6422f83770ea6107419a9462a8c351847d2546391ae3ee2a30c219011a3d6c17c8f4709b212ec70f8035014621cc4788f5b1e8e03b418c845f0ea610747dc93d121863e442918bb2a8b7072408d5451a35a3ddc018945110c2465ca2d545f8ae2163aa28c2cb28a2517608d865b0c255146018852128a201f2a2dc11b031e07240518e1ea8a301542998f9088a301547c880090236063c32d81bf03663bbc75892e51f6e176430642258ffa1e943d187a102ce114411291ad1eed08966d681431eb6514442f8fd1044a5166a2c8e1f033a065c7778eb1047618a48f7545995963bbc12a93cd01ae188c3148e691f4a3edc758857128af078c8e64acb832645f47584225828636b4a28886312362194887885f1fa221848cb80311eb6028c70f82250a42515c7d28eef0aca36b456580d91cd2013c2b880bd256a163c0e98fb70d363ac431181b70cc92b2e777856502863d1c0e48acaa8af09549e680d70c4618a47348fb720123ac2565c4bb04661a6c35286650c463eda112cdad0062050ca288861232e028c70f8acb1f4a5164431891b10be3f44072838b01b23bbc734804f0ae202f42c7822528ad51667d28dad1eb63d1ca2c8e6901ae3bbc26c84bb03922d4aa2cc14301724264077824704a60db45a9545796a6074c0db8eb0a8a30b2c03f8acb8a523e92228c1671b5a1e843d187fd1eb60b2c0a187a528a2)))) (q (q (ReplayFast.packedGroup 6 0xac42029032821304240df87a50f46058c08d4231809e15c410ed39900f50426112821d021208c40e48ddb0d5e1152118c7a1044a042411884b90d5e0db2282c1670c2512e68d68eca86db46b47b3423181421ff41128505043a0424118818f006a4f7c437887110c6443c1b68143097212fc35386af04563e740e881671b3603a479285d908c23dfa25cc1431db2059c3518d6f1dce50f4026805526623b42230c0550a4a01ea1b6c21d0f321ff43d087a30f4a089428281090fda063c11893df10de218c435890310e623c401a80a10c2612e4290860d0b920db476c853f0a6635bc768856b27c50db629084bf0d4e1abc7ce85d908c214fc7bf8f0f1b3601541b6807c88c324f4a348387011a03c2118cec70d5e3d4a0f5c5750a19042610e8505044a1e943d187a10ffa1e6408481eb235a07247a58df5031e4f7c8cb89190c2614842998f531e9e15ac2c741eb8f321ff43d087a30f4a0894282821d02121e0c0f5823108c213645f08bfd07f62d5c1da827916123efc5da44618f321ff43d087a30f4a0894282821d021208c43c181eb06ca1184811838706fa2f845fe8bfb17262f5c1fd898688c31e643fe87a10f461e941128505043a193c08482310f0607ac3f6876f08c22c040c791ad039206cc49e8b05160e2c241c1916b06112c265f0828717f52c1e0118019023924f6023893d05592c166f28e791e024f7c438910f045e07440ea81d31e3638c42c383470d2a034c7e3915096030d945da8ba917962f241c1838b07f62e8c5c6898785620a1448ec2d7096b261c3e24461831e46b40e48ecb1bb64f7c43988f1123a2ed42308bc907160a9c5c682851d6d08c60c784bf16be46b40e481b31d96376c11884b5123b0c6c75b804708a108c61c382310e2e12e629092a2896b12cc5d48bcb202210e47e38bae84630e1ca348eb704620a144238be68463211c5ce41eb96222c240f58847161507ae1fe907d20460e0c1c58365160a2c1c58082810562415a084c1b3039204240f581430462063c25a84b9097e3b9c7388ddb27be21ac8cb90091232247225cc18f09724f7c4358871232e443c48c82331dce39c4804891d9c56037476c8d6f0ada4b3a25cc18f1bb6385c6e482331152229c45588932012218c9728db50012037422a943d1ab112d626c8b5f17ee2fec2788bf3011603c2228c2710559113e8ab83328213050c118818f039246b40848ecb1bf612fc11988a9232e113c26c8f2f06322ed40548333005a455c0448d88889f063c1188ecb097e08cc4549197014e028c189831b005a3c046c482eb054d07ae0a18231031e07ac22782331152443c8cb891d27be11542288755039237ba228c4510a4214a429181c91c0235642748063102511560e48e0888a3163c2b8856b08a207246da445181b24ccc700444f8286063c73881c91bb64f7c435886f232e224443189191db2113c22880dd1ade50f4294804d0012163c2a1856f02f63bb40e883531f8911463aa8ebe83d719bc0c784b9097e12f425a8e711d7e07246ed93df232e2464437886310d622440a18ed9089e03740f58d6f287a14a4004945b0b1d113e074808901161c5a0f5ccaf196602e406e8d6f287a014402981ea8463063c76391ad039206cc7a58df51d0e4f7c437887110c6443c119822d16aa07440ea81d31eae391c2c380dd1b063d4ca1e804d0e9e034c1a98f58843b141411287a50f461e843fe86350236050c22886650c4618a48d68b31089e3b1c7ab8e870d4e07545a381911bea010405b9023043a08c45fb8bfb221e13c448e8b451ea508767638b5501c6360c10e8f52889f1e943d187a10f321dbc5a48b5b16c6113c4238be1204645ac5d4844717b5113e3b78783089e110c22a8b7717ee2fec5f484f1244e40d45f98b87180217cc5fa8bf896ef408c8b58bae96c72f9c227845517fa408c5e54b5b8f4a1e643b7884516b62d8c4258be296c7408c8b58bab088e2f725adc44f088611545ad902322d62ec25adcbeb244e40d45c48c05043e19d47734b498f4a1e645a38b5b108a2d225adc7a10f322d8c42587990ede1e0c5bb8b5b204645ac59e844116a12dde1fe83b516af23445ab4b6396c621145bb4b63850a0a1c4228b3d1656408c1c38b5b16bf12fc5ef4b598b22169a5a3c7a50f461e843cc878316e22dbc5b18b4707fa13c45af85f316d616445ac4b5793064f1a598cf4b1d963dc4747917b097e1a9c0ea8b571636128c59144518ffa1e843d187a5044a14142b084511e963b2c7b3917b097e1abc5a38b5709b2408c1c582a716722ca41408f0088a31ff43d087a30f4a08942828799023615942a8854f0a96050c3c1816701e203a41b2845117de488459888a91156465c43193df1ab23824a1e86af0a52014c5b7921700fd2cc625f8143046608ac35386af03a23e7479290150d2a17cc59884a5164548866b78ed91bb614a49ef92a310de218c03f943d009a01540298ed1242e1a8c9988ee6a42f2dc45a383fd050a415e16b93ad07692fbe0748bef1ade3b646ed80310a52065c738901501fa4524062811f1dce00642b686a320ad2fbe25f8193033a35647048dc90d5e14a480a914903a2385c118856d221e24742c7445181d202e47638d831ea637d401886af0a522fbc0c884511d0e4dec00c90150ada031482bc58f12320c2c8cb926897df) (q (ReplayFast.packedGroup 6 0x418c1658cbf01ce333c94a831710e622dca76507599c2137c04e938f009a016c9268cfea0cf06649f0907524813386a7e9505033e068c0cc818f0a4200d426f809d07420e7ca848ce11726167431d945f1232004c02d94ff0076419a670c521013a0e841cf88f911fa213c48d805b29a653fc07e853519c2329ca728d0aaa1353f4a82819f034606640c78521006a137c04e8ca91932338c80b815f007603f4a808d1b022e16742bd8617078613d483d8cbf11f20c4c18b88db199e1c64a83c349176154160cc818f0a4200d426f809d07420e7ca82884f10d6217c47c8917014a2e4c27b863b28be326462180fd269a01f40238283197d541602d804f0a6630f2a7ec52109be0274a7e938f27be013c43591971886224448c857129a64dfc9208c4b1862405c61654fda9fa540e290950327fa465c48c94a70a6a33faa81c52109be25fc9ef859d10d6224492094ff2a0214d465355018076057c8ec54ff8a6a3252920c3a1073a4902a7ec4df013a016c9c7c3a1073e00d49c793dea00b40143a154fba29a4faaa7cc0fd272d53de19a8bb0a9eb1ad433254f38a6a409a5f4c04717d12d7e5c98b5f27bd53c626f897ea427012490954ef90ae2482851c045214543c60d990f0a9db0e7c1cd8033051153ae02a943ca9d315ac2938b62a627188c98944278356109aa72c1f329c9539e1908425068a0c22a72c62f0356061aa71c4250619418e01d9062a9c34ae404a52af82ce4abaa6fc05d01b6418a884c5652211537601c832301c602baa6dc1870aaa0332a6cc8f912023f4443493f0a9af013c8cd526b85da49aaa6ac1050051534e2b6869d0b1d53462ec853317e1533e0349334a95b15b4a56513da3c644f2a66c04f2569532e30b8644a25b13ac89654c98aca4e940e4804101fa18a48be81190cd61e9420783270791531e026934ca98b036486654c38a7243caa60c1af229152fe9668fd8a97b51d442f532d80d22d1a8aac4e70abe4554996535b866a4d6a908c57124213ffe3928ffea9771c948d454b989c2185c2b988daa96f1d1c3a284b10e463f2a80bc62f202d52d63718b62a96718a40d68626a96320243a14b4981be2d22a57c03f0a6213fa992c56126494e0e2b8938326fd489e47c89011fa221a47f4836b00f906de2b281b68307060c91354ad8d4a163a9fac52527e940460ed857b0d42185c80854ab81fa0632a54c5d90c15529e2b8937ea94b15ec05e5211a4220c2a983c617260d528e18b80a88e9708f459147458e96155c3a254a181fa06128f1c4e900da478aa4fc5db0d214f2e1a493ca8fef1f4c3fb549d8f2a0ecaa4ac795088252526decdbb1b79526e3398150a93318ec5ac5497856a1cd48365495850e0ec2a49c129029552464b78756a91f01dc16d548d85620b5aa45c7910765522620594878f4a0f22842c7d3210952162b89413a8264742a41c96513055206290907aa8ff167427c47d58faa1ec297dc02d009e4bec03e547d866a0e3aa3dc6c9254551e625184d6a8ef10443cf83c8a8eb15dc5d75473890619aaa38c9bd005151b620b908aa23707bc0d4911b016200742a580cca8d715749bd5467800605eaa31c03b20d54046808867ca8c321fc4a4441988320fcaa2ec47b09b1516e2328fc6a55f00ec9b992aea8b34e8c7b85457838e0462a07c35d27b10ee601e83b905de0a92a06cf4b063237eaa03c329022107360e69296a7f700cc94a53dd814a4f6e18990faa78f18a49ed53ab8ffa1e029d4c3c3054d4e661f99193084a0c229cbc42903094dee0d893dca6b30ee417882a4a68306bc80552cd866a44aa962c57b28ad4a5e0219296a56f07342b28041065202da94bc331016d49f62c180691ba214640e885c90cf949a6392874ca40f15fc903523f8bb212e2910c5d90c5e0074966521780c6024a8e4c42f061145ee2a8830ea2eb10748c5515da2ba19128abc55b00511b7e19186dea2a313a4a06514f80ae075c05e511d82ce025a87bd39700f54346259822ea14f00548ba507d8aea2d8a82bc03d237540464a4887f01793efe1848f258046062a5fdc61d03a605f25fcc18d00460c225fbc4cf21a12fd63548f7697e704040f6818697df0ca40e080ae97d706848a24be987860a925f3c32511e92f8e034924c97c306c48a44bdf85be09bc1524bdd8ad64eaa5edc03f0a052f5e1fe83b497970e7424c8544979311f44014bb58a9e18cc90a4bb188520c325c4c5771711243e38e890e975f016c7e8890324fa3fa236fc0d9068e1b7c05980150032429c06746df868e152c2a886df26b12eae30e819502f52ea60ce80a8974700c429484f4973b453c87b93fa972700d427a4b8d8c2e250c7e886a1256a076c02693409713240c7e8805b27ea02f42e4940e970f013c9f88283218d2dde1388429061d2d8e02a850e96bf063c8e44b5b8c8a48fc4a04b578206166a5aac0d7169307ec6e84b4789d214b4409475da0ea028a2d5c4cb05d20e5a2d2d407014d0f2e2d5875d0b49054609787c6829305441e58148968b00b41184b3180da4a5a588c06b256d2c2e08d80fd0f3e104496281189613158c27f464f8c9e3b9c3518ed8960b12c40c641b7836e4ea2580d00910d5261e9988e588c9f1abc3538f9c8973188c2bf868e88ab0e2c88e436d8a52013c2b8886b10de3f444318fe9017a01f4a1e8127093a) (ReplayFast.packedGroup 6 0x3642a96c6290cd5549ea93952b81aa54a602e87f4aa4f148c5ce8e00a5c34c24813417182e24ae45dd92e0973b2e742908be31e7654968328fa4a83f0754310867ca2330ca421481b527ce507c88c80b6aa4703f40d78118aa4303f40d8941caa3f18a40c4531187e6464c9885401813e5002a55c62f29552e762948b9d1afa14a42908be30ea636aaa8ec4290919546e36d8780a66f4cdc2af4b9d8b0614845ce8def0b062e745f187531c3954664bc9192973b017406a80391739545e0d794a0aa2b50a433287fd0c4950a633494290ccd4bf631492fcaa271ab4a88c4bf045d4bbe1a780d109460e4a151c2a325dd543ea5581ceaa1b3fec0545177840a45dc7e251b180ce46c2a85c0df00d237440fa91b0aa131eec3de80690a3d41c6054907109e9541606f834f03f2032aa81c69d0d5236a2a7fc39727ea0992a7ec4cf1eb553e626882f7072d39be0af8e6ea9ef1a1c346860ca9e7019410485db01f6055c0a054ed8d3a1aa477554e58f76147aa4cc19f02d552262ba93e2a88330a4a5654358ada500631088da927b0f0c49e82a727eb050c165807ea7df18840ea817ca7db0ea41d2818aa7d714a402382a7055a0b2c011941d023e050c2ce807f237a2e8a9e9c6a50d5e3eb29e2c0cd03fe46c29e0c7551eb54ef60e888090cfd4e9634d91b2a72f18a49bd539381fa06c402383c3023d4da63199266a46b0c3c91a830aa6870ef48c95323840a43c296bc0230309114602383c308a14b562eb8780a55b161c0fd80d0a52b006c01382a4a5271ea41e45243a14a490a90ac7bd027a0fca8ffc7bb2725472e2059478a37314a49cf51ab909e217a88dd4b9122d424e84994d2a1b315dc9de50758af64da2833c5392429418e0ca92d69f9f1e5ca4c4d1b8ad64fba685c529288133fe1fd93c099cf15dc9fa4bfb832a2fea5d4c02d1751338e01d93ec99c3037c8d54ccf88164f1207cc3a101f1220e1d0888284db0e7c1364851874221424bec39b12f91d2e251874a97bf00f45ef4ccd81ae446a3eac5772801126e24d87d497af1e2c5eb4b77864a2dda65ec727286932a606a91fe994f0c7c8dc4c9980924d0a64ac58927a5324631592ac98ab16248e54c4b80924c8a621c58721b130f62b293a4839b15940e64c3788f25222584c045161130d6393929284e71c8413941819f9e0602618c0e7099e0e5a616c84f10be01f2614d09309ed309e0d992b2930b04cc10a494f80c653ca470c6290b3a1ae433248df89420d8a409c6c921791cf617980968c83185c33e44f98e7a19fa1e6c7370cfd0e663988fe88133026440983cd1a8a15f401a84df013a02e41d0839f02ce0e6467f805b10a64e3c43d818f0346067c7f880bd19c632a466781d1099e039c12d439982ce419c64c803b01420e640318535052a4b6a04cc8130076028404e80b909f2059c04c8219033e1904a8192da8133059c27c9067079a351446f8ca70a7e02643a98ccc91bf018c29a902702ce00ec04880a101720e6496a80e7052a1d4c648429580c614d481384e902ce00ec07e81a7251a0a5408b89790792109c46f85dd03da050246fc06312f226147e487bd0a39204e1e68d450afa137c04e88e11886237c27c93fd033e1aac61e886b232e444c9c784e91fa22464026858f0a42204c625861703b6245439880c091c3419c1e68d450afa00d426f809d07420e7c027939710a64e3c64c887b031e068c07e80bd1a36338a46fc8e111be419c6218c2d186213e480b8c3d18961a7430b894f186e068c9ef88711ff219143f98c54929f13a461388ef81fa109c26781a726f610a4190855d29420c3c244830d03da007c00c83bb057d23861e68d45006a137c4708c43079a1d4c6a248e1813a0e841cf804f23ea214c43d48df999e4e5c61a48c983a253e23fac03b11dd1da60b493ea8ecb069c0f894a1093e097a3afc3131d090f3e1a48392879b419c6148ce709f20f349e88c94879b30a427c8ce7013a0f3432083ce8e3f13a4409464189be0134031938f033e329a27cc571006a137c04e83a1073e016c291884f271e23e448b84f50c76163a1e7cce70076338405080b902ce4b6a1e6cce7185215c4670872b006a137c04e87650ebe1da40af9501202e16741e6804d00b6418c07383cf09f221c48898ff911921a7430b8641122a190c3aa871f03461fd2464d24d1a1513e601d8095079e4a5492682f319790f3e9268ccc879b15c401a84df013a0e843b283cf079a1d7c3b4839f109e214c43588f910f613e47f480bd03a247bc30a88df0e3e23844a788c90d9e4a5419f4ce798524e5c833907519ce30b29cbc571006a137c04e83a1073e013c427938f11f2245c9cb5075985215c401a84df013a0e841cf9075109e4e3c47c8917033e30c49cbcba3248318ec9675075985215c4670804d00b6013c61e8c3109d216049fe881310d62e346254ce799c2137c04e8ce7034649049c74ce79852338401a9241202e137c04e83a1073e213c83a8917186e339c29494d2a483013402d804f249a30f283ac1a701fa15c426f809d07420e7c429887b017a346e0e893969853419c670803509be02741d0839f193203f483a818f0346067c6718ca929ca109c68d857b0c2e30a4621804f109e214c435887b11be02947f48719062653da614cc29006a0e6401d815f27da045c8b994150786))) (q (ReplayFast.packedGroup 6 0x50720bfcd9b1db244247cb94c11d3a05fc7d183771e1e219c48088691fda5672433c61d013e348c68f866f0062137c27b84f50d964ccc7bf8fed0aea218442f88db1126240c38e9489132a04b40978baa86ef530474e861d013e53cc0208d251a4200c426f837711f223fc4808ff910d2219c193827126663dfc040805511b601f438c82cb11ea4d0c15249958b42167c7f048cd926e173a433c61d032a567c2ce91810c850ddea79893d0082349469084f70d920c9c13882ad077a0f1c8c99153224d05fea608e9d0c3a065404f94f30b0e00c46f98f0f05a20ddc47c8901112221a403e8009175605fc0e8899486ef0b4401884df09ea1674a678f7f00aa3fb4433885f119a240c86d8f53010212ec18a88db0a1e0ddc38c927aa1b73494690872506ba436c194830d061605a421292d0ab3f0f0c0e380430236047c0a1802300fe0b2ca98559da6663dfaacdc07b00fa050c1659468927b16c449e4c478b76311a5cec047173956667048007aa5614740039552a04325c415981472041203e2ea8780800f001c40795979e8a56563a78f46aafb0754310867e901f001c75f8df31dee35f44079055a99e3cd2407c56b101e4b3c4b3c6af1e8d203e02a856b0e5600c466c8cd51232247c48b891b11f6251c4818863174613dc9f18b6329d601f436686cb0b2204a44b882b3028e256c4b0896312b23d1c82a8967126e15144c086af096e169c3f785cf101e1f144265575852e00a2930c0550ad600c448c8917123623ec4818863174613dc5b1926100f9001e003946f8eaa3bba89ac6a91ddd24f607f8c90916701f43649574800f001c3aa8d50800f55bc49e88b3000d436e0e3922d2b210c1e3e3903d12e1001e0038753295a0c1c283957d000e4ccc183c7551f62346c7c840078062246448b891b124223ec4a18863115e2e8ca37830705a201fc03e8143028e051400380530ea64ccc2ce8069008223ec27b86cb0f26436c21b93352269436e2c180690a0e13a42ce84df21b615b43528041216a5644abd8ce919da3d5489a85330b3e185ca02871d0a321dac2e4854503ba19f286dcfa91eae0ca488c8041038e14cc05b8eab0236436c0ca83bb05fa2c92ac8c0410652071c05b811b0232436c1dd8023273303ec9cc43079e2a4ccc78d86170ada0104355858300d213a448b89430a6614642e4941f0cfa39e40e881af01fa528483983070051560e5e58938a8df246c43195911fda39aa9dec58906ba25a49de80d2916724f4ab788b328de52b43a980690a0e4cc4abe546fa95a44247c4856b28de4b3a459c0311232246c49088b311f6218c4578ba30b3a560c168807f00fa050c0058121987a07241898120ab0730f4a3983291cf23becac19593a2123c6aac8c031123223ec27b8ba30f26246c431891712063c1c3a99580aafb55f47da558faaf63d62ac6d5811e0d562e2a8830a927b55bc6f9913b127a1d4ca568faf1f6a346cac5493d808609e40188919122e246c49088fb1206218c4578ba309ee16743c9893d0ea644d4ac0958aa26b3d647da8faf09761a9462081a1226a3aba49ec031123223ec27b86c91746167448d8863066224f2ac5d3331f1d56263aa9464ab0f53447c25135835e03f489a8232ab0b533c7c855838d4a3102ac0c56b00aa2d8c03e957f859e497aabed4cf1f1151be357946eaaf74cd47a755798ea635c2ab2c0432ac955ce27b86c909ea1674ab955778d9242f2abac2cb217b010c19390bcaae7010c19881c7078655c608f8023055955be3aa8daca4bf1af492f86e8aadb259c4ad8970aad70f0ca345549925625829aec22d01e64d72934c5890f721eec1ae926882cb0594aa4556989020aaaaafc8911755418601e853f20c154aeaaf952b1c11559e0808028aacb0cc4aae556387520e8c08e556180062eaaaafd52b2aa555760e380aeaaa7554c6f7555b8076055407d8118aab301746eb555780ba08241059555a612549aaa9c7551c3d55461e180fb28390bbe17782df07e5553e8a387488b8f171c3c0554d8362062aaa5c9370f8d55261de941caa8f0174a9354e18a7e5382a9cc05d2a695136138944caa6b0bcca93c53f204d54260aa80fb028151361928be8988307546205183977643c289ec59d09e541ae01e82ef230511461928450988f0f0ca264c41832645125cec1b321e203f408f81ff040644f228ecb9d0a3a31bc6208c470a4a3412620c5290a463102637c5832a1114765ce852100ba14748358c728a3b1ef43dd852100ba14742918c6f01aa1fd20b8c58906ba43f402e9535040607fc199930908520c4400c827502e131c630e9546973b2e74a938c712a7231142928d0109d201a402090b4aa73148402e906b81aa00e483555278a52148c6278d0f00ba13a485a803918f52e765ce95272a7253267bf85251b3551ce8be81af0aca18a461e9473299144ee2b2913a818706bc07e804306620f0c94b80af022e153c0b493a101865512aa3c1950c85551607e80430a9a153c01493a104de2eeaaa1c1330202201aa9cd52b2a71550613a82c8aa7f184c30587cd0d1a4854379874caa7b510c46b553b89821a9c1175539aa4e3822a9bc01921d554d602e858906ba1c947e2830b03fe080c00c8275261205c60b88094aa6706c408c553186622fa2157c2e1055d54be080818caa4f148c2948b9d2a4e) (q (ReplayFast.packedGroup 6 0x565a183d597006a1624183911f09ee43f447c511f8e5645fc88f886f24c6218c141896aa2ff23e4480890310d253a44b594eb080a0a0c96e511f8b124f6c77b923910be43f61ae872512061d1c37194e8a163246448d925324c10c1e3958055006a029483d909110d621bc481886311fa13dc18386a31e8d42068588f4282e307e405a8007014203c40b8959699534e5c740417186be35f40b890811e6905c666b8cdb1d7e15ac0b8939f031e06740c88f3f1e4e3a048c185bb02d22252327c1c50ccd07e600380b503f243f465480350e561d54ab7911f10d621bc481886311fa193c5c9511fa7f63c8287ed4cf2b113f5e394830a9e9b07bcad14ccda29a097a654c7531e3e3e3c92c8daa8c9f13dc3c9958d24b256120fcc1f92b110bfe20583f283f302d400393db0eaa1cac13c8035014a41ec435886f1206218c47e84f70f2655bcac09584816b08ac0038035016a4cf417f8ebf1e8607e47a694ac85ff0bfcac4464d8ada3ed217fd4cf016b001c05a8ebf1e6a05c40fcc18f0322067c74092b31e7d05c62b58ebf006a028c8cb891912ce163a05ad5891cd619342c48007014215ac934835d0e4a43f429f81f905fe02d40b883a5074e43aa05ace711cf23aac18b80b485ff1c941ae92690b120174102820b0412327c73c9309062e550483d90912572167434d953e83f3162400380a106ba43f42b5803521f60bfc1898205014a42448cb864f123207e2595c03d1fad19362c4800700ba00d405084df24d20d7439290fd0c9a3b446878191014625fc8cb859d123252b47c4820b041214fc984954125724c44a9f88998f9a1a14307464d8e4a0d7493481730b1201742b5875512d21d1c25886f30a7e1934108815d027a22643808095206a54da44cc60f0c22167434d943f1725193629f84b104121a343438d4d25720fcc323c7cd0c210bfe1ae8271245107e677794ad1f6d031ea1390e0816b1a948484007a7e63cec00395a50a924fcc74e8007018e1484ad2959f01ae4fcc6908d252992366c27480690b062d547e685191ba24f0c0188f9d0dea1bbc2ee85d703a207e48528621229a1f34a958f0f05a202d47cb80412a563c3c5f78f53062a06ec5f78f53033654ac78780af05fe00a4079817b1132224445b893b223e45fc32340b5816a0c0c32648958776046a2a4d4db199907d635a862312ed03260dd8116818f569402093f31a4a348400395a501ae031c2a481f500ce03240b181bb2b22096c250924283eb035c0fa80cc8a93035c06881f58a964032063d3f3000e56948728f97199a3a7430e809f1a4a34846918d1f1e76035c26f81d103f607d47ce900d02c606ec2a680af27b23e8c2bc8ca9018e53046cd803123f63c3c1688bef23260bfc7a983f50052066c079817b112a225c47e854909ea1c6c38e859d0b3e168442e811b0f9a260420687c516555306a6080069953035c806854b0376058c0fa81f921ca3e5c6668e9d1a4a34840678ca9003a019c6cd8119022e46fc852840d0776102cad353d9800e569406b93f303ea07e46928d211e760d7c852835d01ae0d7c806854b0376058c8728f97199a3a746928d2127b2033c6cd801d0232045c8df955f081a0eecad3cf0f04ca3d4c16885f703362c92ad2d3f31c11568e5bb8429035615740c452298e4a43ac914830aab431f3438a5229864a48a2a14c5c1078e0472326c5650d72070ca14855f0c9a1452acfc03929bd5676a678d90a7e7001c9f99552aa5706ec8fd53f3a7e654acacb55498b92074432054db802a005c06b81ef0352536aa95d58927e7035ca9580d7199a552400f835d17de4fcc4b4559983760992ac8c0cd003a045c205825aaaef06ec08c43bd877a046aabac3bd083555ce3de87b90d25557e1af8c950b120e8c2059242aa93035c85755458776106aa95c015215d4d0e06b9342a98300e429f94dea6870d74956533ba612056404b52e98b76184a973c35d0e8d4b460df8118a56f058c0de83c3023549ee4b0888d029524e649c888f029546f602a8306a3031aa470f5175a28e401289dc12912610c1e018830700f9434e5ac954912e13f362c18fcca19704a43e34307a7c6143ca758129060d22d638d890e915b161c86548ab83de44c2247c48f0602122a432c2e70a7e4c2490a851d8f6e1842115c0db2a51030ea43811a800f1474a9580072b323cec0618ed882ff3a74090c1d121e1030e6cd817f00623e740618f0f05a201040908f970d4208ac7a984bb03424cec2ce88651d3a03f40d78119028622b2432c6a103aa310445488ab1126218c8698baa845704847cb822b22323a72115c1c70d42010401881d5032a4cec2ce822b10c22194449910f25d22eaa115c2d11a4a348403f81432b21048602082d1006216ec0e494731d3a075431092b71ea612ec0c9812110c22194449910f02f64b9c115412180fe01f40a1800b0012048445a92e4818734946908031008644ec7cb86a101863d4c25d81a1267616748ba8e9d01fa06bc8be8119077a050c11988a9115623ec431934d009a0154aa28f7f016e13a4aba51758062310445488ab112623ec43192e509ee002445940c39a4a348401880c32ae645d474e88f900120754aaf5175806255cc8de807d00f60b2c0a18866a1b755dc27b4fe189be240c9a488da91ff1c648ba4867838e0f0ca9883778046) (ReplayFast.packedGroup 6 0x547aaddc4f72b7613d2af9c5770b0a2ebaaf2d477023954a61a695e481bb0374a9455f183624052af7c4c522e557b63dd87b70e2957ae17c894eabd30e8c1d382a4abcf0cd406055e586a20fcaaf1c34907215786a53908da11a4ff2aefc537255d576e27b84f50d921674aed53c783724f1aaeecfd90e6a1f52aedc04706560f0c0e595709b0306740cf8d80abb3118c26b55d79f7a0e42aeac3212b813c962148bb10612157479255cfa3fe573aae9c4cb07294bc67de92f0aba3431c16591baab9f0aac17fc3a305fd573601a93a907862fa4364802309ee5074480814310d24a92ae5c0a5232e24644358fd10ae2536c8e6822328bd442e1a4910aab933a1400f8fc4ab8f119c08b55c5878a0eecaa783f2ab87240c43555c1a6f615745d855bf868e41ca21ac4351d09553e40d893d2a9d56f62b88919122e246c8cb8fd110c647448e6821b254956ee364859d24b536566ca8f830a4a36726cac5230a523652adcc1ab04b510d61a990eb12d20c843f38434ab6f15448d455b5874a0e9c188538d8346065c74c5299834e4a62680c3470725311668085251889098e06f92ad069e1adc0fd9573271a019c2c38262923b101c48e4263a29a490c2688262ab67433c00f835324d249941d290eaab63037cad7c347255956b606f8ce1099e0d1c1c655ab8af6236a20dc7cd02de1c5c9cc87a9083556a61a495a786420e3aad2c3211d0949ae18f926aab3f1b84389559d803e0064048558d83fa1a42ac4c77b0ffd561636a8c348ffb1fec3fe86250f0216b42eb91b30b36007428c558188de0c3a61ac6ef1869415e175905685bb0b741a1838caad706fc487535d809e4a9486381430596096c9ae838ca1ef013c87b555f8f721d1282ed28d20ba0462477d37b0ab223ba1bbc3c306ed555e176944c970f23ec48b891b09ee3f444318b86aa9711bcaa3c0230032047aa9fc86110f24fc2a9bd54b12c154ae267901aaa4b0e8c1d28488aa430c841c654f983a23eea061c163037e16ec061890ea53303f48df437786ee2fa286bc31f061d42fe0df9164879f0c841e74bf781fa08aa328c5332531192e01a84f70d9242fa181c03b02be0be4047801d037e045c08c805f0042485c18184cf18622fdc235839504b61ad4325954d095a085a181c1bf022e046493f840b29f20e5413290d706061ad432586510b16157aa8fc4f72a331b248dd54dba1c6466495253a986564ea2a65c59d23b153260f981ab085244ca4c6c57d009e21ac4378fd110c602f47f4898d00f55306a608264a98f2c4438f54c182660982a1fc313031e53fa9fac349071d4fce9b4818ca7bb1c4437187d4a42f14dc90b53db8db61e9415353d98b3a4daa9ccc7170e2a1b0c370535d83a20cd405d531183a2097a4c6c127093a0cec4c6530d8b021bc47ff4b5fa32e23ec5af52e982d2170430945b98b72417282ad05503aa4d72972c0350cc619a42ce818f20e14b761e195208f5b1f241e385c10f594b460d9952ca31b0c4443a918ca4c70074a6352619f8e2642929c6e30e2548a6179803d0a6e26740828094a3071a84a6551778c5e45da8b7c1cb0ccd43f68cb80a303224e5c73c40b5832e06447634007816a001c79d507d851a21727ddc1ad2a3d001e05a8007299e5492487c6b90b76199a42cc1630d7206fc333825f186e046a170c7cd083508ae0b185bb25a1021e292896a810315cca004007810e02d40038d211a4a53246cd8f7f24b23c3c0408fa310b208ac18983191ea609c40b18047037a0f0ca269359022e0b849cc422b9a46347c11548599b3649647878d231a3e0284078822b06323d4c1e1944d08a21c24566870712fa2b82115c0350aea496404d90e320f621ac437890310c623f483e948909ee1af42c887930d9e243c4ab8fe110b102067bf92591e1e015401a872b27b64f7483d886f0b3a218c47e896b00f613dc93182cb02861b24ab58080810f08ac05a80871db1187e5dd9072810f021c0b380b51a42160c29a805d0a321774637861f2a3241ca30fc007016a01748308f0f27f621c47fc886b112221cc45b8317267a3e7429a85830a361bd401a954705960bec30f475d83221d7482a461f9a4a34845dd8e9d20aa03cc007803b02ce0a241d5811d0b3a16eca4c8f96851b1c7430f88da810f021c14649118f921e02146c0b52a49021e05a8f7f1f7615cc4888167000e02d4a9c8f0f0b1202848b7805d010e03143fa40879db24fec4358891062e16246928d2100ba033c043954705960b9c17d828d1776003c82a8e9c810f3b649fd88711ff221ac4488873116e0c5c6928d2100ba00d4278952729320b2c17382fb010e3e5c5dd8e9d20aa03cc00785bb261a0472488c007016a54e478793fb10de23f418b803509be41ec27b86cb0f261624050916f1db254e478793fb10d61cac6928d211a46347c02e952705ce0bec5dd8910a0ab064497249119d3a22440c892e528024fbc2c987d712213eee05a8f9d016a001c050858922de34946909556816b3eecacb80b50a4641547ddc0b50a4614a43a98fbb2b3a36aa7ddd0fd016a14843a987551f763ee288fc7a10dc13eee2c1805d1f7543f63aa80b5060f148c7c841f982ce311a0b8c16725d102d600380b503f20c1c0b850818c264fd438b4307860e15a42b7856b0ada3d148408f34860f35f41838f35299e))))) (q (q (q (ReplayFast.packedGroup 6 0x15c418980352b7a517c46484f7043e028c97d91970506327210fc21f044e43da717c0a1043203a482e8e2f1ac1417601a818f03964a8c051886f232e218c48c96171c6138be01a8e3104de4a8c0518a8f050621bc431896b199b14cc72c426f8322067c71393971cbd05e627b86c9008e56ec154826f1c5d04ae0bc812b1ea633347234e61849a0e3a717d14d1c5e13241cb4e2f8286094ca3e9098999b15c402382ed04f200d46768d8319d2547ca9f412b82f204ac76348c991f224047e88869194104ae0bc8f530256391a367c6a91eb50f3e7e895e6825715c4189803506ca3bec6768d8319d2013c09584f71a1623e44808fd110d242a405e9421066a0ac424e812705960b4c442838f119653f43a7833e825715c401a84df013609fc14192fb28421b3c09588631d0e246c80b94d31ead05e6aab817884f74d5ca9f417982f209ec46483ce994350849ad90a8919300d427b890110d223e47e88313119235bc76c804f284215c49ad8fe8919300d427b88fd1236240443488f91fa20c4c0de84cf26ba366c6668ca125450f3e01a84f71202444c43488fd123638ac6b08e5d099e47441e7943f1cce1a6c2b792ce84f700d427b80a101d24a8c46488fd1236240443488fb11f20c4c64e827b194234947cb88ef03323a72650c8fd1236517c34d8571037a133ca92890110d223e47e8803519420e3cae082cb284236840cc8d6484f73f44189803509be026c6668d9b009e50842b49397017a09ec74e8175109d3336a2f869b0ae206f426795251fa200d4650838f059650846d6945f0d361d3c3518dab1b4e4c342c2862317123642650c33506860d1485480c118a207446664c9d9e1e15c464e4baf9cc21d3c73148c9814203a401a84f7120221a46b08e5d11370d34165896b1cb24c3418e434d899e56a418ed6071ccd05e618e834d02f20c4c01a88c50ae2028c8cb8919193a517c141869b25f635bc6288c4f037a133ca608a8307260d147de4179863a0d340c7803509be026c0bc827f0506226c6b78ed90ae21b3c5d288c91ce1226e0bc828304fe133c01a84df0ad254acb07889b18a226364778d649137063c5d281d102c6096a2b4c57d113505e675b84cf19960d9447783cf02f23c7a1a6c34d062638ac6b08e5d037a133c8e883cf10de465c7338863123215bca7f869b259d0d3671584cf2036582218ec03509be028407481bd175e15a418e834d014625fc43591970b3a3f444818919118a163c34d91b3131a57fc64e828325f636ac9868d90993b3324662953f1aed23167878d9b05064bea1a6c3130d920d34141827f0ad200d426f83652c1a2314920960f1d4a359474e8ca1193a3abc986858506da3a5475590b129a523160de84cf2a4a00d404d8635118a04ac6d58c5106923a148c38023003209d413b842b084a453482e412b89be013c095807d10c223ec009859309e90d36364831306ca58340bc8e79069a066478a431d8ad2028407481bd09be358472e8e31063a4744141897f10de465c2ce886312324b3c9d29610863b0c4c05080e9037a133ca92803506ca35846478e5d2c125814733930d06923a1472c918704ea09dc8bf842506392ebe5d7922e931b00d40519197123221bc4318e2f235600d41b2898c9c5f38bcb0bc2832c2300d472f8d611cba25ac03e94d31cb201349988e649c5f38bc71ac74f1c6948be01a80a3232e246443589031fa2137c4bf80a101d2133cb0b922f2c220a0c97d8d9b1b56517c98695ff1b21585e01a80a306ca58144c691ab85064bec8d556138e9e36b24c6ccc9198a26346bb53f99fa242a25d7d3f9175e0c4c05080e9099e1b24b0696132c11585649e8780ac2700d426f809b2c22226c13f82832c1e584c6b2434d862606f42679525006a33246628d771e1e3c7c2b8953f11f613d42ce8f21069a0e3c1658ba503a221621a6c5711996133c0de8335069a0d44854914d1fa2046c48b83bb259e54a434d86a304be07dc78d4baf86261b2405080e9037a133ca92803509be026cb06922f2c2209fc141889b2c2631446d5930d0e4a0d247428d91230e09d413b8baf084a23e418ed14d09ea167418e5613809e1b3c03e8eaf10be4c343928baf1d29226e2bb85711f464c347bf412b809e01f44308013174a1b3c09581a501f2226ab08cd771e1e3c7c2b8930d0e4a56a47838baf0596582e42f896aa45f399c6b08e5d1c624c347ff82831cb21b8c4b5856b245e2d8a9fcc0a101d21b24189836527f2582cb0692418afa00d426f817904fe0a0cb078ea51aca3a74027807d10d22404490924109e9583e04d81990d9e3682b06c8ef2b821eec3db83810e1d582e05080e92c13323c72f88ef0332389a9fcc365272e58140bc827f050615f49cb88c5806a137c04d88c50d9e46ae6d6874f1b35231674e874f1d611c6e2be862103c64fe2367c04f174a01f40ba91aa863b046c1e295250c4a1b3c246866b085615443c0831d06151b3e08d83c50ff611bc3c08309063b03fc00c811882f315f401a84df01360c746648cc51cf235dc462804f2a7e249c47d84f50f261b3c35f871b002605e446e56078e9e39a2b02ce690e9e3972b01c1db26a1580604992d3012d57fe3ea945126a23f6415a906d2bfb40f4a4d55fb863e0d141c855f9894a1d2288ec53f223957de2548214abeb546442a551f91f6) (ReplayFast.packedGroup 6 0x366c2b89091001636843548dac80170d9407c907b0b3a00d4052886b1fa221cc45b8d77043206fc0b18859023607441d5809926a2002c02c80571b220a240a7853315fd03e683d859d006a02944358fd110e622dc2b890911aee0864277818f0c763684a01816310b2046c0e883ab013230dc9a8800b00b2015c6c88289029e14cc165841b1606120c0614053843200d426f809b29b6438c027886b10de41ec7e8889110c623f4a1084f7059610143648053271e10041a082b1092a3c3c6918f9704fa167c42781250296221c46c80f9092e12748f04495a32e246410c945f06da34d43548d4e880321bc47e84f70f2610142ce886b0286086426f8635037e046c04c8f0f04fa213c1bcc593024a09be2d38925029502668cb891910d63f441374053806a438c43788fd09ee1b24a6d886328420b2c83d859d10d63f440a18219031e046c0298341066a026426795a6813300d443788fd09ee1b244319421059621ac48194770e1e1c5c37187d506f2068c04c8ced06da3d4a1bcc5331f090d068548fd90ae215f47bf86511f45014e2ce8143031e046c01a886f11fa13dc4319421232e24644358fd1009e137c029826f8ae2517ca0180bd0d3630dc98840539fa2026c787827d109e014c2b480bc80a707440ba947c80a304ac01a826f015221bc47e84f50b3a13dc36491971232218c7188d61014239740288e2b01d252b4732805305960a141a089190642100472f939f1a360de2200c919295a399431a8bdd0d663964299908128ee2b321bcce590ade0d369868e6686832a141c883971566128423b8ffc80a742244b5804d130d01466b08e5d006a09bc0549197123221ac481834d00a2397ca698e652c0e399c986858511363ffa028c219006a02a44378863191232341b281bf0c920b2c1c38379070a422403f8a8d150e014c0288401092a130c3a783408c9306fc1908035015221bc47e84f50b3a13dc364886b120613bc0b180c30236134420886490835226e37194e91cb10d3672e803504de02a48cb89191ac221bc47e84f710c621ac481834d118a5844165889b2c0e399c1a48e612bc5226e44d8b34918b06fc59a889b05ee030a44dc6c91c622c7c1428b2f28ee192638786e329d233321a6ce5d037a133c5998b35069a1c2c7348847167909be01a8d611cba0294437886304de391c0ce81971c56389c80b8e650ada42443518e6884df09bc44d8e2a8607067405141798fe61922095c12b063600d426f817906060674462897f2546028c3c986c910d6465c4ce8fd1120624642b895e1229e52b4498945120ae3c6c99e8f06918b38c4a3d905686070be418d8313118a0c0c95186c9133a15c48b290571d6d267682b8f0e86070c4c18d88c5032e068c18182f9006a15a482b91650d9239c477084f701fa43c447c899d03a23f449a88ed086073adc78a80e70605231617c803b1c56322c64788c482f304ac5fb819d02f12fde095831b17ee00d495180a30d92465c9358c9c9a630bb48dd4bf79c62011c1769519254505e6095831b031e065c0d1943f02f235bc6bb8d6517ee36820bcc31b086e0c4c01a856929823e5c6998f151dc234dc69a8d3105da53640bc54c18ad2013c18980352982011c176827123761b2427b88f91fa202f485481d1066a43c41c788f506121ca48b554c18ad2013c75b8e791e1e405c8788f1b03a202f47e8891728be1a8c790547da1e23a72a1fce2b1c62389c72f8bf7808e2fda9d2c1911d494ace07e8e2f834e045a2d5cee102ab0664738412b825616ac71782f902aa3d4caf080351eaa4acc0c781b301463a1c43592ab20123d3c9bbd33d1ead4ace01a92b31d0e4aacaef8f4e82ab00d40aa818f0362072c051886b232e24649ae8e9d255640247bf933d1f394d76a53945f164b1abc7d8415585f20554a2692411e1e2c94951535b8a6e14620aac2f9062600d4a26935b02aa4a8c05191971232529c5928f1482ab00ec0c8819f1d4a34cc69b80fd26f65704214927519c61574318834506860c3c1f9827702aa4dda9adc2f926af14fc9574e2f9c5e04aa8fed5dd2bfd468e317937a9c5f38bc8d15165807600d4073815f0722023c19a804d1fd221e48cb88fb014613d40c7859d22c9468e8d08ec69c5f0be41898e2f234546ae0aa91fca34700ec76c8d211a4a06f4073815f099e0e34047825b003a018402f84ad19c60fca82ec04d2a4d2c96141853f164938be17c911d01ce32d465882f91c5e131426591732a4d38be17c95a9171f3bb4464c74f1ddd16ae09585ab1c8e0be401d83131916323c13792a30d924ea47188287050614fc5928717171e104423b810b071e0d14a0a45ab8b5604aa462c0e702be023c8d183968b574684715412b825616ac7a988c504f2391c2b8803519da360c67488c9246254fa462c12b0b56028410c80e9118a391a464c571006a56f410f92ce918b3d4c4648d828b570c4c01a88c505da4ea436484f711fa246c2d592a3031e57348d58d9a8b5700d417693a90d9213dc4809113008e0f0c152801f00464a54050821901d23584647939d23a2397c0c781910b560e5c1c881171c4e1314aa182be918b028410c80e91c5e417492088c5254549060c8819f1d3a4e5c7cb522f8d5e369282ec035119241740519197123246aea2f917f8d5e36b282ec191033e35949cb8da09193)) (q (ReplayFast.packedGroup 6 0x21cc43588b7112232642df85390a9e154428186c90da61b648ce85471fc23a740e792f72406213a7f0d129009238247a98ca7234a261c5d485bf0a72140c36c86d31932153c7cb8d251a4206749648fe11f394b264388ff902563e928cecf971a4a348427088db297218747ce8e9d1fc324f47f08780a25302647b350fd8092072c89c85c5235a158436986d90e1218941c7866b08f21fec07f811e9fc3452410284332a1d34c62aa866a9743047c0118be8951f00b41e1804700aa25ac03d82cb0286248e8948be886070bb436e93a881331b7c1818099151e00c42928ba11f7e248c5ee90fd1e292e8654780310a4a01542ba8d311c224dfc48c8917123623ec4818863174613dca74807d0b3a1ecc1a383212b82379463c8c7b18fe37241418285013e3f8438c873b061a2eac2368ba09a6315d427081cb18f631fc1a393970b7637245d587190aa21c9ca8a869b0d664b3c8ce8e1697570c84666830d0046006413a8425023e04641dd92c8951f00c4292857517564e7ca1f4099860613bcaab809886072a3c69880310a4a51547df892317ba3bec8cb8302a8ab1d3c70f4d31808e00c429294551f7e2f7447d84f70d9234c2a2ac0310a4a50fe0238c7b18fe0d1c138831f23860bb415282a90e521c9c1e386c90f02510449e8e16951f13bc547809981323c3a547c0470a4a01547048a8f27be4a8c43786c910c65742685c041217d2eae1958d0b17563842685c52500aa2f7447d945497570cac02a81cb17561b24a1f8d0aa8ab0f0c01884f709ea2a1c364859d031e566c8cc93dea87f050c623543580621494052919717b9500e13f84f6836f16740db52a782064a9a9f5c20501a541f60818c9092ff01542918919122e246c47d890310c613dca74807d0d921b8c165870e92473efc04d8523006e138402a8bdd232e23ec0529239174613dc42f88630d9a09fc481891b109e5224a56812d825a24c2441c01719211dae9898c910ff51ce620e818c81331b7c7b3809927ba382404d80550a4a00dc2ba84e11db2347c6918f97273a067c951897f10d621bc36686cb0b3e240c4a1886311fa2d8ca44807b00fa3f849a48739028a09f438e8995109e1dac350888303aa19fa04ccf6727ba01542928635006e15d42708ed91a3e348c704809b01324a8c4bf93df0d9a1b2c435886f1206218ca44807b0b222d640a2892320fa24c29eec0dd1b354f4e10294aaa79f03f4aa653ab880e0b5a200c629037210029d2c31f2b594db601f853b29bd4d760d79012a623444c4a4526b89ce00fc85a410da02600ec048810d161149060cb91baa39318840ea8191013615e43ae80a3002221ac4a194350e5e19fa8dec53b28c546ee0199454a33b020448b5165940e0a1450851218ef6200285fc32f2ab9317662e8c5b07e5423601e95e89bb31aac34e8dd8a113067c9d25081868e5482819cd471a920fca818c1ef2b713ff60e592b09fbb32c465a83f29f7f423468d47fb8ff64eaa730c7b70f761db43bb959e9b3f1aac9e94d358d5a3e52666c321061532763ba903097ef16d407f8118950f0f0c5434bab87864faa543c047150d2e1e5c3819703463a925c3ce8703323d5205ac0b51d0e06747384b35a6e2062a599c4810239261e4c38f0e965f16749b64b03868a472256ec1d31fba2eaa559cab3159b06740d18ee095673b1c0cf8f54951f3d4c0ce8ed8950f13dc27a86c90b3a55c24ced2411db1261e18d8f52918b1d3c7ad48c38ad64f3a44dc2770df1192614188c28ad300d45c38918898715ac96784958ad600d404d8919122e246c8cb88fb10c648e485884f709ea3f843c9859f1169116e302871688374cf47c8440188523efa1b6d19d24690146202804f215202f41588050868314cc092433daa06367c3518da48513188c0df94f482ff00d40d1950d02571fcc89041258d6e52a202cc56b29d246f43968fe080a71574335400b8256002c02982f9006a029483d886b10de465c02c890311fa246427b86c9024a4d7429f952700c64f747bf4125abd604940a791a11db1053e01a80a510de23f427b9197123221ac4818fd120f647f4a2f4125a3423b4202cc2f9006a167402b8125014a21ac7e8814f00b2549c0318f7e829f00d4052886f11fa13dc3c99197123221ac4818fd10c6a15c4a2f94ad229e1abc49894512bd63e42092c0351db214fca9392af014a15c4031818f10d6424476892a301f33f4448191fc813306749208f5280b34aac0bf935080a7002c095805280af00ec07390be80a7397402982f9006a0294435886f120623f427b86c90a7e549c388804d00c61b8c2878e5880a715bc2b58e6727a23962005c00b05da011c09595f480a3049c24e90328017014409580350142002c07480531b3635bc052857121225784435886f20f61a947e8890311fa369c8a784f70f2624c4a288d910a66176456e4053806a137c050809b29b6438c027814310e621ac437907b11e23f44481886311fa1674a1084f705961014364879300a64ad4ae581451e1e348c68f82cd050a09f442783410b260cd41ca83910966015c02c8635013211ec0e78f5302e6116c42884971101026608d8a8f08ea14cca3b8f7f0e1e15a4a5a40599a3e348c7ce89310b4e51444918f7f11b2534419e8fa280af063c0ce811b08ea3d4a029ccaf1db232cc1b6400b80a6) (q (ReplayFast.packedGroup 6 0x18c1e7830924d60cd465d80c11fa64f7a1e7c313074e0e9401980a310d60f3c184402b8ae21dcc4d181d300120c4c1f083e502e60834050850700b64aac6868003005600cc83189e4870f15c43b989a303a6064430a8009062652141f083e502e60834050800b294e0e1c28392ab005600cc4f2c9e517c632ec8b38cc293cb0f8c1f280e900de33d21c3c38701d230fc61d852d1545185648c93e9122d0e1ea5694a713ca33c499e8cf680130f841f289a302e608343b9819103a615c4053886b232e3f444489009123202f49a88add001205ec30a8c4d070e163c005869b13ca33c48db8cf693cb51ec8b38d06870f1dcc4d18191014e31342b881d310d63f4405e804d10e2443c1f083e502e6083401d852113ca33d41c38095028616341164cf5935242d24f2c9e5216931364d181d30ee6064443585711fa202f402693512012521461f93311899268e4d18cf500b61dcc2b88d1310d63f4467e80bc9a27327c053818f190133f60e881db19f93436291800a934733d402d87730ae20e9c1d283131856327c6278c8117c6063c663830900660cd44d180a2985702842b88071005a149c07495bd1856163c10f91d099eb327c67a87731902063c686886b1fa2313c0279485256a074467e4d0d831e47446274cfd874a0ea464f91151a7d33d69058d0e9943445c0c64c978a422ab62df8b08953f158c625477398f61dcc54f8c81193d2a7e0d78c9e8ee7325c63d83e107ca05cc10681d31a661dcc0718c4f270e14a49aa8cf88ee701043be8773074a0e8c54f8a9d217e33ac40284451559325ea448c7a99270c8c61e4c8187c20f941d283a9030a4dc49f64c6d8a6601ba634c6dd175130ae016857110d621bc7e8886319412f8e175908c90232044658499fa32e23ec43492389023335c4088be31856139c1d383a9133e01a4629c0490051267e4cf8c530a4e343a4cfc99f18a7314c9ae499f98d2139c02490b5009a31b41d38099133e3202636c04907460ea401685bf023a047c0a1818f24a131a62738049216a01341d28c6d1a1a00b49e98c9703224744437886300f6050c62dc5bf2ac530be294902c98572f8c4088cd701ba0e9461592fd185e30ec6348c93032247448cb891918b633c49998cf698b7037461d856b0a4e163c3578cfc985f0e9461592fd185e31ec06e86351a1e313c64f852303224be45ee4c2fa66634fa615cc7b01ba30ac61d8cf719ea1aac9ce919712324ccc678856b0a4e163a615c0dd185631346248fbf266630fa615c3a7074a14a469986ab033e3efc9fe939f10e2150c2b7910f1ff2191461593151a2530ae0348c2b06a641cc0e8822f10823532615d3311a852f8e36f8cd69023335c1f083e50cde2f8c1088c2f1022036462a8dd1200e34e404c8d0690230f841f2866f042203741d383a9193e2044629935d185613a4034802b0051314e1d3899f874a4c52408c3a7074a1d74a7f907306a632043a78c848ebb18840ea86a50ada00b48e4875d0322004407b80f523a221ac43891971122250ca00910f12324fbca0f867f0fae08bca568493106a2044293899f12661742617c3e107ca19bc108856d01ba0e9c1d486df29724154274806920e600a41a9804918a6316c61791b91925314e27483a7075201a4014802b01ba06540ea8c2b29be13a4352856d273e14849184c2b8d4a314c8e48c2aa9731b7c06e83a7074a0264a6c80990ada0e9c1d28527273e53d282ac6a50ada0e8c61f8c6d192e4e7c0cf91d10a5221ac4388cf11122443c02485bf20a94d7606e8c53013230fa5f1ccd701ba313c66b94b91a662f8c2b6939f2a0631ec06c935d19f1540e66b94b91a662f8c2b6939f29be534c48c88fb074e0e941d18ba30b3a45f4a7fcc6d013253d698a8c80a9bf0e9c1d484e900d200a40208c7a97c70e9c1d48be30a4e14a468784e900d200a40248cf897c703741d383a517c630fc04c94d998a64c561a990ea97c7148430b86a50ada0e9c1d484e920b201a42e480290092010461d8c2b09be4ff45f1809b10d6314c4a19314a4630e9c1d4905900d217240148641005648c44a254c18d76182aa5cc3a525f9482e27483a7075200ec90554b5839248b2a54c05d24d5522602081c9042551f601d81672ac551ee031926aa87f0e941d18a8b151210e454653dd9932153c9bd52f787b60f9c26b52c98d76184a216c0fd085a5532953c7a90f01480e11686411286229a8cecfa10d423e6a89ec347064210021dfc5d7254d0a9e1df86db054d44a68948099119144a604c8ed89743072c33545758d9244f22a3c8fb150d026604c854701ba584a2a3d3dd01331b7c2a380991742149c2ba939f1fc31d3c7d84303868e575204cc54701322e8489483030aea149c7f0891b10c6012402a8c990b7e154463d8c7f1bca00bc1a38321199a2eac03d830d0046050c236811ca253149c2ba8fe1122e240ca4485c91236218c02a8ca7009216fc29c8de5005e01ec0a1860f28ee046c08e80fd039d3f869bf8e10975301242df85390a052e868d280998132151c4cec74f1eed261e023832b05da0f0c5d045479c1244a42a3809b0aea13848d2899d1f2e0d1c190939d2b8221ac74e88910c3a236c38c8c99199a0c342a5801f083a034c0e891e08a8f38247a9819d22520124016809b00aa15d42708347194e46944c38f0f1752) (ReplayFast.packedGroup 6 0x49ac07285290062466c47d8ba30b3a058c02091d8921f424c4878ec6a1272a2472393771e9e016c8b08f57212615c4a5c8f552bc2529c6fa8919122e224c7e88add28c552e68848c271bea3a1ca3dc03525554dde8b09376a8c73a1c05e933f81fa06bc31781d1030d470607e80b4a2c32a2472394631e4e458448b8fd10ae2243c76381db26a24cfc8e05463a2c2245c7e890931512391c0058df501c6243c76381db256a4d440268f4f0a6b14d4a3151619512424ca568ec729a63d548b0947aa3833d3c9e88f58a127148c7a794df2bd63c9a487c90f1eaa536429194b91e9e3c9c8e080e121255366a7a94d91be953d64878f551512028400590931e4d243e5449161121e51ee6fa800b28f5243e0df85210a463d3c031890f176e25e4a9a9486a127424ca6fc5231e9e4f44906c7531eb1424e6fa90931d0e4f848cb891929e9424e6fa8ceb2a02405c14a859d1eae3d3c849920ca9b3486c8b0854f1eaa53d448b94df1fa23a1ca6c81d1274153d65448e470ae24dc2a6fc0e10376057c5448e47122e3f44a6c81d103c6097435b8f56a9b303845448e4726a247047a753898ae2013c9c492cea97b03940dd804123f152e629491a11b0552967aa91091ead522636f8e468d9f1b3c7aa547ba7823c9aa1fc6731ead49c63a48743066a1b8c938526ba4d63c9a8e7c335239d42c67a985270ae63b1c35291a51e964b3c00389192252465c8588df5262a401a006c57b013a3f4446d800d256950d604b91b924fe0a6c08b5423840e10bca555417a02e3a0a904c0db24114fb6175894ea7d3148c0a753d380c62caa9ddc53f0e79344e48c8d13122d4ede01782d100f94dc6367858ea6bb313ca1a53498386444298ac0d9000d4be61689422a5df1c8c833529b837648aa893c335224d49e6866806506a64bbcaeb52378062218c47e92372841060e2c48182a4d74f047a9421d8ad6149c10e52518a4a52f248ac4e10062149427a84f71fda4d242cf85a1116a2452926c4c11eb548c62929474a45b493437890d500d60e04ad09528a15f0be488e4183a15e1c941ae801f0042157c068818321d548762be933e820301ac0808519027a201a24ac525092948362918b92a4170c84a8351c9807e48328dcc01724394626192918889171ffc245513386323d1a88bc1a323754456233830ea17f55a415450b5862e3c52612c847184942ce41688351052300a612c841184942361bf84132515415603e8051254940ce06680d1002a0b0c8a69591248540b6a4c819f265625040008ff5a2264e6a717c329214510b6319842c9a9b06a494d4d478bc218326a1d01b037e2edc61b890e9a7f1b7c0034d39800e03aa699d50f2265344e4498fd115b9343e43c89052bb9341e0f9913099fb2d1c00a932499f3465c63d4cf78332474267ac22f087e460a054c02d015133ce0e9935099e306ec6634cd781ba002a663c0e120250b661d893ad05b10ed61fd83b499871ecc35e956c9843330c6638bfd106a3082663c83310963012661c847108a20b46004135808e0f0c1564133826604d40664cb189ce15849dd4c9f819e12b40664c8b8b06542a63dc1990145316e0cb8319015130ae016852718560c4cae54c4f8a4e15ac9cf4c4d80864eda624c04f294930ee0048cf2874f129424f87ea874b0e9c1d2831f06112f8e03485830a352ede0df8163250d05ee449817a950700ec5414aa3874a0ea40f781a703092a0e1d183a902be38ba4d1c3a30752414a4bfc57121510f9601d8ff487c714cc1f140c987460ea402080c887c71bc438a43d78a7e182a1c3c00907460ea45418c4f070e31ec01c81bb1fe90e1e5418c4f001246846248cf9006a2a0c6278a89191615c41f183e107ae0f9466b89a3189a02944358fd112fe0e1a544c0dd000d2a0e6248cf9001214a45db8c7b1512002c541856f0ada351c9bc8d3e95072edc63d8c4919f22a2400485290016037c541818f27be465c48c92cf154607ec11c8d3f0d3a406c6994aa3976e31ec6248cf915120024294800b07c60f841eb83e5216640cc3a78d4c9513335c0038c5b191621ac2b889a327f12a0e5db8c7b189233e42948009074a0ea40058a8317c6327a541cc4919f22edc63d8529001600245418cc719c20e941d184cf06561222541cc4919f22edc63d8529001600c400483a507462a8c052886f11fa13dc5418ceb099e0c842444a838746065c544943f150a0a141c28a82976f2edc66b8c3b0dbe322a61dc009176e335c0728c4919f215c40278cb111f2240447e8fd110d2246c05e943d259e07440a1869b04ba070c61d4cb18012312467c8ba30b3a06ec9164bb7989233e40188529074e0e8c1b28007191615c402789a31fd221e443d88fb10c613dca1086c905960b445db8cc698b731ec8718c4d86260f3a4d1c3350672268a624c0490012058c62d4c3f81ae158c8064c3b9a9a1aa46994be383de0612551c3a7074a0c4c1a3830893cb0e9c1d2927893470e9c1d290eb1a8d25fe645941721524f446274811806225fa004c0090eaa35323b9c4bb14151856059855123150f3e1f183e1074e0e94184830f0e4a0d8a1c3c7532065002666b8811001232c2015c2f92a4d002664585710ee6268c0e98191290a00241c3852100560f3c62693df014630ec00080032272418c62443cf86260e9c1d28be31a1e)))) (q (q (ReplayFast.packedGroup 6 0x3d56a7892a3232e03e47aa4f59a6a24e144614f559232230a144c5bb05113d3e01692330fa93d2e47d93ae90a317242bd819f10a139be0df8e6e820343c497e81b3020257da793c191201221ac8a14efb83aa064482291429d8f16eca394e8780b633aa1ebc5bb037e1ae4aad8bf70bc20f5a24ac49529a539be0b18bb72ad61ae480d825d08f2102c25184d49c8f011467685630b0a33ba722c055043932c68a38cb09beb2e246e8c55d28e903e607c886a9b07153c6774d4da5721504690c7cd282933be273935320cd33b62a892ee979f18cc31891ae960331ec0cc8b00978f1034a434bc5874610341f94b85906a308a3e1c43323191e2e3c590490f852e065c08bc5170619e45e74b81978e2e043388b84978f19cc33a8bc699d752b49c292b4985b138402a8527185933a601782d11fd5026610c8098998f0d74ae442dd863e0b72645c7cb25d11eb636d87ac810313840404c35808e50a242cc5bb10b12f761ab9540973b1aaca764b8d98de322a14aca8305292d5607e932e876b1e5c1da42a785e20a9a1dfc631077d2c2e13890d683eb07f40fa40c78b0a031a487c05f2a11235e0348fcc918b036c73746bf8e4a482a2e2c3871a4102fe2bb80be8b27027c90245319f7e2f720f0c1e11ea509b63f1855e849721e48cb93fa846b410c9ef41e183c23d2c136824b1b0600fc9928f55046a3b1c13681e11e96092c6c1853100c6141c6778ceb267a3d5c2b685c51bea164c35f85190b92214472380dd121e3c9a428cb8d202221ac9dc46bf8a96160ca578e470b3a40b22e2c26d03c22a7c7a5424b84da092c72380690a0e55ec462424b83c23d2c13682351d8e013c462852d0a0e55eca688bf1002a3d5c2e4932520223d5211ac1e11e9608d46fa856310a108d611a8d8311ae3d545858f570d3a185c2b6826d0a0e092c7438b8719ee21ac8cb89432012246472394d300d21484abd85c50d7e3d62429c1ef01be37422e2c0df24f9092e0f083c11e9508d61368ceb046a0a54743423584da018c0f08f4b1616235c7aa8f570d3a08d46fa816d2392039c9b68e470b8a40244358852846b14c40318f570ac6353466380e12812482474382350496391c0f18aa8961709b40f08f4b024b14b40b185bf0249243eabd920c91af07847a5856110a3312c13646bf8ea63c9a136c1e11e9609b49aa8df484db3d3c0f08f4b04da1afc76388511b06313c8d28f54918b23147ac48818bde1a62428c1e11e9614ec8b3803f014216fc0b3909d10a2073c08c811b003a1ea404a9301250921460f08f4b0b7e42740b3853b007e15ac07e811d0f52214477d9477079200cc307840d01461724813886b009a240c979851290a307847a585bf0dba427235fc26d1e9e1afc7aa81e11e9621446c180a126da391c02d91a11e4e214c4358fd128723fc419a8f5911ae1c942df920f2a02152ca214853814e31a4a1748518ad6149c8e8919712324dc235fc26d1e9e15ac0f08f4b0d7e360c293802d00aa4744435886f1206218c29c91788d9f16dc8af46bf83c2459c7a545c5a2ce0f045c34593807e063c27391c1016a2acc98b8807235a171497e8165023e12a48b982a284db09b476381e11e960f048d28b86878301240b185bf23b109b60c781e11e9608648e080b5156642e489c862926c907864878d830a5249ac0f08df5001609b476383c11e9e3efc5ee8f552162465c7ab93df264602d21e0c90f1b0614a493581e11bea002c28380692b1e09b40f08df50ade164c48c919727be0f0405a459384da3b1c4878d830a5249ac0f08df5001652b49998f568783243c6c1852903c237d41368ec7273e3d54314926b001601a40188cef19d6063c8e09149202a4cbc7ab86a5295a5104848891912361b2447d8863174616745ce8efb050649d403f8c350286046c58583bf0a663f3430787810dea0f0490a426d921e360c935852903c237d400580df04da56bc7ab426d921e360c935852903c237d400580df19da33a41368f5529a612548e28f4e84db243c6c1926b0a5207846fa800b19de33ac8da41e18b263a1c04f890f1b0614a401884df19da33a44288ec70d9e214c48c8917123623ec7e88e4510c62e8c27b8e47254a50842ce804f271250e40a18405056207840ef8b551102004c35f827d04d91b3e4288ec71c8a391c8498f570d9e1a6c4878d8324d603945d1859d21d23d5435494fd02c65662874c6232799424e3518f5a9c8b1b7c93546cf921e360c02785710d3649ac4288ec701ca14a401888fb2336070c3674b5581e60104abb49539fa2240caff485390a23b1c4878d8324d60d9429492cf28be15b47228e4716aa3d5a428c90f1b0649ac2c98e8710a652240e993888b27164c763885110a71a9435594a490a306bc4878d830b263b1c935852910a60364723885128bd214e4878d830b263b1c294885328be52b472389531ead214e4878d830b263b1c935852919de33ac48c891b11f6218c5d1859d10a2391c02080fd22fa4d0493181190a96103c9e24851922e3f444878d83009e4e2495a81d121d23d5a2c9c173121e360c93585290062137c6768ce901ca15240d48e47245602742b8804f1df6424c34d858f271208c448c89171236049c47d8fd110c62e8c27b8fe900fa127416682d304fa2204429859310a1424e4878d830a92391c02785710352) (q (ReplayFast.packedGroup 6 0x94c078496f92de1d5a24dc99b09352a160118310923b152c698489b95ae07823c1c7830c7618f460c4783982a18fc60e474b900a02da042c08502c6136230ac0430c291b160c78ae7241112d65cc863f173d0a8e2a5854f0d290a5e5778297155e19c455342978ce619d45784085881e2a14545854d020a181c04282a3052e0dfc5a8870e852f0a5c1f38b1c852f2dac5458551052e0e14186429797222a2c2a8854b0e920414542854d081e0214151860723921c3c36285330df10216545855116d62c2c58c8a85010a181c48e810b11360a5c1b28b6b0226103c94983c9186e058c3b68783163e1d2c1c48b1b096a0364636474b82c62c6c20783c90eda2c7c54280851516152c3a580d118d92c7e25082c305fd2c6600f8a8b0aa22dac672423d847a083225ac6670e9617cc0b18b23094a371c59d8b37163e12d458c8b4d08922ce225acb7f167e2d0414184b496331a4c58c8b3d0c722e02590c34304ea455c1884a8b8226103c590929323aa30dca3b810b15160a5c54285210e96180c2f9816302ce2c8c25284a116ea2c643498dc716d2386c78e8eeb1b523dcc839831b1f1a4d747d04b6996321a4c70d800b1ee52d3e41c8b72969739440058db896432dac91a8b1c96370f9c5914a8ba0160e2408780b691372dac085874b294120162a8830c8fbf06740cb8e6c852f20140c78b6b081e1f7c949829707d6226c3a58b232942094c9158b8707de0fac63a8c5d0336319a44dc8050fbe1ea414b891d0eea063c08988010ccd0a662a685590cc90a5e20788050fbe1ea494986d505320a5c0c78a8502260e8c44d862515160e4425082ff058647242a686030cc92a2e20788050fbe2a2c9494ad7816a2c8244dc805081e1f7c949889b15172dac14b920c9137041414b818f16d6103c1d1839109420bfc0b191b0900b0a5c0c78a8516d6044c20783a307160bb45e383c90c06043c3b68667015e2d3c7de47df950a1f7c303870e8fbf47fc14b818f150a2dac5a8839104a6022c299810f0fbe201405b80d90a9615342a882c7172201bc3a4889b23912016082818f081e0e8c6de80e92942062c5dd8559058d1f7e129840f150a022c3018297031e044c8d9866724d6521c07490a70e96034a14bc163031e2dac3ef854f052e04140c54297852e0c8c6de42978fbe15342a5837b070a0e240c78a850226103c48e8667290e043c15082972392021430385330e1e0b1cae7806f094603423efc389031e1f7c402900b1b7a1f7c0c78a850226180c3334805831e044ca96818f16d6103c1d1810520162d3c58d8a8b05fd1f7e0c78b6b0f4a04143ef92fd031618cc40247df831e0e242079487245624743d281131b7a19943ef8800923b180c54244b585622472203c2b12756101c3c484b4953344a46b64a8ba942062c11e91390419014e2a88052950b2dac83487a50f3e1ea40858ad703c21c5c1c58385150a2a2c2248a98966f2cdc5a5844916d12b5e38b838b070a07849388ad7088e2b12938c45908962ad2935d007071230f2931cfbd0e2d41a60b1906895df2bec5778679155148d62509233863e449290cc1e10fe63daa5bacb73107e20a45ba4b7396fe21145b95069881e486459184a116d60f2483495faa4332c8c2508b6b081e0f241c29124a41b0e0c89251b1a45636f40c58b35227315548d8506987124492106c4a30419371e3498b191ead36ee27f91390a96153c8344b918f72129417f4b8190763eb25a8c4a10f760b1417f420d966a08325a7c4a3099252846de4b219b92064c6ed4b1f969e2c845968449163d2d3e3498dc7170211642238b90967b1a4c58c8b3d16a211247ab4b35966a061259dcdbb16f22d3c2248b3a858f0b041634ce586fe0c42652c02706210b1e16391c896db00b4a6d4ae78c7e18f45734b6b893e2c760b18b2296372c6c62f8c750342319a58dcb1b19ca06746564b1b833e068c6524b1996322c6c5b5867916e92c6e33a867316d92c6658d8b190ce22c72905c0670696032a548d209152618e4548520995322bac31d8af8a40f101c49752058e6a497a8e9cb39167e18e459b42a385464a4a8e4c10f29a90ade15d82b69f9b06647e651c582da474a6e2c09723723714a1a51c1805a56f27facff51281043629e805d02190f360ed86170ae21aac43c8945079a03028cdd30928293a1e2918e86a2fb4c540775179800e03b20dbc1b709e9458601a9281256924e63968b62843b15ac018852500aa230c10e8919122e246c47d890310c613d49f1807d0b3e04a420289390b9d457e02d857724e1456e9ce819f22b5452600c92188833453432341338b1201741af80910126327c0998418a1d3050c30850d78ae223e447e8fd11206246c9a894510ce6163a028cfd110c6014486350b18692461a823c29b178d0ade15b80288c2b0c9c30a485785e64472282c5bf0a091eae025827123860c7c7eb85510e4e1b5c5d387810f560ab238fc39f0742215a25cc6b30c46176438f91b7097201ac82342938aa24e9a145c65b08fe200a002c293000a0a2a3f4c7e92469424e75581db1c4d41263b787790dc12686343821092df25bc4d04d938a12364a822c3e707b20bf2821c1af22213fae2b88d13294d38be0e38e2e868317642bf81630d6e24f429993310682481c30885c10dde1f343c08b110c5a56327e6c03518f6) (ReplayFast.packedGroup 6 0x1b141c18085098a094c1e18105021e17cc163845b010611dc231847905861eec3dc874516ea125c656819119362cd463783e6892f067c65a42bb8d8a021412983c3022617cc163845b01061ea423a847708f20bfc3bb87b9092e126c63a8c870d5a17bc3a582bb0c7e305a2f7c5ef169e2dc23a5c839105a308a362c5f3058e116c042847708f2058c08986c505fe1ee46568d3d1a321abc57b8af9104e2bea17fc085021e04141e1808305871ea423a846307460b0c17f84a110ea0c3437086c38aa21ca483345f3858e2a422f7c845107e2dfa2d5c7eb22590b1e0b38083058e103c14f825715560b9420782c7010a020c14f8257155613141bf810f08ea118c30185fb0f520bfc3bb85f287cf32b469d80991a110b1e30180850786043c12b85fb01061ea420795ed058e136c25184a50b561b0c37085ef1b750b1e04280830f520f0c26282ff07ce0b1c2d5471389ce1b822f9c30d0dc2154427f45ab88b61c5225ac4a10706136a24bc7a90eee317c1e1849a883f125c20f449ba1461b8222dc45b010a11d404181130786043c3038463100a1ea423184ff10ea1b8222dc08501061ea43db810507860f9c087840f09422c7c15f43e789ce13b4370423d96ce18e45bd40838226020a0c2c69f03d10226097867303d22294451893311ce173c3b184208107021423b8475081e043c11e80830112094c23184db09421d2a044c08508ea11dc0878083016e153411e849b0a060f0c1c58e610b55020e11e8083093602141e1847708f2103c044818508b61e0a0c2c40f021e08f404283c30112020c24d8503030a11d423b847907ce378c22d84b487cf061463f83e6896b1fdc14184b487cf103c11e8085078602241298185093645e426282ff0e221bcc37a81671c3a380489480e8847b020c24d810f0a060214082818508ea11dc231840f074602bc1f38c7f047a37eca2781951b910f9e1f3810f010a11d423b80af030a376a1f3c08508ee020c23c82570d8908f6a5093cf047a2eec2aa855907cd020e24d810f0a0602141e18105030a1c4c23a847708c6103c70880b70a9e4f3c0418f6a8b57126c04284c507160bfc1638710810702dc2a8854d015e094c0a193151e2a34dc7708f971d4a397c01b81d30b56020c6d045ab8ae214a487b408381062cda27ec039015d0aee60f863b18350a5e2a780b6831342242d5408984a602241c58aaa830b061414b849b010a11d4231840f021e04141e1871701120e2c15d418589361c4c042847508ee118c259840f0286061434d82570312043c08283c30a0617cc0cf84fd2942128c1618fdc8be7513c2f980331e0117cea2780a310e2456476544fd833e16aa0c4c18504ae021423b84fd152a1c4c042847708c63b840c481910946528475244fd810a118c23a849b052e1c4c27e8ae10be62ba227ec085086e11e4231847509361c4c27e87870f0a1f0227ec49b010a11e4231847510761c4c27e8ad509e2062441384a515d920ee042847915c6209c0c484a515c91e164c18965107617cc571878515a120ee5698aeb0f0b1f4c3fc45f389e213f20c2c297010a11d423b846308f210dc0c287f715862b045628abf107617cc3c24185810a11dc23c86c5030917cea4187c0830b126c389808508ea118c0c284fd9ed6140c27e801922f5061614b849b0e26021423b847915e6513c56a818509460626389808508ea118c69b82ff021e17ca0c2c47508ee118c4c98189030a15749f24993814211dc2318ea503222a5c1e18ee110762c742678f46852f021423c8477093618144c986c50bea1edc3898475021e140c14b8ab915822aec2788f6a852f02141e18105021e0284389847508c62c741618b9105fe128c2628693052e3cf24c9c7b7010a11d4231810f020a2a2c26289929517059c12980a101e1126e303808508ee11e43018a8b0d8a126c0878085020a11d4262871308c60b0c69b82fe9517126c087808508ea041423184c5071647fc4c9c2c305fd126e042847508ee118c207849b04a6043c26d84a10e962a2a2f9c1050585126e042843708f2118c23a86030be611dc3628aef1722126c5788713021e02bc1e18b1c89372af45628ab5157e2ca43c28ac7132619c424d4af182c6043c04284790c061c4c23a847708c6103c5938ef715e201c40828f3f0fee1e0c14182bb09692c9e1e1808495e32bc430180070a7e35ec07786c495e3180c29c8d791e56022c3624ad7800e3cba3c1c78315ad0b0e578827505860c2215dc2fd05762bc23fbd1d3164e1fdc5e64b278c7e18f45e044b5965a12d431e8639164d2cb65cd8b9f0c762cb2594c83b10562f4a58ed0b51c212bf69e7842d24cd2bc613a9157061d12d625a8b288fef18ec5e14785958a2ad456187850fed2b565758afd09e22b8a389c08508ea2a4412b86030c0a118c23c84770bf6014c56a8af1163a1c4a578c40f05f22bc259bc30d09420afa58ecb5106192c6e1418e7895e32bc426d4b1980720442578c4a106192b561d1840f010a2a4412b86030786181438b8aab098a3f243864aaba08a136a548c08508ee11e408986669103220435d43e780ce0f9a362c6c515212a5e54b8ad502ee2aaa1f3c3e707de0afc0674aef881e0f9c0b184da95cf095c26d4ad796f22d9431c8b6e935b26b41b589aa884312642104aaf8e6e1cd45be4a8b8116))) (q (ReplayFast.packedGroup 6 0x2e5c011829b211a0c220c2c8871112228444e818503490e6e0418b0f04322b941268b6104822e2c2258457024e105c1cd83fb0296221c44488d107660ebca4e87591782303c248893688af049c23c846917ca2fb41fd814b110e222447288d10eb5112e0418b0f15ca09045c5812704b230341268b610432105c609863d08ae2f94225845908c62fb424c81770ba5116620b8ae5049a2d84609844b04b2303441f8f5a889710dc22c844b177e2fb41c4849f09a9115e1fd879108ae40ea31cc2b52409124626a928b09222f6415888d881072ed431c8be502ae020a31ccb9f11d62e5c1fc8605181a105c2ff84d70bea302421b8c0b0f2e0ecc46a892b1f9e2d645b0863908fe304a5cfc8eb172e0fe43028c0d0942128c24f8bd917162fb415885ff0bea2e7c6048c0b29361ed4ac148eb8c0a303420b85ff0e0e1c042fa8c09181e30446058bc311d6136a5e1c4a109462f645c595fd292d2f061c58389172e0a045df4bb584a62b925cfc127025e2c3c2fa8c0a9737120c8234b99807637123adc3b30eb610825c8d02315c924de3838b9691d70e2c572436786ce523244fc53b2181174e44f908487ab1ed41ea89370ba5227e475889f03492e06984853f28292dfe96f80d296fb243caaa4b7b87f6522a5bcc02321d52dd6158808496e7094c7f14b71824e2f2a5b7c0250036045a5b5c40b08ea1352362c1530d890b163dd82c507e52da63a182c50e912d9e019831b01491cbe9949162879b185c2b8809d0d560f34a0287310e5e0304a30867e901f184c30587c9101d2d963568178963721dca104ac197ba538241dc783062114763de851c8e4f0d2466644b9a2a212e203fc5c51aca00b4050818f1d3a14a45b28e71113601fc39389191582230c41d8e9495831abc758483ba59e15bc9868eae8e4f002c8cb88fb014a13d4189859d1076199c1498ccd2a960c3203fce9d16ca39c4294802d0e4e050c56089191236465c47d8863014a13dcaed8b1b00fd2b0674e8529295a1acc75547279d3a2d9473885290016328c2dd86b3188e046c7558e79078a52b448c891b232e23ec431883b24722eac74a87290e4e14cc5604b658a52002c65191b496bb133c06f8d0096a307ec12f4b4f8c4a4cda5a6c7bd0f76145a1cbc4cf0656037c1cb4b33966604625a1c4a106212d06236830e8f170ff43c54b3f9072292a59ec2d1005e2aba59dc56b0a4e4dfa59cc1b5065e428a59bc2b106d64eaa455c0df115607bc00e80ca965f15c405e9385294d2cb6072929a965316248a391a6964f161447c8dd115a92c7e17c80e7230a17ca58ec1b30c5243c45aa82149633149c92b4aff820a4352579c049176a47ba578c04f0ae200c4294922695df03f40d780411e95016629494d312060162576c91729a52bae217834519412ba63e9842095c711ec26b418183c64b14310818095a31b7429c86968b2751bc76c417b82f621e216fc27b1bb60b7c75b8ad11c5638bc76585931ade3b641b48abc8b270b7c75b831304f6376c7178ecb15a238ac88c8e7100722c6476c8ee10a7e071c05b854b0a9e15442c981e30d3a3d6476893d115a71d4c7764593806e059c30e857100e2137c04f8ee7267a3b4402d85230b262b4c56a84f509ee18ec13f94ef11852b5629188f911fa2e2448d869b11852b4e079817502322cbc9a8459380b600dc57f8149110e407c2c980f301ee03d408c85cf0b3a48ea2c9c03709be027c1898593066a3fa443c88fb2806004a568c365000e38bc7654ac786160c3413b842b0b5d0b7e13d8ddb062609c402182df26b22b4216fc36508a22b1c003944d2aca0b7c0774ad180862b4c56a854d15a12b562128fdd04e2010c09881c72aa12b4e1388043061e1544568c1c7016d2b1e36e8eca8e97040c9f9427b8632078418b8eb708a21b2418b8eb7195e32cc1b28ed90dba3b2c003874b1c5609ec6b7474b862e3adc01e8ed90d9202841b28035000e45e471582f3242e3b44291805b09ee0da43a54ac5a89a03ec177427b8ae200d418b852904f52b0e394842b231116d607f804703960f0c2da811e95834b5482c4abf88520c3c13b8afc957b14a4027923710f650e255dcc9f04211bde01892012841146e03686f70a352ae63a9925f29d12ad69289420955f013ca1088771fe12aae97a811c952f14f48204a958b1249e2548c40522d92a2e17c80e3223924fe01a81990c3a24fa540c09d2b55264e24f846909ad259632984dc9147100c3c48221206e33fa41dc347000d209e0239476827712b409d4805a33e51da3fbc5910b5104fe23b91ca827304fc09c4787825205323c2c1290b22174481c814c8f0711cc9af474ba0f250e22f9c5f300c2017c99d45f38122024c17381588bdf149400545978a4a2d8a24dc6170d3a2d6a24bcfd31891116e0c881d315010f9e992801526690f961a383a4827b013c09e43a9870e334217fd0b3184a301a163cb5d21c50b0e3508640857700b40529199010d08f61d183a907c904f67e89438821f1a34258813d10421dec2f0410591ee00542978bf10aa21c8c27f85010b2e46ba042c49d024e2362041c40f010a020c362810f020a0f0c11e82c304a60fac26d423d82ce1b1412981130be6021423b84790966050c1c182bb058e0bfc3dd87b9196e34f462c8745033e456c6a9823d0e662abc5a142c78576) (q (ReplayFast.packedGroup 6 0xc43e2942110be51d47dc47c580622bc427b86c9059642f479047c189d23e443ad8f4702460aec01b80e10f12156c2a98dad0f823ee23d7c7890eb63d1c35882bb0246156c2a984e91f0638347d380e11b3a00c43d78f130f830b4455a47af8576048c3588e0d01c2367401884e91f06156c3d8887910f623ec43184f728421b2416587ae8f63449c7ec47af8d6242f47064789813a02e43ad8f470576048c2a684e90afa1e240388b3d23ea03ac43c887b10fe23ec43189070ea634b47c18d291e2624549a48f9a8f131d6c7a386b102461d4c6ce80e11c191d6e358812301ca387a358c2bb024613a435880b90eb6039c6ca800a8eb71ac415d80350246156c2ac854d004e154c7a387590aee016c3c4875b031e093c11b93df255221ac7e88fd920960cd47d39107061611c48f785590aa63a847e381e30d2a3e823adc7890eb61ac43ac805b0aee3d1c15d80350ab615642a680270aa600943d793df255221ac0e88fd1030e3f648258ea1066a3e9c0f1910706163e8435b869528b6097a3d7c7890f5e3d4c6958d2f0eb6006c012822b251a3e6c8968199085a3a823d7c789003600940d1822b1f351e263ad87591e8e1ac415d801b004a1d843c3818f23b51e1e291803509ea41ec47c836928311d862918f5527bd1d6e05086b101725114091475989d23e42358c2bb0142048c27384e90be2039c06f8d95169517c615d8409800e39a21e9c55b0aa651d215dc4e71eed048e2738f7702463d1c2a6801b2636048c7a383d3057610240058e1e8813048c7a380210aa63f9a1e9c1231e8e00842a984e907a638342048fe7001510268d08d9487a7048c0a4cf470a9a006c98d41238a9a0524091900d1c19048e2a6900d02450b560b6853f2811048e0a4812300421fd46ad4123857626dc0a4821902460b546f382d102c626ac1e989a485ab1534806412384f20aec4db821902c626941e989ab05aa048a15dc4e709d21d64204414989ce13a43ad82bb029210266ca8f610a4e36321e8d4251aa505263ad82bb136e0864013801b004200941158163134a0f4c4d583d1080a05246d28887111e407c4c587af138618042f885fd28e226ec4dc869d21950f4e384870b0e0626fc4e189c10f8210243a9898113122564446906d07a6052a1e8c9a5136e009c00d8021004a13a44d582d505a2048c7848f1907a204a40a58887111e407c4c587af138618042fe947113721a743e343d18ad626dc013801b004200944dd93e30bd6179448294711372465c31d91d082472694275802509d230d43b089c30f5e26044c18989133623444468bd72926052c4d789bb02460f4409383a30f7a17942f089a9225a19bca7b87cf0f62271a15dc75b06ca086427380270036008401284e91ed23e0c6ce8d9524b226dc7898163134a0aec4d587610d620b544e194710f5e17ac4c489bb111a524a15dc2cb0e120aec18981350b511ac64d284eb09d226ac16a876113861ebc4c4888d1296524c0a586b11376048c33785e08ec326ac1b28027003600943e685fd0e0a04644d690bf06ea4a2c4d9475b8eb214fc4db47598036008491e4735806a0c6491280a48e5f161c89b465f87ba41fa2e1c74f1e8916ce31184e70b8616cc39746498ee2448231fc025030e11c40c641798d5205e231ec57300b6076c05e92bf2289174e3db86088b5344cc7ad44dd9c2a37340ca8dde89230474599947688b32a140c54457868e22aa225c35b0e4a0c441858425066511262978bf088871f6c76244238cbe13721dcc7db08fe25921cdc271064a0ee216fc2df1d7d069602f9566830b102482887890f8902262c88787124a16a2041c417011206940418bd909420dec26d4083834a06140448083161e105c1cd8b9705620dac5c8840508fa11ec232847518262d845f68be516f6233c46988e511822ba416b8b8b09462b945e084da873706940448083161e105c1c287070e02136426d8c0f1822119423a84a30f660ad4a4b8bed17ca2e2c4b183fb16e106960c2808901062c3c20b8bbf03c206943838701181e30441d78bd9292e0e6c4ad8c1311a211e42348be517da0feca4a43af89420dfc26d439b8f1a0ad4a4b920512b60a1c4738be5204a0e6a0d2cae501062c3c5cb8405082e02240c281e1177e12d45ec83af182606941b38be508ee118c5b08bed044e409460688e90bf217b44798c0918161e3c31f8b5886cf1e44140836707610ebe202847917ca0a041d78367a75a0d9a0d2cb97082e022425a8bd905622efc1b88083161e10140c281a50c92303a1cdc46317d9069620b8089096a2f6437d8c110e8a1cd4776418587362b941c48bbf034a10dc0448083161e105ca3c84d71716127c10d822317da2d8460684491826196c0c2439b886e022426c41a5886e02240418b0f082e1364a3c84d706ca2e2c250812717b206945f2947704f20bb45cb840505620c260a5888b05ad069620b84370112135c24f8bed08822e445df4185886e200a044c083161e105c3e4821915ca0934120844b011210dc0c2909f17d9061621b8b8b024e2d841ce8443088e12640bb8be5177e2e6c1c48b97251610145ec814b0562221c47280850ec2108a044c44b0f92020c5878ae504822e2c0938259181a09345b0821908ae3d6c1cd8be5186e209c84f8bed093205dc04481851816052c2f384050232) (ReplayFast.packedGroup 6 0xaec7ad81490246377c1e881971ce6068c6138ee487a305240918ddf1f4a139c766876109b90aee091802505760f447fe8ee487a33e940a481230576377c1e884e71d9a32dc00483d31ce23f3426eca891c590aee7d2856b0246052400484e7057637f464384dd1c2a346c48c891707a6224c7e88dcd15ba2a246dc44dd804a3ff215dc0251ffa3e9415d8fbf006a048c0048d3d07a63aa49558a891cc511ae01995351e050ebe7a3814f02460ebc7ad43d3803600940b381b1085a4a3489643af89b21dca116c413075d053e116814907a638542748e050246377c15d814f003600942358e0d1a362ccc48d814302ce218ca758d5a88d7167415d822d02920f4c70a84e91c0a321c64281231bbe053c70686ab1a36170448c912d221a10b46e684dd27290f4e0a781cb029e13b42758149045a321c64287fb0ab2153484d422d829e08b431f859d0ab2006c01293cf036211ac08f422d845a17c41e986b106260aec750935d1512359a116c22d0b3a18fe15d8313287621bc47e8b9307a613a45448d94845b0aec01a8313287621bc43185f1003600940a78b33028611842ac854d09da13ac116863f18b2369462b876a8c7f006c012814f02ce2cca116c16705760c4ca1d8871221e1ac41e985f1006a21bc431814308c208b434d85530ab20644350863f21ba21ac448855b004e00840ab81690f82034c0e8914123c11f0662b9192845b06440a185590042154c1168efb03a2034c31f90e102ce315c0ab8169232518fe0b38da88be30aec0a7801b004a13a42f8863f0b3a2ccc0b38d948c7f1ac427487c11f0e067c15d83d3062650ec4388ff9029e52647c6863f1d2e18742d286ab1f0518fe102863e8f8316ec0a784ed09d613a468a8d170ff615642a68ba08ed71fec5d045f189d23e0c15d83d301721ac427485f11f0e067c3e084088be313a418982bb029e1ac483d859d2876465c48c94ad1f1a345c68a876a87a70aec0a783130ab2153427684eb09d20f4c68a8d171cb63e0c2b885f11f0e1fec43f90910d364b9243fc4e90576365409181490a42059c413c01b00424b6a2f8c4e907a6396c7c185711a2e34543588313057650ec8cb891910e2443c43588911fa2053c00d8021294e067c35585f115ba14846ca8f8d1d2e18fc0e88201040e4c2c11645f18d62067c27483d31cb60c4c15d943b10e2443c0a7801b004a076c3508f27205a08b474b859d028654ca1e9c14f06421ac418982bb287621ac7e88035029e3d1c2f892ab26a2412c0e8863f1d663a8429183d28c7f156431f476b8a9a13b4012876a8f8b465c9fd8f028e673f4448195dc8b1b016c8b0412182423a4215ec2bd0df108a64e08733138d053e3ac8fa50452048c0a48313029e1ebc7a384e7004216346fe8e51185600ac6c6458d8292343470f414f8292048c27384e91bbe3b4c76683d1029e38aa114c1231f4a0c4c27380b904521634766943b10d6240c204812309d23b4c2ad855301ba44a46b98ef10f8a53a22c6cfa50452048c0a48f5b062613a40ce80a710e2465c88789190f823d1c26c84bb136603c443f8753104e03144f3858d11860d747c9458d8b1a088c51f808b1395209e25d89b30042154c413487f89ce3e94114812302920c4c7ad819d014e1f047a384d9097626cc0788871221e00842a987531ef20d74413c0d3142e07441b5914513ee16340468a3e8f830c4c053886b1206156c273855309d203743e08f611b1a0264a748f790f8b1b8c8d347c18eb24d746d64229824605247d2855b09ce00842a984e91bfa377c702856b0a461f0406e80991ab6388401890cd06a6408c06991a70e921b8c08794e9120a242448388fb10d2246c5d184f729d6230c9bf94ad0f260514114893114851f0627381491bfa3e942748e050a46048c6ef8f5b1e8e136425d89b3147e14fc07847af9eb6052409183650976136407689b2829305247d2443f88e60c3a110c8791e9621ea0e6d305148105262738f77039a3d1c2a68149189a4004071832d087e1ac427487af044239a40d78d95294e15c46898eb08f5f07347a3854d02920724626422189d236542ac80270036154c7c38e631b4a016c0188ceb1f5a0bb456a9277055105262738f77044207347a3814901c61ebc21f855b004e0c2c19a8f211b5a2af4734422189d207347a3814901c636543d7843f0d62156c013830b066a0e0c5058f21006e36b47349099044208a49c447af839a0c8c7a344418f5e282c2208a248f5f10ec21c8a068eb711042228a14829307340a4443f8a9a006c010855301b2033c05980b106f60c0419789b313623d6c21f89c50392200a358c1231ddd0c1e2a6801b016611ec05841cd89ce13a40e683071eed0f4609184e709d23b4c2918ecc839b139c7bb84e91f221d4c1b281230d623bbc7908fb90eb607341e88f5b09b200c425d8dad0f1314fc51f46b18d621d6e2b5875306ca048c2ad85531dde001c7dc8fb11cd24dfca3a89168d631d4c7dc803707a31d4c1e88365024600242ad854d0aa63bbc0038e6928ea016c8af88f919d613d47db859d102a4c4c112912c87a3156c2a983d0824713a409182bb0d621ebc3c4875b01ae39a23adc6b10eb60aec27481230f5e1e240038db88f5f36540708e0d0a4638123c4c6b11c3e048c0708dad0eb21f0415d87af0f121d6c7a3855b0aa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20f62408b408557091403f8027003620f443f8a3f0e160aaa41ec0270036222c28482ab0e0229220a4c36f0291201603f87ed0fef09140a7443f89ce13a47af436f908201fa0a4c55b02920b24150c803090e009c21f41498542052403f42a185922014150836e876b1204a3b42a1811201fc00d8025109629ac30285f909210a6e27684e71229022603f84ed09ce006c275802101120a84383879b1462280c38283d12052212c1ba8a3b14d610e430282bb012a35fc1958d78811309e4538808914621e5414d8a6b0bf2297430289cf076a235449585ed0fee298a14dc84b00fd022603f829b0216280c08a83ff14ba1e4c0448373909629aa044c9cf0c0217b415d808914c50dbe40284e7004e006c50a883d06de0aa417683731e5d0dbe13c8a1500fe13b427587070df61e6c5018a7707a20ffc1b782b30f6640a442582d7147629ac45d839d092618142f688d9139e04a4531483d859213b427388a3107a24563cd86e09147156c0138b4128ed20f64028a71142a139c51882871e012016164855b004e200c3cc87ff0fc21b16243830e880713b427386e10e0e4a52164c24500fe275c164840313be1b14421883713c2278c3cc93c88d8b100c4ef89dd0cd31814012801b0be317e408c4403859209144eb807f080620f4424883113c227744f1880327923f5421b87a30f4a274c4ec89d5114627242f886bb0cde1a0c87a89da8be3277412a89a6859309144eb807f0592211c4ef42c9848a275c03f82c910962772164c24513ae0b2400d80250ca6181408c42c980fe15642a6866913c219ac41e85f913bd091649b85f10592094401286c5094a006c12b82451f161352122c5f1059209440128559048a061c49b86c51f8e156c01383110be20b2412880250ab209140c389370d8a3f1c2ad802706f60c3a362c5f1059224dc36286b910051b162f882c904a2009400d8257126e01fc27386c5243229fc41681190bf229ea362c2510a9a09642ac866b0bf2048a164c6c5100a0b2449b807f09ce200c90c8a6b106629fa362c5f1037e1b12402c5f10d8a24dc03f84dd037e200a164c07f09ce256c2f8893728da17142218417094a1534362824d049208e403f855909ce0b242f3866324322712164c7b90ab2009c0108553004a1a440a0902f07e63ef416446c5926e17c403f84e700360094402895b0942245420586c524fe4f2c26a48058ab624dc2f8801b004a094c08b840b251a0e8c03f84e7004e154c4a587b9094a44b422a84d50fb60e241c184dd12b6475c402494b881601fc273895b126e128426a8553221524de2f889370ab6009c88a894b122b24542f8494b8ab6009c469493788ea11ec23e872780fe006c0128117023e095c2ff84dc8be324dc03f855b09ce009c4ad84a10be2105c4a545f180fe139c4ad855b126e009c393807f09ce256c25085530ab617c449b802700360084012880313160e241bd8749277e1acc4e1884528e117c649b807f0ab6139c01385f10816256c250894b8e4e135a2f8c07f129624dc2f8898a8943156c2a984a12bf1252e4a5893700fe139c20b895b1312260a4c5c07f09ce260c4ad49898ab6154c571837b2bf1260e49b8981804e3a124b2c38911cd256e7b3874f1ee9252e03f8b6f0036009408f85ff11d61372058c54d003602c41c480b6926f006c01284d9126e517423a846512963a8c26d494b8ab6009c5a149378ab6009c49b84db09420c2a49bc4d9081610542ad802700360094ae3830e924b285441c8a129157153400d88aa922b006c012905291e71a1c81a48eb8036009408b85fb023d239e25a830a91a7118c18748ab816e093405948a1829e01fa44ec87f0e0a272c445809500ee3612447c1771d0522368b28281050628b2445ca4d00fe053c37d883f1492222652285090bda290a43fca3f0e0a053a15dc2bb14a9209e24195808f83212c4fe47af8c0a04723c5c3af00fd1e263c48f2309823b023c4c4bd097e3ae2234c4d508d211f41874773940620e4500476b8f721f6c89647598c0e023a358c707054918fe50f8839144117c61c481228b5315642a685ff0c0a198a1d3c55b0ab2105c1d384d689bb1374534883914d5137641f884514f511ae528883f14a90f4e515883714650ebe1d78835108e29f21e8c835108229fa1d7ca4f105a292a15dc077139d053e0a48b3f14990526423884114f504d64238a688247270c41c89c480ff139c7bb87590576053c091802709d205246d68eef1b2a01fc7a383af24b210dc790813517d20f0c3848707144e1e2c529407f829213a415d8d9500161d640918eef1b5a156c2ac854d0042154c7d29129189e3ee42988fb106a6465c5af85bb01a61d248e891431faa4b4403f41498292387a1b6c1db25510aee2748f910292048c2738fa505763d6c1e883d31bfa148c1b680dd1e8e136425d878886db3e94273814907a637f41e8814f0ab6009c6dc805b06da38542d48d1a86db05241e98fa51b72139c6fe852307a2016c6758e1b0576053c2ad854d004e309c2dd836d26250f4e27383d305760f441d780dd1ca2016c7d2856b029e156c013816708d63dbc35584dd0b1e16a648b8fd12421137615d83d1075e03740a481230a42209a1d7c5a9075d11ae2738c2707a63a441e880211ca211ac95543d387a20aec7d285231512002c3d78f4687a3) (ReplayFast.packedGroup 6 0x13542ad802703e60c3c233855b004e234c39341f3811e0dbc20b84d508f62dac393408f811e01fc155843d09920dbc20b801b004200940f9881f104609245908c9c849315642a981f7293d07ce2ad898106f63294047c07f055610f4267836f01121564013801b0042154c01284e91f8e40d42558d0703e63ffc742818707120e14124808f08721bfc235443d907e29b221cc1e10fe636842928f84881f093c4d9436f86de20e403f43ff893e102c23184d487f7137403f436f80fe053c52583fb09b90aae03f82ab06dd0fee12c89c287a7102c24f95d887a3006c01281188763156c2ac83eb093e16aa1bac25909b50dbe416882914f50aae404807f05560dbc2fc837505760ec451880890bda18043028a6314aa273c27883fb14e21c1c37d8a03073a29da15dc5f907460aea1d8c82900fd0e7603b85090f090dd64148a5c86df20a44198a6a8593006c012811c85771edc2ad855900360094302879f225a1fac24f8ccf02310aae0a7807f105229320a7c07f029e20241e842a594ba13c4538414f80fe12cc0a7836f14fe01fc27684eb054a1c1c3cd86fb140640a453b82ab07fe0dd41598a3b0f6617b4302839d0926298c4e7812911b222ec16d860105750a961b7808900fe29c4155860114aa13c42fc8a5c8543295c53984f114bd09162588fca847f181404a421389e2299a0a4c285054902261d8855b004e084c1fb80890542200a044c1490112063c2ac854d003600942dd81190c0a1992109c07f04260f44109824500fe293c526882b047e2912109c24500fe084c1648a4d047e0ece41f8a4487630524044818f06e7006c012811f0bfe045a109c1490112063c00d87990fb61dac10987fe859301fc11f82ab90820dca11fc1490112063c3344149848a01fc0a4814e83171564012818b11e6061a0a4c14907620fdc044824500fe08fc14ec29d100508fe1d187a50ed600940c785590316156c013801b0556293c51a882f148a194c08c82a1081e29140c7854d07924444273823f04aa1f7c6e981931b7d095612a89b2847f139c7418df102ee06444f3823f1d810aae1d187a50ed600940c7855903161534273801b10620ecc51e8653087a0464207829d1d060aac1e482c913e10ec6044818f0036009408f85bb0112063c00d8025023e1e8c122807f0ffe23ac3ed83b307622912155c43d111d0526044818f048a01fc00d802514960aac0a48653023e01fc044824514960aac32983f7031e006c01283d302310fde3d287e108de20021e9c40f0f4a0aac0c785590a9a139c012818b147210f414e83c91d0605dc4f682c9847e1e247608c4d032237c214ec55b004e0a820a4c07f0112091452582ab031e156c01388030292512c3f082a111d5052640180890ab6009c0a487e1053a0a86241830e853b063c00d8025023d0526044818f003600943ff87a5023d0226122807f0592052414e8089029e196c15082ab909629a2150c07f108e0a72044c2a1053a0524164807f0112196c2218285909620d45364089850a0a74164807f011201fc14e83d105420a140a482c90ab613b427384eb0f3e40a40df8b0b0f110a8614e807f05920a8414282ab01130ed44208088876b009c00d86b105590aae16482850ab60aaa142c14905920a141da81cb28ed0ed6142829d02920b2403f83d3076a196c3d2904f07650f4e2ad802710790ed63fb807e850b091403f8285029e0a1414e8149059201fc32d8135909604d21d9c3b314da20c453443b3909220dc53e428587660a1415084430592052432d829d00fe156c27385530f821c043a1895a85431edc0a482c909da139c27581c518761fea142c3b30f320b240a4865b05421b2414e807f09ce0a143be8cbb1002121c44642858f321edc27684e709d61fec89684430fc20f4c1428ef9087228dc41b8a3c87670a841da8a310f2a0a741fb81490c6a0b2403f84ed09d610fc32a8a5d07a217b453185910b4624b442d87c9205228ec21c83b2887f0dcc03f43b586de0a72150c29d02920b24122807f00360094150814f053629c44218a670caa1eba150c4ed09ce196c150911f14ce212453742a18536212c533429d848a01fc27684e7053a0a84370829b0f42053a150c2450542291a1d8c82f149d0a8614e81490592091403f84e709d20a84526814f1ebe3c041d889f7050a0a0c51283b514150ec6122888900fd0a862ad84ed004e13ac32d8a45106621145278a4b0f32110c81486c4853b0b24013801b053a0a841d88485090e0ab2150c2a10763091414e8a47149a1e3413c81490c6a0b2403f814f107e29142f68655148629042c886d1132e255a150c1490592091403f865b148a20cc4228a4f0886292a14ec1490592091403f829d0542196c3d08801148a1f6c152c833149d0a86122807f09ce006c01084e9029e1c1c2d4889d13ed0a7613c81490c6a0b2412284370542121c2408471053a29345128a3513ee1e443e983f90762216c4cc87f885430b24122855b05420a94155c46d23110a9603f802700360a94383814e8543156c239918882930b240a4855b048a0aac1508a4c8557139c03f82ab1e0210fc90c8245100a0a6c523888913ee0a14141887e91131c043858a49147e20fc444487f9416120451242ab80fe1fb4122814f00fe10fc27392190fda09142ad8027107e29142f68a430556)) (q (ReplayFast.packedGroup 6 0x412494a82f105da136a203c3fd09da19bc3418a63025e25f4497827914ba1e9c38943c9810613b427587e7205240d447993d50f4e19bc4f78a6321ea2972047c083018a0964252838928ba11945b9865f13c2062c51d89cf011e26844f74115810628c40a787b9088a1f9c51d87a914f613b4274840b083e10dc1e4934504f20a7c50a8a030e2a111c1b8874113c2288408a840714b9107e20584a50f7211143f38a3b0f9e1ea453d80c509da13a403f846b09ba1d0412c863f09b60e2c3898a03083e09e447488bf166d11ae20580c500fe137412c84db07161c52231d04d14050b261648a5108e6118c2e2846a88c7295c164846314a1095e12b80c4850f0e0c143446b8ed601fc3cc884514a5095e1c1825701890b261648a5308d6295c416807e88d711ac1648a53018a01fc4238a3f07160964209903e85930b2452b80830bf22954302846e8593020c52a807f106a0b2451f446b88d611ce0418a5488d711ac52980c50ab6009c302807f0bf211bc52b8835147e096420b84b513260c42237c7990036558c3b5446b8f7e1c5c03f8083105a295452b84698f420a162e2876a8453296c52984f114dd031603f82850452006c01280c51366211c4e185f90f5d031606283a30f4a1dac03f8229136620d44e3444d87461e943c04423889a2822142c28500fd04d609a8a45108a292a142c423137905260a482851489108e114884b13650a2e419882d14d108a6145822900fe20cc4de428b8b8a031423487a30ed6271a114c22913720a2c062865311d611e4401428b818a0a2c4de8463018a11fc11489c70fb6108c4dc4469845226e2233c7a30ed510862928d9885930a2c334423f905a21145364229818a13b4013801b09d60084012807f04521ee43ed823f28e2171442287810f32270a11fc0c504523f544d493d7137604bc25293bf0cde1f6c3dc823f09da13ac2e287810f32481c4e14229811201fc11f82cb0b3a156c2a984e9138e118c4de882d1386181421086010bda269416489b7137601dc37d8743138208a46c94463906601fa11fc59d018a26ac11f836f138e01fc044882d13861c2c38382c8847f26ac2ce84a1047e104c062855b004e11a211fc55b0aa60dfc3a386fd0e0608fa230c0352505111627684eb07464a9a21fc1e1285e50b4a23443d8ea62b5a21cc0071ecd0af627684e905790ae615c88de829f053c0418a4c8557020c1558a7e8843006c01087590125103e3398a64851b086414644038a4a14c20a4c69b02910fe63cd840287eb00c423043b58eaa170a1d9c41515cd0ec629d8504874f20d46124239806a13da09fc239027d0e7620b903e87231acc4c743858082548a1bdc5810a350dbe252901c81071fb404143678a46130a183c3a32b8902fe01680be85b756d45d542d987d6553a15dc2fb10c90ac6350920282c30584ac8428d817230aa140c4df271d0956af6854083e715e4146417780c648a2091c1a12a2503164e2808380fe20e4041408f843605dc738408380fe020c062863f03e60954041808f0112048c03f41f38106270c06281f304af156c0138286818b020c0f980c50706270a062c08300fe023c04480c5024701c4091820da2fa03c2062c08303e601fc1558257094a023c26d840b145e1e4427484ed0e8229d42098773056610544e683f509b210dc32f802505b20a04492945d08ca277c51c87d316f6233c472842113da048c062820c84ab020c0f9807f0556095c252808f09b6102c5178415139a104c3b983f509b210dc1b582b105b6095445e428787120c2a12bc83914f909564688b7a847f0b24044408384ae17e40f984170f6e023c155808901060e9c26b83e1094a44b43cd86010541020e12b8601010502c644689ff13ea0a1c4f9408384ae17e40f982ab011202c415d80830542297c51987070df617b43028a0514f229944e883f9073902c621b82570bf207cc20b808f0112129481f8367047e02c418380ab199e12d41da829b04a908fe04781f304ae10dc20b903f01120d9c11f85f906de0e141bd82c904ae07cc252879b0806333c334438587220cac14d82c886df023c0f98417207e095c2fc80890ab215340108553096a03a41c480d328921a1ca5b86bb0df619ac09f825586de0e142788a0d143227e412a8a26847f006c010823e870b28744ff8a1104aa28b21b7c9fb1436283c12a8a2886cf17e4044870707160b264df89b709e226e212bc07f011e07cc155843d082e129426b82570bfe1e7416484eb09da40a42ad80270036009408b8ae3061d0b2627584ed0f3a40a42ad802708ea0c3a12bc07f04ae11ac04781f3082e0aac21e903f094a135c01382c905360cac3838be88593022403f883f0427084c52c42578c0e07cc20b85fd011e01fc155843d094a135c00d802504ae0b2423b8118859320fc515425787560b2212ac3f906cd09460f18e7084932d6449588d483e722840a7808900fe20fc52285f90bda18143008a411486272c51f84f10b2204a452387070df6222c4fb8a490ba21014159893512be23043758751291d023e0a7807f011e0ecc0a7808f081e023c0a7836f0bf209541e8408f86de023c12880250bf2006c12b8118811f0dbc155855909d6154c274808f07d20f8425284a3093e0ec42638a6d147a27c434a879f0bc228cc5328445287d023e047836f082e) (q (ReplayFast.packedGroup 6 0x94e06e8a991ae109362c2910a848b006c07e8c52847f069ca504237873e0e84427422d83c615ec0cc92a8839b09eca1d41a99e5a001c71e418b803603f4020818716aa08541828136829f016c2bb906300064aaa0a4c40d053e4a4a09fc01b232a09b441041358a4e33a208ad027009a4aa2085c10b0322421a085d0971ce1031631484588163018c2c0935a811f10a40d5808da5ae0c42045c19f06d9022601992a881071ef42e9401b80360222010c1db0799006e010801b029d01fe2b588c31ea2143a013c56b1022163a012c05b2021006e041801b0042009453d85fd00420452012c7bf004e006c2fc85f70161006e01080c5004a129400d8257011a0964045837509b201fc0418a150816104c3b9843714f64134518408d8036009e01083fa80370094062855b004e0a1c25280c528da2dcc00d408b811e1362012c0210555006e00d802521890086045808d0042052403f4021804211fc062824d04ae136206dcd651b4235bc7f58d6081573e143558ed08043023404580210036009403f823f0bfa181c08c408d804a02340108603003617dc08c408d811601fc010865b018a093c300808d0ab2154c2f586bb0d3204fc1d7408d8042180c00d80250bee0472045c7db0116512c3dc83fd0042006c01280da8117042c00d808b0f721f6c1fe8027004202ac38482ad018a02342a6818b000e078469c80ef208a02dc0d488ab0f0604d20c5c0c50ab6009c1784135888228d42118a2282170084055870b018a0234045810b07160912085c0c50a9a006c0038d3901de070405b40ab850a022c3dc87db07fa4a54055855b09da009c27483c90e1d02ae27684e7223d022e3ed802101161e6422187ff090e17f4300829881170084062810b026a022c04680ab090e009400d87b90fb60ff408b40ab8f721f6c1fe80c50ab613b4013801b09d2200440187a30f421c3c227874101560c4414c818b1f8d04d608580070fb6031410680eb015604d4120836f201e2f2423e90f8826b01fc3dc87db07fa23ac09a410b80fe1ee43ed83fd0042031400d80250712171409a846701b7180c08e4021845a02c40108605004a073400d85f10161008601280b109d20b2401081cd1b2a042c062801b01b60a6c0a4825304820af42f3811881b703142ac85530d2a09040a44021821602c400d8021046e025438380db00fe02c406285f904b20a7206dc0b10036008411b80950ab6154c3808743018a042c07380db0f321edc2e2912d0fc2009c27582e700fe052446f918c846f05b4085422d81620a1408a41cd816204543cc810b0592031400d802109d20934123824f00fe073438380950292101c3b541cd821603141278237049a045403f80b10f320b242ac855302921dac1f093bf0d22179c0e64115822a053a109c1bd28ed04562ac810b018a0934120825904a602c43db82c90042154c2748083055629ac4f784a516de0e8c1e885e716fa298c34886730535042e05882c9018a006c01084e902160454155814f073a0e2c04a8228822b08b405880c50ab6009c1098115082e239a08ac373022a01fc1dc80b0822b08b4058811508860a8208ac48502290a8603f81490cb6200a109c07f0162031424390231006110c32d8148839b084c42581cc85370a6c29185291b1d0a6e2108f7c821702c4116829b054202c42ff80830f6e0b2427684eb0b8a042c3c083f90f320a921b9c0b1029e0a163cc828485431edc06284ed09d602ac8bc83890b8a053c3cc8780853702c42ff8083045a0b24062877d0ede0a6c3b5814f054a0e74085838907f10a6e05886050bfe01fc11680c50556042c14d83f9022a408c0a4429b80fe0b241508833042508b61168372822b0a6c1fc832b02290ee60a485f905390dce1b980b0853b0b240e68835054108b605880c50ab6009c208822d0556053c4b2839c845b02c400d8025045a43b43db83a309da13ac3cf87810fc20a72116c0b10ab215342ff86050cca02c43db83a309da13ac3cf87810fb601fc40184790291045600380c50a9a45e4077929706620bcc1dc40b1822a02c406284ed09ce00842a9807f05561e841d7823f04b2103c1c5822d08260dd425180d301de0bcc370440f8162045403f823f018a0ebc12c82ab0ab6154c274840f09b20e0c3a492f704a9103e3d084ed09ce009c00d847d08f240aa1dcc48525290ece19c828b806a4a4208ac11501621e2a08ac0b1018a156c2a9828b04b21c5c08a822d0e910a2e058807f047f0a2c11f8a7c857b0af4536840f13e10af615e89eb0ce227a215ec6750cf2298208ac717057a1c32058c3b9022a02c438b80c5029e0ecc252838b06e9101e6178c44877302c41fd43b3829e104c38b4229845214942918d9a845336442948f7e81631f6c1d9944b00fe02c408a884704510ece05884b3048b04d403f40b18f721f6c1fe8115059209140588a2d144a13c451483b9076601fa1dcc7b90fb60ff41dc88ea87fb13b4275844c876721145154245822a08a42e2846681631f6c08a82c90b8a119c0e684a500fe211410993d5018a09641d5860f16460ecc21b847d071602c44be411588d204541fd8245029d0f263a0830a85e30e041854245818a129412c808314f60ff41e48a3b048a408c22a8a150eb6118a122c083018a096425283ab086e023c178900f048a101c4f742f189ce) (ReplayFast.packedGroup 6 0x202c25b884c8a13148c68d8037185114167e889030e663f648a787d528a20ad49d944f18062148c2b58919122e246c47d890310c62e8c27b93e329d61b3489d44ed8e66217a275c59d070913a643e910f17d5139e0d08b6489bb11ac7d544db8976493226bc35d061513566f484c78eaa37f2261d011096b4b0c99585c90b3a12860a194c089274afc09144918b0a50947f98106890f1d5472844838eaa3c0a240c7551edd11fe2fd85e915e911f659d937d026911ee3a78e5088f3148c02d8ceb006e15ac48c891711f63f4448184f709ea453ca2886cd126111de3aa8f18826700e406a813288e737ac3aa8e148793346c48b89031fa2148c02d8ceb165e3f643ea83c928a111be35d8ade88d707440e993a31d4d11a629180551c8a53a403e81470d7a0acc92f875312a1119e04f8ec288c7368c3a98d7a825b04b4427444f9bd61d4c70943ed9e2e1d4c77a43cd82860e12042c0851da109a6a93801d009a113c7f480bd04d2127419f42a18b0a105a086c88112ed02161508b8f27960a845c7808507da04342b58009007e14f417c95ed19da059c81383cd003a013418990b908aa063c923890488ab00fc29e82f92bda33b490785bf02ce409c1e6854b003a12447ff91e70c1d0b7e189831b21623a1416f81e0889f00fc5d485bf02ce1b24555444d89960aac81a42df884a007c16f444785f20d0c1a28d4c888b14ec0b391b92171110e01f8539193216fc5d48167237a44742a585512372017c03086fd023a50948028bc4834b14ec02e8589241e2ea481385510dfa4b9a00dc01b0349110600d872e886b006c5a74137803604da09dc01b027504e600d8138856f006c15b4131803604c2211c01b2205108600d92a0883f006c3ee42bf80360afa20bc01b2651104e00d8fee820f006c2af4029803600a204ac01b0a7a00fc17980950dba2f6c1388106822714f436e82f308261cf45ed81132185104e29e8b2a881f10941ac830c87fb1a2c09f43af8d2217242ea85130dc61c548f5874681f30bcca9c80ed22390216042810d01f20ff476542df85f23a1400c8ac0853b2e7477242538076059c1e1892281f30434129856b1d7e3b2c16f829d039a148c83d90911c5603e442a42539d960ebc086840f2796148c04282530015103e2c98ebe881b007c835440785f24d1a1d7cecb075e021408683fd9ade0fe62918cd6821b04346ed43cd85f214fc813801f00c20c2c742834504aa1f348b943af821a0ccc086808507f23b2c0f08eb7075e15ac01b83cd2876423c83d886f11fa08e407c80071c550f361d78d551b9e14fc6ef84d907990fe62918eca875f0c6c18a8dce81270be4049410d87f2401c08643a192e6493a1cec2cb000904361fe810c87173f1c885410d821a0fe485783ec81273f94049809716064b4a086c10d07da0fe419481c709f904367688ebf071604341f683f91dc20e747388ecb0a460ebc1d08037035e47ec75b439d9d964f040cd861d0a460e7477743fda6de0fb21fdd3a90aea261a1fcc2a101c60fb60428d6e87a34c2456043cd897a2eca1e4c151066e40f483643b9922e3f44a5f43af8a462c9c86b8ee6821b043471543a3a70a534a1d0c4f50b3a0e7e0b38384873b1fcc354915d28bd0e2e5698ebe86c712b41f6836284db1fa41874183a4464782086c6df021a0e2c2b1826d0306400a136c085021a0e2c06a801b1866158c2c4800904d90e2e086940f010a001c6b5410d873a02141c5810d1add0e2e1c58a891d950e2e042838a873b021406a838baaf235a21bec2f72ba50dce1a9858901a2433400f942b0e4a0c440328fbd221610d41ca87e7040a403a1b7c6e32351060e194818286db00bc02a84e1122e08dc152c917057a240c3d994e883131eecaaf40b3a98a00542c480d9152a02cc2a8942482230cbc088408583120214152802f05423b442b585270012376c4648eed06da38ac0058ecb06de438c8478b6d10d61a6c0a1890327c614e42db924a86df32d46ed831306360d241b7436d91923bb46ed802f00aa15ac293836d1d960dcc871908f10d621bc34d83759206218c9f1807b0a721b3a1b9c353196a376c004831306360dbe87e81e086db232477685891bb60ab4a7486e31ffd0ab6482899f1211062604282a505423b442b585271bb632cc6578ee103123bb41b68e2b057a0ab21b6cddb005e0dbc189836c86df15ac2939135211d0db62c483531bb60c6c3928fff03c22ec43718e7129d2570c67b41899dc2149c8948e2b1a1e0b248cb94d323a23b9c55991a303110c165838e84810b021464982a085e30df43328293236650c431242cf8ce64f8a164c5270e66245a15ec09d005e01542b5852709c2246448b891b1fa2240c4318fd926a253a49f1807d056a127409782d3110a151445289630dd21b0446e94050c3a07a2042ced105420a942b585271dc21b7c04282ada26a163a042ce2b196600bc02a856b0a4e245c48d8fd11206218c7ec935129d24f8c03e807b056a04bc1698caf1c56052c7ec9351010a221a155d30316fd009e02a852700fe009c37187c916510a9646482a11d6e4f2c77642a1a8de3afa14ec0071d950a6e1678ab885330b4c93d42878b1e0a163548f4684f713dc39988f884b3006c0228ced0ac60d4c2c4825884db0d7439282598abe158c02290670fca1d2212bc61d1ce1)))) (q (q (ReplayFast.packedGroup 6 0x4aba28dca890a3517b698c8d888ab74c64726451b8a36001a26dc4db1e8e12fc0f044b5805e0154293856b00fe230c48c8917123613c447d890310c651045d193e300fa1b34869445580aa149c2b58031118601fc48c891711f6240c5d184f70a1a1e4c4aa421b864210a45fc409181720f22013c027012202147088de50a1237ec2e8855b1bde02146f28e110436356429e8c7f00b615ac00484551b921afc0f081a10bd6385c012c4b5004917ae1a48cbd007e33b429e824d102a17a62d785e92139115602d8cf310f6241c22a45e98b0a1d1c3a486f30df6206c95c860f0d06184a2e9c16701fa06c485c45d1a8aa38722e1cba9127a52ac21991ae8ab702147088de50436356405c836501da1d4c2218e1c88fb4d447ec81d1066a06365bc818c88f30be482e8454879303b422142098642111c5d8413380ba375c1ae92690b1214f4104820b26122f744bc82aa804f02440428db51c2237940138dfb079238740428e111bca04cc0d28d58879338446f280271c2237946fd81331ab203743a98dee82672cec23e89171bde240c89494e91c3a1b8cadb8c98804f1aac63f856b0012148c54484791a3635648948919122e015470e88fb120601fc5d193e30dc646a4013859d0b92157493940b38bb6243a048c09126de02ca048c085026602442ad80b3079214242d5ca8b1e5d15667f58b2f03a21562284c05b0d56148c28480371a363d6403f8ceb1232245c0eb88fb1fa2240c27a8fd928a254dca4b43c9810a156c3aa83c91eed13a60d0863d0ab2074427493508b53016c35580390ad633cc0e9906310f221f4079910d221e059c6388beb0b3a515c0f043c98ea6148c28480371a3624641e4936a8abf016c3558f750a463d646758feb03a23ed49d18eae8ab7016c3558f010a463d646758feb08ff07442ad4091826602cc2af8563010a1aac048847f263a38fa23fc0850d56024406ac7551cd1024629e8b090ac644fc01c80d500ba452c04886fd08fd157e059855f0aea2a242d1ca8b1c7d15d672680dd1e5d157e2af87550aea2a247344575a81e39322afc7531cce2a247ba43ed9c622a247804133816602141f68132896f1c942c2841709210fb678a936f1ed6148c01b83811e7e0be41ca8919122e23ec48184f70faa1b24371853f0e210e56291856b164a163a1c0c7551f610afe9d18ea4826702cc0048d371cbe03745448f3f1ed614f409987531f5d06d60e889908167021405983ed072a157c0048085017236246288563008a12dc0da8dab0ea635f419191f70a72419c15f8b090c66162c8aa42bf8c5e14e4833872908660c341878343068a0e04011801f04aa06343e68201057d12de05c8c9701b506d62b186ab001206d46be8b3903c206842ba960310f2443425b41b58ac602e41b280ef2026063c0da81e10c7a15d62108da68abf016c2939383270e33ac0e8821b26aa39d49d18efe84372cec48b8fd11fb2240ca7482b50f66149c2b593e31236218c48c910d2706075c0ec805b19d6027435584e1005e5084952823705a6086c96c455b9cf24e8c78d4559a8b23a3a2a9c3530311142e3d987b50a150e5604280b307da0e542a6d3551b11151640187f315f112de62885391c8e2c2497f8da688d71674638439580aa149c59d891b10c6248445786ab08d611f4017807d059611dc9aa8e4d225203647ba8d0b06a631540f0839503a206848684477a6aa3cba235d3551e010fb6059815085071614a1390dc82a34d547b540b38ad60214291846b0d56346c48c891711f63f4448180b30172027402d8ceb165e3f648a787d528a207440ec82b50f66054406d93a31b4d02ce042846b07da11dc14180b30dbe3582059c72b010a346c48c88fb0a4600dc27a859f0a121b3448d8863122e240c48f89470d56002402a8e4529d201f44088147028a1ecc16582cd12e21efc3e689630166322425b8e6881670364059835318aa0cbca3c839485070a0c2a0cd610a3744a46d542839a36246447d8523006e13d42ce856b0a121b2c48d8863122e240c35580551c8a53a49f1807d0286051416682830a3619bc36f8385041e389c35d832303aa2e0a28dc7b30b3a13843e3893512be1ba48948c89132a0e1438e84671c4d11de68d891b10c6245c481891911f61aac1b284770e56141436f8d5c8a0b148c02a80311c8a53a403e902109ed11de36f847688d702141f683650a363c54291805b19d611ac46186af006e15ac6d0850510be23e4a7584f509ee051411186cd0a634d44498887b120e339a28dc6df1cbd13ae7d791291cbd0fb6291856b07da1aac68d8919122e23ec7e8890308f213ac04e805b19d63fac5978fd9229e1f54a2881d103b20ad43d981511aea4e8c6b1415189c200c47228ba3046e4b1c0a844eb800e38c223ccd1b122e240c7e8891911f6001c291856b09c2142401b86cb09ea11e404e805b19d63f648a787d528a208dc3e387b3056a265449a861b12be237438e86e888f3358423e8e3e88ef38d47194463828613aa1f6c52307da118c28d805b19d611ac7d488c30a3600dc3958523164e368479f8ba309ee04d44a9885e88c711dc77a43ed88c60fb2235c4f11b41118e291851b00b633ac2b584791186118c298846b1f5114c601b8ba505a23cfa235c22308d613b41fa451b800e397a287c01726e512de66185450fde) (q (ReplayFast.packedGroup 6 0x3dc434e94d3122e240c4a194e90cfe1b8ca58443da6aa121c71b43958a420e521fdd28905f62312142c66f050a08721e6cbf3253107ae88d94d281cb02842838001077203940f58daa81cb028428380010376010407280a10a0e00041e683b98376038427e815f00820ee21e6c1eb0ea635f21dccbef0a7e2e621cacbef17310a9634d94d683d707ac0508507000206ec02087532b2a039607291f883d74d54050850700023dd47d781eb1a7e399a0f5cd45043204347a28b2d1e3e0a9446186a91f7104361b283b51f71036e2c393ea812b148c2938d5e8003009c00080db077204349e58113012a03b2086c3b9010a0e54013800101b6043468d84c7279637a2086d3cb079a245c7e8935103a2580c2b58d1301720bcc01e800901da0fec2908523012e31ac6df8df903d618bc2c2881b02190fee1e680b901da245c7e8856b229e580c48182f30d56514429f809715be2ac430285fb15c2481c56d43cd9b6a2a246fd43b9810a0e5401382790002036c6348d590e560f346fd4395804e000406d8e10857f04e448741eb8a7e580206dc08503d60afc2b580db21e614841ca40db810a07ac15f827901b60ee429182f30d56059c545847710ce16a427481e0877315ac1cac3b926fd036e06d85230a4e362206dc05b017233ac28d80db1b4d0afea618b2500b63dac2918ceb1f523d640e881d3057d07aea618df3010a00241ca86ab0e5609e47268d1b123244341e68d6105e607ac0f083fb0b4507ae0e383c303d654c4aa3846b1c4d0fee1798d1b124222bc48b8903123244342918c8f191a3224355856b09c206848a284bb03a208cc0a181270a7e54d4287804d00be018403f850d07f6389c233861d18e2075436086450fe226521fdc1af2a2e05945a9849f07e50f3668d891b10c6245c481891911f6148c35580550a0a00c45d194e909ee01f42d0957e872b397ca618f6b1a6e094c98a832d1529094e0038f6a83d706bc198825280430bb41fd4001887a009c00080211c3a1d4c6538dee8043009c21e8001010a002413c84e11c3a31fc7088db51bf61d4c35585231bde00847f58e1708d237240238d5901fa0c7c138942320d645cc0144001a98600040f584e1010a14c41ca8f71004239321cac56b09c2148c68d89171fa2240c1ca809d00b63fac5978ceb1fb21f5475581d10e764c3c9d043959a362484457891b10c6246447d85230d5639941ca8d6105e62a2c85e944d1c7e1b240f084f3034212ec8a28c410b3a08cc1e69092872b148c02a844f006222ca0f5c001010a3ea472f8e871ed500062758395010a002429880db00021d4c2d5400185e62a2c29186ab00021d4c7ac8feb267e3a02000cd1b124222bc48b8903123223ec29186ab0cde32246468c8f1c7e42f4a2686c90db61b540f084f309ee068425d9145000208cc03f81eb024e24f437287810f9e265206dc6ab1ac236247ac852303a24e8c06d45318abe399a1cac4eb010a3ebc72f8f6b1b421d4c79f80e3072a400448b85511fa21ec2275c66f04f20214293805509d6146e35584690ab23932275cfe104f202147d786ab08d23dd2227c0312881025602e8094887b10f46348026887b0214013843d089e13ac28d8dfa89d71aac13c84691bf5113e7099129089d10f6275843c89e3158c7b5443da9863dd4894843c89d7021427886ab017213ac00344f184f2021428d84699186246c43189171206246447d8523006211545d184f70b4211a21e5c8090e8900de2c48422804f0214013803709e20f2a111c561044513c627885310d5e387a298cde50e5618d431e84b51ab22a246da44f1a34a37ea1e5c0370ba106de3a78db8806f009c0db803685cf15d46c442258f6e1c0480293088447188c21141b7836e1cac04285bb0082072461e9109044608942f6916702ce4ac4aad8cfb250e2fdc00e853f2a4e17841738b9b178a183c029891d0e024012112d109039201042dd805b010a148c6758da71e36059caad863d0a7e2fdc34d85e10c15088e05c91090b7651cc1078c3d0392401c395863500e203bc1b2926b065e0784112822303a6064c58b8b15079612fca488928844b149c02d822519d63c6a0dbc1b709e2401c06c855a89e34c641f6cf2f05e31d547bb41b7836e02142dd9007039230f41129109187a072480380410b76159400482f10a7e059c958955b0be24a1c5fb80230bc22e6c307866b00a61edc3e487070e021b1c31242f1841a03646b042258e5618d403884b50d361abc33382250aca1994a13800905e208320dbc1b72632401c27883ed041913c606c8e30806f009c30080370c0615940db84f10bda1d4c98e861a89e3149c59e8c930c35088e98c8e8e836f4c6478040378c02021431f85650ca613c498e8635044600dc291805b19d6369c359917f0a463d6446181d3123206dc6b244f1810a180431f8653006e1d4c291805b19d63d0c35989670a463d6446181d312323a040dbc8fb036d088e13d86cd0a46016c67584f111861ccc42f88f929d62e8c0a282230a61194e291805b19d6564a31fcf1f0c7a1abc7dc427b806e148c13d463d8a46016c67580371eb2230c03f81d71232245c47d8fd1120613d427b8fd928a21b2c15a87c7207a1ba2300cc3d0c02156c30191290c361d4c301461ba6323cba301d3191ee9180669f83231cce1d4c71f45f18392) (ReplayFast.packedGroup 6 0x38fa1c0cef7006635f429380490b7e058ca6991d9123233e47404133811a054423a8381070e1d542408fb7026639a2240c56b0a0e12049fd8483010a1d54355886b1286185c734805d2779120e9b680d489030694718447582a206d458c956e83bf405c73c41b58eaa3c820a8c0011bf64694046800109aa141c013800108ea36bc6f5800126da355c63283a902a237b40d6c6b703590546293856b0c2e1a74a6989171206250c5b186e302a106b60fd87251bae264400f806709ae112c1998465229a11c412f41518e4a0d742c4866f0e9a202481a81b50cfd02360a8808d22ce120479781ad0a7e459c05c80010a0e120c04280ed00023c047b893fb00660c5c31186b310d64aac5d68fd11d1e077c1994483835a459c2b58f011ee24fec4358725057506b68b38f2f22ce141c0d680852c061d543e28878835b0e1c29f916700b605b435c851d0eaa3c0c9fd886b1fa24d4492781d1035a3a42240c08d02a2459c00084d48577161402d8fd112063fa49a8833503a21d1c8f39168835b18a40d691311f762fcc287842f2611054604681510576469479742bba34a0aec58c847d8eaa363215dd1a5090505460468507004e000405c80eb1a8502360468150850f120479541df885211f2046c08d08ee077c1438f2f0a7a00fc1d4805b0ad6336c77b8f4319da161415d886b1fa23fa419a84438e921d1c40a86ed0bd10aee01982bb18f63a02143c08d08ee077c1438f2e8793068c09542878d3a185c1d4805b0ad6336c77b8033045a3a0415d886b1fa2240c4a18fe9066a0a1c2e48cbd074216bc25242bb96ce174c0f0408d83be11dc04682f1070e00fc05c80010ad60f2419a8fd910f2465c9fd8ccb1e3633b45d484430da60aec07643c9817200041e487551f6e1adc24344a58a7a2f6c5e78b57235d121e3928486874318cc1d04487a41e2ea41d8854b23ad023623b81df05e219bc02d85070a7a0234042819f098502363aa853d070e00fc02d856b1e4235449fd803319da21ac1168fd11d623fa49a8833503a232f404644778002554a15dc5850a7a00fc02d816d0d6e33bc21e854f102a0a8c34781d103ee07f415d85c917024d443e6887b0c26241c27d92530a2502360d3808c88eb1d541e5c0011c3d040eada8cbd061a10ac21e408d811a10cc2d78102850f144c143867a820700fc27f8bdb0a9e040c8d742878dc60f2a0efc1df050e35f2239c7e123190a1eab781df80b60274395856b09c2149c0ef802d050e063c8e892fb1e9e4aa4435886f0f660acc7e88903046e218c7f493e300f612741b5812f15210a1e0ef8001017203ac39582871e7e2c6478a446b86d64922143c5270ad611a41438c4f005a149c02d809d0ad6138448c891712360db48cb8fd1046e218c65c866c88d3141c6278085005a149c02d856b05aa0cdc2c7869b29ae465c63d90e303d20dc4b0543379232246c8cb886321c60dc486342d5a9a61a7448b908f1fa20da47f441df8a4e1cac000856b0a0e009c10c81df1bc237ac6308c63057a0a1a0efc00108e61cac28380270432077c3aa846883bf149c02d809d0ad6138497c802f05a20db4430885f174a534c7e8890303d23fa45b193e303be119c19b86c105aa1ba43b188cd12c111a60008de6889f453421ec5af101d0a961528084830f15948a493208207040c0c3440b84a6397a1fdc81b0e910ef606e8e30874310cc23e41e99fa2240c0f4439595ae38fa136c58508461c94136435f883a42c218ac6ab01090b567e889031fb21f5419b86c10dd225744864289a9a607a69a88fd90faa514424e82b5025e07a49d888a4850b21e448291fc84cb016c1d041618d463ec2000c0011d8e00042b281c902c200040e485652222010400090e50185058688881608187159402094070185058628380a1004d030e1448859212a030a072c31503c1035e9e58f6c812b0ef49b14001808202842838001037602540af80e109fa0e5405085070002025490d85510a9633c41c380e502c233ec27880d707f6393206bd47501ad058605085070002025490d85510a9603840af80e503760104544828505aa323c1c3869b04ca0974251816085ab2a24647838701c20b5429f804d0be601fc3719004850b057c1c39475122e230c34d942522be099425281618a7e17ca04ac0a10a0e000404a80e5026b06ec90f409581ca1cac0508507000206ec10c8041012a016c21e8135050a4034057854b0aa205441af816111861a6c8af947510be23e4a1e8ba302861674132811b08ea102c845443d8a46149c2a64285826a025407280a10a0e00040a8828506bf55bc6be42858e5608640b088c329a61aa47db82190e56058446186a90d3600c402d8387037601045938283174613dc2ce86c912a6217ca1e934d2842050c07f82cb06be3c847f6828486bf046c139925b078e1e0405682a082c300c404e8919122e0db447d8fd112062e8c27b8fd90faa168431c415187023cfa09ac151012a153404e80e50e560284283800104324d5479781611e0204d41b6885f29a61c94af98f7082c30394a5f8fd101af245c5fa945e812b0284283800101ae148c2938095187e362204ad3550129035e06b800701aa38fa06bc38701ca02842838001037601042b5843d0b12152406b8c3f04a632541af8e8f201a33ec6c492430c3a15440b081d103f6))) (q (ReplayFast.packedGroup 6 0x20246b28dad0d7e049c0f04401806602944358903080217142b5850708f1100629c82f92bda00cc052886b1fa2580c955935103a2171420084090b863aba204c033014a21ac7e893512556580c20085c50a720be4af681d10e9e170c75844019f6a09ee3a78fb6818f368401980a510d63f449a881d11fb20cd42e28401067e031c13d4401806602944358fd12c063ea20bcc12f02ea02340908179011a141c04291a1006602944358fd126a207447ec833510e23fe402d8401075a369c1168d650d7e07841e48dac875b1c9465e85390b8a031c1d64401a3420ebeb098daa82f3141c0bc8084875b1adc2c2824d0e8e205440d86f3089d05e68d08da082eb04bc0908033011a0d942b5850702f2149c146808504d60c4c18d8175034a163ca6986a929fa0b247bc81e905964fd20f4d2fb12d606640f4885e8593149c04d856b09c2343c8cb80a30c6e2374398872d1fb241bc5b141a581360b241b641758636141c14680850a4e00cc04d856b1e92133c7b7874f1eda1afcad295a91d16099c16592fb174a05d46164179811a04bc0908178830b18bcaf841799ed6016c01980010ad6141c2b38d89234202140cf92ab25523a3c0ed8f711eee10844ad412f811a04bc0908185034a05e42e28507189e021413180df075a2d9c87181e106264fda1d6c5270ad6465c48c858f29a61aa47db417980aa149c2e280330ad6141c19f8d3724ca02140248ced02f246a219fcfe11f5d069672f8507189e021401981a518f60f0471341a58a4e15ac8cb89190b1e1aa47344185825e04840d2808d030a0cfc01980dd043214e41d683af1b4e49a41a985890a7217144b48cbd1ffe206c40a86f30b5e0aac1ee87cd24c646bc2ea8c910c1200743438dd6875f4e6c4388ff9221e21ac4a1856b0d560a6c6d643ad81ba15021d4c58705ca0bdc155433f811a03746d042db81fe32642a7859a834b0234090812f034a061213dc585007e33b429c8442834b397cb038d610a720be4af685c5034a17ac73341a5806639942b586ab0a724e6c4388ff9221e21ac4a1829b1cd106162838085034a17148d09613070236aa097c121011a09ec09741798dc62d8c4828909120e465c434891b014601ec113858e824f1aac0bc87f3097e048c4268233024e061214dc19f043219bca4c91830c2e167441488410cf608cc2e484a084f709ec6278f6a84f70d94173412f824202342838085025e0c4c18d8e4d04572d740f0412fa342362429385c5006602948cb89191c9a3dac13194d31ee10486097808d02420c6c0048507010a00cc115828d25560a6c13d8cfb05be362214dc56122ce16dc29c81e11aca13fc00b93c684f700cc955828d0636141c1898cfb03c23624747853f278e100400b844684570c4c004822b04f615842db853909fe0064742427b862633ec0f08e4d068e1c944b48e85230e09dc3f385b903960b6a115d1a5038b3dd48948e4c8243469401980a510d63f4409780090a0e0214046856b038a4aac9a8822b211e1abc090422b806602944358fd126a207447ec83352c060a3402d85210456362443589030ad60be47308f710c461acc2c283ae845700cc052886b1fa24d44955895b0241071601980a510d6240c0978507010a02342b5822b211e1abc0e28b630dc609eca5d8e5084f70a6c8948f7884570d9429382e6838b363406e8e50825f09ec0978539038904be046827b07520d940978d8904d60c4c7bb895b1d0a008c00c822a84d7016c019809b09c202945b6926d10d61ccc16982cd1fa2240c11b8fd926a21f5424e81270f6645b2097c08d05f204bc189831b18620782097c08d00b600cc04d836509c20294439886b0e6622dc7e88903046e3f649a887d528a20cd424e87b3056a04bc8f484cf03c20cfc465895d110a41b437483ad04d60a421d4c521038a0ea21e5c5c505f200fcaf68b1e838b15842e280330d7246b42db86d90da6020c27f86250032189c331818f038a028c4358fd11fb20cd404185c50c9211cc40043a98a4e46846c4427b83ea09ea1c0c3530312499213dc27b011a171401991a11ac239341bac0550d7215ac8d685b70a721b6436980830c4a189c0c791d110d60dd4437429b88f6393a13dc527011a06940fac133011906968d08d608267037c6a1408d834a0234099415b89c2056a099c0011bdd023604681a51ded02360468523034a13bc0008507072a4fa43b08313087e063c0fa8085026635f415690d924aa48dca28833526a2246c2e48f2503a2230c74086732bba3f347a18f4522d23cfa0fac4ef072a00d428492ab19523cfa099c523000210fc1898cdb09de0e541d481f51e8a1c940998f3f1f9a3a04a8085c1157d04ce0fa8f450e4a13bc1ca8cdb07521ae47a3827b02663d0a13dc761031e148c86b86a31726230c2ce8917236651d20fac4ef0a460e543b0818f00b600d404d84e104f6343c13f88fb00262e4c07991dc834b1d540d283ca836b50ec437886310d6240c291907b10aa1e4c14d8086835b49844b441a5836a023418b93e9021b1d54204408d821a0234acb415b91b6240c49c415182de056c436410d8ea60434046c08d07d904ce0fa86b902da14fc01d81bf0b762edc0b8955b28ee0eec5c0408da34a054404681331e7e06b40d28e3e835b141c0d68085189e35f20d6c387070200047a18cdb035a) (q (ReplayFast.packedGroup 6 0x2666d58f4507f23dd2046c8170e8901f635f81e0804f3434173401382f64d42004c001002600246f24013818e02340048507004e0264096866f043200040b08103005e015429382190002138431a86b5025e027470e8b2703be2e8c27b885f122e1e4ca75807d0026230a0d2c0df271505867089181043904b60968161018e02642838009004e08640d280010a4e15ac63c8c7d1c22387c15e86a90b1d077e2c28df4834b171400086b5034a158429c91ad0b6e1b6404184ff002e32446588e1c834b00046fd41758a4e13b20b0c0c7011a141c0048027025f00042e282631b69031e2838009004e086404c80c702c204bc0008e16825f027401780550a4e15ac27090d709ee05d47e88903046e04bc7ec935116c64f8c46181e703ca1ecc15a86771232246c46e88630e7601f483682d3116105d6293802f21ae13dc5d18793013a0154270885f122e53ac03e88c329a6004e169827d050a0de40094161818e027404c85270a0e00240138219000215ac0b081751c1e06941b6858f0d52386a0d2c0010e9e386a0bac0990a0e00240138175013a149c10c80010ad60694351858f06da38420d2c52700020694a698e14834b027410c800106da38520bac52700021ccc5768e1082c300240008e170a0e002401380c70132015429380010ad60584351858f1bf6245ca598fd1249e37220b0d1a51bf9052e29c8612825f3f4448182cf26a104b6004810380025152063c099005e015429385070012009c10c808d000215ac081812f02c2052c063812d29a61a7448c8917123601fc72288fb1206218c27b93e300fa25c42e682988297149c0178055043200042b58e171c2231e463e94d30d3a185c48c8917123601fc72288fb1206250c43186e50dce2e8c9f1807d0b42167c2e682d30296387c443880d11b2217433f871d0fde12643ec4161805e01542938219000215ac6d98db129a61a7448c8917123601fc72288fb1206218c27b93e300fa173416982cd029636e444389590e9e41b2097c12f0a0e00240fa8026825f00240008db4825b171463a92651c25040e04c8527011a141c00480270b8a00042b58dfb1b6a31fc70b80df24ca38740818e1129a6245c481853916c60d1c4da8ac90e7607aa081c0090002141c013808d01be385c04c85270002387c35186b90a722b7a063c5c518ee499470c4099811a00242838027000246846ac4009811a0d942b580090a46002c063810300aa049c9ef812d27fa0264201845511f61abc1138b9304721d5ca1e896d10be249c4818fc116c504b62838085011a0024291800b018e040c09980b90b8a3c540ba8cc9198a1252093c5230ad621ac437890310c623f45b1808729d62e4c11c82b3080a1af43c989508207031c04680090a46335c6bb40c7811a0024291800b006a026c2b584e1018e3efc04c810300aa4d741568403096a14348cb88fb0d4a2e4c11c92390d9a09fc096885e8207023400485230016031c04c8fbf19ae040c9ef8b67228635940908da30d7e3602090c62926f60782081c08d0012148c66b9197123245fc46140c78012141c04280c702062d9c04680090a46002ca1d83130455040e15685230ad6015428687b5006a026c270886b10de465c11b886311fa246404394eb172608e4169812900b21644366826e818f023400485230016335c2e28103018e4f7c5b3818f1b424f846b280df03de482c0b1925d04b6155426784c909a230e492140c78b8a465c48c80c71185040e04680090a4604cc00540c784c60cf2004c0c702063c040048c4f234a3c52012c02d00aa149c04d856b10d621bc8cb890310c624645b193e300f6431ca56858f0252051c15986af05ae4ecc45d815b203e16542e74009818e040c78091a5024235dc29c8219001200fc78a8ccb029e009473c8f1b0b7e059c2e980fd023a51dc1d8860f0d0a170a090c0c7011a0ef46bb4025833e016c10c866f0049040e063810302c202342e28507010a04bc09381210ad602341b28527034a3c5478d8cf703bd0696016805b013613844359197120608dc5b187b3017d04be2838085025e02320b0c103011a17142838085018e05840bace3104c63c6a0b0c507010a04be8d28127005a149c78a869d29a6391448c8143232e474467b818f216e39e2093d1a11aed0486293802d06e9040e78080c7811a0d940ba812f024200cc2b58507018e149c146808504d60c4c18d8103034a534c2c786a9059253f40f482cb071e0d247dc41038626141c14680850a4e14e42b58d3703c2133c0938fa90d6e3f847d78349075a1c941c9823b0205049e05c866f024e3a949628fd1122e05842c74127899e1afca0881ab0852162c2468489083e1e943ff40c782ea14e4046812f00b60484019856b0a0e031c189831b024e02149558209033e1aac9cd92a910d621c40e881db1fa2443c7ec8335046607846b28da70c5e086a119c5c505f200fc0f095ed071e12cc26284cb0466050ca0a4209863614e42e28da1007e34dc0f08ea50d860b7c1044127a34236848d085390b8a016c04d856b09c231440f081271b4e1adca648d6518f618744358fd111b63f6438c8335061a0c2c563842b084a09d413b8179a29a203a093cc51045a2632063c175025e04840bc80c7033e00cc052886b1fa2580c95588711ff2443c4398947011a10041d78da7049a) (ReplayFast.packedGroup 6 0x431c03d82b3080a04a40138365004a0c22013c2f10729006e00080510206002428391d100b2006c72680d703c1006e02c80510206438c18991d10002149c01380090ad6006c42f890316c61b8c1e18bb71c9a0e1c2838085038a050439091a88037063c02885270036040a02cc0510206438c00080091e5e0c4c3a98e4d21f63dd200dca8f0011000602885270206021c05c800b0206021c3b0818f017201440168527003600042b5850701d6016448c8403054a230a02cc051010e01640818761031e0e1c29380270012141c8cb88fb287608e466d83130d9203540f08271033a065c0428e81008e03f497e8629085e2fcc15482b7237d035608180510a4e23ec8cb943b0626021c3b0818f005a2a1c004408780a2021c1b281270206002406a850703c2343406bc19d19c20212043c0d500a2040c043919701ae50ea043c5270206002413c856b10c22414201808729d64f8c5b18129080a0acc184810310c2021c004827906e206d206bc1e106320e5206ac10300a2002428380d51a1a035c48088fb10d2100c043808505960e5a06bc103004e014401680090a4e576a028c01b00a2362203fc4cf04e20d1ca7393a505ba333417485572485014608180510172343400d8d7d003655ba028c103003600241408d0d03d204fc2a04027804e06940288f6b00fe01663a9805880ff040c05c8d0d1e7d0166293805b02062bc43c3833727d208e4461837112a6217c0434051834a149c0138103001215ac9cf807f031e0664028805906562a3c42f886302ea3f44481891b0511016601381a500fe063c02c85070a4e15ac081939f010a02e400d8009000203ac06b81ea80a3040c01381a500fe068c02c85070a4e15ac9cf808500b607d466f8cdd0d3a534c5a2891700a2246a06bc75308d101fe293810323a2056c23592fa80b3149c2b58103005a016c04d84e10ec208ec06b8fd1046e3f6403f836900b10696129801b004e06946c682330e9e362a119c01b034a002411993cb1af108ce0d2801b08f90696081876101ae3f449a881d10036148c7e68d650a0e3efc04281a30012568c0f040d78a46040c47c8917172618ec4614027801208cc01381a51c9604fc01381a51c9608cc004912901ad0696081826f0a4e009c1198365001215ac283939f010a056c0d18199034a390c1358e24834b040c119836504de056c28385270ad64e7c042802704fe037c0cc818f0b1e534c34d81f5099e069413081ef1d1909fe119850704de149c2b58103273e021402a80091236218c86382cb2749056e081802d00aa149c04d800904f215ac8e8886b10de465c481886312324f8c5b190c700f6534c159840502520b5c45d8959203e173c3b3861902b61ba2137c02700363622013c23306ca17140818009004e09bc0938d0d1a6e09fc932833e84ff063c29180350a0e021455984030656151a093c103001209e409393de84df009c129c01b1b41009e1198103006a0d9404d84e1004e015402c88c300fe1c7c4904059820615ac02c8523013618dc31d86a90d3a2e4c47c89011206056c43493e316c6021ca75812905664eca013c1030466009c0d1826f03c1009e28381031f7e021429183650b8a006c9ef91971232534c01382631b4d08ce142823304a6392a119c10304660a341428287020609fc293856b23a2465c48c858f050a2fd213fc27f050b0a14119810308160a360d181e0850b102c00d80590503001c6b041eb82c607aa13fc01b08fa35e2119c23304fe3dac08180090a0e067c0cc80851c9a3d34747427f8466102c137c103006a148c0c7801b001215ac2838fbf033208ec0428313150e24044348a8f1aca09ae0b192dc80ff0154081852300fe1ecc1b3423ba0f618ec848423384660a1c00483c30036040c11d8163037a046c2ce8d890a4e47448898bf5215508ee00d81030a0e02146278d888467006c08180090a0e148ca7893df0b3a465c48c88c304664adc04240598ad6148c08193df10d6240c2859197123221bc47e8863254653c404d805505020162119cfbf080648ba115c58505b107ae0d1819903d5089e1e181bd283908762b0842082c314ec2df90b90412427414f850e821b1b6c8a9401b80360584086401b8206043406e8d0d133a006a086c01b001200f4081810d152e0bcc10e8f2f072a148c68793e911f60c4c4098238821b0024634810c843b1d4c00d4099833a078200dc00900360874081836500e231a404c421d83d2006a02bc5bb00ad006e097801a841316fc0b3811a8037006c1f6414199f606440a08e8e803704341c38009007a040c06a876127d20c4c10e8f4519b608240f0819704e21c9447a8e8120d6006ca1b421d82064fa4291800905e600f410e40d5800e03541ca410d821a0fb20fac1a30332505c7ab410d8206141c2918007021a3cfc71f81f52bc20212086c1030a460024179803d021a4fa410ec31906d207847ec887911f6192a104c1f9001107d608187610a46002479f8fcd03463a040f0815f25b907ae73d92dd03c100860e58020828316d49c9842d0b8d04c61e1804704e21c94192918907362f9c5ef8425286e04ec8b98ac5026204e40a041e9a7960022081c47700124f2c08141df902a457a0bdc1bd0235040e00081031c3905866538008827f0bb49d2412f98d20022096cfc70d31031e802813f0e85))))) (q (q (q (ReplayFast.packedGroup 6 0x3067048e9d1f3a03047874129837a08f40b682b5007610b4a8080fd25661ffc2138769104204a415287b70bf217f4a0a817504bd04a612083ff047d000e05c837902b23d4c7ce8635025202e4001812b12762504804911327be370a0acc16d2a0203f40d38a830b8214fc17d906105e6059403095ed02b20f343b293690bf21b5438b42fb80764acc081947705f50e2e2b892a886f309fc7d2800108350c2e1898317079e3c3c177838a86031c94a9e421385421c9405986b7050605b410981bd047a0ad4248830104ee0c2ca1b84cd07761ffc24742b5878a0ad2180c213037a08f4150872501661adc141849104ee112c1bc8301286e13341dd848a86f3161421187250d6e21d43a4846506f2417a109c2a10e4a00ec35b816d21de0ccc1e7826d004609dc24885c1251a2c1c10991f083cb00cca5140039e5237dc7ae8e891c920c6400140439afa3cec34e856d19aa33641ca8f2f03ca079c29492cf00623bdc74089190462010c47d814329962e8a0dccf3b0d4a0e540dc8f2e888f3cec19bc0011e690a663528e3b037235ea13fc0a51e8d09be0038529053236ba0dcc1db2711029613780a51eed031e0dc8629088d02960038e6908aa02947d28fb71b5a14a40278ceb1ddd02967d2800104fe02942b28f910ea6031c7dc40a59f6e09fc7d28455000217142b68d511b5a3e4470f80310a521d4c0278af11f7249bc5d185810de23c842ce8273014a0cdc967869b0c9e14cc1cb87fa814b07840278319014a49b4435836b27f1111e23590f08183078c2bd84df27f621ac7e8940126a2030490e8719088d11ae5aa898525b911a625d8aa0842b40545aa955b0429118e38c907484ff09bc7bb8fb11f6e3e94003845504fe39a434e8dad006214a40f38af1046213d42318eb084ff001c7db8e691c3e09fc6d644559f4a10249e89464889f4bfc1c244479efe0cd486a8fa282ef0bcc0bb9100888703cc9a6443f8af6094a205c0011f0909be1378fa5081300047c8426f953e09bc7d28753264a005499a8fb888071a743528ee084a700b4129426f8806387c7d285c51f6e3ec430b875318d235447dc8f210b021bc408294b104dd100e7d28fb70d3a3ec2200d0592a9241ca1e6cb5507990ff60de90ba80130f3c004416b8e7e05aa16cc02305b10db629986f106da0f8a1fdc53727a50db638682cb0d920db2063c6f10b021c9406342fb85f64e621fcc52d20b1057e0af822687db1eec3db870c857b0af45c28bfe879715f49934235abd60212097c12f033a08d21dec52921210ec624b90e285cf1fcc17343a796ce3fec1e443998afa3f441cc8a80874b4b14a30871a8737026c7e888db0e6242a2156c533055a0b4a1cbc5d70a2d0e2e0de815f06ed0d862c4836107f50b7e2ea82de86ff31bc30f43798aaa0ff202cc19500b109b6210826c821702840854373a4d20dca178c77b05e10b7e2c382de85b3005c16c42bd90820af20b0c16702c10b6e2df82da86eb14f41e5436d8a521bda1b3c62b0bbd0ae61bf82b886bf16ec8b743078b0a0c1a19ed5b5158d0cae299922c86131ed44ca42ff8ac216ca178c7750f850ba61d287aa836b06d47be857b1ca50566179803d282a45cc0ac80ed1655085e3e49614826f04dc10b42e783462d6a170d035094e1d1216fc1fb23d90b760428ece85b3166409cc1390bc10a7614e82d905ba34d476b42cd907e0b3214ec29d233a3b7216ec6a70d3e3b5216cc6af173a1a8c76f42d78bee146216ac2d50d3e1aa479c42d59e7a1a8c79b42d396224d3c1f942cf96d2327214fc37b053d0b36422884b18050b261648c1f108e2ffa164c841107e20e45fe42bd905220fc60042b7806a41c215ac5c102350ace02380fd23c64a62156c7bd29c90aa67a98129a71a04a470342a5a1660bfc1d3883918090a7e90a8b11225d0a766cf829c8533013c67541e583ce0792146c4b1277d0a260de94fa850f013c116428580d2433a140c7f3024612fc0e8873908bd04f6871926d10d60dac09e412f83b60674097427f8ae2013c016852905a909be2b6803327f60c5c435908f0a42250c1378bf084fb1a3428f426f8b9219ea135c1bd1129099699a806b16223ef43e683e284c3066c80441798d6e05e2129c04f0115079e0f1869d2711079629484df005e013c04e869d29a64e2448c891b03ca079c47d8863174613dca10859f05a60b3413e918e84a32aec066423b8a42534a119c8a9114e224c7e8940a834b06941f941f780c614d20fac03b005107ae1c590b083d322e44a441c5a2e600a20dac56d0ae2395a0a9c047078606f40a9941a816707dc05941a5807646aa0bac1ed2611056e3d4871682830eec170412f8d4e544202cc57700b60162001c2652012000c92241298336370a093c1db04a1040e07e81a724fd035e0fe897681ab4c24a7040bf89821ab41174087805a08b203dcc7b273639c202cc1d30305014607e81b1023d00a607e8028804f3d4c26d91711d7500961af817c80373ed480b8eae800304bc0004009958616ba000c0010206014429380090036009487180271e5e4f2c4ad8f76804f0dc41b4896b10ee3f62012c103005a0154293809b001209e42b584e110d621bc8cb8fd1120608dc4318fd90a16431c1b580be803700040818051005a0154293800904f215ac00d886b10de240c43193e316c6) (ReplayFast.packedGroup 6 0x1f409682590b8a08442df816f0a5a012428190590bba17245f1932d18de15bc0f482e111921aac007939d0e9e21ac4a1801108023eda008c6fd06960d3c1c182c50df64b2caa2400f8d56012428186c90ade385c6e4809f032a0754a0f82b1011e25140a1858f112601d403b807325c64bac0078011051e37920f4cc4b0a9e07a4af8416f971a05bc1354211a38e0842047c919122e465c4a191d1011e385a108c52d20b2175c2ee932d18de18d40248c4b0b7e153cadf81e9042212a4258828683d30744024852d0b7e140c3648c4b0aa241642eb85c917c64cb42c1806918de091407e820304ce0b0415692cb25d646bc9b0811d0866063c1d58347061a0c4c0f4802d23a221cc11d88b705223c6a0f4cde51c2e00bc14881e9011d0a1e27f85030aa246bc40187ea825b04b454f8258825b581c02785c504b20a1c1859455005a15bc31a8ab323a24aa443588711ff215bc7e890a9066a0744296872b03c20b6c2bf821b168e17645a68015003e1b0c67783110a9e04b216dc56f1fa242a40e8802d0a0e0cf412981d31a823aac5d480fd0db21b4c9f98433235e175c16d433d996632bc19e8ee68617515414382590b8a0c2c0368ca703c238c41a4ce65074e39a219ec7370e62250c0d1809b0ade1a7430b849b0cf64c1c321878f0fe216444ba84e51fbd0c2e185874f194e3c82185c06d009e00b404d85070ade1d3c0f081a316ce0c6c954886b1fa2250c85487370e62352c6a78fb7260e1a7430b849b0cf6139427185a50f1e1fc47ef89748603373410d8e1a850f515414380e904b21714b03852f0ade0c044358fd121521d3c19a832106fa0e4c2628eef1aa2531c1298fb6860300b49ee807a85a706aca8e428784b21714036874f1f6e51540fe802d1cd20a1c75841fd9aa223ba036c52f0afe2d1c2ec86b7169a01b418581fd08320b4a161c4cf01be07bc818920b229a541400e842684b300040eec74f1f2101f6104807d0602096419e81dd0dbe38720eeceed0a5a4cb482c85c91f6a4e744358943033e1aac016856d0c2e126c161867b03ba20a44b787d0867b05e412cc20904b201f214dc01f2b49096618082f504b108ee34e856d10d6465c4a189190476100212cc085062a000412c86df1c01096600082591f1200b414d8e950c3a0cf40f082e71f210cf6000835304b23e2468885890b8a1c94ad2910b0642103c1868275089a0ea4ad44319a35e2ea214dd39d10e2443c43988f1033e00041a98589040a18bc069801d1f222f840f082810626331a12cc0011a2216242e282590c2e15b400086351c024e740cf939f10d621c42908943221e3fe4321829b0eae25b4499910b101219ec4ba867e860356cc092d1c702f1023e2b6869d0c8101f6104935506020c6403e8e1d18d205e4016804f1e3e023c18d81e1067a04947da433d9a9208b44778eae811f352402785710b8a438c4358fd1017a07441858fb5011e3ee2185c57f0d6e2d1c2ec91b7002a42846c1408f805a15c402790e310d63f4405e81d121520cd411683a71d5e023c0f0417980023e3a03ec301069a4f2c0168001009e0c2c7838f9102f23e2411683a700fa3a520bcc571009e1714000802d061605e4871886b1fa202f40e890a9066a0eb20bcc5391e0e3444189831b03c20d243928cbd1d0a42c435f833d04ea10942158e9502f208b47c4434d80024d542e28350863300041a68e5886034d542e2831906020e74776437785960dda1cec10501090c061ce804f0ae2000470e802d04a6067c95481d103a63e3c7da821b06010e76027857100020de40168253273a067c43592a91fa207440e990a9066a06240828e950b863e221bcc00106a3041470043199cce000472c830b8b8a04162c0852d169a1bc4082900504c90c0675794d11d550bee361857f19dd0a56a68829485c3160c03485dd0bb2094215dc1d1043715fc10d400d8c2e003214ac581052a14cc5a642958de2160499a8265003a0d4417090050e8a1574582428b92b63de210dd2212661023e10d855d011d09f61a9907300d21624378827d0e89097e2bf8533169a0d0211ec347080108264ce8208842700049868f5e841300047af930d1ee905d6a358b7682db136440190e682cb127c25194aa82bf18bc6994159800237fa070c56f1c81030618c81e081674f9493a408d9fa64872001c003011a0de40608f3a811b111c001c3790eaa000c8b3800318d20de483280030a7a34942e2803f06f205b405985f3238a567422585631f86419c37e835b011902ce7878f9701c23824059831703c2200c19987f3097a068c5dc40b39c120c5c9fd8873116e14ec0b6803f0b7e06f4104909d02320eac364839d0a1d000e00180b30263000479a837901834f441da40b380061d541bc40039e760ee400184391cb9000e0018f67267a018c0b6829520c20302001ce091ece3dfc69285c5000602e40b69017016624f40ac81bd056a454c098831706163c3c2129188826338247b38f7f000624f42e28d2502da405c0ac81bd056a454c2bb943b076621ac7d182bb0ace04c20acce091ea60c6414583b3066a3e8c2c28300826306f411e81310425000e0018f97007605b41eb4003800605b41bc803b20ca1714692853f277617ccace844a8253200c21687fe8007000c31a8379025205640608f6682b305b4830801d02bd)) (q (ReplayFast.packedGroup 6 0x534471c407b804237bc0108f4700f60b5400784ef013202762b8856d0351026629484ef077a4b3c48b891b1fa2218c1ca8cd919aa48dc9f8407b80423d1c000807b1e661d3ca688f4080f700847a3800f0d5234e435b807b202e06f40598a9280f73d1c2a281e080e74ccc799402180f61b7c03d8073001e14a404e8109000200847c48e010eba52b474a8919232e4f7c0ce82668043003c039807b013a04240998529004252b448c919727be06740f0875d261a02643a7913d1d5d026689e8eb0804314a498681e902de4b3c09f89191e36465c47d802101324f7a0b7c6af1f6d04fe2949091259e0c6c48c8f57232e44f48a18eaa82674c342e841098212021409f81328213471ca678b8e813b027403d8073001e17140b793230002161c29483471c023a54688819129e2167412c8f8f0e4a0dcc7ff874906c21bb437988150d6624f410b92cb0f0253dc084835f035905be999807a813b01ec2e28263010a01a40b7407b80f60c8c0398c3d00f7003c294800b1b6a01ec007809d009e14a470b8ceb1bb5027603d8073001e0274104800f0b8a075470e409d8a521cac1048e170d7214cc70f880d0d460e9460693891b922094a7c407b801e14a40058db5000201cc00785c500f602740ea820880f701cc00785c5036e31fc03d409d9906380c03dc23b0d660e4499885d90a6612c40e88b1115961f34874407380e61b7c03d809d00024c3472c409d813a01ec039800f0b8a52f402780010a5207640ea808519d63e220ecc0010a52023c0ea80851fd63a520eac6f10b0214cc1b68b4d072e1f248ba8264813b01ec039800f013a00049868e54820b5344042409d820a0004ac3408f8ae200c429493a303a22b2c8e6814310f24f641c2407b863a01ec039800f0a52013ca5e809d03aa084c774808f29a607647384213809e14a47f594a719d6076475641d5801e013c29481d51fd6529c6758eab03b32464577891a83ab013c29484df050e3b9a04ec00f00e601eca5e809d028f14a47768feb27064cfc757409d801e01cc03d94bd028e0bb4018852909be027486d416fa66202120a3c00f00e601eca5e866f0a52051c75b8feb08fe4e0a04ec04f0ae2027447c88fd1fa2246c8e69439294e074439893a304ae236a0a3c3230cde00c4027809d000214a426f88c90d563fac9c194a7046207440eb81d9122e246c0a393a31fa208dc91b8e9528721764299833b07aa2ef203dcbaf001e01ec0398105a97a14a40278ee119d63ea203dc00f00e652f45d7866f1fc23b8c7d986af09ba4e22039c00f0a52171403d8105001601cc1c0816f299e00040428f890ada4e7a0b7c5c500f6003c2948105001601cc1c0852900160d4c000803104fa06240428315033e4e749cf94f110e2150c2ce910f16b653cc7c8884105ce456c11781e1028607447e2801d002a019c183811c80e70004294800b1f0a0a140b780730ada3ea20b7c5290016000413e8f84824b10846e0410580f64c34104407b820a003c2e2823d04260004294807b1f1e0494776939f266607a203dc529000200c42b7939f02de3b449998ee729a624648cb93df03aa01ea0b7c0010a5205bc68882631f12534c48c919727be33dc0d18e95058607820b7c0310a522d24429827b1232465c47d93df09ea16740b78b8684f7534c13d421380023ebc7c2856f05224ccc039c21300e64b3c48c919703aa4f7a148c001238e3e1211ec105001e384400085291c0238742b782911bb61aac9bf8917128601a49988533047a385a148c001238e3802147c71d061104160078529001638740078529020a002c0dbc0010e9e3812082c00f0a52002c0db800f1c220a3c0748529020a003c708828f0a5219bc3a78ddf1fd64e0c0e88300851f171412f8db5009e14a426f874f1c360a1e30b94d30732245a082c5331bb211ba007c105001e3cba0a5cac308a216d4a8d412d8f9a052a007c105001e04b400083e71e69003e082800f1e7d042e73f810b1d7a074ca42407f81be01fc6704245905220b45e842139dc23a943ae8fa8820b09141098245001e17148d28105081509ae3148036848b04b41224267a27a0782122c99d1ee908ee359923e842309dc3fe4209800238020f4c56f0c9907561818ab2802f15fc2978b4d0a5e15842bf82ff082e13fca29801706ce46ba096c00f025a06ae8d2840a825b003c83b833e80e7100c7d4400f80e6003c6be404b80962e9c36b85e50a0101ce007833700e6003c79740e1834e058c8f7823f04ba096c2aa83ff2566046c00a85e305ad01ce007807305ea4cb403e40b39bde0664740408f87464b12039c00f26aa023c0398def1c7e013c2b885810b8a3afc9cf939d0a4221ac5a68fd11fd20cd457f4073811e01cc0598def1c7e00b403d886b1fa23afc9938e808167023c6f78e3f00fa3afc0cf82bb2909027e0e8838a811f023c04f85c500da3d0a04fce3f1bde00b4027822d1d01023e047809f29a23d0a04fcdef0c2e1a742b685810b8a23dc2978449003a00545a685c9013e250c33e81d115e5027e2e2886b23a2438c0c781a3062649d40f093e720cd023e2e2806d00fb0ed413f40738ae20382007c00f00e601de0008d9080eb465c4499561273501ce104800f0b8a584c0828daa802306ac267832108520b4c24487a50ffe1ca4059400f841201f409686df0412) (q (ReplayFast.packedGroup 6 0x46cd426980023c3a133c0011efd098e0008f9c84bb00047d2425980023b6212bc0011e7509560008f28847f0004669423d80023e5a11bc0011f3508d60008f948463000476b421f8002361a10bc0011ecd084e0008f5c841300047b141e980023d920f3c0011ed107760008ec883b300047cf41d580023e620e1c0011e7107060008eba837f000476e41b980023b520dbc0011d1106ae0008e9c8353000474f418b800239da0c2c0011d3505e60008e9882ef0004749416f800239f20b6c0011f0105660008f04828f00047bd413f80023cc209ec0011a0904de0008d968267000477e413180023c32092c0011de504660008eb482130004785410580023c4205ac001198102ae0008c72813f000472e405785d6015a021d41500c21f3412a40098bb6080448740018012010c00081090eaa106a04ec1c700724e8c07e862f16aa0804671919a810b1fcc0b64043810a010c004809f013a000479a8219015645e41fd40ab8012010c0008f3502ee027a021c009013e021454480ab1a1a010c9f68e588087002404f93ed0ae200240428a890156002c2908d0d013a00d4050809f05d60e1c0218d1102ce54d4287804d186a02d42b3840b033e022c9548f8903a624f474a841303ba3e3a05ac219184e3ff405a8e9503a64aa2055c009013e0bac05580e310ad02ae004894f0411027e04e82190012021404f80a1000202ac8bc81f71e6902ae04f809d001257ac0558009010a2a240058521000200d472c857105f2059c813850f009a3ff4205819f01164aa47c481d103a6061474a40ab810a00245448001015639649e8831c81570024af58571010a07840ce93df10e2443c4358fd110e623c40048a89001614840008f0706360be40b390270a1e01348b093811f123a543178c2708160a047c8409f813e04c4004409f80122a2c00495eb04110276004809d046a00248d0809d801202660018ebe810b010c0008f5f1eee010c00493d112b501f63b687770dc247fa021c09f008600047358f3480430a8c010407784e20c9c1364043808601dc04c81e080ef010c9e5800900ee037403e80011cb20414718933d069101de004809d00864f2c0558009008601f40008f0705f215c40828077010a00cc9cd886b1fa221cc45b93b506ca1cac0f0831b09de01c4295890b118e09a2082c04300124f440d540ab80860266ad28275003e026400485c5007e14f417c95ed29c1027e004809da7a2010a04cc321084a42c203ec0090b8a010c98f837880ef010c1ba800880db4684001404380da010c0bc406d8e9e010c2044063899657ba021c0430012018c17c95270011010e03e933d0011008634a86930c5618b4025401b83824a5a00bc1c10652562c05b400f95a209cc2d740098042003c0008e6b00120084ab7800e801300249aa8021001e0424a6880768013008400780430212006c04f809d0212026418b83130a5e15fc5a68387002e00b402780b906ca0da4a1c8879232e01b478a95850dba002434b406d870e4e6c0368592813b042404e809f8ea6534470e409d8182042404cd0e310d63f444bf91f50a5e15fc5a68335070e1d5457f8fb8803737ec04c8879232e438ca0681091bf64fec780958519f60e1c00d814b1ed5006e337802d273631eca68875300362b4a04cd1f512fe473c7ba40778ea63dd2021c021001e0464010800f021202649998e668043027401080770232010a04ec3af004302640108365020a04cc106809f200e042404e80011c3a5344700409f804204cc0828099013e0424018852915e213dc3648001024a04dc1b5942110c6246ca2f94d1015504de027857100023fa443d8fd110c6245ca10945f059619440554125828e3eba04fc021021202640108365000e041404e8133013e13bc2b380010a52534404281591fd6049204fc0011c06027c7094133804204cc084409d809e14a404e813c8267008404c80011cd61714a688d4906810466a68810882171ae40df901b0b76058c6a180470232097495e8023094604da082c021020a04261b28755014904160108365000e02640008e5929a2399a04cc0992c2502368a181d3011902ce0f7823f24ba069c21785552065027e2948ddd1b6e4e0c7f581d103b6372c10d8e18813b00c4294857106d20dc458d90a881331d4c010408f9fae48cc8b5838c8087010c01083af261a01da03dd2fd2ad60fdc5db40738016097c11440439afa008600784ef00420264039800f004202647a3804300f6070c2b280310a5213bc1ca8f430d46517c9c4891903c623ec74088e109e901ee0078021013213bc04e8f470a5237bc1ca8cd919aa3d0c351945f0ad20ef2039cebf03723d0a021c04300e60084007820d1e7e001c03d80af0a5213bc003809f1c52023c71140af808206bc9a080af0a9e062a047cfeb072901ee059808f00f502ce294807b1d023fac75f40438086008479f4043813201cc010800f09de010c7a1409f9d02079c7a1409980420004acb94d11e6901ee277839480e70084007807b00e602646f6826f1b9d0266010807b00e6003c04c8ebd1e7a001c14c40998a5213bc04e939f1d7d01ce010807b001e37bc277809900e6001c2b38e3b0842042a039c0011e663af401885291e8215bc0398e3b009e4704085945f0436087c04f4073800201ca04cd597000e000429481052bc2) (ReplayFast.packedGroup 6 0x2bdc56f85fd0c0e1c14385946880bf16ec02f407d84fe0784131812f04b1017e31a804704f202e421b83c3018e072c1078185023e2a9454e82d90f2e2a9c12483b680a7004c05c80532342009410b4053842e4f2c00980a10172002c2908085045224f42e2803b02ce0be4287807d00be018c2b3809500a6073a04ad28d022e51dc9cc406382ce00ec35985bb2bca05c202fc2f92a4e017c03e816700c602540a09528812b549c02f806100fa059c287803b060e04742e0822b1a424e62042c0130172002c1148017002602e40058521006a4f2c2e2816705f2549c287807d003e013402f829b03c2006c6138acd2552074435d8aeb016d0096114800a803702840c2889b2551005e05c85770369004e0098163002e1adc0128003058a032400d821704ae09b4134804f04be08a413393b70692217a00dc08502c603240dd86b7202e1614392801b23f644ac8c5854f21be0d6c1ab8fc70d1e1a5404a85db242a179c12082af2ae9021610b808502c603240dd804100061adc2c2825704da09a4027825f0452099c9db885f06520a5c5c4408582c606ec06486b7252e054c433854f21be035c157406f927a058c0de82b5188e1e042b382a0805316142118fff049a1bb434484b70f92183200bc013004a0b1410b80b90052005c0f0806f04c608f40d5819b04c224ec095825c80df058c06481bb00822edc35c85bb0aca030c5fb83c7236650cc1398434802f00a40b180c90082000c131825704da0b5c0d5804f258a21ec431806f04d23fb49db82670a42005a037c26d02c6089c18a801d266a08a200bc37b266a3f6c144835b002d00a688c8163070a16c402081bb01fa4a3495980c9000602e4042810328ee4a141ee83df07b649d43c0827700520f8c03740858082058c0dd80c9000602e48958271222247ec1ab80290a9e0c048f78bf30f7a1edc121806f0a661842012c013026a0b12009c217004a004c1628085006201c404e825704d2096416894d10452099c2bb8ba503a2074c9d181aa813b0214038820d221255940f08257047a09640d084bb01ca06ac0e9809d17f6225c43e80ba81cb06bc0b28a8c81774b3405d40bf80b223fc18e4085a212534404281ab04ae08f4133825903a618740ca8577046602b605f825c813b107430a4085815a09640d780b91902442412b823d04da09a416b81670a7e02740f080e503420212056d3a30402081c05c81af1902410c13682d710ae14fc05680f68223420c09d40f782ce011c1779027081a505205bc16700764c24a0a87cd19164e6203bd53500c2007c179803b079e41ac1984013804a0b1403b80b704b206ac884823d032a18740e982bb05ae00c402780710b8a24f42c284df0e565344114826703be15dc02c8cf326ce004c0888ba5063a21ec07b82690fae241c3668cc30b2d0446196827305da1e049ed87ac816f4e8c0e880fd035e0104a688267015f013c292822126a101de09c82c480a7104c2e087c902b60472012c259058a014c03880af00ee098c0f0804f03b6533443c887b112623ec43180b7035618840c98024816f17140208071035e03f414a8229269902be05b826280ef02e40778077015e061205bc0710172076c05b807781de401c057820f00ed02dea66887b10c621e447d857b038e010402780710222342c19785c5016e152c2a89425065644640d5823d0452110c831416b82ce06c415a81f480a7014c162813904da05ac0c2826304b206ac12b823d0af618840ca8233046209720b5c39f0b3a098c12c8257047a076c350911903c206840b58bea82732a2c13640258646009203bc6bb053a2aa2029c2c5200e07240c3820d0a7e072495880230082059c5fb85bb0236556ca5a8c3d0be22e6c48e805327a2089409c860e8037006c03b43698b8a002c14a822886931614292834886cf133c0f0435f81ca021612b825903c212ec11e808504b90cc68b994e08463076ca9d4185830a08c218ac1bb00620cc4543890110d24a9418a942086a30dd40014289802a00741448b10869b1dc4ac4434997121574918433d885206320fac0fd0362338c6408429067a52843bb827710ea12b40fa4165808203f40b281af09a50d0e755814f1f11048687881d1058a085c133857700b61cd409041df8e46077a1a0c02d25550cfe140825c83eb45cc0fa433d81fa06c42148c8115fa0fc41f58b34852306540cf8290830b074c0c2433ba55606da19bc267255606aa0e2d2c12399023e1758047063e09c4a26808f160641ac0e2431d88ce21e49c040a5a0ca029218ac14306ed052e0a586d508a1012e3de804a81672a8c059407f87ca01fa10dd4d1043502961b280a4861b27941b942f18efa0bc213ac275251d0b7e31582de861718c45ab428183420a02184c53908790c1e0c4830681f3000c07c4301834e0f32155c587055508ae1f0822a85ff4ce438d424b849647d2093c1d121e2049a118c12704610aa60738118830b076c0c241a583ea2c0c8b9408f84e20c7c835808f068a0d0c0d2408f84e20c7c047400180020aa2013c001004d0b860008d2285b700047d142d78002349216ac0011a310b4e0008e0a858b000470442c38002340a160c0011db50aee0008d1e8563000465f429980023752148c0011b850a1e0008e0c850b0004697427d8002349a13dc0011a3909be0008caa84db)))) (q (q (ReplayFast.packedGroup 6 0x11c008820f0396469422d80bb038102a605080b9004a03ac131826d00f64b1443c9197008e0004008802d024a042c62d820f023207840e5845a804b0004134826304da01ec9628879232e21ec0f18047004a0322051c31b032e02a2012c57d282649040c7819103c200942e282d700460962012d0e30b8a02e416b8259042e16ec35c8bb72ad648dc0128293104e14841084047802206ac1368263005a2c0411e400184c60044136802d019215f4050804718d201ec96281e3160221e4a09820911f600040c8845103721b24a3f92b6808f4e44131826d01921cac05c85bb00f64b1443c91971126011c20e808503c20f0c192944d0396122415c9124810b065c9ef821680f700440d54047808e078c310818102fa03cc0c78197023e0f0c0f0401184c609b4064857d0172004403d80fd0b76049c0428c49008e21e48cb93c703c2504c5b3819d0231004611e826d005a10fc00881e10346028c4388ff9079206fc13680c90afa068c01680a310d621c47fc83c90c2e0f040f384df07350046053826d01921cac05080b901ae203434f801101d21aec216881d15f5035e21f81fd037d031e1e4869f05fd008e2df816307fa0c840de82b5004603fc07d811b22a6539c1dd80c68193003c16d400da736003443540c784ea0fca006c9431fa215f400640c38b5a41f205dc1cd03b902de3d987b50a260b0a006c6a10c2e076c00684f926e902c600782db23ea0ce413693751fb2031c13140af868a538a053c00f04fe419412b409d8ede0bc204ac2db2252099a043c30303c1003e0078013013a021c131408b8006039c04a81bd0889021e04581ab001e004c1a8853904da013c55691a5058a021c11e409d8b7e1adc0b194330092558c29c812d19da182c2ed85bf0092058cab186b7286624f42c28c991752153c8d780d7102a0b3a04ac1630b7e012400180e70a76471484e91b902920472048c3212161022e00783c1002501d62e28539197a46bc4889262804f074c04a400f84b2003c04580af013a004c01381ab04ae099c0e9819119fa08f403a88a90159009e0078091015e02742c280130aee06ac0e98191029e088c058400f801e0274a688266801f09642bb809d0c5e024405780a1011602e40768013016e067c16b85c504da4e74a09886b03a23f447ec83a1066a0cf4007942f0666009a048c0130a76024455680128123004c048808b84b202bc0508013013a171405c808b014e02ec31a81cf0186031c07482d70356099c22d852d168e420c14f801f2855031e99e8266818702bc04e808b0176053c0d540a7811602bc009809d017606ac0a780a704cd02ee00981ab047a459c67e826d0682099a045c0af0026027431780b70d7e078404580bb04da099c9ce8b4710e621c400e801f11e2443c12e875f050102ee05780a10172027404580e90d7e078405b819f0c6a15dc136939d282621cc43881d111e23fe40af841d1006097435684bf0fe6139c8ad8ad908be16740a183d306260c12045c09d267a099c009803f00e2027435f81e1015e02dc0cf863501420b8415d880304ba12fc3f9808b03a2075c2df80fd02ce057c84e811d083a0eac0a483d308ba2e5458688ed080a3f440a68fd916ea221a05bc09d047a087400940a785362d1a04ec25904c602bc00981db014e02ec05b809d032206aa04ec57b013a02c205dc5bf009202e404280bb033e08f205dc1db0af602c405bc43f04d902c6a098136814f02bc053801322ce06ac11e814f0162099a053c013241e153c2df909d0a76059c0578049014202e407e85d3042a04740c78149204e025c00f804d01da4ad443c91970ebe029a058c013007e14ec816859d09fe152c42880b0815f004c9aa82c4813b46940094095a6a221e444992ab0322519a045c49326a1005e0e880ae8027085c00b94d1002600d40458017014202e404a8071009e027469c810b05ae17141318257047a08b40d580e103a207c40f683b105660c5c134409d80260254027807109be005c2c080b90b8a0b5c13186f106d209940d58463200902560458017012a000c1364095a20a09b2045c01729a2004c045809503ba07a40ed857b2826094c0ce8191041207849cb81b6812b025410f808b8026025400b853304da013c04594d104c5022e12c8035017215ec793808b035608f40d9862916aa320487885bb0b022d341bd8101053e4b2c11d94f708224a1a04ad3d1002d018e7fe8062810b4af40ab8b1c80df067c0aa405f82ae05a4965952923bd014e77383431f51005e10b80130142014c00b80b9000603ac02f86b7050639bc80b806f00024f7c4358267069209b2037c0130142000c04281bd008e09cc4d1806e80bf085c00980a100a602e400b800301d6042c13f805f03c2098c11e8257018205fa02fc01300a6005c001827f00be0216133822904d2095c136805b24dd017e00980a10172000c075810b02c64b7495b859d04c608a411e81ab0d3e24fa00bc217002e004c050805f0ace0212013c4d9004e2ada042c035084201f619b825880bf014c00980350142096412b8121066d005e0298013042e005c01a805f04ce016c1318259011608f202fc05f002e028405c80ed00fa09b4133826924b2095a03ec0350fea309c00e804d1ffa006a02fc0a1017203b413c80f900fa10dc1e1805f053a1aec567897d0452) (q (ReplayFast.packedGroup 6 0x1ba000c001058a003c004832304ae419412e4009801230f411e40118c5a1f8c083400b87ba0fa403582ac80130004162800b297a002c020801103c2071c68580e304b24464064857d04da06ac004804f032a098c83192c3265603cc9a540118022068412c401184b20044005801329ba09b2009c00904c61a840ed8011019215f4a6681c510f2050c886844f0012098c0ed86a1299a21f4887822f009e002c064857d017206ac107818308760c8c5894011835e004c0d5800b019215f405c861d03a608cc004832304c6083c3509009153608bc49d80108027002c071826d035e03242be804f0356002430e81d30796098c119818310f21a848868cf48023114c8c1400b814e002600782db0afa0b5c00582590b8a002405c8011267a1764136804f0026085c26f853326622cc400f8017035606540e9831d03061c6420e830f06220c8c194836304ae03bc46f846903c1005e008800f00124cf4136800b04b20b6c2be9119043607840e891cd10fa443c091825c8027158c02282fa80230024133801702720024008800f05b615f400582590026530c10b401380b6138400980bf0355005e004826700220c9c00582590172005c13680ef0c2a400c20e821700b2004c0d540178012099c00882d70b8a02e449e832705e601dc85e86d50db61e048a984312315004616b800b04b21714004863504d200441368017223207840d0801b06be095a00dc53f00720c8c0718092802f0044136800f05b6002c12c81ab03a618740ca857d001208cc54580ad04ad004602d84e1001e0b6c2be82bb00160964004866f005e005c0d583cb20c621e443d80f511f6241c9aa82170a4a004427a8ce7063a1b2c14740178012004c9aa8216802701049d180fd035e005a008c52509ed002e00082c5001652f412b400b8016171412f400b86ca000c007800b04da004429282668023013c16d857d23ea21ec48380b710f223ec01884df167a2abc27b84f505961b242d0859f217a0ac480b88b508ce062a005c21726aa002616280018026004400480010172095c136800b001b469410b400b8b8a17bc00582670a421acc2dd80830c46097c8db84b9040e0032009c00904da004406491f510f2465c2e282d721c6092c060814b04d1004616b85c5002203240048001127a095c136824b04d209c4064857d0e5602e419c82c7062603045f48451021a4a7a008c23d002200241364011819215f40048001017224f42e282d7002209640cf941303a2074c0d594ab0866004c18c82168027002c10d822880230b5c17085c5057600b4064857d0012000405c8219202e06ac0cc8c7b282621ac8cb81d11fa200448548521066a004c03982168027405c0b186b7127a16fc02482e92426008c309850305461e6ca3b8fc7160e4632006c5d91662531c96586468013003c16d8009004a006c009802b004e04240998035001a468408c402780264684013402b804a022c1348027803608f40198009001a0962004c025007a02d400985c50262006c084933d02b2009c08c814f03160024a1182e302ce00ec007802a807b006c009803d046a468400d933d028e0b5401981670076003c00985c503724aac0bc942305f200ae29f8043005500f601380132bd6098c01980b9007a07840b5807c807b00cc88b831b10e621c4478910f04b20cdc07e862f067d009e8d08012804b004c138831f004a41ac2e282d7034a06aa012c01320ae0c7c01e82eb22461ea413881730036171405c906b004a24f4013808f22a60184073827502220d1415f83f2804f004c175894f05aa04f430e8027234209ba012c01305d651340f0801b004a0b5413d80c7050900960b980a100260baca26894f0b8a023c07381cf02c2014c10b8f2704b1006e2be80130b8a028405c8167184e009402382eb03f2226c02b803527be21ac7e8800b0a424aec287804d186a02f400d8fe903a21acc49e83352ae601868a991c280af07e40f0801305d6253c0128c2722ce084c0db81dd19e621e48cb8084808f004caf580570026009461391670afa02e4030803300c6077416e80470015018e8b38c2700ae0184019857d002602e4031800b0a42011c0bb82f903a6064408a40478a42004c0128c2702ce016c17c93570a1e072c0234063a2ce309c02b806100660cec109406180260aa4099815928f6062a02bc167080e004a023c0630035009607380571a85004e0018013004a00d4050917904b207dc023807b0b8a08fc09f92ab0b1a05bc0e187f5223a0024a11806111c501eea1d886b1fa202c2023c257062e030404681ab02ea09a2009c02509de004c16d402580f6028405c800301da009412a81dd03ee0ce410980471fb100960078025011202940e140898172000c05080ed007e14ec0b385bf088a483c49e8097237251f484e811d0a9e1544383814908da1214309860f0f7a1a0c3f591ae80f7003c01280a10172076400180ed05164cf416091bd0076059c29d91670b7e05b400e809703aa427408e814f0292174c0d440258cde003c0528024808f21e48cb80470322067c0db8c270411011e05081e501f204ca012c0b90142000c076857b013209540ed8113237a1114092804d031e0222008c02d009e218443c90548003028405c8001008e00940758d4304da01ec13192c510f2465c05480a303c2028405c802501d6) (ReplayFast.packedGroup 6 0x7a00dc0150016006c10b82630356450c435894304ba15e440686a72af9007e39580388037000499980390033000401285c506a60064392836123521bcc1554019804a17141ee83d90f9a0bdc00f80190a721c5493186ed00350066000801f0b3a0bdc1a98019071e0c4c00a82172902009a00fc00105ee0d4c00c838f06261f3499980250b8a19bc00a800b01ba09b400f8217287621ac437890310c623f40138521047241ec12c81ab04ce1b243c9819100aa0fd438781450dc614440078930804f000417b835300320e3c1898015042e50ec43788fd0f9a0f641ee93330b8a009406e826d005a498c364822909ed007e00087cd07b20f742c3853924c61b6400f91f319da220c8a3401f87b20f7440a893d00e9006e00085af09f6110200cc0010996161c0208389001607aa00ac0330589004e35c85610b6e46b427f86d30db2005400c8625019e541480c86630aae20ea005c0010036002c2a4801303de037c00880b302c6069c055828505aa09ec05a825b074e0d9a00dc00112f6002a009c00108ae002e00d803904ba000401793c301b2009c2e288d70dea01a42c1804b055a1f34999801b1046002c29990590dde004c1df803b006a00a416284cb082a0e240158515003e09145e9883917a900ae2e281e1063609a4153806080530a94610801f8cae007a013c5bb0025006e00094cf00020d4c00986290036009c4b49035051a0632013c001003617141a981890b12010c009862904ba009c01485510e9246a481a86f30df61bfc0c68203006900a6000826b0025009e00080130c5200dc000801b004e0d4c0c48589002618a42a88749206a403c0c6803d021e105401480c50cba1832014c0010aa20d4c314865908b1009e00980270549006e00083530312004c2c486290b8a081401586b321fe030c06d8977102a011400e8b7f0f9609744038421198e19841c482cd0591004e000801b040a18bc0148c550062004c000402980360004999803880370004023803300520a7406e826d04c608f41628617009a078426284cb003500ee01d8000803700042e280390036160c034834b0559013601682e704b9011e000802912d240d402083892161010618680008053098c0008025008e1aec2e280dd04da0104a6788d70a6641642ee86f50096208c1f987cd0c2616740198c21050e08dc0df802d0051012e00085c507b20d3c1bf404184ba0094023829d0d7617140208c210592416c1a693bf0fb601141f487a31a8d010600080250b8a1f24025903500822074410804504061dfc3a54041a06a1f340128633008240bc01c803d80021f8c2e285892352205c379803c80971f2435d829d02520af2023c001068e000412e804b0bea011c30390590071012e000829d0d760b24610828d20b61f6c7e287ff002a200c3d187a500a1011e00085ff0bea0c2c01285c50b121f248a380450e92205c02f404580021e048a386ed2351010e00083dd07d207fc5bf401b80020374136823d00720b6c12c8263003614cc2bc939d26221002020c00103fe54ba01fc71906dd00f60008bbb16fd009600080252252154c13e403b804a44a413e4039812a000201ac3ed25e100ce36f80008063159c01b402f868e0002015c001040a161c8f2402187be0fbc17e95ec803f107c7fb4011800256c401880210d6e00ac3dc85c503f6161c996801f0ef218b40088819293e054443683db0df2432200fc021005612ac3dc85c5103e310c2578015003e4ffc833402bab62095c01081fb0d6e1a4c2de862d054656c416f85c5005600bc0258007051500be01086b7005607ec34985d902da0a8c877826d020a00bc94e82d2805f496464c828a80571d4412e4021a6860d7495688ad003e27949348033003a0084317809d215a091c127802a804322b400f9191005e0c944f281fb132249a401985871f8e1adc0104033a6f200c60038216805f4de40fd86b72ae6375c4c889e5003e019c8c8844b06661194238914d16a100ae65e830880533fd4a4c402598de04f2001c26d0002000c2df8024804f40d497e40259512085a001c003042e2a24000401b84b21a841314003800600fc29e84ff0a96154429e8001295200fc00d800101ba095a00dc01b20ca000402e80dd05ae00940698027041609fa013c00105ae0174970402580ba0d641aa80d48037000402e835d2ab249a43a484b107a1000e8b3800101ba000c02e909d0a76057444f8707259214ec0ae85db0c1d0006000809e802f0c8413a80af07e5003e06e863504da1b7c10c82c5273a21c4887886b128622440048217002e006c16d800f0356478412e841d024602440f0401b843244a4133932d07f2098c2e492ec801f037431a826d0dbe08641628009001e085a00bc0dd0c6a09b436f8219058a002410b81d1002e56fc1339129001f0b6c007801304c5005e0e895bf0432099c89482db198e0c840d64013a4d20d1ca79893d22ee508c2198074801f0b6c9ce88711ff221ac448800f03c20f2412e400f8606024420e93ef0355002600386df058a003c00493df261a21ac4a1834705b60964999853304c61a842bc8400801f171436f84ef04da002404a85890e4a09642b3822904ce4e7408394f110d621bc2ce890310c63ffc1fa86e312d2050c2cb857304c61a0401440098dbe002414c82910342021a004c1a3010e))) (q (ReplayFast.packedGroup 4 0xb400a82d127f621bc4318079028621cc45b926f0a420c5c024801f00e2028400b8c990b7e2ea42a595630d9200141d5811d003a03ec07e801300320094004800f113204b2006c0070019002e005801f98d20042005c011234a002c008c007042d002e00f82c500da09b4008823d002a098c13482d1062e4fec43988b70b7e2ea40b186c904ba00141d383ab02f60782004c00b004100060048000804b0944000402385ea000200fcc3f0001006e82c8000800f000400580068033033c0004017801603c200ac00b04ad004e0668000801f464c000400b8002003cad98001001e471c000800b001e0b5c03f82688017006c00785c5002a005c16b800b047a09741d38018801700041a38539001e037c2e2800b0025005e16d800b0356000400a800f0022253413384e101ba09b400d801703c20c6c0cb809b05760b8410b8229056e46ec230886b0f261b2c48181f327c6172c489892b04ba05fc2d340178002003c26780df0b8a0b5c1a3908105ca0bdc85280d10196155c03280168037003c00882628033008c0f0400f84b2003c00581aa801f000400d94cf0002006c00c8263002a037413682670ae6003c10b914310d6240c040803f0b2d003e00080150322003c8d2823c80370b6c00581ab000200540c8801b001e08f200dc01b20ee) (q (ReplayFast.packedGroup 1 0x41334003802a001c10b852f0046006c2ec80a4800300449aa82c50016000c038801f002a0034002821724b200040844005803e09a4005800300aa) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38410 : (runProg 6 (evenMask 217) (s38410,get4 s38410 0) p38410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h54 h56 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38410 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3206 u118 118) u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z763,Z4304,Z763,Z763⟩,⟨(R u27 Z1400 27),Z5737,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2266 108),(R (R Z7006 u54 54) u118 118),(R u108 Z2266 108),(R u108 Z2266 108)⟩⟩,⟨⟨(R Z167 u8 8),Z3401,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z894,(R Z4751 u8 8),Z894,Z894⟩,⟨Z1543,Z6094,Z1543,Z1543⟩,⟨Z2411,(R (R Z7340 u54 54) u118 118),Z2411,Z2411⟩⟩,⟨⟨(R u65 Z443 65),Z3641,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1070 85),Z4945,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1761,(R Z6570 u104 104),Z1761,Z1761⟩,⟨(R u116 Z2682 116),(R (R Z7528 u54 54) u118 118),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z644,Z3858,Z644,Z644⟩,⟨Z1233,Z5214,Z1233,Z1233⟩,⟨(R u101 Z1996 101),Z6833,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2945 121),(R Z7774 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3260 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z783,Z4416,Z783,Z783⟩,⟨Z1470,Z5851,Z1470,Z1470⟩,⟨(R u37 Z2291 37),(R Z7036 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨Z247,Z3460,Z247,Z247⟩,⟨Z927,(R Z4773 u8 8),Z927,Z927⟩,⟨(R u91 Z1584 91),(R (R Z6283 u54 54) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2439,(R (R Z7376 u104 104) u128 128),Z2439,Z2439⟩⟩,⟨⟨(R u74 Z511 74),Z3696,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1123 85),Z5076,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1818,(R (R (R Z6618 u54 54) u104 104) u118 118),Z1818,Z1818⟩,⟨(R u101 Z2738 101),(R (R (R Z7565 u54 54) u118 118) u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z687,Z3884,Z687,Z687⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5418,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2134,(R (R Z6871 u54 54) u118 118),Z2134,Z2134⟩,⟨(R u121 Z2977 121),(R (R Z7811 u104 104) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u56 Z3279 56),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z811,Z4520,Z811,Z811⟩,⟨Z1505,Z5996,Z1505,Z1505⟩,⟨(R Z2350 u38 38),Z7116,(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3512,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z977 91),(R Z4807 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1626,(R Z6372 u104 104),Z1626,Z1626⟩,⟨(R u57 Z2499 57),Z7434,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z560,Z3749,Z560,Z560⟩,⟨Z1173,Z5113,Z1173,Z1173⟩,⟨(R u37 Z1878 37),(R (R Z6680 u54 54) u118 118),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2850,Z7676,Z2850,Z2850⟩⟩,⟨⟨Z711,(R Z4032 u8 8),Z711,Z711⟩,⟨(R u74 Z1349 74),Z5474,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6923,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z827,Z4624,Z827,Z827⟩,⟨Z1526,Z6053,Z1526,Z1526⟩,⟨Z2375,Z7161,Z2375,Z2375⟩⟩,⟨⟨Z390,Z3578,Z390,Z390⟩,⟨(R u116 Z1019 116),(R Z4865 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6497,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2592 u118 118),(R (R Z7476 u54 54) u118 118),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u74 Z603 74),Z3791,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1194,Z5156,Z1194,Z1194⟩,⟨(R u101 Z1936 101),(R (R Z6745 u54 54) u118 118),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2919 57),(R Z7740 u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z738,Z4184,Z738,Z738⟩,⟨(R u91 Z1383 91),Z5601,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,Z6947,Z2222,Z2222⟩,(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z768,Z4324,Z768,Z768⟩,⟨(R u27 Z1404 27),Z5760,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2270 108),(R (R (R Z7013 u54 54) u104 104) u118 118),(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨Z184,Z3433,Z184,Z184⟩,⟨Z904,(R Z4755 u8 8),Z904,Z904⟩,⟨Z1547,(R (R Z6157 u54 54) u118 118),Z1547,Z1547⟩,⟨Z2420,(R Z7354 u104 104),Z2420,Z2420⟩⟩,⟨⟨(R u74 Z496 74),Z3651,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4984,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1773,Z6580,Z1773,Z1773⟩,⟨(R u116 Z2689 116),(R Z7538 u128 128),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z668 u69 69),Z3863,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1241,Z5265,Z1241,Z1241⟩,⟨(R u101 Z2000 101),(R (R Z6845 u54 54) u118 118),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2949 57),(R (R Z7788 u54 54) u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 Z3266 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z796,Z4436,Z796,Z796⟩,⟨(R u85 Z1481 85),(R Z5922 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2311 101),Z7070,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3470,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z932,(R Z4777 u8 8),Z932,Z932⟩,⟨(R u91 Z1591 91),(R Z6317 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2449,(R Z7387 u128 128),Z2449,Z2449⟩⟩,⟨⟨(R u27 Z522 27),Z3712,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1129 85),Z5081,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1831,(R (R Z6625 u104 104) u128 128),Z1831,Z1831⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7644 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z699,(R Z3984 u8 8),Z699,Z699⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5436,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6877 u128 128),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2981 121),(R (R Z7834 u54 54) u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3283,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z815,Z4536,Z815,Z815⟩,⟨Z1509,Z6006,Z1509,Z1509⟩,⟨(R Z2355 u38 38),(R Z7129 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z345,Z3538,Z345,Z345⟩,⟨Z985,(R Z4816 u8 8),Z985,Z985⟩,⟨Z1640,(R (R Z6391 u54 54) u118 118),Z1640,Z1640⟩,⟨Z2541,(R Z7445 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3757,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u85 Z1178 85),Z5124,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6704 u54 54) u118 118),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2856 u120 120),Z7691,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 Z715 74),Z4052,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1355,Z5488,Z1355,Z1355⟩,⟨Z2170,(R (R Z6929 u54 54) u118 118),Z2170,Z2170⟩,(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u1 Z833 1),Z4664,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1530,Z6062,Z1530,Z1530⟩,⟨Z2379,(R (R (R Z7171 u54 54) u118 118) u128 128),Z2379,Z2379⟩⟩,⟨⟨(R Z401 u104 104),Z3593,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1026,(R Z4873 u8 8),Z1026,Z1026⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6521 u54 54) u118 118),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2616 u52 52),Z7481,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3805,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u56 Z1205 56),Z5163,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1958,Z6781,Z1958,Z1958⟩,⟨(R u57 Z2927 57),(R (R Z7747 u104 104) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z747,Z4224,Z747,Z747⟩,⟨(R u91 Z1388 91),Z5656,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2253 108),Z6972,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3233,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z773,Z4348,Z773,Z773⟩,⟨(R u91 Z1424 91),Z5782,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2274 108),(R (R Z7024 u54 54) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩⟩,⟨⟨Z189,Z3441,Z189,Z189⟩,⟨Z908,(R Z4759 u8 8),Z908,Z908⟩,⟨Z1553,Z6245,Z1553,Z1553⟩,⟨Z2430,(R Z7361 u128 128),Z2430,Z2430⟩⟩,⟨⟨(R u74 Z500 74),Z3665,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5039,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1789,(R (R Z6592 u54 54) u118 118),Z1789,Z1789⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z7544 u104 104),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨Z673,Z3868,Z673,Z673⟩,⟨(R Z1250 u120 120),Z5361,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u57 Z2067 57),(R (R Z6853 u54 54) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2953 57),(R (R (R Z7795 u54 54) u118 118) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3271,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z802 u8 8),Z4464,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u85 Z1488 85),Z5969,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z2320 101),(R (R Z7092 u54 54) u118 118),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3479,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u27 Z941 27),(R Z4789 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),(R (R Z6338 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2460 u44 44),(R (R (R Z7396 u54 54) u118 118) u128 128),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u91 Z541 91),Z3718,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1138,Z5090,Z1138,Z1138⟩,⟨Z1848,(R (R Z6661 u54 54) u118 118),Z1848,Z1848⟩,⟨(R u56 Z2810 56),(R Z7652 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4004 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1329,Z5451,Z1329,Z1329⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6895,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7841 u54 54) u118 118) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3319,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z819,Z4564,Z819,Z819⟩,⟨Z1514,(R (R Z6020 u54 54) u118 118),Z1514,Z1514⟩,⟨Z2366,(R Z7136 u128 128),Z2366,Z2366⟩⟩,⟨⟨(R Z350 u69 69),Z3564,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1001,(R Z4839 u8 8),Z1001,Z1001⟩,⟨Z1649,(R Z6462 u104 104),Z1649,Z1649⟩,⟨(R (R Z2567 u52 52) u54 54),(R (R Z7458 u54 54) u118 118),(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3776,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1183,Z5135,Z1183,Z1183⟩,⟨(R u101 Z1892 101),(R (R (R Z6708 u54 54) u118 118) u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2868 56),Z7703,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z724,Z4120,Z724,Z724⟩,⟨(R u27 Z1372 27),Z5506,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2194 u44 44),Z6935,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨(R u85 (R u65 Z862 65) 85),Z4688,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1534,(R Z6070 u104 104),Z1534,Z1534⟩,⟨Z2388,(R (R Z7304 u54 54) u118 118),Z2388,Z2388⟩⟩,⟨⟨(R Z405 u104 104),Z3603,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u116 Z1030 116),(R Z4882 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1726,Z6534,Z1726,Z1726⟩,⟨(R u116 Z2626 116),(R Z7488 u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u108 Z611 108),Z3830,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u56 Z1214 56),Z5175,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1962 37),Z6791,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2933 121),(R (R Z7760 u54 54) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z753,Z4252,Z753,Z753⟩,⟨(R u91 Z1392 91),Z5709,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2257 108),Z6982,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3253,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z777,Z4384,Z777,Z777⟩,⟨(R u91 Z1428 91),Z5805,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2281 37),Z7029,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨Z193,Z3447,Z193,Z193⟩,⟨Z918,(R Z4766 u8 8),Z918,Z918⟩,⟨(R u27 Z1565 27),(R Z6261 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,(R Z7371 u104 104),Z2434,Z2434⟩⟩,⟨⟨(R u74 Z507 74),Z3690,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1109,Z5065,Z1109,Z1109⟩,⟨Z1813,(R Z6608 u104 104),Z1813,Z1813⟩,⟨Z2700,(R Z7556 u128 128),Z2700,Z2700⟩⟩,⟨⟨Z680,Z3879,Z680,Z680⟩,⟨Z1254,Z5383,Z1254,Z1254⟩,⟨(R u121 Z2106 121),(R Z6858 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),(R Z7806 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z3275 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z806,Z4504,Z806,Z806⟩,⟨Z1501,Z5988,Z1501,Z1501⟩,⟨Z2341,Z7109,Z2341,Z2341⟩⟩,⟨⟨Z300,Z3496,Z300,Z300⟩,⟨(R u91 Z967 91),(R Z4803 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1619,Z6355,Z1619,Z1619⟩,⟨(R u108 Z2474 108),Z7424,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u91 Z554 91),Z3724,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1158,Z5095,Z1158,Z1158⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6666,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2817,(R Z7662 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z707,(R Z4016 u8 8),Z707,Z707⟩,⟨Z1344,Z5462,Z1344,Z1344⟩,⟨(R u108 Z2155 108),(R Z6900 u128 128),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7852 u54 54) u118 118) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z823,Z4596,Z823,Z823⟩,⟨Z1520,(R Z6028 u128 128),Z1520,Z1520⟩,⟨Z2370,(R (R Z7142 u54 54) u118 118),Z2370,Z2370⟩⟩,⟨⟨Z382,Z3572,Z382,Z382⟩,⟨(R Z1013 u52 52),(R Z4857 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1656 u128 128),(R (R Z6483 u54 54) u118 118),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2581 116),(R (R (R Z7465 u54 54) u104 104) u118 118),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z596,Z3784,Z596,Z596⟩,⟨(R u85 Z1188 85),Z5142,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1898 101),(R (R Z6728 u54 54) u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2914 57),(R (R Z7730 u54 54) u118 118),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z732,Z4156,Z732,Z732⟩,⟨(R u91 Z1379 91),Z5550,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2201 108),Z6941,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3129⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3384,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z883,Z4708,Z883,Z883⟩,⟨Z1539,(R (R Z6089 u54 54) u118 118),Z1539,Z1539⟩,⟨Z2401,(R (R Z7317 u54 54) u118 118),Z2401,Z2401⟩⟩,⟨⟨(R Z429 u10 10),Z3632,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u116 Z1034 116),(R Z4887 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1737 u38 38),(R (R Z6558 u54 54) u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2646,Z7512,Z2646,Z2646⟩⟩,⟨⟨Z625,Z3839,Z625,Z625⟩,⟨Z1228,Z5181,Z1228,Z1228⟩,⟨(R u37 Z1972 37),Z6819,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),(R Z7768 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z758,Z4276,Z758,Z758⟩,⟨(R u27 Z1396 27),Z5725,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),Z6996,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3183 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3208 u118 118) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z764,Z4308,Z764,Z764⟩,⟨(R u27 Z1401 27),Z5750,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2267 108),Z7007,(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩,⟨⟨Z172,Z3403,Z172,Z172⟩,⟨Z896,(R Z4752 u8 8),Z896,Z896⟩,⟨Z1544,Z6096,Z1544,Z1544⟩,⟨Z2414,Z7343,Z2414,Z2414⟩⟩,⟨⟨(R u65 Z450 65),Z3642,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1072 85),Z4956,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1762,(R Z6571 u104 104),Z1762,Z1762⟩,⟨(R u116 Z2683 116),(R Z7530 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z660,Z3859,Z660,Z660⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨(R u101 Z1997 101),(R (R Z6836 u54 54) u118 118),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2946,(R (R Z7775 u104 104) u128 128),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3262 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z784,Z4424,Z784,Z784⟩,⟨(R Z1473 u21 21),Z5852,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2304 101),Z7056,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3462,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z929,(R Z4774 u8 8),Z929,Z929⟩,⟨(R u91 Z1585 91),(R (R Z6284 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2443,Z7383,Z2443,Z2443⟩⟩,⟨⟨Z512,Z3707,Z512,Z512⟩,⟨(R u85 Z1124 85),Z5077,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1819,(R (R (R Z6619 u54 54) u104 104) u118 118),Z1819,Z1819⟩,⟨(R u101 Z2740 101),Z7633,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z691,Z3891,Z691,Z691⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5424,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2138 u44 44),Z6872,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2978 121),(R (R (R Z7815 u54 54) u104 104) u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3280,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z812,Z4524,Z812,Z812⟩,⟨Z1506,(R Z5997 u104 104),Z1506,Z1506⟩,⟨(R Z2351 u38 38),Z7118,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨Z331,Z3528,Z331,Z331⟩,⟨(R u91 Z979 91),(R Z4810 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1631,Z6378,Z1631,Z1631⟩,⟨(R u121 Z2516 121),Z7435,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z565,Z3750,Z565,Z565⟩,⟨(R u85 Z1175 85),Z5114,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1879 37),Z6682,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2853 u120 120),(R (R Z7679 u54 54) u118 118),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z712,(R Z4040 u8 8),Z712,Z712⟩,⟨(R u74 Z1350 74),Z5479,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2160,(R Z6924 u104 104),Z2160,Z2160⟩,(R Z3074 u52 52)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z828,Z4644,Z828,Z828⟩,⟨Z1527,Z6055,Z1527,Z1527⟩,⟨Z2376,(R Z7162 u128 128),Z2376,Z2376⟩⟩,⟨⟨Z391,Z3579,Z391,Z391⟩,⟨Z1021,(R Z4866 u8 8),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6501 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2594,Z7477,Z2594,Z2594⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3792,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1199,Z5158,Z1199,Z1199⟩,⟨(R u101 Z1938 101),Z6765,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2924 57),(R Z7742 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z739,Z4188,Z739,Z739⟩,⟨(R u91 Z1384 91),Z5605,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),Z6949,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3215,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z770,Z4328,Z770,Z770⟩,⟨(R u91 Z1421 91),Z5767,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2271 108),(R Z7014 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩⟩,⟨⟨Z185,Z3436,Z185,Z185⟩,⟨Z905,(R Z4756 u8 8),Z905,Z905⟩,⟨Z1549,(R (R Z6158 u54 54) u118 118),Z1549,Z1549⟩,⟨Z2424,Z7356,Z2424,Z2424⟩⟩,⟨⟨(R u74 Z497 74),Z3652,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5005,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1786,Z6581,Z1786,Z1786⟩,⟨(R u116 Z2693 116),(R Z7540 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z669 u69 69),Z3864,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1244,Z5276,Z1244,Z1244⟩,⟨(R Z2009 u104 104),Z6846,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2950 57),Z7789,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z35,Z3267,Z35,Z35⟩,⟨(R Z798 u8 8),Z4444,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u85 Z1482 85),Z5954,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2313 101),(R (R Z7079 u54 54) u118 118),(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨Z287,Z3471,Z287,Z287⟩,⟨Z933,(R Z4781 u8 8),Z933,Z933⟩,⟨(R u91 Z1592 91),(R Z6320 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2450,(R (R Z7389 u54 54) u118 118),Z2450,Z2450⟩⟩,⟨⟨(R u27 Z524 27),Z3713,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1132,Z5085,Z1132,Z1132⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6626 u104 104) u128 128),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2806,Z7646,Z2806,Z2806⟩⟩,⟨⟨Z700,(R Z3988 u8 8),Z700,Z700⟩,⟨Z1307,Z5440,Z1307,Z1307⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6881 u54 54) u118 118),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2982 121),Z7835,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u56 Z3284 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z816,Z4544,Z816,Z816⟩,⟨Z1510,Z6009,Z1510,Z1510⟩,⟨Z2356,Z7131,Z2356,Z2356⟩⟩,⟨⟨(R Z347 u69 69),Z3539,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z989,(R Z4827 u8 8),Z989,Z989⟩,⟨Z1643,(R (R Z6392 u54 54) u118 118),Z1643,Z1643⟩,⟨Z2551,(R (R Z7450 u54 54) u118 118),Z2551,Z2551⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3762,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1180,Z5129,Z1180,Z1180⟩,⟨(R u101 Z1889 101),(R (R (R Z6705 u54 54) u118 118) u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2857 u120 120),(R (R Z7694 u54 54) u118 118),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u74 Z716 74),Z4080,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1365 27),Z5491,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2181,Z6930,Z2181,Z2181⟩,(R u108 Z3094 108)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3372,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u1 Z840 1),Z4668,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1531,Z6064,Z1531,Z1531⟩,⟨Z2380,Z7296,Z2380,Z2380⟩⟩,⟨⟨(R Z402 u104 104),Z3595,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1027,(R Z4874 u8 8),Z1027,Z1027⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6522 u54 54) u118 118),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2619 u52 52),(R Z7482 u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z608,Z3823,Z608,Z608⟩,⟨(R u56 Z1208 56),Z5165,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1959 37),Z6783,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2929 57),(R (R Z7756 u54 54) u118 118),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z749,Z4228,Z749,Z749⟩,⟨(R u91 Z1389 91),Z5660,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2254 108),Z6976,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3155⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3234,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,Z4360,Z774,Z774⟩,⟨(R u91 Z1425 91),Z5788,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2275 108),Z7025,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z190,Z3443,Z190,Z190⟩,⟨Z909,(R Z4761 u8 8),Z909,Z909⟩,⟨(R u27 Z1554 27),Z6254,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,(R Z7362 u104 104),Z2431,Z2431⟩⟩,⟨⟨(R u74 Z501 74),Z3666,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨Z1791,Z6594,Z1791,Z1791⟩,⟨(R u116 Z2697 116),(R (R Z7545 u104 104) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z674,Z3873,Z674,Z674⟩,⟨(R Z1251 u120 120),Z5366,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u57 Z2074 57),Z6854,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2954 57),(R Z7796 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z3272 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z803 u8 8),Z4468,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1493 85),Z5972,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2322 101),Z7093,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3489,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z945 27),(R Z4800 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,(R (R Z6339 u54 54) u118 118),Z1606,Z1606⟩,⟨(R u108 Z2462 108),(R Z7397 u128 128),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u91 Z544 91),Z3719,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1147 u118 118),Z5091,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6662 u54 54) u118 118),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u56 Z2811 56),Z7654,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4008 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1330 u10 10),Z5454,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2148,Z6896,Z2148,Z2148⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7842 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3321,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z820,Z4580,Z820,Z820⟩,⟨Z1515,Z6022,Z1515,Z1515⟩,⟨Z2367,(R Z7137 u104 104),Z2367,Z2367⟩⟩,⟨⟨(R Z352 u69 69),Z3568,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1003,(R Z4840 u8 8),Z1003,Z1003⟩,⟨Z1653,(R Z6464 u104 104),Z1653,Z1653⟩,⟨(R u116 Z2570 116),(R Z7460 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u74 Z592 74),Z3778,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1184,Z5138,Z1184,Z1184⟩,⟨(R u101 Z1894 101),(R Z6712 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2869 56),(R (R (R Z7709 u54 54) u104 104) u118 118),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z726,Z4124,Z726,Z726⟩,⟨(R u27 Z1374 27),Z5507,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2195 u44 44),Z6936,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z150,Z3378,Z150,Z150⟩,⟨(R u65 Z866 65),Z4692,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1536,(R Z6072 u104 104),Z1536,Z1536⟩,⟨Z2389,(R Z7306 u128 128),Z2389,Z2389⟩⟩,⟨⟨Z406,Z3613,Z406,Z406⟩,⟨(R u116 Z1031 116),(R Z4883 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1733 u38 38),(R Z6538 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2627 116),(R Z7504 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,⟨(R u56 Z1216 56),Z5176,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1969 37),(R Z6792 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2934 121),(R Z7762 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z754,Z4256,Z754,Z754⟩,⟨(R u91 Z1393 91),Z5710,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),Z6986,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3257,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z778,Z4388,Z778,Z778⟩,⟨Z1446,Z5814,Z1446,Z1446⟩,⟨(R u37 Z2284 37),(R Z7030 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3451,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z920,(R Z4769 u8 8),Z920,Z920⟩,⟨(R u27 Z1566 27),Z6272,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,(R Z7372 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u74 Z508 74),Z3691,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1112,Z5066,Z1112,Z1112⟩,⟨Z1814,(R Z6609 u104 104),Z1814,Z1814⟩,⟨(R u37 Z2712 37),(R (R Z7558 u54 54) u118 118),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z681,Z3880,Z681,Z681⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5388,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,(R (R (R Z6860 u54 54) u104 104) u118 118),Z2112,Z2112⟩,⟨(R u121 Z2974 121),(R (R Z7807 u104 104) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3276,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z808,Z4508,Z808,Z808⟩,⟨Z1502,Z5990,Z1502,Z1502⟩,⟨Z2342,Z7112,Z2342,Z2342⟩⟩,⟨⟨(R Z321 u8 8),Z3508,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z970 91),(R Z4804 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,Z6362,Z1620,Z1620⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7426 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u91 Z555 91),Z3742,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨(R u108 Z1859 108),Z6668,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2819,(R (R (R Z7664 u54 54) u104 104) u118 118),Z2819,Z2819⟩⟩,⟨⟨(R u74 Z708 74),(R Z4020 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u74 Z1345 74),Z5463,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6917,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z824,Z4612,Z824,Z824⟩,⟨Z1521,Z6038,Z1521,Z1521⟩,⟨Z2371,(R Z7144 u128 128),Z2371,Z2371⟩⟩,⟨⟨Z384,Z3574,Z384,Z384⟩,⟨(R Z1014 u52 52),(R Z4859 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1657 u128 128),(R (R Z6484 u54 54) u118 118),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2582 116),(R Z7466 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u108 Z598 108),Z3786,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u85 Z1189 85),Z5145,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1899 101),(R Z6730 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2915 57),(R (R (R Z7731 u54 54) u118 118) u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z733,Z4160,Z733,Z733⟩,⟨(R u91 Z1380 91),Z5591,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2203 108),(R (R Z6943 u54 54) u118 118),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3385,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z884,Z4724,Z884,Z884⟩,⟨Z1540,(R (R Z6090 u54 54) u118 118),Z1540,Z1540⟩,⟨Z2403,Z7333,Z2403,Z2403⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3633,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u116 Z1035 116),(R Z4888 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1755,(R (R Z6560 u54 54) u118 118),Z1755,Z1755⟩,⟨(R u116 Z2675 116),(R (R Z7519 u54 54) u118 118),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z640,Z3840,Z640,Z640⟩,⟨Z1229,Z5185,Z1229,Z1229⟩,⟨(R u37 Z1973 37),Z6823,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),(R Z7770 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z759,Z4280,Z759,Z759⟩,⟨(R u27 Z1397 27),Z5732,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),(R (R Z6998 u54 54) u118 118),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3209 u118 118),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z765,Z4312,Z765,Z765⟩,⟨(R u27 Z1402 27),Z5751,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2268 108),(R Z7008 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩⟩,⟨⟨Z176,Z3410,Z176,Z176⟩,⟨Z898,(R Z4753 u8 8),Z898,Z898⟩,⟨Z1545,(R Z6098 u128 128),Z1545,Z1545⟩,⟨Z2415,Z7347,Z2415,Z2415⟩⟩,⟨⟨(R u74 Z488 74),Z3644,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 Z1073 85),Z4959,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1763,(R Z6572 u104 104),Z1763,Z1763⟩,⟨(R u116 Z2687 116),(R Z7531 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R Z665 u69 69),Z3861,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1238,Z5221,Z1238,Z1238⟩,⟨(R u101 Z1998 101),Z6839,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2947 57),(R (R Z7784 u54 54) u118 118),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z787,Z4428,Z787,Z787⟩,⟨(R u85 Z1475 85),Z5872,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2307 101),Z7058,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3463,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z930,(R Z4775 u8 8),Z930,Z930⟩,⟨(R u91 Z1586 91),Z6308,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2444,(R (R Z7385 u54 54) u118 118),Z2444,Z2444⟩⟩,⟨⟨(R u27 Z515 27),Z3708,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1126 85),Z5078,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1822,(R (R (R Z6620 u54 54) u104 104) u118 118),Z1822,Z1822⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7634,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z694 u10 10),(R Z3976 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5431,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z6873 u128 128),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2979 121),(R (R (R (R Z7816 u54 54) u104 104) u118 118) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u56 Z3281 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z813,Z4528,Z813,Z813⟩,⟨Z1507,(R Z5998 u104 104),Z1507,Z1507⟩,⟨(R Z2353 u38 38),Z7119,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z334,Z3530,Z334,Z334⟩,⟨(R u91 Z980 91),(R Z4811 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1634,(R (R Z6389 u54 54) u118 118),Z1634,Z1634⟩,⟨(R u121 Z2529 121),Z7438,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z570,Z3752,Z570,Z570⟩,⟨(R u85 Z1176 85),Z5116,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1881 37),(R (R Z6701 u54 54) u118 118),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2854 u120 120),(R (R Z7685 u54 54) u118 118),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z713,(R Z4044 u8 8),Z713,Z713⟩,⟨(R u74 Z1352 74),Z5481,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2161 74),Z6926,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3355,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z829,Z4648,Z829,Z829⟩,⟨Z1528,Z6056,Z1528,Z1528⟩,⟨Z2377,(R (R Z7164 u54 54) u118 118),Z2377,Z2377⟩⟩,⟨⟨Z393,Z3589,Z393,Z393⟩,⟨(R u116 Z1022 116),(R Z4867 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6512,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2606,(R Z7478 u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u74 Z605 74),Z3801,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1201,Z5159,Z1201,Z1201⟩,⟨(R u101 Z1940 101),(R (R Z6776 u54 54) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2925 57),(R Z7743 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z742,Z4196,Z742,Z742⟩,⟨(R u91 Z1385 91),Z5616,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),(R (R Z6956 u54 54) u118 118),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3219,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z771,Z4332,Z771,Z771⟩,⟨(R u91 Z1422 91),Z5773,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2272 108),(R (R Z7015 u104 104) u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨Z186,Z3437,Z186,Z186⟩,⟨Z906,(R Z4757 u8 8),Z906,Z906⟩,⟨Z1550,(R (R Z6159 u54 54) u118 118),Z1550,Z1550⟩,⟨Z2427,Z7357,Z2427,Z2427⟩⟩,⟨⟨(R u74 Z498 74),Z3661,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5010,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1787,Z6582,Z1787,Z1787⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7541 u104 104),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3866,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1248,Z5320,Z1248,Z1248⟩,⟨(R u56 Z2028 56),(R Z6847 u128 128),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u57 Z2951 57),(R Z7790 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z3269 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z799 u8 8),Z4448,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1483,Z5965,Z1483,Z1483⟩,⟨(R u101 Z2316 101),(R Z7081 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨Z289,Z3472,Z289,Z289⟩,⟨Z934,(R Z4782 u8 8),Z934,Z934⟩,⟨(R u91 Z1596 91),Z6328,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2451,Z7390,Z2451,Z2451⟩⟩,⟨⟨(R u27 Z528 27),Z3715,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1133,Z5086,Z1133,Z1133⟩,⟨(R u108 Z1846 108),(R (R Z6627 u104 104) u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2807 56),Z7647,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z701,(R Z3996 u8 8),Z701,Z701⟩,⟨Z1318,Z5443,Z1318,Z1318⟩,⟨(R u108 Z2144 108),(R (R (R Z6882 u54 54) u118 118) u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2998,(R Z7836 u128 128),Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z88,Z3287,Z88,Z88⟩,⟨Z817,Z4548,Z817,Z817⟩,⟨Z1511,Z6010,Z1511,Z1511⟩,⟨Z2361,(R (R Z7134 u54 54) u118 118),Z2361,Z2361⟩⟩,⟨⟨(R Z348 u69 69),Z3550,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z992,(R Z4828 u8 8),Z992,Z992⟩,⟨Z1644,Z6457,Z1644,Z1644⟩,⟨Z2561,(R Z7452 u128 128),Z2561,Z2561⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3763,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1181,Z5131,Z1181,Z1181⟩,⟨(R u101 Z1890 101),(R (R (R Z6706 u54 54) u118 118) u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2858,Z7700,Z2858,Z2858⟩⟩,⟨⟨Z717,Z4112,Z717,Z717⟩,⟨(R u27 Z1367 27),Z5492,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2188,(R Z6931 u128 128),Z2188,Z2188⟩,(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3373,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z852 u21 21),Z4672,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1532,Z6066,Z1532,Z1532⟩,⟨Z2381,Z7297,Z2381,Z2381⟩⟩,⟨⟨(R Z403 u104 104),Z3598,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u116 Z1028 116),(R Z4875 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6523 u54 54) u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2621 116),(R (R Z7486 u54 54) u118 118),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u108 Z609 108),Z3828,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u56 Z1210 56),Z5171,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1960 37),Z6784,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2930 121),Z7757,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z751,Z4244,Z751,Z751⟩,⟨(R u91 Z1390 91),Z5671,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2255 108),Z6977,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3251,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z775,Z4364,Z775,Z775⟩,⟨(R u91 Z1426 91),Z5796,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,(R Z7026 u128 128),Z2276,Z2276⟩⟩,⟨⟨Z191,Z3445,Z191,Z191⟩,⟨Z911,(R Z4762 u8 8),Z911,Z911⟩,⟨(R u27 Z1558 27),Z6257,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,(R (R Z7367 u54 54) u118 118),Z2432,Z2432⟩⟩,⟨⟨(R u74 Z504 74),Z3670,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1106,Z5062,Z1106,Z1106⟩,⟨Z1799,(R Z6598 u128 128),Z1799,Z1799⟩,⟨(R (R u116 Z2698 116) u120 120),(R (R Z7554 u54 54) u118 118),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨Z675,Z3874,Z675,Z675⟩,⟨(R Z1252 u120 120),Z5371,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u57 Z2076 57),(R Z6855 u128 128),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2955 57),(R Z7803 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z3273 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z804,Z4472,Z804,Z804⟩,⟨Z1496,Z5981,Z1496,Z1496⟩,⟨Z2329,(R Z7094 u128 128),Z2329,Z2329⟩⟩,⟨⟨(R Z297 u69 69),Z3491,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z954 27),(R Z4801 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1610,(R (R Z6340 u54 54) u118 118),Z1610,Z1610⟩,⟨Z2465,(R Z7403 u104 104),Z2465,Z2465⟩⟩,⟨⟨(R u91 Z546 91),Z3721,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1148,Z5092,Z1148,Z1148⟩,⟨(R u108 Z1853 108),(R (R Z6663 u54 54) u118 118),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2813 56),(R (R Z7657 u54 54) u118 118),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z705,(R Z4009 u8 8),Z705,Z705⟩,⟨(R Z1331 u10 10),Z5457,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u74 Z2150 74),(R (R Z6898 u54 54) u118 118),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7846 u54 54) u118 118),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3322,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z821,Z4584,Z821,Z821⟩,⟨Z1517,(R Z6025 u128 128),Z1517,Z1517⟩,⟨Z2368,Z7139,Z2368,Z2368⟩⟩,⟨⟨Z380,Z3569,Z380,Z380⟩,⟨Z1006,(R Z4846 u8 8),Z1006,Z1006⟩,⟨(R Z1654 u128 128),(R (R Z6481 u54 54) u118 118),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2571 116),(R Z7462 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u74 Z593 74),Z3780,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u85 Z1186 85),Z5139,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1895 101),Z6716,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2879 56),(R (R Z7720 u54 54) u118 118),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z728,Z4140,Z728,Z728⟩,⟨(R u27 Z1377 27),Z5508,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2197 108),(R Z6938 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z156,Z3380,Z156,Z156⟩,⟨(R u85 (R u65 Z868 65) 85),Z4700,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1537,Z6080,Z1537,Z1537⟩,⟨Z2392,Z7310,Z2392,Z2392⟩⟩,⟨⟨(R u1 Z417 1),Z3614,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1032,(R Z4884 u8 8),Z1032,Z1032⟩,⟨(R Z1734 u38 38),Z6546,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2630 116),Z7506,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z619,Z3835,Z619,Z619⟩,⟨(R u56 Z1219 56),Z5177,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1970 37),Z6801,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2935 121),(R (R Z7766 u54 54) u118 118),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z755,Z4264,Z755,Z755⟩,⟨Z1394,Z5714,Z1394,Z1394⟩,⟨(R u108 Z2259 108),(R (R Z6989 u54 54) u118 118),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3258 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z780,Z4400,Z780,Z780⟩,⟨Z1447,Z5841,Z1447,Z1447⟩,⟨(R u37 Z2285 37),(R (R Z7034 u54 54) u118 118),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3452,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z922,(R Z4771 u8 8),Z922,Z922⟩,⟨(R u27 Z1570 27),(R (R Z6281 u54 54) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2437,(R (R (R Z7374 u54 54) u104 104) u118 118),Z2437,Z2437⟩⟩,⟨⟨(R u74 Z509 74),Z3692,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5072,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1815,(R Z6612 u104 104),Z1815,Z1815⟩,⟨(R u37 Z2714 37),(R Z7560 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z685,Z3881,Z685,Z685⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5400,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R (R Z6862 u104 104) u128 128),Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R (R (R Z7809 u54 54) u104 104) u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3277,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z809,Z4512,Z809,Z809⟩,⟨Z1503,Z5993,Z1503,Z1503⟩,⟨Z2345,Z7113,Z2345,Z2345⟩⟩,⟨⟨(R Z322 u8 8),Z3509,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z971 91),(R Z4805 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,Z6365,Z1621,Z1621⟩,⟨(R u57 Z2490 57),Z7428,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u91 Z557 91),Z3743,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1168,Z5099,Z1168,Z1168⟩,⟨(R u116 Z1860 116),(R Z6672 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2821,Z7673,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z709 74),(R Z4024 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u74 Z1347 74),Z5465,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2157 108),Z6921,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3341,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z825,Z4616,Z825,Z825⟩,⟨Z1523,Z6040,Z1523,Z1523⟩,⟨Z2373,(R (R (R Z7149 u54 54) u104 104) u118 118),Z2373,Z2373⟩⟩,⟨⟨Z385,Z3575,Z385,Z385⟩,⟨Z1016,(R Z4860 u8 8),Z1016,Z1016⟩,⟨(R Z1658 u128 128),Z6493,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2583 116),(R (R Z7467 u104 104) u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u108 Z600 108),Z3787,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u85 Z1190 85),Z5146,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1901 101),Z6734,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2917 57),(R Z7733 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z734,Z4164,Z734,Z734⟩,⟨(R u91 Z1381 91),Z5595,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2205 108),Z6944,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3386,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z887,Z4728,Z887,Z887⟩,⟨Z1541,(R (R Z6091 u54 54) u118 118),Z1541,Z1541⟩,⟨Z2404,(R Z7335 u104 104),Z2404,Z2404⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3635,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1036,(R Z4892 u8 8),Z1036,Z1036⟩,⟨Z1759,(R Z6566 u128 128),Z1759,Z1759⟩,⟨(R u116 Z2677 116),(R Z7523 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z642,Z3841,Z642,Z642⟩,⟨Z1230,Z5186,Z1230,Z1230⟩,⟨(R u37 Z1974 37),(R (R Z6826 u54 54) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),(R Z7771 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z760,Z4288,Z760,Z760⟩,⟨(R u27 Z1398 27),Z5735,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),(R Z7000 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3210 u118 118) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z766,Z4320,Z766,Z766⟩,⟨(R u27 Z1403 27),Z5752,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2269 108),(R Z7010 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z179,Z3432,Z179,Z179⟩,⟨Z901,(R Z4754 u8 8),Z901,Z901⟩,⟨Z1546,(R Z6100 u128 128),Z1546,Z1546⟩,⟨Z2418,(R (R Z7350 u54 54) u118 118),Z2418,Z2418⟩⟩,⟨⟨(R u74 Z489 74),Z3645,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u85 Z1079 85),Z4972,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1765,Z6578,Z1765,Z1765⟩,⟨(R u116 Z2688 116),(R (R Z7536 u54 54) u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z666 u69 69),Z3862,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1239,Z5261,Z1239,Z1239⟩,⟨(R u101 Z1999 101),(R Z6840 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2948 57),(R Z7786 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3265,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z790,Z4432,Z790,Z790⟩,⟨Z1476,Z5874,Z1476,Z1476⟩,⟨(R u101 Z2310 101),(R (R Z7065 u54 54) u118 118),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3469,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z931,(R Z4776 u8 8),Z931,Z931⟩,⟨(R u91 Z1590 91),Z6313,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2445,Z7386,Z2445,Z2445⟩⟩,⟨⟨(R u27 Z518 27),Z3710,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1127 85),Z5079,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1825,(R Z6624 u104 104),Z1825,Z1825⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7640 u54 54) u118 118),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u74 Z698 74),(R Z3980 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5432,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6875 u54 54) u118 118),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2980 121),(R (R Z7817 u104 104) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u56 Z3282 56),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z814,Z4532,Z814,Z814⟩,⟨Z1508,(R Z6000 u104 104),Z1508,Z1508⟩,⟨(R Z2354 u38 38),(R (R Z7125 u54 54) u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z343,Z3536,Z343,Z343⟩,⟨(R u91 Z982 91),(R Z4812 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1635,(R (R Z6390 u54 54) u118 118),Z1635,Z1635⟩,⟨Z2537,(R (R Z7441 u54 54) u118 118),Z2537,Z2537⟩⟩,⟨⟨Z582,Z3756,Z582,Z582⟩,⟨(R u85 Z1177 85),Z5120,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1885 37),(R (R Z6702 u54 54) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2855 u120 120),(R (R (R Z7686 u54 54) u118 118) u128 128),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4048 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u74 Z1353 74),Z5487,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2162 74),Z6927,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z830,Z4652,Z830,Z830⟩,⟨Z1529,Z6060,Z1529,Z1529⟩,⟨Z2378,(R (R Z7170 u54 54) u118 118),Z2378,Z2378⟩⟩,⟨⟨Z396,Z3591,Z396,Z396⟩,⟨(R u116 Z1025 116),(R Z4869 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6513,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2613,(R (R Z7480 u54 54) u118 118),Z2613,Z2613⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3803,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1202,Z5160,Z1202,Z1202⟩,⟨(R (R Z1957 u104 104) u118 118),(R Z6778 u128 128),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u57 Z2926 57),(R (R (R Z7745 u54 54) u104 104) u118 118),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z744,Z4212,Z744,Z744⟩,⟨(R u91 Z1387 91),Z5635,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2252 108),(R Z6958 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3227,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z772,Z4336,Z772,Z772⟩,⟨(R u91 Z1423 91),Z5778,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2273 108),Z7022,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨Z188,Z3439,Z188,Z188⟩,⟨Z907,(R Z4758 u8 8),Z907,Z907⟩,⟨Z1552,(R (R Z6160 u54 54) u118 118),Z1552,Z1552⟩,⟨Z2429,(R (R Z7359 u54 54) u118 118),Z2429,Z2429⟩⟩,⟨⟨(R u74 Z499 74),Z3663,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5020,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1788,(R (R Z6590 u54 54) u118 118),Z1788,Z1788⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R (R Z7543 u54 54) u104 104) u118 118),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z671,Z3867,Z671,Z671⟩,⟨(R Z1249 u120 120),Z5342,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6851,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2952 57),(R (R Z7794 u54 54) u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3270,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z801 u8 8),Z4460,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1487 85),Z5966,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2317 101),(R Z7087 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3475,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z935,(R Z4783 u8 8),Z935,Z935⟩,⟨(R u91 Z1597 91),(R (R Z6337 u54 54) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2455,(R (R Z7395 u54 54) u118 118),Z2455,Z2455⟩⟩,⟨⟨(R u27 Z531 27),Z3716,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1135,Z5089,Z1135,Z1135⟩,⟨(R u116 Z1847 116),(R (R Z6628 u104 104) u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u56 Z2808 56),(R (R Z7649 u54 54) u118 118),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4000 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1328 u10 10),Z5447,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 Z2145 108),Z6889,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7840 u54 54) u118 118),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z818,Z4552,Z818,Z818⟩,⟨Z1512,(R (R Z6018 u54 54) u118 118),Z1512,Z1512⟩,⟨Z2365,Z7135,Z2365,Z2365⟩⟩,⟨⟨(R Z349 u69 69),Z3563,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z995,(R Z4831 u8 8),Z995,Z995⟩,⟨Z1646,(R Z6461 u104 104),Z1646,Z1646⟩,⟨(R (R Z2563 u52 52) u54 54),(R Z7453 u104 104),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R Z590 u44 44),Z3775,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1182,Z5132,Z1182,Z1182⟩,⟨(R u101 Z1891 101),(R (R (R Z6707 u54 54) u118 118) u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2867 56),(R (R Z7702 u54 54) u118 118),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z721,Z4116,Z721,Z721⟩,⟨(R u27 Z1368 27),Z5493,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2193 u44 44),Z6934,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3105⟩⟩,⟨⟨⟨Z139,Z3375,Z139,Z139⟩,⟨(R u65 Z859 65),Z4684,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1533,Z6068,Z1533,Z1533⟩,⟨Z2382,Z7301,Z2382,Z2382⟩⟩,⟨⟨(R Z404 u104 104),Z3602,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1029,(R Z4876 u8 8),Z1029,Z1029⟩,⟨Z1712,(R (R Z6524 u54 54) u118 118),Z1712,Z1712⟩,⟨(R u116 Z2623 116),(R (R (R Z7487 u54 54) u118 118) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u108 Z610 108),Z3829,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1212,Z5172,Z1212,Z1212⟩,⟨(R u37 Z1961 37),(R (R Z6790 u54 54) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2931 121),(R Z7758 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z752,Z4248,Z752,Z752⟩,⟨(R u91 Z1391 91),Z5708,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2256 108),(R (R Z6979 u54 54) u118 118),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3161⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3252,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,Z4380,Z776,Z776⟩,⟨(R u91 Z1427 91),Z5799,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2278 37),(R (R Z7028 u54 54) u118 118),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z192,Z3446,Z192,Z192⟩,⟨Z914,(R Z4765 u8 8),Z914,Z914⟩,⟨(R u27 Z1564 27),Z6258,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,(R Z7369 u128 128),Z2433,Z2433⟩⟩,⟨⟨(R u74 Z506 74),Z3689,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1107,Z5064,Z1107,Z1107⟩,⟨Z1812,(R Z6600 u128 128),Z1812,Z1812⟩,⟨(R (R u116 Z2699 116) u120 120),Z7555,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨Z679,Z3875,Z679,Z679⟩,⟨(R Z1253 u120 120),Z5381,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u121 Z2093 121),(R Z6857 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),(R (R (R Z7805 u54 54) u104 104) u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3274,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z805,Z4488,Z805,Z805⟩,⟨Z1500,Z5985,Z1500,Z1500⟩,⟨Z2333,Z7108,Z2333,Z2333⟩⟩,⟨⟨(R Z298 u69 69),Z3495,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z964 91),(R Z4802 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1616,(R Z6348 u128 128),Z1616,Z1616⟩,⟨(R u108 Z2468 108),(R (R Z7408 u54 54) u118 118),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u91 Z550 91),Z3722,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1154,Z5093,Z1154,Z1154⟩,⟨(R u116 Z1854 116),(R (R Z6664 u54 54) u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u56 Z2815 56),(R Z7661 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z706,(R Z4012 u8 8),Z706,Z706⟩,⟨(R Z1332 u10 10),Z5461,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u108 Z2154 108),Z6899,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7847 u54 54) u118 118) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3327,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z822,Z4588,Z822,Z822⟩,⟨Z1519,(R Z6026 u128 128),Z1519,Z1519⟩,⟨Z2369,Z7140,Z2369,Z2369⟩⟩,⟨⟨Z381,Z3570,Z381,Z381⟩,⟨(R Z1011 u52 52),(R Z4847 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1655 u128 128),(R (R Z6482 u54 54) u118 118),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2577,(R Z7463 u104 104),Z2577,Z2577⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3782,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u85 Z1187 85),Z5141,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1896 101),Z6719,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R (R Z2881 u52 52) u54 54) 56),(R (R Z7724 u54 54) u118 118),(R u56 (R (R Z2881 u52 52) u54 54) 56),(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩⟩,⟨⟨Z729,Z4148,Z729,Z729⟩,⟨(R u91 Z1378 91),Z5535,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2198 108),Z6940,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z161,Z3382,Z161,Z161⟩,⟨(R u85 (R u65 Z875 65) 85),Z4704,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1538,Z6084,Z1538,Z1538⟩,⟨Z2395,(R Z7312 u104 104),Z2395,Z2395⟩⟩,⟨⟨(R u1 Z424 1),Z3620,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u116 Z1033 116),(R Z4886 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1735 u38 38),Z6550,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2639,(R (R Z7509 u54 54) u118 118),Z2639,Z2639⟩⟩,⟨⟨Z621,Z3837,Z621,Z621⟩,⟨(R Z1222 u8 8),Z5180,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1971 37),(R (R Z6803 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2936 121),(R (R (R Z7767 u54 54) u118 118) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z757,Z4272,Z757,Z757⟩,⟨(R u27 Z1395 27),Z5718,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),(R Z6993 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3259 u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z781,Z4412,Z781,Z781⟩,⟨(R Z1469 u21 21),Z5850,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2290 37),(R (R (R Z7035 u54 54) u118 118) u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3456,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z924,(R Z4772 u8 8),Z924,Z924⟩,⟨(R u91 Z1580 91),(R (R Z6282 u54 54) u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2438,(R Z7375 u104 104),Z2438,Z2438⟩⟩,⟨⟨(R u74 Z510 74),Z3694,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1122 85),Z5073,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1817,(R (R (R Z6617 u54 54) u104 104) u118 118),Z1817,Z1817⟩,⟨(R (R Z2722 u21 21) u54 54),(R (R Z7564 u54 54) u118 118),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨Z686,Z3883,Z686,Z686⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5401,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,Z6869,Z2122,Z2122⟩,⟨(R u121 Z2976 121),(R Z7810 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u56 Z3278 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z810,Z4516,Z810,Z810⟩,⟨Z1504,Z5994,Z1504,Z1504⟩,⟨Z2348,(R (R Z7115 u54 54) u118 118),Z2348,Z2348⟩⟩,⟨⟨(R Z323 u8 8),Z3510,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z973 91),(R Z4806 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1622,(R Z6369 u104 104),Z1622,Z1622⟩,⟨(R u57 Z2497 57),(R (R Z7431 u54 54) u118 118),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u91 Z558 91),Z3746,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1170 u21 21),Z5100,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6678 u54 54) u118 118),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2847,(R (R Z7675 u54 54) u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z710 74),(R Z4028 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1348,Z5472,Z1348,Z1348⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6922,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z826,Z4620,Z826,Z826⟩,⟨Z1524,Z6044,Z1524,Z1524⟩,⟨Z2374,(R (R Z7160 u54 54) u118 118),Z2374,Z2374⟩⟩,⟨⟨Z387,Z3577,Z387,Z387⟩,⟨Z1018,(R Z4861 u8 8),Z1018,Z1018⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6495,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2587,Z7474,Z2587,Z2587⟩⟩,⟨⟨(R u74 Z602 74),Z3789,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1193,Z5150,Z1193,Z1193⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6738,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2918 57),(R (R Z7738 u54 54) u118 118),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z735,Z4180,Z735,Z735⟩,⟨(R u91 Z1382 91),Z5598,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2207,(R Z6945 u128 128),Z2207,Z2207⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3390,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z890,Z4732,Z890,Z890⟩,⟨Z1542,(R (R Z6092 u54 54) u118 118),Z1542,Z1542⟩,⟨Z2406,Z7337,Z2406,Z2406⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3637,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1069 85),Z4911,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1760,(R Z6569 u104 104),Z1760,Z1760⟩,⟨(R u116 Z2681 116),Z7526,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z643,Z3854,Z643,Z643⟩,⟨Z1232,Z5190,Z1232,Z1232⟩,⟨(R u101 Z1995 101),Z6829,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2942 121),(R (R (R Z7773 u54 54) u104 104) u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z761,Z4292,Z761,Z761⟩,⟨(R u27 Z1399 27),Z5736,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2265 108),Z7003,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R (R Z3205 u118 118) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38410 ok38410)
