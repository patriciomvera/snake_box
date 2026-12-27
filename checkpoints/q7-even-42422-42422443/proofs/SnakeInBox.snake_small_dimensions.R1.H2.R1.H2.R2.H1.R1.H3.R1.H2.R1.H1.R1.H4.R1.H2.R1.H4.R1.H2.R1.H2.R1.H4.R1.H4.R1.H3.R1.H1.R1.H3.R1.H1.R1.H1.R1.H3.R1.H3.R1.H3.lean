import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s20278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050654123114616) (lf 57349) (lf 57349)) (node (lf 16174686383) (lf 8117360107336654782484) (lf 16174686383) (lf 16174686383)) (lf 6510338141) (lf 141303956250849)) (node (node (lf 10268876947) (lf 9371846808334429126708) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311925) (lf 120957017227296) (lf 68723839311925) (lf 68723839311925)) (lf 16712016103) (lf 3490135)) (node (node (lf 1302559) (lf 87970325725196) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545760) (lf 127558113624156) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1153054011731837104) (lf 1116999920575774750)) (node (node (lf 1433767) (lf 8707583856803861233678) (lf 1433767) (lf 1433767)) (lf 14698569875) (lf 141304224768189) (lf 900827140743299136))) (node (node (node (lf 4764852231) (lf 9298167906335885885470) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675520925844) (lf 6493992588950267789338) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 140752589668512) (lf 3277077)) (node (node (lf 10671546515) (lf 9150593972437638709312) (lf 10671546515) (lf 10671546515)) (node (lf 139100905971885) (lf 130852890460196) (lf 139100905971885) (lf 139100905971885)) (lf 16846282987) (lf 3244397)) (node (node (lf 87421577519247) (lf 120955675049996) (lf 87421577519247) (lf 87421577519247)) (node (lf 127008023060679) (lf 8191345257408394657840) (lf 127008023060679) (lf 127008023060679)) (lf 8389566565) (lf 1135014320024813612)) (node (node (lf 1417261) (lf 122055320911886) (lf 1417261) (lf 1417261)) (lf 118211661586583) (lf 9445872513899808129212) (lf 963880284506996808))) (node (node (node (lf 1269899) (lf 8265042159511796252716) (lf 1269899) (lf 1269899)) (node (lf 8120639541) (lf 108861986488346) (lf 8120639541) (lf 8120639541)) (lf 134706081079461) (lf 3424567)) (node (node (lf 12416458905) (lf 9372062992111659581512) (lf 12416458905) (lf 12416458905)) (node (lf 12953575599) (lf 8707854084876131860516) (lf 12953575599) (lf 12953575599)) (lf 9298240007368016167116) (lf 3219847)) (node (node (lf 53330676293663) (lf 8781541968785162420236) (lf 53330676293663) (lf 53330676293663)) (node (lf 1794253) (lf 9445777909713082318918) (lf 1794253) (lf 1794253)) (lf 2039929) (lf 1135002772938129454)) (node (node (lf 130303739076749) (lf 8560181040999756775438) (lf 130303739076749) (lf 130303739076749)) (lf 14698569883) (lf 140203773386943) (lf 131955758227542))) (node (node (node (lf 270349) (lf 8265006131814288850990) (lf 270349) (lf 270349)) (node (lf 11585104751533025091610) (lf 8781388857392947822624) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 131407143526599) (lf 3195205)) (node (node (lf 14832328845) (lf 6936615359831718608908) (lf 14832328845) (lf 14832328845)) (node (lf 96718788228421268288176160) (lf 140749300564016) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 8855513644349823500462) (lf 1116999920173121560)) (node (node (lf 15235063971) (lf 6936642382528994508814) (lf 15235063971) (lf 15235063971)) (lf 909391) (lf 17114833147) (lf 1135014320561684532)) (node (node (lf 131403384938639) (lf 8117288049742616723476) (lf 131403384938639) (lf 131403384938639)) (lf 1826911) (lf 70926620958785) (lf 1035953271707844708)))) (node (node (node (node (lf 1204363) (lf 1080958478769815576) (lf 1204363) (lf 1204363)) (node (lf 132504104607917) (lf 108861583835156) (lf 132504104607917) (lf 132504104607917)) (lf 6510338081) (lf 9482770506747171700960)) (node (node (lf 12147957909) (lf 8265006138411358617658) (lf 12147957909) (lf 12147957909)) (node (lf 106115557187757) (lf 8191345248612301635616) (lf 106115557187757) (lf 106115557187757)) (lf 16712016101) (lf 3244381)) (node (node (lf 52228882915343) (lf 90169349013516) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 129757942218856) (lf 1630403) (lf 1630403)) (lf 2056437) (lf 878297596391964716)) (node (node (lf 15503581351) (lf 6936714440123032567822) (lf 15503581351) (lf 15503581351)) (lf 7852499029) (lf 141304224719085) (lf 1008913531800387648))) (node (node (node (lf 1630343) (lf 8264952087519248678956) (lf 1630343) (lf 1630343)) (node (lf 516119) (lf 96767358402586) (lf 516119) (lf 516119)) (lf 15504007331) (lf 3490073)) (node (node (lf 14429642887) (lf 9298194946625347829824) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 8117360116132747804708) (lf 1564735) (lf 1564735)) (lf 1639370194860933164) (lf 3359091)) (node (node (lf 122606218043535) (lf 130851279847436) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486466157489704943750) (lf 8781650074967428808752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7852433461) (lf 864786795295408174)) (node (node (lf 33538393350157) (lf 140747018862606) (lf 33538393350157) (lf 33538393350157)) (lf 118211594469526) (lf 70927023726687) (lf 131954818703432))) (node (node (node (lf 1171471) (lf 9371909854331165917228) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 129752707727386) (lf 12953526453) (lf 12953526453)) (lf 1099008066820260004) (lf 3359035)) (node (node (lf 10404369013426299748362) (lf 9298185957018279116896) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12819325087) (lf 8781695104366632828964) (lf 12819325087) (lf 12819325087)) (lf 9298226494919463764140) (lf 3539325)) (node (node (lf 6510092321) (lf 127552744914956) (lf 6510092321) (lf 6510092321)) (node (lf 1794255) (lf 140752253354076) (lf 1794255) (lf 1794255)) (lf 1693419988130267192) (lf 878304193998700596)) (node (node (lf 1062946280693858444) (lf 127552879132686) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 68725987057749) (lf 1153061708313116862) (lf 1144031966183538774))) (node (node (node (lf 10134659219) (lf 1080980470479093806) (lf 10134659219) (lf 10134659219)) (node (lf 137451705696443) (lf 1310752) (lf 137451705696443) (lf 137451705696443)) (lf 1044962122311188646) (lf 3342661)) (node (node (lf 14832378005) (lf 8559928838321111941132) (lf 14832378005) (lf 14832378005)) (node (lf 106115691323553) (lf 127555966140476) (lf 106115691323553) (lf 106115691323553)) (lf 141303419363565) (lf 878297595452440606)) (node (node (lf 10773348927599370608644) (lf 8781316789903305113614) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 14966972615) (lf 17114816731) (lf 900827140340645946)) (node (node (lf 1071953480082833550) (lf 8117306064141126238228) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 69825364418591) (lf 141304359002305) (lf 1144039662764933220)))) (node (node (node (node (lf 1597587) (lf 9298167903037351002136) (lf 1597587) (lf 1597587)) (node (lf 33538661720085) (lf 127553281785876) (lf 33538661720085) (lf 33538661720085)) (lf 8657838113) (lf 9482770504547611443392)) (node (node (lf 954862087250813074) (lf 9371846811632964010042) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091067) (lf 96768029491236) (lf 16980091067) (lf 16980091067)) (lf 16175145161) (lf 3318163)) (node (node (lf 88521357615247) (lf 8117306059743079727116) (lf 88521357615247) (lf 88521357615247)) (node (lf 178127595274312) (lf 8117459201921619902512) (lf 178127595274312) (lf 178127595274312)) (lf 2056403) (lf 900827139401121836)) (node (node (lf 1450149) (lf 8560027918612425900046) (lf 1450149) (lf 1450149)) (lf 120960574963860) (lf 141304224653501) (lf 131954483134528))) (node (node (node (lf 13355901063) (lf 8264979109117012951084) (lf 13355901063) (lf 13355901063)) (node (lf 1515687) (lf 122056126218266) (lf 1515687) (lf 1515687)) (lf 7047258211) (lf 3440927)) (node (node (lf 10330428900450345598996) (lf 1080980472223924296) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8523358271) (lf 8560181053094384680996) (lf 8523358271) (lf 8523358271)) (lf 132507057823949) (lf 3375481)) (node (node (lf 8191210140627843104910) (lf 8117360102938608271372) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7047028807) (lf 130854501072956) (lf 7047028807) (lf 7047028807)) (lf 16712114357) (lf 963877534318641198)) (node (node (lf 59927477723173) (lf 8191147080333092323342) (lf 59927477723173) (lf 59927477723173)) (lf 6376087579) (lf 14093884496544365527102) (lf 1144024269602144328))) (node (node (node (lf 927837190347636870) (lf 9298185928430976794668) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1581241) (lf 90170691190816) (lf 1581241) (lf 1581241)) (lf 61029942616135) (lf 3326269)) (node (node (lf 12550627475) (lf 9298276029010826690656) (lf 12550627475) (lf 12550627475)) (node (lf 17114325151) (lf 103365904662576) (lf 17114325151) (lf 17114325151)) (lf 140203907735787) (lf 3441023)) (node (node (lf 123705863954585) (lf 8707854071681992327180) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925339) (lf 9445732885811436437596) (lf 1925339) (lf 1925339)) (lf 1153058410180968632) (lf 954870335466537012)) (node (node (lf 61026184060967) (lf 9445723835731228196878) (lf 61026184060967) (lf 61026184060967)) (lf 1567320846489067604) (lf 70927023841377) (lf 131956429316192))) (node (node (node (lf 14161207443) (lf 1080966177230372916) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 129753110380576) (lf 1548349) (lf 1548349)) (lf 66527500755045) (lf 3195211)) (node (node (lf 12684796045) (lf 81373255860236) (lf 12684796045) (lf 12684796045)) (node (lf 141300197728441) (lf 1622086) (lf 141300197728441) (lf 141300197728441)) (lf 141303419363505) (lf 900827138461597726)) (node (node (lf 12148121765) (lf 84671925010446) (lf 12148121765) (lf 12148121765)) (lf 14966972559) (lf 2072701) (lf 1026927929907249210)) (node (node (lf 1450033) (lf 103364025614356) (lf 1450033) (lf 1450033)) (lf 140202699579551) (lf 141304358904001) (lf 1144040762276560998)))) (node (node (node (node (lf 106501) (lf 8264952079822667284510) (lf 106501) (lf 106501)) (node (lf 101716973625493) (lf 9445777882225291624468) (lf 101716973625493) (lf 101716973625493)) (lf 141302345474209) (lf 3547567)) (node (node (lf 5838725143) (lf 9371846814931498893376) (lf 5838725143) (lf 5838725143)) (node (lf 12953559213) (lf 120957285662756) (lf 12953559213) (lf 12953559213)) (lf 16040960235) (lf 3457383)) (node (node (lf 122606352326807) (lf 96766418878476) (lf 122606352326807) (lf 122606352326807)) (node (lf 1630279) (lf 120958090969136) (lf 1630279) (lf 1630279)) (lf 8389599349) (lf 1026927928967725100)) (node (node (lf 1515697) (lf 103363622961166) (lf 1515697) (lf 1515697)) (lf 1761367) (lf 139104127525053) (lf 1135014321366990912))) (node (node (node (lf 106507) (lf 1080969475228434476) (lf 106507) (lf 106507)) (node (lf 104465954029718) (lf 96767358402586) (lf 104465954029718) (lf 104465954029718)) (lf 7315693605) (lf 3424565)) (node (node (lf 10268893333) (lf 9371972920119112007752) (lf 10268893333) (lf 10268893333)) (node (lf 4228243487) (lf 127554355527716) (lf 4228243487) (lf 4228243487)) (lf 132507057627309) (lf 3473785)) (node (node (lf 35736342749209) (lf 103363488743436) (lf 35736342749209) (lf 35736342749209)) (node (lf 876635) (lf 129755660517446) (lf 876635) (lf 876635)) (lf 16443547861) (lf 131953073414190)) (node (node (lf 130304007577765) (lf 103363622961166) (lf 130304007577765) (lf 130304007577765)) (lf 14832853147) (lf 141304358887615) (lf 1117009268907638868))) (node (node (node (lf 122893) (lf 9372080991117006307372) (lf 122893) (lf 122893)) (node (lf 2039993) (lf 90170691190816) (lf 2039993) (lf 2039993)) (lf 131407277777123) (lf 3440961)) (node (node (lf 10805797005) (lf 5460875833932270125068) (lf 10805797005) (lf 10805797005)) (node (lf 70922862469153) (lf 122057602613296) (lf 70922862469153) (lf 70922862469153)) (lf 140203907735759) (lf 878307490654584856)) (node (node (lf 15101075617) (lf 9445777877827245113356) (lf 15101075617) (lf 15101075617)) (lf 15906611405) (lf 2056315) (lf 1026927929504596020)) (node (node (lf 131403519221927) (lf 9445804900524521013262) (lf 131403519221927) (lf 131403519221927)) (lf 15101305045) (lf 70927023611969) (lf 1135030264486920288))) (node (node (node (lf 46732801155093) (lf 1080969475765305396) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064504365) (lf 8560081971703559094304) (lf 33539064504365) (lf 33539064504365)) (lf 1621353597059760200) (lf 3260753)) (node (node (lf 990895282853200020) (lf 8781316788803793485836) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 141300197695649) (lf 1818718) (lf 141300197695649) (lf 141300197695649)) (lf 141303419314353) (lf 1008913529518686238)) (node (node (lf 1026919682631049378) (lf 6493974567954688507918) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5839167571) (lf 114852675792889672658419772) (lf 1116999922454822970)) (node (node (lf 4362477613) (lf 130851816718356) (lf 4362477613) (lf 4362477613)) (lf 9371954918371161129118) (lf 141304224751809) (lf 138554572824700))))) (node (node (node (node (node (lf 1138823) (lf 1144050657881211000) (lf 1138823) (lf 1138823)) (node (lf 132504104607919) (lf 8191147083631627206676) (lf 132504104607919) (lf 132504104607919)) (lf 70925010329693) (lf 141303956250817)) (node (node (lf 12147925139) (lf 9298167918430513791028) (lf 12147925139) (lf 12147925139)) (node (lf 68723839311917) (lf 122056528871456) (lf 68723839311917) (lf 68723839311917)) (lf 15638257865) (lf 3539287)) (node (node (lf 18144022454287) (lf 6493974566855176880140) (lf 18144022454287) (lf 18144022454287)) (node (lf 9445602264933595480224) (lf 127558247841886) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1153054011731804336) (lf 1135014319085289502)) (node (node (lf 1368199) (lf 9445453619753585475598) (lf 1368199) (lf 1368199)) (lf 8043744303020015894674) (lf 139105067180253) (lf 954870336271843392))) (node (node (node (lf 1171591) (lf 1080959579623637036) (lf 1171591) (lf 1171591)) (node (lf 1098979476296204436) (lf 90170288537626) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 140752589652128) (lf 3375385)) (node (node (lf 14429642899) (lf 9298167925027583557696) (lf 14429642899) (lf 14429642899)) (node (lf 16980091061) (lf 6936768495413189017636) (lf 16980091061) (lf 16980091061)) (lf 1941613) (lf 3309933)) (node (node (lf 122606218076311) (lf 122055186694156) (lf 122606218076311) (lf 122606218076311)) (node (lf 7896134315035445444742) (lf 8560280138883256778800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389566549) (lf 1144021519279570988)) (node (node (lf 33538393350181) (lf 127552879132686) (lf 33538393350181) (lf 33538393350181)) (lf 122609976533143) (lf 9335178535360133824700) (lf 1008916280780783688))) (node (node (node (lf 1155085) (lf 9371846803936382615596) (lf 1155085) (lf 1155085)) (node (lf 4362543129) (lf 9445624763136495632410) (lf 4362543129) (lf 4362543129)) (lf 1099008067021611234) (lf 3473719)) (node (node (lf 828750302635278484) (lf 9372081006510169096264) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953575583) (lf 9445723847825856102436) (lf 12953575583) (lf 12953575583)) (lf 9298240007368016167084) (lf 3391869)) (node (node (lf 4362346521) (lf 9445624755439914237964) (lf 4362346521) (lf 4362346521)) (node (lf 1925325) (lf 122060555403356) (lf 1925325) (lf 1925325)) (lf 1693423836756607080) (lf 1135014320159031342)) (node (node (lf 130304812884109) (lf 9445624756539425865742) (lf 130304812884109) (lf 130304812884109)) (lf 16846119067) (lf 1153061709118554334) (lf 1117010368419266646))) (node (node (node (lf 401421) (lf 1080969475362652206) (lf 401421) (lf 401421)) (node (lf 138001528627387) (lf 96767761055776) (lf 138001528627387) (lf 138001528627387)) (lf 131407143297191) (lf 3227973)) (node (node (lf 14832607387) (lf 7305550241306580729868) (lf 14832607387) (lf 14832607387)) (node (lf 96718788228421268019740704) (lf 108864268189756) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9372026984762365821102) (lf 1135014318682636312)) (node (node (lf 124255955353763) (lf 81373390077966) (lf 124255955353763) (lf 124255955353763)) (lf 647183) (lf 16980599019) (lf 1144021519816441908)) (node (node (lf 131404458745999) (lf 90169885884436) (lf 131404458745999) (lf 131404458745999)) (lf 69825498701911) (lf 141304359002361) (lf 131956697751652)))) (node (node (node (node (lf 1335435) (lf 9150395792063801491480) (lf 1335435) (lf 1335435)) (node (lf 16174817457) (lf 8117459186528457113620) (lf 16174817457) (lf 16174817457)) (lf 8657838173) (lf 9482770506747171700928)) (node (node (lf 14295441557) (lf 1080969476167958586) (lf 14295441557) (lf 14295441557)) (node (lf 12685107381) (lf 9445723845626832846880) (lf 12685107381) (lf 12685107381)) (lf 15638241481) (lf 3277149)) (node (node (lf 86441664369572614550798350) (lf 6493992581253686394892) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 130857722298476) (lf 1728707) (lf 1728707)) (lf 2007267) (lf 878300894926897196)) (node (node (lf 1368229) (lf 7305649321597894688782) (lf 1368229) (lf 1368229)) (lf 6241820693) (lf 141304224719069) (lf 1026927930309902400))) (node (node (node (lf 10134610055) (lf 1080962878158569516) (lf 10134610055) (lf 10134610055)) (node (lf 319511) (lf 103364428267546) (lf 319511) (lf 319511)) (lf 15772442787) (lf 3162395)) (node (node (lf 7895918115861830975622) (lf 1135039060378615872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592315) (lf 8707655926492527198244) (lf 4362592315) (lf 4362592315)) (lf 13429788191944845590572) (lf 3391859)) (node (node (lf 122608365592719) (lf 140746884644876) (lf 122608365592719) (lf 122608365592719)) (node (lf 1646665) (lf 8781695110963702595632) (lf 1646665) (lf 1646665)) (lf 16980582645) (lf 878307492130979886)) (node (node (lf 59927477755949) (lf 7305703364793423233038) (lf 59927477755949) (lf 59927477755949)) (lf 999917328870719638) (lf 14093889002893577404478) (lf 1117002671837872200))) (node (node (node (lf 3154370575) (lf 9150593961442522431532) (lf 3154370575) (lf 3154370575)) (node (lf 1515701) (lf 8781650062872800903194) (lf 1515701) (lf 1515701)) (lf 1099008067021611172) (lf 3391803)) (node (node (lf 10671579283) (lf 1117024664016584800) (lf 10671579283) (lf 10671579283)) (node (lf 17114325179) (lf 8781713118765142343716) (lf 17114325179) (lf 17114325179)) (lf 9298240007367613317292) (lf 3359103)) (node (node (lf 10805829785) (lf 129751768203276) (lf 10805829785) (lf 10805829785)) (node (lf 1925327) (lf 140752387571806) (lf 1925327) (lf 1925327)) (lf 1693423836756508728) (lf 864790093830291508)) (node (node (lf 1062952877965025420) (lf 129751902421006) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1567305453124927572) (lf 1148555359906676926) (lf 1026943873429831776))) (node (node (node (lf 10403094675) (lf 9298167915131978907694) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065261210) (lf 120957017227296) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1071984270166769830) (lf 3162439)) (node (node (lf 12684894349) (lf 8707502790911056789516) (lf 12684894349) (lf 12684894349)) (node (lf 141300197744817) (lf 129754989428796) (lf 141300197744817) (lf 141300197744817)) (lf 132507192107185) (lf 878300893987373086)) (node (node (lf 11611185315) (lf 9445399576558056931342) (lf 11611185315) (lf 11611185315)) (lf 16040714439) (lf 17114816699) (lf 954870335869190202)) (node (node (lf 1071961176731410574) (lf 8707601874500905631764) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 140202833862871) (lf 141304358969585) (lf 131956831969382)))) (node (node (node (node (lf 1597603) (lf 7895981169550786134046) (lf 1597603) (lf 1597603)) (node (lf 11363716799950966136868) (lf 129752305074196) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 141302345490653) (lf 9482761497348356702400)) (node (node (lf 1237015) (lf 9298167921729048674362) (lf 1237015) (lf 1237015)) (node (lf 106115557138605) (lf 103365099356196) (lf 106115557138605) (lf 106115557138605)) (lf 16712016073) (lf 3514795)) (node (node (lf 105014166282395) (lf 8560027917512914272268) (lf 105014166282395) (lf 105014166282395)) (node (lf 178126521434116) (lf 8191246178216592326704) (lf 178126521434116) (lf 178126521434116)) (lf 1859795) (lf 954870334929666092)) (node (node (lf 15637815461) (lf 8707601871202370748430) (lf 15637815461) (lf 15637815461)) (lf 134154714497172) (lf 139104664527069) (lf 1116998270033264704))) (node (node (node (lf 13356032135) (lf 1080966176693501996) (lf 13356032135) (lf 13356032135)) (node (lf 1515671) (lf 130852219371546) (lf 1515671) (lf 1515671)) (lf 7315726437) (lf 3309861)) (node (node (lf 1261038683667218452) (lf 9371900862525073948744) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4228341807) (lf 8707755005684329529380) (lf 4228341807) (lf 4228341807)) (lf 132507057823917) (lf 3408249)) (node (node (lf 8191210140627843072142) (lf 8560081960708442816524) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 860233) (lf 120959567364166) (lf 860233) (lf 860233)) (lf 16980549861) (lf 1008913530592428078)) (node (node (lf 59926403915789) (lf 8560081961807954444302) (lf 59926403915789) (lf 59926403915789)) (lf 14967087323) (lf 141304358985967) (lf 1008922877850550356))) (node (node (node (lf 927837191354310794) (lf 1117024660526923820) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12953526425) (lf 6493992592248802672672) (lf 12953526425) (lf 12953526425)) (lf 13208364209916567371846) (lf 3350935)) (node (node (lf 14698111123) (lf 9372063005305799114848) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 108863462883376) (lf 1581121) (lf 1581121)) (lf 132507192090799) (lf 3506559)) (node (node (lf 123708011454623) (lf 8781650055176219508748) (lf 123708011454623) (lf 123708011454623)) (node (lf 1794187) (lf 9445777921807710224476) (lf 1794187) (lf 1794187)) (lf 140754200461496) (lf 963877534721294388)) (node (node (lf 61027123601455) (lf 8560289127390813863950) (lf 61027123601455) (lf 61027123601455)) (lf 14832853205) (lf 70927023841345) (lf 1117015862219309152))) (node (node (node (lf 14161240211) (lf 9297996781644673400884) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 130852622024736) (lf 35738222026805) (lf 35738222026805)) (lf 57731273498697) (lf 3260747)) (node (node (lf 14832279693) (lf 6493920523659648335884) (lf 14832279693) (lf 14832279693)) (node (lf 106115557105825) (lf 122059079008326) (lf 106115557105825) (lf 106115557105825)) (lf 141303419347177) (lf 954870333990141982)) (node (node (lf 15369347237) (lf 8781343811501069385742) (lf 15369347237) (lf 15369347237)) (lf 16040714383) (lf 70926889492541) (lf 1035935129162006586)) (node (node (lf 35737416622125) (lf 1212436) (lf 35737416622125) (lf 35737416622125)) (lf 9371954918371161194702) (lf 141304358772929) (lf 136355549110392)))) (node (node (node (node (lf 2483200005) (lf 1080969474288910366) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460773) (lf 9445804903823055896596) (lf 134702859460773) (lf 134702859460773)) (lf 140752589668572) (lf 3383707)) (node (node (lf 10671562903) (lf 1080980471687053376) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472877) (lf 122056797306916) (lf 139101174472877) (lf 139101174472877)) (lf 15906726115) (lf 3228009)) (node (node (lf 105014166282383) (lf 103363488743436) (lf 105014166282383) (lf 105014166282383)) (node (lf 56630687899719) (lf 127555160834096) (lf 56630687899719) (lf 56630687899719)) (lf 8121131109) (lf 1035935128222482476)) (node (node (lf 1908913) (lf 108861181181966) (lf 1908913) (lf 1908913)) (lf 1540282755446358038) (lf 9445872513900345131228) (lf 1144019867797536832))) (node (node (node (lf 221195) (lf 9150449846254446313516) (lf 221195) (lf 221195)) (node (lf 1515577) (lf 8117360110635189665818) (lf 1515577) (lf 1515577)) (lf 130307766132963) (lf 3506485)) (node (node (lf 10805780631) (lf 1080990367828721736) (lf 10805780631) (lf 10805780631)) (node (lf 8523341871) (lf 129753378816036) (lf 8523341871) (lf 8523341871)) (lf 139104127590605) (lf 3506553)) (node (node (lf 53328528793625) (lf 8560136003903971360780) (lf 53328528793625) (lf 53328528793625)) (node (lf 1486246157188972554) (lf 130855172161606) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 16443547829) (lf 131954482987054)) (node (node (lf 130304812916909) (lf 8560136005003482988558) (lf 130304812916909) (lf 130304812916909)) (lf 14967070931) (lf 141304358756543) (lf 1135023667417153620))) (node (node (node (lf 270351) (lf 8264952088618760306734) (lf 270351) (lf 270351)) (node (lf 16711622809) (lf 8117306070738196004896) (lf 16711622809) (lf 16711622809)) (lf 128108608643271) (lf 3522881)) (node (node (lf 12684894363) (lf 5903597691702104670220) (lf 12684894363) (lf 12684894363)) (node (lf 96716463925156082222497824) (lf 127555160834096) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 140203907735727) (lf 900827138058944536)) (node (node (lf 123708011454617) (lf 6051198666989325418510) (lf 123708011454617) (lf 123708011454617)) (lf 14832738445) (lf 8523849851) (lf 131953476067380)) (node (node (lf 105015240155279) (lf 6051252713483388846100) (lf 105015240155279) (lf 105015240155279)) (lf 16980386013) (lf 70926889590881) (lf 1144037459983581280))) (node (node (node (lf 10182981044251920580612) (lf 9150449850652492824628) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723570860085) (lf 8707655924293503942688) (lf 68723570860085) (lf 68723570860085)) (lf 15638257893) (lf 3391829)) (node (node (lf 990895282853200012) (lf 84671790792716) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 141300197630113) (lf 1933420) (lf 141300197630113) (lf 141300197630113)) (lf 1153054011731837160) (lf 1026927928028200990)) (node (node (lf 1368103) (lf 6936696425724523053070) (lf 1368103) (lf 1368103)) (lf 14430150867) (lf 114852675792889672658288700) (lf 1135009370007896122)) (node (node (lf 11879702701) (lf 140747421515796) (lf 11879702701) (lf 11879702701)) (lf 9371954918370892693662) (lf 141304224686305) (lf 139654084452478))))) (node (node (node (node (node (lf 1335431) (lf 1144052853146370172) (lf 1335431) (lf 1335431)) (node (lf 12953460909) (lf 8560081965106489327636) (lf 12953460909) (lf 12953460909)) (lf 53332690051105) (lf 141303956119745)) (node (node (lf 14295408787) (lf 9298185932829023305780) (lf 14295408787) (lf 14295408787)) (node (lf 68723570810925) (lf 129753110380576) (lf 68723570810925) (lf 68723570810925)) (lf 132506789388489) (lf 3178845)) (node (node (lf 52229017165851) (lf 6936696424625011425292) (lf 52229017165851) (lf 52229017165851)) (node (lf 9445602264933327044768) (lf 129757271130206) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1153054011597586608) (lf 1144001176099864606)) (node (node (lf 1892519) (lf 90169483231246) (lf 1892519) (lf 1892519)) (lf 1744981) (lf 139105067180221) (lf 963877535526600768))) (node (node (node (lf 1237127) (lf 6862999537914772619308) (lf 1237127) (lf 1237127)) (node (lf 516153) (lf 8707601877799440515098) (lf 516153) (lf 516153)) (lf 6913040483) (lf 3408153)) (node (node (lf 10671546503) (lf 9371954901322555981888) (lf 10671546503) (lf 10671546503)) (node (lf 16980091053) (lf 7305703376888051138596) (lf 16980091053) (lf 16980091053)) (lf 68726792429613) (lf 3285391)) (node (node (lf 105014032031887) (lf 127552744914956) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486430125394151096454) (lf 8781641067768174051376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389566517) (lf 878300895061114926)) (node (node (lf 26941055082509) (lf 129751902421006) (lf 26941055082509) (lf 26941055082509)) (lf 122060220809414) (lf 9445872510601273245884) (lf 1026930679290298440))) (node (node (node (lf 1206988890263601156) (lf 8265105209906579554348) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8120705081) (lf 122056126218266) (lf 8120705081) (lf 8120705081)) (lf 1062977070778040484) (lf 3506487)) (node (node (lf 1269787) (lf 1080987070099095636) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 8707863092075386617892) (lf 17114341567) (lf 17114341567)) (lf 8855504637150434525356) (lf 3416479)) (node (node (lf 6509830169) (lf 120955675049996) (lf 6509830169) (lf 6509830169)) (node (lf 1679499) (lf 129757136912476) (lf 1679499) (lf 1679499)) (lf 13872528070710125199416) (lf 1144021519413788718)) (node (node (lf 846773498580074636) (lf 120955809267726) (lf 846773498580074636) (lf 846773498580074636)) (lf 9224371956933029675162) (lf 1153061709118554302) (lf 1135024766928781398))) (node (node (node (lf 401441) (lf 8265042160611307880494) (lf 401441) (lf 401441)) (node (lf 138001528610971) (lf 103364830920736) (lf 138001528610971) (lf 138001528610971)) (lf 1071984270166999238) (lf 3260741)) (node (node (lf 10805747853) (lf 78074720927756) (lf 10805747853) (lf 10805747853)) (node (lf 96718788228420168508112928) (lf 1540156) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 9372022478413690945710) (lf 1144021517937393688)) (node (node (lf 1351717) (lf 8117234003248553295886) (lf 1351717) (lf 1351717)) (lf 7449731143) (lf 16980599003) (lf 864793392365174842)) (node (node (lf 855780697969049742) (lf 6493992585651732906004) (lf 855780697969049742) (lf 855780697969049742)) (lf 53332690001951) (lf 141304359002353) (lf 1117018065000661092)))) (node (node (node (node (lf 1597579) (lf 1080969473886257176) (lf 1597579) (lf 1597579)) (node (lf 1080969475564880044) (lf 9445624759837960749076) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6510321697) (lf 9482770506747171569856)) (node (node (lf 117110136316053) (lf 9150449853951027707962) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107373) (lf 9445732852826087604256) (lf 12685107373) (lf 12685107373)) (lf 136905372803273) (lf 3293533)) (node (node (lf 86441664369572614550765582) (lf 6936714439023520940044) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1859779) (lf 8707709976285125509168) (lf 1859779) (lf 1859779)) (lf 2007251) (lf 878304193461829676)) (node (node (lf 1450151) (lf 90169483231246) (lf 1450151) (lf 1450151)) (lf 12544308438262509879316) (lf 141304224719037) (lf 1035935129564659776))) (node (node (node (lf 11208351879) (lf 9297969755648862617644) (lf 11208351879) (lf 11208351879)) (node (lf 1396149973103722518) (lf 1261594) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 8634112179769926238370) (lf 3277083)) (node (node (lf 1253401) (lf 1144046259633373248) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 8707709969688055742500) (lf 4362592303) (lf 4362592303)) (lf 1639378441399468076) (lf 3539315)) (node (node (lf 8191075032088930599054) (lf 6936768482219049484300) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 598087) (lf 8781713125362212110384) (lf 598087) (lf 598087)) (lf 16712114405) (lf 900827139535339566)) (node (node (lf 59926672416781) (lf 96766553096206) (lf 59926672416781) (lf 59926672416781)) (lf 6376104027) (lf 14093889002893577273406) (lf 1135017070347386952))) (node (node (node (lf 783713206178758790) (lf 9298167914032467279916) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416622745) (lf 9445777885523826507802) (lf 12416622745) (lf 12416622745)) (lf 1892455) (lf 3440955)) (node (node (lf 12550660251) (lf 1135039062526099552) (lf 12550660251) (lf 12550660251)) (node (lf 12819226783) (lf 9445795905419894161444) (lf 12819226783) (lf 12819226783)) (lf 1957999) (lf 3383707)) (node (node (lf 12953329823) (lf 130851279847436) (lf 12953329823) (lf 12953329823)) (node (lf 1794243) (lf 129757942218856) (lf 1794243) (lf 1794243)) (lf 141303956283625) (lf 878307492533633076)) (node (node (lf 8707709976289488437388) (lf 140747018862606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1567320846489067610) (lf 2105473) (lf 1035951072684589152))) (node (node (node (lf 14161191059) (lf 7084387492795500675124) (lf 14161191059) (lf 14161191059)) (node (lf 137451571470490) (lf 122056528871456) (lf 137451571470490) (lf 137451571470490)) (lf 1071983720075411622) (lf 3211591)) (node (node (lf 14832377997) (lf 8781289767206029213708) (lf 14832377997) (lf 14832377997)) (node (lf 141300197744801) (lf 130854501072956) (lf 141300197744801) (lf 141300197744801)) (lf 141303419363561) (lf 878304192522305566)) (node (node (lf 12148056227) (lf 84671925010446) (lf 12148056227) (lf 12148056227)) (lf 13893165199) (lf 16846119099) (lf 963877535123947578)) (node (node (lf 8781505959783715618958) (lf 9445471637450629873684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 140202833862815) (lf 141304358969537) (lf 1117019164512288870)))) (node (node (node (node (lf 873787397950750854) (lf 8264916051025648255006) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11363716799950966136852) (lf 140747421515796) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 123710025212065) (lf 3318163)) (node (node (lf 2080579607) (lf 1135039059975962682) (lf 2080579607) (lf 2080579607)) (node (lf 12953559221) (lf 108862657576996) (lf 12953559221) (lf 12953559221)) (lf 1925227) (lf 3359079)) (node (node (lf 122606352326811) (lf 8707601870102859120652) (lf 122606352326811) (lf 122606352326811)) (node (lf 178127595175940) (lf 8560181059691454447664) (lf 178127595175940) (lf 178127595175940)) (lf 137455329886418) (lf 963877534184423468)) (node (node (lf 1515685) (lf 9445471634152094990350) (lf 1515685) (lf 1515685)) (lf 1098999269653364884) (lf 139104664527037) (lf 1116999922857476160))) (node (node (node (lf 1646745) (lf 9297996777246626889772) (lf 1646745) (lf 1646745)) (node (lf 1564839) (lf 140747824168986) (lf 1564839) (lf 1564839)) (lf 59930430971941) (lf 3440943)) (node (node (lf 1261038684137005078) (lf 8412724213885960978504) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4228341791) (lf 120957285662756) (lf 4228341791) (lf 4228341791)) (lf 139104396091597) (lf 3424633)) (node (node (lf 8191210140077751713934) (lf 8707655913298387664908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15638012103) (lf 122059079008326) (lf 15638012103) (lf 15638012103)) (lf 16980549845) (lf 1026927929101942830)) (node (node (lf 59927477723149) (lf 8707655914397899292686) (lf 59927477723149) (lf 59927477723149)) (lf 14832853203) (lf 141304358985951) (lf 1035944475614822484))) (node (node (node (lf 7600842271574514024582) (lf 9298276000423524368428) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16711688377) (lf 6936714450018637217824) (lf 16711688377) (lf 16711688377)) (lf 13208364209916567371814) (lf 3375425)) (node (node (lf 8043618172539877081226) (lf 9372081019704308629600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 70922862567473) (lf 1441840) (lf 70922862567473) (lf 70922862567473)) (lf 140203907735783) (lf 3539327)) (node (node (lf 12953329817) (lf 9445732841830971326476) (lf 12953329817) (lf 12953329817)) (node (lf 1925259) (lf 9445804943405474496604) (lf 1925259) (lf 1925259)) (lf 136905574121656) (lf 1008905281906409524)) (node (node (lf 91277957943850287122137102) (lf 8707908115977032499214) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 123709890928845) (lf 70927023808609) (lf 1117015865977405536))) (node (node (node (lf 945840594210685075) (lf 8265006135112823734324) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 35738222026797) (lf 140748226822176) (lf 35738222026797) (lf 35738222026797)) (lf 66527500755017) (lf 3211601)) (node (node (lf 14832607373) (lf 81373255860236) (lf 14832607373) (lf 14832607373)) (node (lf 141300197728433) (lf 129755660517446) (lf 141300197728433) (lf 141300197728433)) (lf 132507057856689) (lf 963857191004717086)) (node (node (lf 15369412773) (lf 9445426598155821203470) (lf 15369412773) (lf 15369412773)) (lf 794697) (lf 70926889361469) (lf 131953878720570)) (node (node (lf 3288719405) (lf 120956211920916) (lf 3288719405) (lf 3288719405)) (lf 8265145767599913156766) (lf 141304224751857) (lf 136355549569144)))) (node (node (node (node (lf 172037) (lf 9371846796239801221150) (lf 172037) (lf 172037)) (node (lf 846777897163456660) (lf 87971265249306) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709958095008) (lf 3178765)) (node (node (lf 10268893319) (lf 1080981571198697536) (lf 10268893319) (lf 10268893319)) (node (lf 16980123837) (lf 127554355527716) (lf 16980123837) (lf 16980123837)) (lf 16846266603) (lf 3309929)) (node (node (lf 122606352326799) (lf 108861046964236) (lf 122606352326799) (lf 122606352326799)) (node (lf 12027664488512367419398) (lf 129754184122416) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 8121131093) (lf 131954482970668)) (node (node (lf 1908921) (lf 1163278) (lf 1908921) (lf 1908921)) (lf 1540282755446259734) (lf 9445872513900345131196) (lf 1144021520621748288))) (node (node (node (lf 1155211) (lf 9298023798844391161900) (lf 1155211) (lf 1155211)) (node (lf 4362543157) (lf 8560081968405024210970) (lf 4362543157) (lf 4362543157)) (lf 130307497681061) (lf 3522869)) (node (node (lf 10805780629) (lf 9371981927318366765128) (lf 10805780629) (lf 10805780629)) (node (lf 8523341855) (lf 8191345250811324891172) (lf 8523341855) (lf 8523341855)) (lf 139104127590573) (lf 3539321)) (node (node (lf 4362346527) (lf 8191246158425383026700) (lf 4362346527) (lf 4362346527)) (node (lf 1695949) (lf 140750776959046) (lf 1695949) (lf 1695949)) (lf 16443416757) (lf 1116988374428614702)) (node (node (lf 130304007577741) (lf 8781496933888400261134) (lf 130304007577741) (lf 130304007577741)) (lf 16846151899) (lf 140204578824415) (lf 1144030866671910996))) (node (node (node (lf 401423) (lf 8264979110216524578862) (lf 401423) (lf 401423)) (node (lf 1531963) (lf 8560027928508030550048) (lf 1531963) (lf 1531963)) (lf 131407277777095) (lf 3547567)) (node (node (lf 10403094669) (lf 78074720927756) (lf 10403094669) (lf 10403094669)) (node (lf 96718788228421268288241712) (lf 129754184122416) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 140203773452463) (lf 1008913529116033048)) (node (node (lf 1008911880453079192) (lf 81373390077966) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 15906480269) (lf 8389615675) (lf 131954483036212)) (node (node (lf 131404458762415) (lf 87970862596116) (lf 131404458762415) (lf 131404458762415)) (lf 16980353237) (lf 70926889590849) (lf 1144037463741677664))) (node (node (node (lf 10182981059645083369476) (lf 9298023803242437673012) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723570860077) (lf 8781442900588476366880) (lf 68723570860077) (lf 68723570860077)) (lf 16175145191) (lf 3359063)) (node (node (lf 990895282450497676) (lf 6493947545257412608012) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7121298999747529801888) (lf 1949806) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9445818464107210014896) (lf 1035935127282958366)) (node (node (lf 6912598055) (lf 87970459942926) (lf 6912598055) (lf 6912598055)) (lf 14698602707) (lf 141304224768237) (lf 1135014320964337722)) (node (node (lf 132503030849709) (lf 7305703368091958116372) (lf 132503030849709) (lf 132503030849709)) (lf 9371950412022486253726) (lf 141304224686273) (lf 1135043454868357240))))) (node (node (node (node (node (lf 1597575) (lf 1144052856904466556) (lf 1597575) (lf 1597575)) (node (lf 16174686381) (lf 8781442893991406600212) (lf 16174686381) (lf 16174686381)) (lf 8657838175) (lf 141303419248833)) (node (node (lf 117110136283283) (lf 1135039059573309492) (lf 117110136283283) (lf 117110136283283)) (node (lf 11658900736126696718380) (lf 140748226822176) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 16175145189) (lf 3195229)) (node (node (lf 52229017165839) (lf 9445453618654073847820) (lf 52229017165839) (lf 52229017165839)) (node (lf 9445602263833815416992) (lf 130856782774366) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1666398940121808978) (lf 1144021518340046878)) (node (node (lf 15503515811) (lf 6493992582353198022670) (lf 15503515811) (lf 15503515811)) (lf 6241820755) (lf 139105067049149) (lf 1008911878976176192))) (node (node (node (lf 1368199) (lf 7084360466799689891884) (lf 1368199) (lf 1368199)) (node (lf 466967) (lf 9445471640749164757018) (lf 466967) (lf 466967)) (lf 15504023779) (lf 3424537)) (node (node (lf 14429708439) (lf 9298185939426093072448) (lf 14429708439) (lf 14429708439)) (node (lf 9298023808194401697964) (lf 96768029491236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1639378441399517284) (lf 3482023)) (node (node (lf 122606218076303) (lf 129751768203276) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466154191170060422) (lf 8560289146082511536176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7852564533) (lf 878304193596047406)) (node (node (lf 59926672416805) (lf 130851414065166) (lf 59926672416805) (lf 59926672416805)) (lf 122060220809366) (lf 2089087) (lf 1035937878545055816))) (node (node (node (lf 112161729912970) (lf 1080981569856520236) (lf 112161729912970) (lf 112161729912970)) (node (lf 8120639513) (lf 127553684439066) (lf 8120639513) (lf 8120639513)) (lf 1099005867797004452) (lf 3522871)) (node (node (lf 10404368998033136959498) (lf 9298167936022699835476) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819325103) (lf 8781650068370359042084) (lf 12819325103) (lf 12819325103)) (lf 9298240007368015970476) (lf 3441021)) (node (node (lf 53330676293657) (lf 122055186694156) (lf 53330676293657) (lf 53330676293657)) (node (lf 1695939) (lf 130856648556636) (lf 1695939) (lf 1695939)) (lf 1693423836756607032) (lf 837768496066019380)) (node (node (lf 1062952877965025444) (lf 122055320911886) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1810525) (lf 1153061709118423230) (lf 1144031962425442390))) (node (node (node (lf 1812111379) (lf 9371846805035894243374) (lf 1812111379) (lf 1812111379)) (node (lf 104466222637210) (lf 108862389141536) (lf 104466222637210) (lf 104466222637210)) (lf 1071984270166999206) (lf 3293509)) (node (node (lf 12684894357) (lf 8190993956846249820172) (lf 12684894357) (lf 12684894357)) (node (lf 106115691421857) (lf 122058407919676) (lf 106115691421857) (lf 106115691421857)) (lf 132507192107241) (lf 878296495940796446)) (node (node (lf 55528894341157) (lf 8559955861018387841038) (lf 55528894341157) (lf 55528894341157)) (lf 5302181903) (lf 16980598971) (lf 878307492936286266)) (node (node (lf 1071961176731410598) (lf 90169885884436) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 69825498701855) (lf 141304359002337) (lf 1135032463510175844)))) (node (node (node (node (lf 1335443) (lf 9371846792941266337816) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 120956211920916) (lf 1482805) (lf 1482805)) (lf 70925010313249) (lf 9482770506746634698944)) (node (node (lf 14295670933) (lf 9298023806540972556346) (lf 14295670933) (lf 14295670933)) (node (lf 139100906021037) (lf 8707908125872637149216) (lf 139100906021037) (lf 139100906021037)) (lf 16712081641) (lf 3342685)) (node (node (lf 88521357615255) (lf 90169349013516) (lf 88521357615255) (lf 88521357615255)) (node (lf 6778691657) (lf 108863462883376) (lf 6778691657) (lf 6778691657)) (lf 2056419) (lf 878307491996762156)) (node (node (lf 1908903) (lf 8117306060842591354894) (lf 1908903) (lf 1908903)) (lf 134155184283858) (lf 141304224653533) (lf 131954281373760))) (node (node (node (lf 13355835527) (lf 7084387488397454164012) (lf 13355835527) (lf 13355835527)) (node (lf 1564857) (lf 120956614574106) (lf 1564857) (lf 1564857)) (lf 1876069) (lf 3326235)) (node (node (lf 1261025489527685140) (lf 8412670170690432434248) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362592287) (lf 8117459195324550135844) (lf 4362592287) (lf 4362592287)) (lf 139104396091621) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 7305703363693911605260) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047028807) (lf 127555966140476) (lf 7047028807) (lf 7047028807)) (lf 16712114389) (lf 954870335063883822)) (node (node (lf 33538124849165) (lf 8117360104038119899150) (lf 33538124849165) (lf 33538124849165)) (lf 6241869851) (lf 14093889002892771967038) (lf 1144024265844047944))) (node (node (node (lf 927828394254614662) (lf 9371954890327439704108) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16711622837) (lf 9445804907121590779930) (lf 16711622837) (lf 16711622837)) (lf 57731273482279) (lf 3522875)) (node (node (lf 14698143899) (lf 1144046261780856928) (lf 14698143899) (lf 14698143899)) (node (lf 17114325167) (lf 9445804912619148918820) (lf 17114325167) (lf 17114325167)) (lf 69826438291503) (lf 3408255)) (node (node (lf 15100813471) (lf 140746884644876) (lf 15100813471) (lf 15100813471)) (node (lf 1925315) (lf 8781650099156684619868) (lf 1925315) (lf 1925315)) (lf 141303956185273) (lf 900827139937992756)) (node (node (lf 1433647) (lf 8781641049076476379150) (lf 1433647) (lf 1433647)) (lf 1567320846287716436) (lf 70927023841401) (lf 131956428857440))) (node (node (node (lf 10403111059) (lf 8264979113515059462196) (lf 10403111059) (lf 10403111059)) (node (lf 137451705688218) (lf 127554087092256) (lf 137451705688218) (lf 137451705688218)) (lf 1908841) (lf 3162443)) (node (node (lf 14832607393) (lf 9445372553860781031436) (lf 14832607393) (lf 14832607393)) (node (lf 106115557171377) (lf 140750105870396) (lf 106115557171377) (lf 106115557171377)) (lf 132507192074417) (lf 878307491057238046)) (node (node (lf 15369281699) (lf 6493947546356924235790) (lf 15369281699) (lf 15369281699)) (lf 16040845519) (lf 9372081034554964132026) (lf 1008913531397734458)) (node (node (lf 1071961176664227982) (lf 96766955749396) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 140202699612375) (lf 141304358904033) (lf 1135033563021803622)))) (node (node (node (node (lf 2483134469) (lf 9371720695450234617886) (lf 2483134469) (lf 2483134469)) (node (lf 11363716797751741415444) (lf 8781650059574266019860) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 141302345490593) (lf 3514795)) (node (node (lf 5838675991) (lf 8265042170506912530496) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472885) (lf 1343524) (lf 139101174472885) (lf 139101174472885)) (lf 7449976939) (lf 3424615)) (node (node (lf 88521357582479) (lf 9445471633052583362572) (lf 88521357582479) (lf 88521357582479)) (node (lf 178127595274244) (lf 8707755012281399296048) (lf 178127595274244) (lf 178127595274244)) (lf 2007157) (lf 1008913530458210348)) (node (node (lf 1908901) (lf 96766553096206) (lf 1908901) (lf 1908901)) (lf 134155184283796) (lf 139104664395965) (lf 1135012668542779456))) (node (node (node (lf 13423018118) (lf 8265006130714777223212) (lf 13423018118) (lf 13423018118)) (node (lf 1564823) (lf 7305703371390492999706) (lf 1564823) (lf 1564823)) (lf 7047258149) (lf 3391797)) (node (node (lf 1261038684137005076) (lf 9371954905720602493000) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8523341883) (lf 122056797306916) (lf 8523341883) (lf 8523341883)) (lf 139104396091565) (lf 3449251)) (node (node (lf 1318945) (lf 8781442889593360089100) (lf 1318945) (lf 1318945)) (node (lf 15570903238) (lf 127556637229126) (lf 15570903238) (lf 15570903238)) (lf 16980549813) (lf 1035935128356700206)) (node (node (lf 97318390243469) (lf 8781442890692871716878) (lf 97318390243469) (lf 97318390243469)) (lf 16846135515) (lf 141304358887647) (lf 131955624009812))) (node (node (node (lf 2214715405) (lf 9372062976718496792620) (lf 2214715405) (lf 2214715405)) (node (lf 1515673) (lf 7305649331493499338784) (lf 1515673) (lf 1515673)) (lf 13208337187768711561254) (lf 3408193)) (node (node (lf 10805797013) (lf 1135039062794535012) (lf 10805797013) (lf 10805797013)) (node (lf 70922862567457) (lf 120958090969136) (lf 70922862567457) (lf 70922862567457)) (lf 132507192058031) (lf 878296495538143256)) (node (node (lf 15100813465) (lf 8707908114877520871436) (lf 15100813465) (lf 15100813465)) (lf 8634058124478226382986) (lf 140754200363192) (lf 1008913530995081268)) (node (node (lf 97318524477583) (lf 8781695092272004923406) (lf 97318524477583) (lf 97318524477583)) (lf 139103322218709) (lf 70927023808577) (lf 1135030260728823904))) (node (node (node (lf 1220629) (lf 8412580087702768582708) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 96767761055776) (lf 68723839311931) (lf 68723839311931)) (lf 66527500738633) (lf 3244369)) (node (node (lf 990879889287708812) (lf 8191020978444014092300) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 141300197728417) (lf 1802332) (lf 141300197728417) (lf 141300197728417)) (lf 141303419347121) (lf 1008893187278503966)) (node (node (lf 125906229502117) (lf 87970459942926) (lf 125906229502117) (lf 125906229502117)) (lf 184724396556360) (lf 68726792364093) (lf 131954483085370)) (node (node (lf 4362477615) (lf 122055723565076) (lf 4362477615) (lf 4362477615)) (lf 9371954918371161194654) (lf 141304224751841) (lf 138554572365948)))) (node (node (node (node (lf 303109) (lf 1080980469405351966) (lf 303109) (lf 303109)) (node (lf 1098981675520925860) (lf 87971265249306) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1153045214564941984) (lf 3326221)) (node (node (lf 14429659287) (lf 1080987068756918336) (lf 14429659287) (lf 14429659287)) (node (lf 12685058221) (lf 129753378816036) (lf 12685058221) (lf 12685058221)) (lf 16040943843) (lf 3178861)) (node (node (lf 122608365609119) (lf 1146892) (lf 122608365609119) (lf 122608365609119)) (node (lf 12027736546106405347334) (lf 130853695766576) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 8121131061) (lf 1116999921515298860)) (node (node (lf 1044936280432230564) (lf 120955809267726) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 122609976631495) (lf 9445872513900345000124) (lf 954873085252239432))) (node (node (node (lf 1171595) (lf 9371810775139363586092) (lf 1171595) (lf 1171595)) (node (lf 3825639449) (lf 8781442897289941483546) (lf 3825639449) (lf 3825639449)) (lf 134706081112293) (lf 3359031)) (node (node (lf 12416393365) (lf 1144046260170244168) (lf 12416393365) (lf 12416393365)) (node (lf 12953575611) (lf 8560280132286187012132) (lf 12953575611) (lf 12953575611)) (lf 139104127393965) (lf 3187075)) (node (node (lf 6509830175) (lf 8560181039900245147660) (lf 6509830175) (lf 6509830175)) (node (lf 1679555) (lf 9445723866517553774662) (lf 1679555) (lf 1679555)) (lf 9298276040562678857908) (lf 1116999921649516590)) (node (node (lf 130304812884133) (lf 108861181181966) (lf 130304812884133) (lf 130304812884133)) (lf 14967070875) (lf 140204578824383) (lf 1008923973604081750))) (node (node (node (lf 3288604685) (lf 9150422825756193669166) (lf 3288604685) (lf 3288604685)) (node (lf 1414197357364871227) (lf 8707601881097975398432) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 128108608413863) (lf 3178821)) (node (node (lf 12684845197) (lf 6493893502061884063756) (lf 12684845197) (lf 12684845197)) (node (lf 96718788228421268288241696) (lf 130853695766576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9372026984762366017742) (lf 131954482806808)) (node (node (lf 11208532131) (lf 6493920524759159963662) (lf 11208532131) (lf 11208532131)) (lf 778319) (lf 8523833403) (lf 1116999922052169780)) (node (node (lf 131403519221903) (lf 87970862596116) (lf 131403519221903) (lf 131403519221903)) (lf 9298167940976811344076) (lf 70926889394241) (lf 1035953265466703883))) (node (node (node (lf 10182981059645284720644) (lf 8265042163909842763828) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 35738221977645) (lf 8707755003485306273824) (lf 35738221977645) (lf 35738221977645)) (lf 136904835915977) (lf 3408215)) (node (node (lf 990895282853150860) (lf 8191048000041778364428) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9445602264933595545776) (lf 122060555403356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1085498367919587504) (lf 131954482855966)) (node (node (lf 1368227) (lf 8560009904213916385294) (lf 1368227) (lf 1368227)) (lf 14430134419) (lf 141304224768221) (lf 1144021520219095098)) (node (node (lf 12953460911) (lf 96766955749396) (lf 12953460911) (lf 12953460911)) (lf 1843297) (lf 141304224555201) (lf 1135043458626453624))))))
set_option maxRecDepth 524288 in
private def p20278 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29400a4c5780ce031a619c62b0d89301632f83af0c892e061b78b80977f0d4426f4b8d85f605725adc15f00291b161c583168d8716dc30740c9875e019c06446c188a20c7a35fc1df17211ade1b583228d5f0db4017805488bb117419246ad831a066411c46ab86da00bc02744d980462e321f7c4d907dd014e1b980528d27147c5df465d86de30ca329c03b180906de01e81b6819300ec06440c78076031a022c2ab16b500e601c804488270dbc209464f8cba193a320c6b70c81194632986508c5f194c317466f8d8219ba340c6930d011a6e36286aa8ce71b14361464b8d8a192a338c6af0d35191635f86448a0f1ab4283433b8ce60cea337c67106751916337833a845b191411646438c8608b2320c64104593156020803f02591fde1bf87f697df09645f747418be21d0206ac04101a90ca61848328809b00fc0264b6d807e2db202ac03f00a92d761848b5c90170914405438386160e0a5b0c52716c10c9e184832686470c24191442d861a10b2027c03f009d011e01e8046805b0dcc0164be98bea2fa25d3c489174d314e1b58356989b0edc6264c518226043c11c46a183ae08e2013c025004e08e2254c3150d4212a2028c577079900b601f802d03c20142627c121047131361da85149897067411c4c49842201f2323c22d0cba191a617c60f185e1842623c00f0121311612882fc98870c2c1ab46a58f121e742ea87948d171a2c352866498830e2c4b14c3f812203f2029c03f00a5134e164826a80a7013c029800709a51a5e35b86968d571aac2834c3d81361a8a61dc6870ce930e629f8514986f06040f34c35814e0ea2315c62b0d7e197a354c0231721127e1ab84a1093e145233dc6a90cf530ce2e083f889a7134c1ab4c318b6e138a617c52b0b4530b62b3826898570c3428a4c2984a60bf2613c4030799309605f8238984702f401b46878d821a1a209c3b30b6e104c1fc4c1f807a307a610c03f183f008c0274acb886610dc5654c1d8c2a0c52316c6a50c5916062c0858d0a291a361fd868c976b0bb417c8238975b2d0c2068a82900b16dc30446a3806e095c0614691822e046c11c43fb8d221a8a1fbc3fb06920fda3fec9c700b2251a3fbc0a3074d1fce1658bb48fa7022412682208f371ff43e987970b9e1e6a3e9c5d70bba20123c9c7f70fe504c63c98131175a1f4a60dc6610ce930661648266982f012c4cb4c15807a00fc609c9971823016448c4c0f84b62dfa606c48f180d302e16285f106091b360b981c88d971b343654c0980c2237a3c9c1310f25301e12c8550980b0ec408480c6980708dc1824c0182b20c0a330c6c10cc119a62498b9e8c3f187c329866897ff00fc5e446398d6e18e25fec07904291926366864897f70b340f2447d88fa2fe258ac32d16292fe60c2846897ef195c16d4bf185822fc25fac43b0a292fce15284c497e306040ff81e497df12242a84bed83ea24625f5c533095e166a5dfc241177d07be16784db030207ba5f4c2590a56123c2a84be7891e2eea5f2c2cf09c12f6e3e787f30bc21e3a5e0c53317811d0612882c504160bfa268c74109a12f562488036979714745ba85490cfb2f6c33e474197962f5231ec5dd0e81186630c863c97c715842e14be18d8a19ea5efcbcd01652f7629b822097b71b3435847f78fee17743c74bd98ad609ba5ebc4b70b412f563cd85e10fb52f4e32c86b58d6e1ad25e8c5330b3d2f3e05a8bcd8c2e1aea5e5c5d50bae1e1a5e4c4db03d12f1e2b0859c978b09241104bc3896e072a5e0c4af0b392efe2a48213177b18dc359413182621f5c2ee87868263176c2f08796825b04b411b81308d4f14dc2cf465b8c32196a34cc6a70d312eee298824f0aa11aa636286248c37186c3548506977318dc3124bb78cae18de3628636976b15ac2e3463f8c3618fc11646958d9a1a52235c18909ae11aa313c6270d6e1962314c0ab0471185e30b8628976715ac28a480195222b740d989188ffb1ff440085d30f252ec60da8ad0975f0acc12fc55d04bd2eb62ef87fc97571b3433e41eb8ac217120f4c1e9046a07aa310c07b0cca169635286208b43169428485a09753159c1364ba78a5a2e5a225c5350b4511160c3842908cd0c1e222850b08950c0e183822f06052e9629c84428d3b20dc2eb884e8c2b199c23c86150d392e8e01e81c106ba011a350c6a10cc71abc3314ba1846a0bfa31ac2550aad07560ea822d0c6a1adc320432586120c925cfc2590aad134640087d30bb21e4a1f7c4d106ae0df41f78569072f0e9c11b85c687230e442868396973b1424288838e836f06dc0234b9b81422dc25ccc18508d52e5e12c8554972b096c2ab4b9384b615525c8c03f00a12e3e05383f105a20e9c28885c6971b00fc0278051006e029c166825716e12e2e21984a897131a943454b878872007c18a4b8589320d5a319c6670d2218ca5c1c3bb0a292e061df835696ff14ac2a94b7d84ae067a335c6bf0cd52dce168856116e52dee05d823896f31afc3154b77844e08a416f4b7586f20e6a5b9c3ed0bce171a5b8c18504712dbe165856b04d52db61b9805496d705bc00a4b6989ba2d9e0c4846c96cb06142334b63830a120c190846896c308f40b3827f04252d7e04f83a690bf0aac156885e96bb00c41944b5b847a09cc16e4b59884a11525abc16b0029202e11e82431015) (ReplayFast.packedGroup 6 0x9ba6a2c5090a1e111a6a1cd41065131a63488c689a83029c11c4d3b819a0a9a69ac5911959346e1248d1a92af008c01f89570d59349e29984468187026c06140b3847e02ca619c01d186532f61238cbc996714646594c5f803e317a662c2411a6920be138882e954706b45514bb1835a2ec2630c249198900c60188c608d8b00743624cc986ba34ea658c2411a4d0d9e1588cb0863f0d9c18f4a45856e2912663c2411991303e15b8cc6955b17dc607424d849a2ab23e9c5370fa52fbe2968bee862b306c18a4d3f858207b25f2c53b08852d965f284de884f109c23d8b6498ef0d8463b8d3d98360dda69dc1c3008d34e616681e69a6f096c2a94c1d88a23072615c30b185507060e084c898fb14bc603428f851e31f269acd27177a326a5adc30900662d6a2bdc55d0af534ce12389d49a3b0adc68e4d31827a32da697c0a7026934b616381e499a314bc6684d2b8a4a0852694c48f173d349e28f82129a4b14dc10f4b7f8bf209545bf4d23809625da632ca9318ca246a67fc51f19fd09862ae82609a430b3c2e44cb18ba62ffe2ad85ac8ef70b1c27147658d9616aa3a3c7650e8e0a043bd473d8c4e02ba394c519196118f63c9879b17fe1ca431e873c948b157c2d64107820e291241ac4eb1069088e125853b02ea088a68fcad503522b9268ec55f07ce16b268dc2c30601093e12782209507093c298821e8207040c4be8105138d040e08481031505346601e891f007e30f602c899c8deb0f8c1f386f4817f0c241858cf8814b0b3401b80a5187a02fc0c082389a2f095c11c4d1585320c0a689c337006d165e2cb85149a230eec1f94d0f869e1392002c005088a0c92686c02906490ffe05683ff02b9342e0118199031a1a440264d0984960872683c06901720242682c441087a1452681c14f0d5532961a08ca4994f0d846368c1b194d191e15a86469a030b040f343bf877e0e7c0398382996b16442614227847e32d205bc09916e902be05b8227015d33fe1208546991b00c46464cfd8d7a152267dcc4702f10e361bc838c98a70c24629425384a60c0267cc09f07512ce65de821681930d9c06449d58a3a151a4c9c3ed05a217224c8c9d5132210cc4c949d5886e10e44ea4935848e02543204835837232ba417c1a917622b72416caab1269209e1968b38904b209441e882d04e620d2412c825105e09ec413482584ee0a04412439b87ca0e6a67bc09917952ab60468aac99eb0c6c59b41d582fa0752679c43306660c52319c4e9195d031e31580c682d318cc0b44cf188763132586c0a300292ab629e822291b3017446c48eb955a24d402e88ea955b018c02c89b4954706d40d98aa295572ab458681af15552ab60d481a5155933be0d1891492af028400a4913922610e44ab4ced80c626ca30cc9c900ba2c6a283c6190a0d33ae00e831299d306b40d381ab1219339e1a8834109d2130264dc51f1935339630c86c89893019c6244ce3892e0d84322466f875a0d7c337431f80420c7a052c0a5013600da670c56709a5337e01b818116f93376179820c863b047c08c86ac8193008418e407d819201f413d83ce99b715dc1e74c57875e315a66cc37318411a3e34583ce8ca31944347462f8c5e1a3a66bc3130d160f2a66ac10f0d5932561ae8c9499a70dcc3544bb980461afa059c217177202ca2e1c5c90b8608bc284855299a3124c5cb44cb8a36150a261c4c30686132a2b1c5630aca0d5a667c2bb0b5533362388b5888bb0cd4014845c99971844307852b172d332628f8548998f157c1304cc582b20a541804c79805e31e2661c55b0b553306291824305022ff265fc5e5059e136c0f54cbd8a3a02c45e6854699770ac416f43978a1214341f58396997313542e44cb7855e0b7a3e9c2a30fa532d603c80b089a703342694cb3855e32c62ee82450a8e2f4c16f4caf8932131a656c5610b8d309e1d68c2699570ecc1b78356995310041bb4ca788160dda652c3510989316e1b78c5a98cb06cc575411d823a319224fc309093d328e24c84e2993f14ec64f4ca18ace09aa350c6a1025304a40274317803e10e418b4c9f82ee087a64ecc1f059a1aa224fc36b093d13661b6802909b110161c58c6d0d16101264dc2410a89326621984a897c3019c5f04c978ad60b2c2e24c6d803a31b264ac1bd008d30f661e80369897063c62544d98646136419246a1809e1a845c84c85990a00e2631c1e103c608e2095c129025608e2350c2cd0d4110162028c62992701b4627c39f07052f8608283b1018d1b061b9804e86cb0d943604125824a313a1cdc37907360e345f0867e99230b2c2b58268991f0e841c14c8b8612322a646c03304712e060208b8088bb0dac22e4c8b8932314a641c5311905322608e83711841321e1b9802d0d22308235fc3730d7d321630f8314893b313428a849d06ad317e1b28c5e9907093c2a94c818782145263fc3590982310e2c98583189a310c28a4c7d858e30b263dc373183d31e61b68b9098ef0cbc6374c758b121452639c35918e3163c2604c6f886e0c52636c38b062531ae165856b0b952fd621f8bf498d3013c01582388c5b13d4223433b8c5a0cea633c42f098931961b883f898c70eb41e54b7b81822dea630c3a30155317e21b832f062a114432f866b063d317629a859e986730cc62b4c5b8b6e0fca62cc2390142)) (q (ReplayFast.packedGroup 6 0x278e0158cda92af02543238cfc9177095429686050aa51f7e2ee8d70842f08fc03c82168d4306bc568409d81360274027469f880e10045a4467180b226b224dcb4b08162d0a216c49b085919be5c882cd009d009e1258d65004e01ba2cbc3590b1e18ca051c37f014601d22bdc52f0aa50d0e1a18341058a0afc2b7454f86de30c224ec49906b232aa23cc02b0c2910fe3ae82730eed0d96140827710e10d6e1ac8c8a83bf077c1b9849909d6138219dc5250af5076e21f849c83af184c307854f0b7608e2000cc99166600041b2869e824f10fc678402b8322049c5dc833b01ca36840158aa1024e0cec0728da100562c945dc81990d422c2c5c386630cee2c12015c33b03b6066c592830714d6049c079895717722e64015849703ae2a745288a9b152a10cc6ad84510cea1f7c33741d7957e296c5578abd086611440eb41db964a2a7c0cd819912ae2c943508a6083af11e46ad86710ced00ae1b8802b03b5049e0c88bb903ae0d6c0938aa086b706444ab819b065a0ccc55841278322075c4f18b2503ae049c6448c7701da03641ad83611536125c6b7865f1a92288a1adc9eb158a28946cc8ac08677075c2cb890e824f31dc0eb819b15f606444f1802306760dc40938c1f0202007455c8c990342011c1ad88ba8677125c1b08ab714b2101419d8ab501c2288a0ebcaf518ee2bf40eb80231ab206640fd8047067a31a257ecd0b15eb2bd45dc8afc960b29cc6ad8b0695eb368463b8afb14d72e1c33186770cbe0d846938377034206c4023835b14d6103457b4a6b94ca29ac06f8ce3143929c61b8802a94c3007c5388af5161229845824afb964a2bea693c01f1abd10262048d74983b0c3419f834f098e349c26246a9886e30720edc6a903b61ab26b4c333129124fe1968333127d34ee196891c98ef165c48f4b5186c20d7c4a94b258b2e299e64a891e94c3102463b41699ad210dc0b44a579a7603da45dca231aae2ad22cbc59712ae22ea4efcd8313bd22ee0cd83368b2f008c2cb8d59031a2c922cbc19b032236845dc8a6712ae2e64100806114de165c53088bb14ad299e0cd81911b422ee463c806114de29642cbc019086e29cc60e8a668b0f161c2cb484b881a2d4234ec69d10953686199819b1b41364e06a80fc98670ccc61943ff853e024203dcc6d0cca2e242d2838b1aae019c6c9810107fe01ea6d8c059036626926d7c5610a56167a6d6c1bb19690f462ba83d09b570eec1fe4da9866a0c8a66dc05919b5369e2cc83590991367e0308d9e9b470b142714d9f80b225ea564c1d915912a5e0308a96990b0f641c84ac983ba08e254bc05912ed12a62fb8c82836730f40cd8da3032230f40d98bb9033600642548ac9190906ce0cd8c3d177206cc6cf8957152d326624b8c989b4b0f141ab44a9892e006464384a8952f2a5454b8a9c9b470ccc6d0c9571865367e0d98aa09b3b08d42364d9b880e0dda5fbc63717ed2b2621c8433159101fe33285a500fd0c9e0148326980b30146364d7b991a0e8c1944cdb8336268a643c43908662a7262bc4391af62e1a619c32d166d30b61e180d4937f0cb44df4b8b985a324430746158c2a2b5259dc01919092cd60ca8c869667125c5c54a97886600641978c1c94830e2c1d68cda8cf714cc224438d816219ec1c6461580c61852504c1a5153d209e1d78c32805f00bc1b6832518f2062469c468d882a0ecc32e46158c2a247c54b832d19121a3419580d901da209c0118c2309b22cd45998b3b148228242008ce30d0a364a413c32b09b2209a317cd930c5e315a346c32b004631ec0a58036895b1a342564d998802365e636868b1b25365608086aa9b232e1c21c81b11b21364e1d78d7987160f2a54bc615123e2bec6bc8c89152e2be26bcc0ed15ed306e00f837718360c4a54bcca90cea19845c38c6d13e635e454b4b2596f600da591cb23162211445924d918aee35ea6c7c6771951046e08d8d8d822e312a654c35f1951362e2f481ea9a7b34f46364d898fee0ca26c3c181033d361616082fe9af3008c05e818b032a35e434886aa8b930b142e4446388c60ca26c1c38b1501338e01d8ce29b0316f42b740b3812a02ca35cc6990d7135fe184833699c70ebc6714d7d871e02426bdc66707f612b26bcc037032e0cda6bbc2c305320bf252ec439086629726bacd3d170d35ce33a8661170e2a9a6b8c2811989357e21c8d5e80df01bc00a4d6f98da2ad26b6c4330fc535ae0b8824b053e08726b4c01f18dd359e19f80469acb06540c582389ac7026c11c43658cd60d9245dc4511175358605c80690155357e24b84a88c2b357456a43118c2a0c426aec06514d1356e1af840906ed354e16381e68d5f078c3574be180de035253fc06514fd12ae1fd84aa867700ec1d8833b17c1352601d8d529a731aac69c8c78825303fc6a480fa805700ac094435186820d44263437b86f60e3a30fc0390c3e0c4a576caed154135660ed811b0099355e636862b18ad355617982fb15dd2bb60d78aec951b10042058a8c92af06640cd8c7903b6075c355836d06122ee40118d41065211144ab449d86b212726a9c3b10c891a861b880230d413206206840915fd2d46204841116a1049e1b88127009d0f0e1e18c809aa3008c6114d4f868235361a884c89a970ea41fe4d4980d603521a5c33d069613226a3c2a701b6) (q (ReplayFast.packedGroup 6 0x2ec2282ccc119550f5e35a8cfe84770e444594053913207c40fb81f910ce22fc421823b00a6173416a8859116e149c125825704b2220440788c10bba147c46184b707ae18dc359854908de14121ebcbfd11660f5c3614527913222fc0fb886703f2210c11d805305aa06040f8892d0d6618dc650819f02ca05cc0b888b91102149c1094ca18b9a123c24388c11172177428d88c3096e0a84440821302ca0a942d080ed039924b644c88bf03ee219c0fc884304763284247848719c62302150c2a11259338e2378b0d117132ae0ab880e9943226445f81f710ce07e4421823b00a617340f88d291182177446184b70a0908ee11d8ce280a7014c32c86b50c7222640fb886703f2210c45f81f11942092c12c888119fe2302650ccab0302067c0b281711102328462d8891051e230a655c46f091e121c46088b90a361512650c273193223045f4848f1186067c0b28c5a9933326c658846f02ca067a029c89903ee219c0c081f9108622fc0f881371942095c6718c9911220b1c65581e700a60792671c23d048a22044608171091e27aa655c1f9051a210a650c89903ee219c0c081f9108622fc0f88137101e090c64c8891058e079c0f2828d00a7099c134811101b215b40e584b900a5326615582df04e209cc13b8881125a230a63bc28d1771319e0fb82ad05c530a60b88d08979b094410282fe96f305546144b6d84a2081417e42dd855a0b72149c24905260bf2493c23f1a5523560be8b6c91a7025432348a5998e2f340584485890a0cda42cc5df0bc2230c5f488c090af137c0c484e2830f061c234830d0029215624c84e709bd06b60d381ad124d069e0d681a68d0b133c59543498d0a0d22256c3af036212b41e6483f83b6041a41ec18118ed20ee46588cd0bba227a344c8d311aa177445246858d0a20f42e7883a8d0b175c2e988548693216441f85dd10ad076e1da83530692076a32fc3fb098d191629a838e894f15f42c48c2a87f716142ca8c2a879f19945c4866707f615dc1e78339094d01f603383af071631b432f866516f216945c4807c892b05f42678b5887970e2c1e586850d121914331849518ce1b12604c1fd172124e602c893892f330244bc498183e2017430a89809927094454c4c578aee315a052c0a5009d30c624c841d084619f61b784e918610e3604b8421083604dc1e3838c816f147405b867d0a8d320612a85508d3714741bc869a98b30b3462c4c77859a358a62dc5250502084a60cc52f1a6d2ffe1de83f2977f0a8c35346d3852a346a15ec3e9057a02dc5ff86810da5093e298824e9773033460c4b0d8a361522054c0a916192ec61488ca0831f063c0128c4a831f00dc0c78b7a97330f5c1c74a8d865a2a325c3c165038d2e1623a87e48a230fc416880a70b8e14441d54b6d8572025431f4b4b89c217125a4c0631289237e02d88de964b00ac5928304968715bc615462d8c5a1122599c33f098e11224c1c8ef00c2260a54cc2c104060c120d2c92115ae069454c4951858a171a488c2c50bda0c1203fc01d0d8a0e2c03f480192a210e448841a79002069c4844b2585860b040264b0b8c2a23aa583c90b130e015c52941ad835a2002084c1090c5d2c16609806311e90d561a2835509912bf619f834f09912bee030806300b225e21a5c34b0d3e35341fc4af5868e343a026c02300992b164be8ac180ca26b253cc08901f125fe53c805d00ca25fa4bdcad100ca25ea53cca7900b626ca55fc35d09812af66408a8092f72b4402e897a8d83176c5a4469f867a0d041fc449b83ca1b040f344638d3e126a019c03306d6118a50fc9e312b1115634b8454934729bc4928057134511166cf8a1e816f0fa405b4327864e0c8c1b5844488cf2d6c2334ab9895e110a54bca97156f240402d88dc951f0afc134418386420ea20bfc18302fd2a3663686631b1d297e250835694bb2d946564a5186e6008c01680370cde027468b4a1f920a016c470492d82e21efa0bfc17f002921b60c081ec820f00fc1b98b848207040c50f810712e1213e1ed829d0b41144e44182731145143e289850f0789212652e8849151d211628488448857004c0b185130a1e10ac6d2450b8a26142c1c74849886610dc52f48458a1e112240bc48117f11f1e14086f483c7078c5b647bf84963492172c18114a10b860b88a82844b0b9411282e08e0b0a1413e886c8deb0b745e98c9a87cb0f943ed87bf07d21bda1f2c6f50f8e0f9438248139026211440a83e9109d204e424881307c6205a424c3e507ce2122439c275050609fc439482f95d633a454f892c887720bc21d4a258bae289219dc27b06751a860d286a080030cbc0004529829a35da21ec40d1519058621e8160842f14a410b4ab58776324a558c4f71b591a3608f868c955f00946b04a0987ca2b9a1ccc44d073216dc62d836f177d10ee5d88aea885b2e8c23c41db8876076a0b0c16108c210b203dc01d00f506b60d68a088d23092c3484aab830231a40f24aa389b60b3c2e24a9f95462aaa54dc66f03cd2a561008c3694d70b04166815c94c30b340f64a51859a3502512c5cf0baa228a453cb19071627fa442c1ff04a2361243bc877114e09fc442487785060a1443b49139226288e2198437122927ae1008d86884f00a421383248d870a942d04633882e1b0a214c5910c65061e0c3842908d1) (ReplayFast.packedGroup 6 0x12dc00087f10bae230c483891715ea140a48bc2510026080c0bc89ea920f0c34184846907f608c61188ba08fe30c341848bf90fe1230e186830917f21e32460c30d06122fe43f048bf87d60e9245ec561185522e63ca84710f1522de239874f116708f462d4899910a1d0457a44738fce11cc3d64891869e0d1c110825115321392421c843170a1e92421c47310851c6e38d871091031eac3d685cf0f61051e0a3872a90cf14b4223484388e21eaa41ec3370f51207640e87ee8e371c7c23a871a903b1fb42ee878c901f1e043d585dd0f591ebe3fc87f50bba1e42394c7290fa11cf61a680110296364a394c7f90bb61fd2390c7570bb21d8a364c7fb0ba61fe2363c34d068e02fc1fe46c1830a11b2354c007068e3022327c64f130600ac570806500c6241a327c05900b6241a324c33f008e325468a4627838e011a010c3d901160e42000c02115c2000453a805b005626a213ec27d04ea09dc390427d8e1e09f43cc45498a0a1c3c13c874c8a0b09d4139870a885b1b6413a86d683870cfc14c8046808701744bb40218002019453a400183862b841a7833f061a0d1c184842d0d82193c02180ed01ca011c07581b7192a068406c8aef0c9200ac2828bf903f6081c31384e10042000462f8549143500065668001159d193e49586c1085a070c57083090032193c0158a1f032201644ec89c30d522652327c6c103862b8400386bf1b620d1c1a784eb061a0c240c88bf90c9d1b0e0fd84e08cbf0d3c19f81bb0cbd1b060e1819b15c1193e27081fb1839070e0e1864f01ca2852327c063129d070e03186c10386001c1a3805d0c9e23ba360c1c3000e0d1c07686c100ba274464e8d8d009d1b0606c842d01d62bbc03e8a348a0b0c244a180ed01b2039459f8a4301d61414506464f809e19bc6c6442d86120cb459e41c380c61924199805d125607c419f80ed01b2039402380eb03422bbc3138615085a070c00f8169042227ea324c30912b22d0407680d901ca0cb45a98a4d01d6141450c41c3867e245c07680d901ca011c0e18ac3144e14144f6462792d6274403e89748b3b320c04845438a3a150a2a4ca4f00fa2d52282caef00fb007403e44d38a66110a1b8c371007e0ef452f40b9817200c224fc097048e2f7c2a3446b8466300a21ac0291b510ee602083b906b50f4620583d087af01cc682410f821e2f821eac35f1b350db61dd8d0486770ef468242dd84861cf417141b9888e06e42214183813e060a14bc4b70bea168212fc257107908ee2b0852b0bc61672114c3dd18b9089e161814d05f9088e03c8926844309441058c0a84070a5c2fe82490406361210fc1f3047a2d845db82dc82ff159c2d141478e86177439f41418a321ca42a38229179d01be2f281ea804b0104012806e81872c6c01589c881632c7401589ca815f14e4242838f07aa127a046c51d0a91022628c85db0a8d021e16081ff0609014e04b8226809b021c02688c3054a02c2026c04d0112220404688c1113209142ee8c9b0d7a196c0298891051a2ee4698881c80a7177464d86b10c92051a026c8c1011222040468087009a226415288c30bba05041468891054a230c02988990a3e091410a80770476147c44c8245042a01dc2828bfd101e095c44c80c3103a04f46594053913217741e3833b07ae1b1a026c46f11820224440851f011a021c44c8245117e02bc46185dd15de05fc0f8805307b21064459804d028318dc3598cfe809b084c10a8bfd02ca01dc4078257018627ac026897a80a722640bf805303ee219a029c899015e230c2ee817f03e211bc28f82450302014c45c8471117a11ac26b8d5311220aac2ae814104c203140f381e9059a340c1b68c1f01f50506326864f0c721b2410984350af1014e0f8817300a6337c011897a815f0f6c0574089811a226404488bf053e05040bfc20715a1050623781f710ce092c0b889ea81130a7c04688c11132091415088c30a3217742a286bb0d7a185c32d8c290112203c0a18b76811b230444c8087011a230c13880b187b622fc057c5fb17ad023613882450bba0a0413b888111220234407824b185205c4047821f1166142469984d30d76207430b8095027202c2046c0891851021e0a08881011a021c42180891ad5021e04688c10282220404386b10c92226445b85e1015e1f4c461860d15de0a2c44881478556097a057c2830fa6230a046c8b71132203c0a388c10282220404386bd0cb61aec30b85e1049602340b88843015e07e411240af848a09c414186c31186207429b809501620882046c1411102092c45b8899101e051c46080870d7a196c35d86170bc209145bb8271043a087c692853d1186183445983c90d8203a45434087913222dc2f082450f621ebc4ea88b3011a203c0a385470a96146428d846f118622e4111824b02ea01dc0438d2502fe09c40cf81f1015e189c112408d916e226412285e113aa22cc04682231172146c2a34141918222dc44c85e119fe226445b86bd0cb623040a085e1195605241124cab918209140a086bd0cb617840a48cb705be2074155889118ee07e44214b7796ee02d20a0c5e1048a09c413f828104e6210c4618891051e3384433881d028233fc35e8ca18cb6319a5d8c3dd089524b632c86b50a8d1b0e14186c3118502c603b80b090b3039c11146c384ea2244293c0cd0592)))) (q (q (ReplayFast.packedGroup 6 0x25c12382b302fa02d61168617016916c602482090ece000408285db0f1204dc37781570db2025412385b10c4602d22d8c095056a0234024879d00021ebc31f813909b613540a388d51039082600081050bb6001c1a3815914321ca40a686f9009e2f24399804b132e07d438b82990e81041604680490f2a200c16281050492082414a82fe841301243ca820900010416024879500020414104c15904161ca2082c0490f2a0234401800102b21ca408282710e81041600080490f2a0234401875f02b21ca4292810504121b8411f892717fa084c03b87b902ca1d041a7833f0616070c14c80ef0e3e0e540d685390991082602481550f2904160248795020a05543704105811a200c1848105012a025c38085110f85041631d86170ebe08fc09b80b4811b012400085a7011a286452782090b9e1e542e881590416041415f82510609041600085cf020a324c39f41058002173c3bc820b0ebe09ec15b855b069a0c340088309175e192c3678251060a0b0c38080d508fa22443f684cf14e616c40828a328ba3023402480010412173c3ca85a7149e286414a820b180110c65c88a968413000404685a7143201243cc8159000202342d38a4f143201243cc843104920cfc003834715320a543698c0100aa08240238a968a0f001c01b4485869e0d3415f8b42886302343ff80490f3200042d38a4f14320c3418487610482094423e87ef086211bc24384910fce220424286b10d2a12543a18159010d10c6000808d0b4e293c186830908fa1fbc3ff80071afe220423a86e3006d023600084310a0e190404688bb0df5141e3fc85d10fa110c6046848f0c69085e21b84310a0e085a046c5a70092000450a86410f221e0c5f78b550f160c3c3c0404980020b4c02485a70ba628544ec86c916aa19045f787ad0f760c3c3f340498092201c00085df12b20b4c3ff8245011a1f9c45f88d3901e1ebc281c30909220cda236c0010f5e0c34184817b08da2074248817d0a0608040a348bf8ffe0004185830908ee121435886bd0d2a2eac46989930e06325c3be8acf117e1f12567c0990c8e2b0e000830d061205ec236881d02fa0c6c0a3839d07c23482469c7af099a136c26a8147103a05f45ac448588ee2c32046c00105a6177c024880712b21ffc122848500021ebc186830908fa2074046817d159e051a046c7ff0002203c3d7830d061211f440e8487011a11d4371c309017e2f82046c7ff0002203c3d7830d061211f440e8475090e1b8c56187bb011a1af44698be199ea1f12469c30907d614443f9870311a61df2561c487061a0c2c29c8ba51766111c259877d02ca05d413e86930ec112162ef800105a61ebc18484848bbf2fbc02480010fce2b0c2ef86410f760c3c5f04ac380922b0c5f0c6690f592b0e3f3830f16821eea54ac48d18f91bee5cc86fa929f1ec43f4830f0f7901260248001129e34a42ef494f809234a4024885f8c821edc42f8bef0fc5217e18786fb8cd21ea2320c30b07b22b0a2eec735061e1cba137c6fb061e1bca130c30d061211f43d34049800217741698007068e1ebc4ec82610e0201243bc856b15460154169814713b20b2c2b58c9104de036c53a404984c2000416985dd0092253c000885f0c81274602781e890bf00044ec82d3159e1eba320c95902ae1c041698007068e051c02a8a7480930b4c00085dd13b2098438082af0f5e090c04a80490c8204e426a84db103a05f40a3413982f600043d7830d061211b440e817d028e0b3c54a4049800217741308701012a04e41218277055e276416987af0c62196416d81f110be136c69081e907c2012242fc2d303ee051a130c00113b2256416987af0bba0c24168814f13a2287c1f685111972136c3bc87c3103a051c42f827702fa2f843708243012e19043268261018a2b340964be180020b4c3d7895913b20fb4168809b159a04ca5ccc7e3061e1eda29ec53d0729285650a879d0f3217443c44b85970a1e422efc7f90bbe1f42352cb990d4927664ec85dd0bae201a5efc53506160e3a5ecc0bf0f092f3e1868be4967f004c59f4bc780020f6c1518537178e2e625dbc7d1174317843fa4b9997321f742eb87d4973317842ec8802970b1fec2ec87d096ef17643bf4a5f890e0c1a33dc30d07b6297c33d8a878f9617843f24a5f861a0c2c54387cb0bb2297c3f44b558612123419b4b5387be2d062978c0c967f2fbc0bc4b3d86160c2445f4acf859e136c54a4acd800e0d1c0278b9109b6264a561c52f071d2a1e186852d089129d609e8d2294bf161c11d4a4f8fea1fec2e787f8914b1bfc36f87f50f6e1d7404a824100f222921c9c53506160e4a526c34f068e290e1608da2946b06b438e4a27867e070c02382090605287e1f687f292870c34184894294370c0c00080ed1802168450c44a58e3a1f8c25287f89433286450d87dd0b9e1f6250dc5d50bb6201a50cc7ff100617443ea4a15942a201c2ec87d8942b177c2e987dc941b0b2c5ec495992b21ffc2f087d8821b27b43db4049809204324fdc4b70f2127b629a8b9893b3200c2e987fe83d70b440f549d1800225642ee85d31326200a4e1c0010f321e542e785db0f3a264c3c449958f2207dc39d4983800e055401b4975869e0cfc263848715f925ae128879092b317742ef87d4929f1b842ee86d8928713542324907895e) (ReplayFast.packedGroup 6 0x6440a0820b009213dc19f8207008e08041a38007172206e46d889248093012401c8798841300e4046880683730cfc0a08207008e08041a380071722082c1848d7f041206e452f84f7000230cc40741b9869e0cfc0dc4209869e0cfc10481b989920c240dc8c330f4906e6511805913210506184830d037211bc5fc834f067e0d1c3f581410fea083c26087e3086610dc0c8802b156636c4228891515961b0c023420f869e0cfc18682090a5a05cc10741418ff200e42e68309061a06e42378bf90fd60d3c19f847508e21ea43f18191006a0c1c22386df098e14ec12382050eba1e4414081430281083e26384428373066c0dc41fb80721cac14082770e4a1c9c170820e83730d3c19f81b909822c240dc87e30322321a0dcc34f067e0c341a38309037217340248039011a1e64403820503fe0b1426381fb17f2110c27085090b8907ee1a78347032611ec4228b4a83732e9c3fa819b0ff207c4186822d040a07ec0dc87910e7614ec11f422d8ff20d3c19f84c70e3a0c1c5e78165045a1d7211fc75d055a09143e3422d850a3312111c30d0a2e148428c84490fc90886376827b0dd5083e648860a8267341c0994209861a219a0eac2c5090907062f78acc817301a405c416986ba07020a3c029064d04161418704820717fc42740af858a362a01cc57100710256167886c810f007c0b44055846635ea029c30d0612205a01cc0530072000404a80550e52088450c4055815e021c02a800706122f5419b408780a602343fd82c5010e31843ae4087810e1b7c057c03500a9021e0578241011a1fec043805300720b1408183010cbe09c408286370d66331c237802b038636c40c8894b040a0c1c25241059a56088c03b8c850f6d040e04687fb010e014c12482ef0eba2b9413d8c910eed02be04a87f480ab01543d480870612066c619408780a602343fd82c5007201244b5830480ab014c01c808d069a0c2c003834700220c24128820b0442021c235830505860afc383805501aa352c08140958cd202543208053011a02bc45d894e815f00e402982551222001c01b819b1729025602982550072023469487fb12220254297819b1901025669480950f522fbc5cc40958072014c12a808d1a521fec48882c5069e0d3418583470612025431a8cf90aa611fc28489510b8a0fd4270809b1591025602982550af634a404a875d09262eea04acd29069a0cfc1ef87d1041e004404887b7020a1b7a029c049012a1e445f7878b00a60c3c5a0878280a7012404a80af0f121e441048053069a0cfc3c08a9507be0752057c095009202bc3348780815f01243208783061e2fbc3c540958002012401c87950bb61e24210804900021e542ed878900a61d341208525011a1e7401c83e107d60fb43c286ef0132051c3b3855d04f6025436c822d101e02bc5ba878307b2108a057c0010f5e01243ca8241069a0c2c006867f0d061a0431b86470d7632c45fe846d198e10dc3c180af0f1508b602487950482051c3b3822d0d021aec663846f08ea230a116c0490f2a026400087af011a1e741ce831b065e1e344ab84d51585051e04c80490f2a00043d7808d0f3a0c34185856b1766325c55184cd09aa051c40e82b902fa190c11686990d0233345ba878b0a721e0a04ac049011a1e7400087950bb61e241f5878507da1bbc04c83e100a61d3412087af00421e0c5ba8bcb0cfe1a0c237869b0c8e250c227881c80a701240008c830f2a176c3c4800111a6012404a8783061a0c3c029878b0a7602d60ba8446812b0c2c04783d90a79014e02480010f5e0c3c243878a8073012401c80b50f222f9c02480b50072014c3c48791041202540ea420997de1e2c12d8c190f060c3c3c0848d0aad07563a6879100221b645a08783012204161e48079141d02560248039016a014c3c8834d067e2d4a029c08d009200e43ce80b50c822cf43c187850a46055c36c8053082a320c3a6823f00f20e32029c1570c8200442ce86410f06055c36c8523026e0004641874d047e014c03c8625141e18dc2ba8bfc8073056405a808d069a0c2c1a38309007208dc16282c3057e121417387dd0efe1c1c1fc853107561d8c3e4827b141100e608280b504aa0bfc0778299016a04146b38bef15fa001c1a38155029a0a54073804f167e06b438b870b0e321b5c3738525012a04e4389807907920c3c1848801003200e430e866b073625940648a0a82730c2c2978394820b04141028d66820b081408280b519062cfa082c34f067e082c26382f3016a0954046834d00222a0c0828c9102aa053406a857b069a0cfc008809107be03f2082c7230ec60a1463240b5816a000408281590e510416104820b016b000408285db00921e240a78049020a00042ed878905661b6405a8767048e02343ce820903e21bbc04a82b503aa04e415a87af126a1934103820104fa2ebc0a341d58f5e133426d84d5028e207402581d4816b0234024879d00021ebc09b856b192e287c55184d50dde051c40e8095057205f405a42b3800204142ed804902ae1e22104c001020a176c09b808d009208243d7879d0f120acc2b587f3192e287c55183eb09aa1bbc0a38785103a0ae404c817d016a055c36c40b5848e02d2159c001020a176c02482090f1202343ce87af026e0c243b385b1138614440a884db09aa1e1436c8147103a)) (q (ReplayFast.packedGroup 6 0x1fbc0108007049a0c6c3e280bf006d09363d68309166e11cc23a8ba70ffd09263c4873314ea1be2123c34d06160d1c18483a50752029c1fc407980f2127a11fc1811a0108b61208b3919fd08961858309014e0eaa0f6c80307c61f520dcc5250a321d7a0bdc4710fbd02260108309066e0084044817b028206e40d281ec83df02945c841ed861a0c2423e800704c21e040f7803704be07b20f7c5a7069e0d1c272872d03ee1a120f6c5a70616001c1a3804f0d8e1bc45af87a107d22c9c02e89d2837300840448141000e0d1c0d2826103721334267872d0a0e097c4e841b9800e00dc044817b02820c34184847d004206943c082b10072173466186cf0c6e169c1a78007068e095c0dc81ed1722139439689b70096016c378814b14f907b612b86d50cb61b3c31b80390b9a27ac12f81650de222cc09e874f044a05c41418710837309840fc81f70e221cb44f5816502e605c445b41a5861230ca0bdc04d000e00dc1a3817b17e2097c027417b809a001c0a080210112169c01b830d061211f41a7834709ca13fc0d28b7d1866128c01c86030ab6173413087ab0e5a14640be84cf011a1b3c36886730d2e15e466682710f4a05ec22081d4834b050401080890b4e0c34184847d068e0d3c27284ff000e2e4402680370072181c301834d067e08d40c5814502f60bdc4bf81a7088e12cc29c871b07be30cc0d287a307921e7a0d3c84311821e9c23b87ec82f705040038b79006d05160e18b78811b133c66740898072008418480890c0e17c43ee833706ea1ec2044c08d00720084186830908fa05040448137028a17ac2f781ef009200d40bd88c30f2a1e0423a897e82f705243e687d502f61e8a0a2c1370f3a1fc40a4814312fe1f743728601100611d401a87b081130234010830901120cdc1848c330f6102260108309066e07bc01c85ef0bd60084186830908fa050401c85cd028a069c3f6878d0e6e1f341228c6717a602220d3c1a706ea1e220d3c17b06ea1f520bdc30908ea2c540fb827c828b00e42e687810e5a1eac0fb82ad048a146449682e2811b01341a38007009e2e4412f8036809b00846bf40498092050c0a2878880931b640a486dc8043008402480390c0e13cc026849104a20504046817b05120afc4c182fc811b012401c84f302821852024c021009a121c247846f061a0c2423e81410fde1ffc3f380490b9a13b42f8880709961ac434a84950e8606046a9404d892200841288487091e11bc186830908fa01242e686070be2023402687ef0ffe1f9c3be87d909961ac434a86cb092a291468e874307c61c0c17287c4809b124401080491306008430384f3009a12441288141000e0d1c0d382fd0cde25ec0e38171037209ec3a783750ead06e63b483750edd069e0108299009902363d883750fb90126248802104a2050401c808d100e0124605404d804205044ba861509220134280860702f70cfc02388eb032e069c38883750e2d01360108bf109220c34184847d069e0d1c27684e511220126162818e8043121c247846f02820cfc00383470092173427984ed032e008402381ad0e321c7c387851b048a151435e865b009a06040a8ca9b03d1013619f8047000e0d1c5c8870911d610e40dc4021809213b40a08007068e00845c8866f186d0086010822d02f6065c02484ed0b9a123c0a0830b061207dc026823d048a090c3af87ff0e7e1b84126818103de07b414a86c70f72200c11b870107560af43e1404d804208b40bd81f7009213b4247814104920084116817b03ee012427685cd090e11bc0a0804d0fce1d0c28d818103de07b416382950a8a201c154877d0e061ac411f855f0d961f141f485ac809b0504116817b004207dc026804909da13cc243848f061a0c2423e824703a20a5439b87350e62096c18d85a70c1a001c1848bd502a210e453f42958302298212dc2950e89091e23780490b9a065c24784f30446151435886cb028208b40bd802103ee0134276824704b607bc14ac5ef04fb0dd4399425b83d21d12123c021045a05ec0fb804909da05041b381e90dd20fa411f8730809b0124276849103d21cb2010c22d02f6065c02484ed09e61734243848f092211bc0a0825b04c21eb43d587a50446091421285450d621af432d8247029204f40a187a30de21b6c2f7802103a201343cf87a10ab60de430d4247848a091c63382a910da1cb212dc141061209561968b0e848f091417186590d6a151428c851b0fcd08ae5e982e282f70124279848709220c34184847d02821e2c3c6878102f608ac18d823f0f0908ae1848439162d07461858309186905ee02484f302821854243878b061a0c2423e878d084a12443c0848f0f2a012427685cd08de050411f87850636132c35886951756114c22b81d102f608ac395839d03de07b4166879d07d21bba11fc007017e2f52116c197009213cc248830d061211f40a080070c2a08b43c68781048e2f5411f831b17b108fe02e898a845b08b40cb804909da13cc2e6848f0922050411f87ab048e07dc124c1e90e7d091e184832d154908fe247822308de09142a286bd0cb61f7c2438491000e06e40f487250e6a1cb4187872f049a00da116c197009213b427985cd090e123c23781410ffe1f9c122851b0a8a1af432d8615037207a43a141b983ee319c02d898682830504105804909f2) (q (ReplayFast.packedGroup 6 0x1e4071808d0946013402b8181004205040038347012a0734252810b060e122c0ce803704be013c04e82c116f60bf204ec0390c1602741678b7a813b128c0e68445046a33a40d88b06812b01e404684a302820cfc313407980f2015c0c0814104a2067c1608007012a122c0ea8036812b01e404680210532129203cc08d009a00e402b8181004205041a7834d061a0c2c003834700f20964085819f094a124c2a6828d006e145412f856f0b66013c04a407986120c2c02680390042184c03c8417074a03bc02b860b059e0c3404684a301c606040a08007068e00440ab80e7029e0e4402780ab10da08e42d985150a7e0674183407980f208cc04e80e3054e015c010804d0072182c1678613011a128c0c08141000e0d1c0f2804f07da072204ec23300ae008402680390c160b3c04684a3051a1294625830680f3015c010804d0072182c167808d0946088c0c08239009a00e401080570c160b3c0c0814103ca013401c80210c26038c2e68057000e0d1c02780a5013a074405f83d900f1038e010808d028a0a7c0714145869e0c3425281750a762cca071c08d0946015c0a0800702e230a417081cd01ca03cc06e8a79006e02fc1608292817f013401c80570042182c30982cf017e1072046c021069e0cfc0f384c1098e0234071824b193d038e0a0804d00420d3c19f81e70982042c0dc814500ae00e430582cf0b9a0604186830b000e126c61b81d503a216cc28a853900f1023602b8021009a00e40a2834f067e079c260810b0c160b3c309808d03020504003849b186e16cc1f6830b01c62fd40cf40e3829e08cc09780e30839079e0a2808d009a00e402b81810042050419f8007041207ec119822f04b2182c309849b07da079c0e4c1410392037c075812e83f7050419f81fb00ae06040a0808d033e08240a28007039203d407880eb049a124c01b86a3046e0752126c021009a00e402b81810282001c3058613059e079424d812b083908d638782810e1508260468141038e08220a2c08d009a00e402b81810042050419f830d0616001c1a382510582067c11a8b0b008e070c0a2852905fa00dc02780ed01ca0564249848b1a7e0e4461486090b6630e211ac05703020504128819f058200841a7833f000e1304263848b006e051414c81c4841f2bac54f8cef1059023619f8021069e02340b984c703cf011c0a08b0a811b008402681e7069e0cfc260816500ae06040a08347041e08240b8808d00a62d94110c61503c9023601c830d0612182c5b4808c841f18540f44209867e07ee0238b0a83cf0d3c010833f0982015c0a0861517e107560c0800704be126a0e9c165094a05c404640798fea1f0436f875d00f21eda0bdc7f502b71fac23887e2811b1fac3c887f50fc605ec3ae408989be079a02bc0210ff2008404487fb004202241a3834f09c604e402b810b02b6265419f84c1041217340a0855b0e761fac3f1817d099e02342128b2d0da210cc22a415b869e08241a384e30c0a1fec39d8347000e2e440a087eb0fa2133c0fd4057811208240108347069e138c09c860b00ae1fe43fd85cd0e76156c3f5817d099e023436886970fea33343f1405780421fe404480210c1217341a3834f09c6050402b823503aa0afc29d873b0ff604e43f5855b04a2023436786d10c6e1ad43fa87770eba09ec64c40578b9a1cec1a3834f09c604e43f587f50ff605f428c855b099e0aec04686cf0da219cc02b815b02a61b7c49a86fe80af09441a3800717220bf413881c30af2128c02b81f50d9a1c7202bc9b714fa015c49b410b8912083a044c089058a0b441a38007172200840a089950e76305c37f408980420d3c1a3804d007202242f9810b09c20614186830908d2120c3e883750f51042e010804d0112042c635873b00420d1c0038b910282074c4d6805b00961bfc0a68a6283a700e41a38007172201940fa806300ba25dc38e82f70441042e010804d007202242f985ed0b6a1cec09c802104a200e41a38007172205043fa87d103f6042c02e805b0096016437f81d303860bdc48141d38282089a085c0210fa205043f583750f5205f41a3800717220d3c19f8309021626ac22889b3091613043f189b50872065c4c3410b87c200e41a38007172201940fa806303a625dc38e82f7044209ac08a810a84430d1c0038b910eee23744cc827b01ca35ac3ae410b8dfe25dc062810b02aa18c449a86de83f70dd40fd89b700ca018c4bb88ed05ee03b406c80e5137a273c4b9807d12d107ee02e805b009629f40a686fe82730c3418486c0811300840448790817f001c0088309066e02fc625803507da0fac0554089804226540448141068e001c5c8830914c607ec196813883f7298c0a186df006a1ea209cc05b135502fe01083090c26124c19b4089809a0d1c0038b91028202246098141068e001c5c88021007202fc20c833f008e0364072814f01d628346148ad103f60884025896f065a26bc03e895e817f0c245874089828200841a380071722013401c834f0612184c02984e1011226ac02c892f01da036407280eb1622283409c89fd15a20e2c3b582770f05022601080390c26014c3f58141069e0cfc044820f098202fc2288d6d165902fe18489b300b224cc07680e5164604e43db83c90fa10226249818e809b1fe4010c04d01121eb4186830908fa) (ReplayFast.packedGroup 6 0x1e243ab813d19fe1be435986bd0a4e18dc32d876f008a09cc0fc8cb10e2e1f440b282a5096e073202fc0790042145c299852b0a6e06e40e4805f0b9a16342c480ff00ee073c0a487cb0eae042c0b28167039a1c5a0e7c78b0e9a08b40b28167039a1c3a0e4c0790f2a05243ea405f800206e40e4840f1632017c4a241c9804214dc299807900261e243e582d705b22b44152859502f202320dcc0210a5606e40e7807900021a940e887890fa232fc0e4873283a3000401085370a6601e400383470bc21e443c5874d197e2e44395897700961bbc0f584cd09aa1e34238817d198e1ae466641cf80f2000435280210f2a1f545d08cbf0e7e07260fb8a76837306e401085890b1a14dc299807900261d340e781790e1607e454f8902837300842c680ff0b1214dc295853300f2004c0e487950fca06e40e781790e3e07e452941cf8b1a16240e541c980ee00842c4858d0b9a14cc28b807919fe08b412086b302ca18dc0e6821503721c6413f878a837310e4542418780f2008445e86a482b7146c238854482a31e141f1879c828b07e4150871507c61c8a086c52b1179040e01080af861627b2044c30b021901e6010830b00220a7403c815101120f6c08180af0c92072463082530c8a0242044c151028a01e4010829d01121ecc1ee85a10c9207240e74151828a0084044830b0bfe056c3d9414580f2008414e8089028a061c0a88302830f061c0a28089004205462fe8150830f008403c81b9030e072414e81cf84a20c020e4c29d069e0d3419f830d001a0d1c15f82c3188604a20c3c14500420a740448251030e0bac16285a107ba1ef20c3c14500f2008414e808906160c042f4815b0f790516010830b02b600840448187028a00020c3c089030e00820e1c08b072506e6010830b038603cc32281b882a30a743fd85e902a106e603c8021011206e20e1c079011200841c981b9830e022451387b6830f17f43db407980f20084044830b0f6e056e29a83dd071d05463db87fb0ac208a203cc0210bfa00040ac829d011201e429a852b0f661ee42ea87410f7901e601085fd0002056404488bd00f2038c3d987bd028b17545bf87b881c70c2c1ee839480f3008445e85fd068e001c0a6804f02aa056414e8089061600440748bd71afa0d341a383f9011e080c3d986f30f7a1c4c39783e7041607d403c40af804217fc14e815907b6040c32480fe80730c34184803908c902261a7830d068e0c2407185cd011202bc0a281ff09c2066c5fc4145949a0944010829d05fd02be01080af0272054411f873b03720e142e6814502a2150409c8021015e094419f8187008e070c50d8d1502aa089c15084bd026e056c4524187868e001c0e78b91027200840c3871d0536072c25e815b038a065c595805d13ad054609c8021015e0cfc10281ff008e1c7439d81b9053a05420dcc7fb099e1faa0a8c19115da24a20a2c02116fe1fd2044c0e30b9a0084186830908fa082c5f480890fda0514057815110061f9418787ab092213f425b871f122e1cfc267818783ea2b7a0a2c021061a0c2423e829d11310226010830d061211f412880e30b9a0d1c0a288bd011222644488af505ce06046348bf0811300840718145041617340a8829d0111054624384af09f9022601088bd17d2082c12885cd069a0cfc0098007068e0c246c282ff060606e45c882c302a2011c0bc8bc501d230042d083f9030e124448380891692071c2ea84030e0e1d1402589c6838f1ccc0fa8716830f001c6114151838e00820a2c02117d2082c2e680130a6614dc0a28151030e06e40bc81c7896e286c0e541b984161734128800704620c0c0cf815517a9061e10580210026070c14d83fb02f213f40d684910e320c3c388415184160c34184847d04a20d1c44c889115ea0b9c555414580420a743a040e381c60084000819b032e051414d84a7038d051601085fd067e011c2538a3482171f2c3ea87570a3608b2071c021000217f42fc85e9067e0c340038347061200e423280e305ea0bec1758b6d03fe011c5c889a3032205ec60e84d281c7008400085fd0bf217a407182f905da0c24186803908ca00041a3810b02f61fec3fa87eb0fc6150c3588695092a1cec436818118d105062538020821700841868533094e110a071c309061a00842fe85e9007211942fc830b01c605ec2998443088e15f468240e38042001c1a3897f0cde18542c88c44812b01744c6408d963a10e45534089961e2c6c2288b1e80f3012c4d8405794422aa46cb89e480a71cfc3ca8a750e01013618684471746110a01cc34f001a001c1a380110612215c0c384de804305041a783470042015c0c0804d0072038c03c8165012a0b040468173028a042c02985ed01110516003875d04f61ddc63b849a821700e42e6830d06121d743fa8cc508de02fe5fc815a811b01e4071808d009a0084252810b094a059405f871d050a1d7205fc0390b9a02fc3ae8cc50fe902fe25180390b9a0c342378ba50eba1fd43db824119622ef44ea409580f20594071808d009a00e42e6805700420c341848095094a042c3058b690e3a1e443ae87f50fd60a0c66280a588de11d441e409580f202340268057030200840a0834f068e05cc04a8053013a137c02b808d059e128c0c0814104410276003834702a1025601c830d0612182c5b481d280f3))))) (q (q (q (ReplayFast.packedGroup 6 0x22e43498a9d04e213e427a85a08023008429b852b0a2e031405b805f029200443af85e1048a151c10086bd19421c92008c09b047a03140a480210a6e14ac29980b700be07c41038201002200042f08a870e3e023c39f8b61055a2fda008c05f004214dc29a8011012201e42c680ff01fa06640c68c5102b9026e0628149004202dc02f809b0a4e0a4401085370a5614cc29a85090a2e01e41a6830d00260c2c1a38309040e080423e8179192209a41fc86a5046e0eac00081c9035a13dc0478c64813700842958533018a02dc02f809b0ee21de410382010bc21c34393827f043d026e139823d0a2e0aac062814900be07c416d86590c72085403b80210a5614cc05b834d061a0c2c00882070136035407e8581000217845438b610e3d026e010852b00be01e4186830b0136052c07f85810d5a000416886a4818b02dc02f8007068e031409b82010861031603c8789016e017c01081230eae043428b820704021c5c39982ad0189043603c8789047a07c4010830d061622f43ee82b10a2a159c3b7827305b6196431c810d096e12bc38b8b610f95048e05b805f00f2008429b88bd024613dc27a800117761a92091c0b7004214dc45e80790f12017c086c10d030e0002086c8bd0fba0ac40f8830d0612173427884f90bea110c23287d50f96056c3e640c5847a07c4186827f05b6196431c8b6104261f2c0b285330c5902de03c8791018a024c000807902820c2c010830d0b0230bc2b38777012600041858021061a1604572805f018a07c4049800100f205041858021061a160461785670fa205240e7861104e602da062c0c50616017c049800100420c3403c858102821584225810d02ba02f4648873c821b008445e8537069a03fc0948d0705961ab2062c02100be22f429b830b01260004186858102821584225800705a203142e586bf002204340a5809119aa03f2086c13301fd0316168802100be22f429b830b0126000418685810282158422580c501f6048c35640c58022052c08a8c3e812701e40108b85021a06d202fc07900be1e4406280010042129c04940e3804214dc3ae40b78eba1f4c12786df00ee0b72049c02101260a940e54093818a000402f8021061a0c2c0dc8581094e024c29b817f0e3a2b4413a87768127017c06281b906160004010830d0b022b4438e827f0eb9023e3af827f0e3d017e062800100be0084186830b061217d42f281ab01c611f40478093016e073c0f3875f0e3e09fc2c08ad083cf04dc12282e30cb21ad45ef81d283ab070c0e9ccff0a8e14743a840b780f200841a6830b068e149c148815d07f22b440e18b5f035a09fc3af87630ea21bac05b8752812704dc03c8021069a0c2c1a380930a4e05741fc81c316be07e40d64093839e07e40fb871f0e461c3438485050abe060412282df013a19542668764811f04dc03c80210a6e0a8c3e9824b0f7e023c0ae8bdd02ea149c03b81cf01262b440e987790ee21dcc0adc2450456056a0e9c275085a1c7c3898243045634ca0e7c2b105561dfa049c13703f207dc38f87130dae1c2465e818114d6024c11c41ad8e3e1c8c38986e70e2a02de12280b681c706b4010408f811e038a0e4c34706160d341fc8b5f048a151c35886bd0d96196c0e781c918ce1d120e4c24505620f8c0e485af0f6a133c39741cf98ce1cc20e4c3e3016e16bc37e84cf0dd106ae01081ab035b0a945e141ab818a0004010830d035606b42578487088506b603c870f018a0004010801303920a8c2c881790359072606280010042129c03c870f00be008400981ad087605e45f687d30e56057453581810d2207920d5c0790e1e008400985330a6e16342c4878b0e9a05e4107882f153e059c0d5890a818b01e401080130b9a03143528561177e06d404b8cbf17d605e40e3878b0e1e1d34395816703ea2a420e3c02100f21a940da8cbf117a071c2f0875f0e3e07e40e441c780421c5c0e38757039306b413f859515a106d65db8790818b173403c8021069e0cfc2958be917de2e142b0859b17e6167a04bc2a517ad017e02f80970042031403c88bd030f2fa435240c580f2008445e8b84812f0084186830b000216040008097004203142fa81c9036a2f0c38f410b844a1f0a062c097000203140858187028906e60fc871c830f00840a481b50e39051603c87908217000401084a70395031601087d50bea1f4204bc05f00f200842a081870002042c45e8611037206d404b8bc30e2d025e02f81870002042c03c8541004222f430881cf061a0c2c0da81d3012e1c342b38514812f1c8c15880ff00ee03ec062824500420d3412e855f025205143258c0f0a0a1f4c04786d70e2632f44ea80970d621c54365822507c216b20e9c05f030e000403c8541004222f45e18610828b091436786b313aa05143bf82b10b5a0f841f181d1844a1db20a2c6570d9e008415582df05c609cc12381d1148a0f8c0a2875283a31d8c04787bc839f00840008079039e06d45e1870e82a30f841128150836b07444818ad1094e06d453d41d180c6241425381ab1301073e01081b9861a0c2c2c041878a82061a085c02100f201240e187d30b9a042c0a487830e9a04fc28e824119fe1bbc35985270c6e1d9c0dc80ff00ee08b410a8165038a15220dcc079004209c4152859119621c3c0b281ac8217008403c80490fa6) (ReplayFast.packedGroup 6 0x11429b80890026004402682450b9a014c158805f00910226226830d08de02d40bd405f8cb21ad4008804d048a008400685fb0b9a151428e8088802701140088021001a17ec0094053801a00842f385fb0ff5011600680210bce17ec3fd8021001a17ec022807903e20d1c1a785e70072113426f809d13290116022805300220ac402682450072003401085fb0b9a0c243bb805f05c6196435a80a51935017e09e85270dfd014e00680210bf61d72022c0110562013401c844d001a00842fb85fb0b9a1d74122830d04e6011437a865908de05ec31c8533088e0594658404d801a00842fb85fb0fe900e600680210bee17ec3fa800d0042179c2fd85cd0fd600e4237804d0eba147c64d86b10d661af436586370cb6014c010800d0bf61d742f380110b9a0d3c186830b068e160425385150a661f8c5b0871d012e1ddc14784e30271014e008800d0042179c2fd87fb056217342ac85ab099a04e2026c021001a17ec2f3803908de00443fd82b1048a173403c830d06160c2429b85150ab215fc02686b10d7a1b2c32d85ab009213345b38994809b151428e8b9d0f6d012617181430fa61b7a009c2a10371004600680210bf60512006c04d002601e42e680210092014c35288bd0a6a1e0c18680110616161c2b08bc10f160c3c3c085370e9a1e5465f872b001a0c2423e84910f1a22e40be8cc70d621a5466684cd09f5014e062804980260512006c01100420d3c19f830d001a0d1c6214013801a0c341a7801100f201341a3833f0042012416b8c43012609c42e68013008e03b402f81b703fa1aa433d809b109202dc27786a503d6014a02fc2d705aa298a009c00d061a0d3c0088079009a0d1c19f80210092310c04982710b9a004c02f808f018a2f1c35285611782072c0bc405380a6178412440c597d20082047c05f001a0c341a7801100f201341a3833f0042012462182710b9a0c2c0e6809b038e1524295823b0a2a1c842b3827f0e19017e006830d069e004403c804d068e0cfc01080491886024c13885cd00be026c05b86a5040e023c2a48c910bc21dba05bc00d061a0d3c008804d068e0cfc010804905ae310c0498271061614ac11d85150e42159c1398b770219026e5418bc680bf0034186834f002201341a3833f0042310c04985cd0026081c5f4809b178e14cc0bc4049809a01e40088021069e0cfc1868013061600341a3805f00920b640a487d30b0e024c6218ad1016e081c04d87170a6605e463240b795d6008419f81b70cf610e4549405f809a0044010834f067e0c34185800d068e161c0498c4315d6017c56880b7036624140db8a55087219ea05bc02117d22bac2e681b30022008407680790d4a15845e08a87086610e449d81931219017e0268079004207dc5f486a5197e1ccc2f0873e809b0044010830d061600042c5857f0a290046010833f0022011c1508079009a0cfc008804700420a9402f879d016e16842f28790816f01e40268021067e00444fd804680bf01e4026833f0022011c01085a700be12dc5c28001018a184202fc079009a017c3b3874d0f12008419f8011008e0a942d085cd016e1b4435a80c519fe1e52062c07900420cfc0088047054a0a5c3c840b78abe0adc2d38d1d0b5a0544377405f80f21e24010833f0022011c1528007068e159c293828f009e1bbc395813f009625dc06c826c809b008419f8011008e0a940268757047a017c00081410fa20a5c3ea851f0a8e1acc35e86370cb6025c3b78527051e1be4399813d18cd025e11e8273008a084c0f88b8680bf008419f8011008e173404b87d0809b008419f8011008e0a9402685cd0bb2178404b87fb1b5e1fd2026c14900420cfc0088047054a00040a0804d0ac2178c2f28bb10b46038c11e805f016e0aac13982df0cb21ad40e987f4816f008400085e50eed017e01085e5067e004402382a500f20b2c5c5404d82920044010805f018a14242ac8567039e042c40580b7009a1ac435e86cb0cb60b7c09182730ec616b468e83e107c61bac112875282471dfc2d683e107ce0f8c0e886ec821700840628567067e004402382a5052e10fc010833f008e0a94572404d8a8e33fc2a5851b08de01343ac409d8302027205bc75f016e1de2062c05f0002050419f80110042011c1528079185e001c5ea805f000e0c24689405f8002050402f80210ace073c062875d0eee052411e827305be195436587fb148a091c1f187c0818b0524010833f0022011c15282970216031405b875e818b159c0e78149048a075435886bd0d96196c63380c505bd042e010833f0022011c15282970ace073c2ac830b0ef21d243bf8cff0d621b2c2d683e107c62d7c3b6405f80020524010833f0022011c1528079000e0d1c2d18c2f0a56017c3af80b70ef2149c147804f00a603645d440b7847a200c1398cbb0caa1b2c5228d1d07c207b4085870080bf145c0a482450a8e1ac435e86cb0cb6319c02f81cf05be02dc062c2730ec61c9468e825f0dd502de01a83750ed1017e0a48021067e00440e18047061a0c24293828f08fa0722008c0b700be004404dc021117a01e41868007068e0c241008be908fa2e44352800109ee13e4221819115ea36c448987e90fc21cd42678928802302dc02f807900420c3400983090a6614ac29b80110f2a1e2c3a6820708fa1c3c0bc878d02ce)) (q (ReplayFast.packedGroup 6 0x68e6488c2c8313005c534806500b6265c00b8a6900c2325455b417b8b720bac665410183ba0ba410640c78806006e1d6801a812f105c0634017802e2cd404b40c786de1264274854f0b6e07140c4808794d6079200dc38b003a335a00bc319004a025c0ed8087034606b4075832d002e006c031890e8037279451081d501de2aa200bc319004a025c0ed808703460dcc6108101191206b4075801700c623c400d80c7027a198c47d89230cee355c1ea892102f624aa063c0eb1291005e18c8025012e076c04381a306e630840808c89035a03ac48c89ef15b628a456c8017027a019c1d880c6810f025c04380ed01ca03e2043c1db012e009418c808703470cdc6a84087835e018c478890900c6246c03181b5034608440438924835f2b4448c8a91035e2b6c196812083b700ac04b419d85e606ec55885911a8a351a04bcc3d14ce025a0bec98502fa04820b1c059123d048621b8b3a812f009407180d901d6039407681fd0632017456880970662079c4f74097940a2c5404b8a3c82370bdc20d40e381c6076c46e40e380b2078204bc07d15ad00960cb819b03be126401280e306ba025c06c80e101ba04345348065065a26bc4d8840512bd038e01280e306e6008c337804f0242312a071c1df132e077c0ff402581c63324071811b03be00940f983730046013c080816314d2019403088fd126223cc1968d5682c70dcc011866f009e2e44016803f09ce12640f78035090606742458c4b09be04ac09980691a6a058c261850b07fd038e100803d06ba080c1b9806f183e00b4011819d0256038a101c11b03be2b12100c11b01f6009608d802503be07ce6ae89788237046c0f980eb1826077c0f980eb03ff018c47241f383be07cc07280ed01f203b407281fd865a267c4dc896d03f701f44b141ed92de26bc0f6895e83e7077c08d88e50236018c60941ed80fa2b420f5c8e503c3018c4d6411b86e6046c61041df8336016c53481df01b2017402d8a6901d62b44196805b14d2039402e80ed03c2079e56b807d1451078602e89fe83bf01640edc05d12310756196807b01320bdc2058ae083a70b542ba8c27027f194409f40e389ce126407181cf0aca15a4260847b09bd01be076806e83a3047c32e41498682130203cc079028103e604b814901d60d7407c8106839b35140e641cf878a10ac1c08014839b143c1e2850d088d072e036806b07890726020806b0029045e2708b6503c903e61b9803f0046334c60f81e1019e03e46448117085600541c080748273041c09c836c838f06fc6d341c5893213a426f41c380f214520e0c1bf034d050e1ac84e9028506e659a88e6836f2cd447741b5863224fa028c3af00a106b60888cd8835700ac4e241a789d232d20d2cb7b0c51064e015898e830f06ec66e417f974e184a0bec1af133105ee2cb80ef0389059e2be860a82b7126433e415180e235920a4ccc901f1051603e8d5500f5049e04c807d00f6102c56882f715c102961a0833d0b82047c1fe407986de0ef425080e2804b0d6424c84e700f2041c05281270049050e24c8c7082830dbc5c180e2827f068c1088575050d04f61998c6e804b166426040018002009209cc00106e104ce0008c588153000405441078002041a013c001004d04be000849c824700042b1410d80022e02085c00107dd040e0008b6a81c700041ab40c580022d5a00ac001002902fe2df856e816f16dc20e40b5887a2a2a057c0711a09029600084e706b2041c0ed81c51949027657d890300ba236a04dc05d14c502661968d9680df00040708373193a31ec016803d17461274097823300de067a04bc00118f60d740678106812715b4136408f875a10041e6408987023412037c00109320d7408384e706e600f424e806f03b6116455f8c7314ba215203cc4f503be1164037c00109320dcc01f8359107e31fa02fc57d18e9014e1be837f1916119a026c5770959012602e88e4808b018c02c8a91007300ac4c2402180b226aa006c2810019004e4dd80f112cd00460c084e0801b14944598ce50af1001e0f98bf716c10006009800d000200845aa8007155a00da000c021001a0f6c022805f0026008400087b90072014a000c04500be012400880010bae01bc026894e80df0124122804500be004c008800d004215845b98cbf038222f41cb8beb00de11bc20d83e100f20114184826f0112012c4df4089808a1772037c06f00be004400980210ac22fac45e800d072e2dcc0d3841b008a012412283e1034a01e63cf87a119ee1bc2037c01300420c3418484d51b3a01ba02fc5030025014e3d5830f0fc901360098021007314cc24380388093004c03c8021009214d43c185330f160c3c28187808093004c0248491009901260268079002600340108781090e01243c5404d9afe01e401c878b001a00843c08049861e02bc3c14039802600841868ab8802701e43c88021002600e43fa8049002200042eb88bd0ff50126237830d061214cc05f4039802200340108007155a19a401b401380f21e44010800d0022000401c87f50bae1fec5b986ff055e04f42b080130eba08f402287b7167a1f0404c8bcb198e0f8435e87f30b8e196c3bb82cf04e6265416d40458206003201cc01110be0032009c0110002003403c80210a6e22f43c887fb0bae12a43fa4011804200342fd85f70072) (q (ReplayFast.packedGroup 6 0x2f740bc800f010505360208499097e03140698c528293028c00a408386d62d6c06a8c910242138c13281e4810332443bd826680d70204274806b06d6020c25a86a71a32048a041c06b0042020c05cc02902da05c41aa8014814b00a41b584d5171e0ca2042c36b073e0eec19484d507f901ae035808109d2008405e8085096e33ec5ce8228810b02042748b9f005201ac61180b9004202f406b849902f62cd40428cfb09922e7413680a514d607bc0d68741029a0d2c231817d03be012c08281f5132d0416426882904f620c2052c1590836029419081ef03ce056c4128877040a041423888a8810b00a40358c23065602042748b9f0172008405e849902f62cd40b0836b034212e40f781e702c629ac0d68741029a0afc2728b63018e118c0ef81c3070a02140a480c507ca1bdc02581b88387118c048853f00da304c28a8b490ab205042ba8883119220444638389070e085a0d6c15d1772047c23181e082c7056420d85c102c6021406281678f3605020b1c0910a7e2ad400481c2801b1d5400687d68293006430f414195c2017403188ee8173008403580bd01ae05ec59a808109d2099c0ca8d6505fe341c5ce80b902ba04640fe81ee8173053c05c841a81670ef46c0406f86d61354037406b816601aa092c689144a23442e988a080d70204035817b024a04a6355809c824b008410c8029005a0272035c06b016705ec014836b011719bc04e406b804200a407d804100d607245ad8163011604940628d65035a2e7429a82691a9e04a2016c36b18f200b426b8d428103008424c802903aa077424c836b029206bc05e817b045e06ec0ae802916ca0084040832103c601dc0b0816503de059c20d80a5036a0d4c1de81410a2e06dc0e78879101a02cc40d41cf85aa304a0dbcae100ba018c0db416789320dac0d781e303de2d94190802102c217342dc84e3058e059c5cb8cd10a560734456889b1156227415e881a82cf17340f7807702ce01b410080c5039e080a102c87b04f22232101c8091056214c423851f093d08063ba81ff8f1e09cc3ad416782ce31d430541dd86d612640a48029035e078c0bd809c81030dac24c81af00520584611803701f6020402081dd018a14246528121025107f6231822903c105260148021093205240eac08303890526010817b093205240ea81fb86d62cd40148c230316045c1908aaf1ac90756010836b0932052459a80d704ce00a40bd814d032a062c0f28117173607520f9c1f303f207d443141f3904607dc41c41d583de07cc06281fb03aa09e413a887883ab075444541fb83aa20e20f9cc150f1e07dc39c41ef95a2017403188e083cf2b6c02e806311d10526010802901f6010403581c916b6058c092814883c30784289889283c30784140827b11110786437827710e9077e42e886b04f6216a0a4c0fb00d60dac24c8161173a04840a4412581f60104010806b16b605ec0ca8125013b027457d806511bd07760d78c2d04ca04820a4cc2d025214d40a441cf839e21e413c888a83b7350469783f110ad076642b81e509c507560e7882b04e620ca0e7c27f04ea21c20e6c365110e09cc44a41c582da05c400a8345098906ee1768d85058a328a0dac36b035e17040c441af85a20b342714011979a0be45da8b71002106b61bd80aa835316dc20b8610833b233c46585d7113d06261b584df06420ff20c3c15b104a041443e8279111d060e0c18187110609fc4514187850a0a0c43a418390522134140883682fb208440a8285103105ee0c8802082c7311c6838c2482b70b4c4398824816b212c05a41358b2a1452090cc910ef609a207ccae108162c62063c11f0b820fda04dcbad08022af204ac3c3191501be1f8832880430084015809b00de03e40728d5d0129026e48f8063004202560158ad480ff0cac6a84025842201fa010c025004202544bb8c951581025602d8025004200ce64a809a8043009454b4017802e0082012c02506ba03ac07280ed01b2325401e80c708ba00cc0908095154d0486090813500ba267a09ac05d137225c44e4833303f5048600f8ad1114e2b8408083130cca16945c483d114763124500410186662c6a019c49918a611741b5802900660eec20b815b0b6e025c66f81c50296060c1fb403389d21264629836b039a13042be81cf078a0df401940c7804a325400b8ad300ba266a02ac6c50d1635e2012c05501de009203cc43706660c541ea4025818e009422e8101026a33b4199806300f204844c341358202031c0be410191ca031e063805d1825031e01280550202117402c80c712490406097868d00121ab405d81190061031e012845d1ad201541dc80c7121e007c09e86630cee24ac1ea87fc818f13ac0a184190b1e0bec0638613046614b42aa40c789d6050c20c858f05f605ec30981350a5a2e4c5c64055923e06740b181e1004a13ac0dd8187020207645bd86ad00aa0bcc012845d0052062420d80e702ba029c35b832b138a27343fe80c712c5069e0198238833b247c012805902fa01e422e8ced066604844c6417d93c60ccc0be40798d4226240d4898680ab0dac24c805502320e8c23084dd00620ff4004834106a2165403c418989d606ec08081a710b20672012c017123a005c02c899a80430084471805d125d00860318020802f06241b98017004a0c64011833703dd) (ReplayFast.packedGroup 6 0x126401480a918a600240ba81bf195e0a9c0ab814f006202140634003804206fc0b0844106d612640ba818b00da12bc00180a9054e34140e88bb317fe0e8c11c406d804206fc0b7818b166a06442148499098e1614044835317b6074457081e503e501a60008027001a00840df842908c600a41738191166a031407580e7006e0cac008400d804200040df80270852106c0348021000206fc013842908c611040ca855102ca128c257817502de0a9c3f9812500da1e1c3eb87db0ab60032036cc8b0ada0222034c021000206fc013842908c61264263858502de1f3c0444027804211041b5800109320d141a084b10976009c034806d1862108c2db8857012215540398a4305ea024c0c4812b17f502460138069004200041a28341096212ec036842305e22e9c039406d88820dac01481bf02c212640368a43018a054c01b8189020635942de80ae80db00a40ba8103054e055c0a78037031206d40a88bb280d3009c25d84b100421104000836b0932024405b855500d2290c0bd8805060901a6010802909760d741a28441037e05840ba8103054e02fc0368069018f34141318d64817f0a9c1c88a5701ee1a7c1df8bb281230d041b5819103a202442de8d05073e0fd408c8d64804f000405f802702361072013c021088202dc2aa849906d612c405f8a4309760d14063817b060a18240b78026818f0084000849906d612c405f8a4300520d741a28191166a0bdc2318093020635941958069002103160c58b7a817f008425d84b106820d142208001016e155405f841b083a182c07380270b6616e41c8800f02be34146478238817f008422080b70002155401484bb09620d741a2836b037e126430980bf032205d40c58103054e03443f980f709c601a46318d2c817f008405b84b1068a00a41b5849902061fdc1918329006a04cc0ae40b7832a0082055c28b016501be0d785c107f9000e1b5839f07760fd462983f3000601ba054c3bb06750246258834106d6126442b869f09c604745fd4041882210f42038a88804f16cc2dc8d05191a0054038837f034d00060108ba30001006e5188aff00fa27da008c01b160900060088091004200a40ca844102c212640c5816f01fa010401380010786040c25d823907ae034405f4089805200540448c8a812700a435b816f01523592048c021002205d4048836b00520084008817b02c2126405584e9096612bc1818b35032a308c5f8874105fe300427282bf16c6031c2318093019a0412055c36b0932290c04a8195044e07ea04ac19505f9024e49c89b881230084008817500420044220817b02c205cc04a84b1095e009c07d80bd012600240488b9d04da027a049c0211916024c04f4095804200441b5809501f602f405584bb016e2f440918b9d0012024205bc02106d600a424c80110316025407d8b3502f602ac08b844d0976308c1958ba7017a10bc0d4857d016e00240e58c8a816f02441c2831103cd02ae24c8021002205cc04a836b02f6020404fc18702b50256014816f0391020e016809c80e7184c05b860a80d70e84055402780820252008c17b06d6008424c806b002200a403980ff01fa2cd40ca80410106155c04f8bdd099205b400a8027019604840628155110a300401b84e50d3e0c843fe80cd1025031606280cd9a3e247a062c3490281027e0088021005201ac07f81950aae0e440bd836b166a03f4041804100e6056c24c8179013e12d40508c8b021a0f04067841b08c6013c01b815d06562214272832118261ff400d88131a3e236204fc02102f2003c0ca8161093213246a7853f0216027c06282ff06862a3a062c0cd018a055c0c1869f08c50316014815d08360214018851504ca359204fc0d5021e044c6b2404f806a2d7c0a3402d86d6013c337802c810701cc25b84b90042004403581610082045464583c3072234a429f407386d60084008806b02f6126407f80fd166a065402080730986329404f808280e70044010806b032a155c0bd8171004203fc1c8836b00522cd407e8041032a058424c818b02d603140a681170002034c06880730a7e2dc405f851482b72b440f7806300ca2cd4482412186d613542e08d88822b05c4010410b82c202940d140a180520dac26a810b0651027e24c81af022a0444656885717f6138a008c17b00420044014818b006a1adc04f80a1176a00441b5817b00d613a40108257006a00a435b80a1013e343424c815b0b1215f45c981a902421fdc1d3837d16e206bc6c9415b89d2126426084c30c660d143fb80c48143136404e401186d61264274806b02f6008400885890afa00a401b818b0722028459a8117064206545ee802902c203f40a68ca502f21454007838281431264274836b002200840ca817b014217a40b182fc814302740c5819500520dac0278c790cde04ac6b282e5083a2d7426e8cca80230dac24c84e900d605ec0108ce70982130c1a28029006e06540c580c502d605c40508b35022e04cc0ad815d05da004400080fc82b71264274815b01fa03440f781cd111621e413d88aa80371ff4609801b1691056e2f98bf109c504ce0d78b9a814300840b58029018a062c0ca84e906d61264099815b01422db42f681638582138a050c4e90042183c2dc809d1aca0284027415b8c2618242dc8b6c826712642748c31083a04cc2db81888107)))) (q (q (ReplayFast.packedGroup 6 0xba018c615135900be30a8a69005b016c4d64027802e2b52010c01d00ce33cc31586528033005c30a8c12801b15dc00640178c2a005602e899c802329043458c6c801b32a461d808e80170e2c1e78c6c80130024005801701da248a004c00d0016002406c892280130024005800d002200ac00a401180c6044400886ab00562c4c1968ca701ae280a00ac063164100360058009000200840068aff15ce005401381f10816006407289f7003628c404c832b005e2bca00ccae70aea102c1b088ff075e0f345c480190cf223dc03f8376804f0b544a98b4f149603945d1840b0aea0ebc50b8ac7027e0f32006c00b15fe0004004800b002a00341b0840b146200ec1d7892306ba03944fb8ad9037a0f2a00ac0630029008600580eb002e248a00cc0990c5e365449e401780c60024005801580562b62008c001001b00ac594400b80160034007c0ed00c6247a006c00d15a9002e00584070b521734000841b001e233c1698be30b8620ea005c00b0002005400b801901da004200cc0010022039459889f903a62d1a00bc06315422e8c4a640158002002c075801180c62532005c00b001100360158008801700040158ade801300244d0805d00162b64004c00d01da0034004801100ba03ac0728999130a267c0e9895c8023002c4cb8407001a002c0728ad7002204244f7401181b228a2007c8cf0b92227a006c00b03d60174608800b992a002c006819b128e007c03c8948801b002c004890e801700240058059138d002e00c804500f2336a004cba30322038a003c0630091000601081970001000e01d8c04800300845d1800100060cdc528400382f6005c000c45d0002000c0978021000e160c2c980090766058428a83dd189d001e0008003025e00fc1ac8021106a00f404e800106b2008441a8003025e00fc0ca8007012e052c20940078d1a10540778359004220d4097803d007e2e7c17f81310281000e0bd836b004200041ac81610932000c00385930b1e166462183030016065417f81bb095e12dc0bc80e91789001e001817b00020dac0108499000e00342748597148606fc04a400d804200041ac816109320c0c0e380f508823134083809c800f00840008007028605cc2cb400780420dac000800302f61264003835b01de065417f8d85058a13946008029032a0bfc16182c5166a03b40aa803706420f943fe4007804200041dc800302c231341db83b51a0a18d40bd8499038e065417f8237076a03a41e98075017214fa001c17b000e00fc01e809d0002003401080070016000c00784af096e05e412580e917b9003e000800d0042000c00383b91752163c0ca8b9f07b603a45ed8bdd04022bba006c007007a00fc0bd809d000200342748143083205fa006c007007a00fc001817b004200041ac8499001a13240b8814100422e7c01e817b0f3618f4648815b0e8e30540fb874b04f61e5a006c0210882001c001800107720dac24c8c07001a05dc25980810f262bbc0ff8746801b00842208c07007a05ec00083b902ea027c01e803f16de059a003c00106b212641b5802102c2310c62983b7076a34142648143189a06542ab817100020f4c29f400382f60084000835902c212640e380f50882313408380ef01390006010816106d6126400081bf0052000c0e08007001a108c007825103220c1416282c3148600441a580850269003e01081c108460dac0b0800f0b82004400a8515073e344200ac1bf0436165415382c90695003e6648021032a06440c5823914e20272006c0070042000400181c109320034128800f164a064404e400f853a05a2006c0210002001c1b58029001a0644664808a801b00340108001000607040038041083e06fc1b5802902c212640c881951aca33240078323006a00542ca85851a6a1454038806b18aa009c62984b5033a193a013c3c1194a00b409640158106130a007c0a70251001e0108001000607040b080e7000e0e445cf8195002a003c1b585c1023e004428a839f1b55004624c858504c602ca007c1bf0316058424c8b7b04720464018800f00e205e428a85850155001e00380210006000407382e7038203ac014802103162dec01b832b08c62cd40c88010800f008400080030382106c00340158436165429f40078042000400180db01ce070423180210002000c0e080eb000e06440db4007801a00840008003038206fc0038015006a05741518068802b05b4014836b0932343435b80a3002a071426a84d0800f0034010836b0052064400081bf026e000c0c5827102c205e4005806d006a2dec68686b7009e0aa40138053096a0674167800703e60402036c021000600040df81790016003c006819506d62cd40c880eb031607040b0808702ba0e4403485950b0a145403684b50142304c34e81f503f22182036c499194a06bc0ed838280d3130c0528124804f130c26a8124801b0084000800303822e7a003c8b510fe225c432823d000e2102001c021004e000c00681910042126409c80a900d2314a006c0030042009c00081bf085200340c88195060a0b0c3578ba30139010602080b480d300f404e4003804211040138001037e10a40ca855100d2000c1738499018a02a46b28c5302320024018400380420644001818b06d600a459a84990152314c004806d0b0a12bc682839f00de06941f681d880db) (ReplayFast.packedGroup 5 0x15dc21c83170006199c19c84aa80071a3c18b400195aa003c00180150c2a000466480e500122bdc06c8c890081000e5a480070c2a0004004800719121854000806316a2000c01d801909e6012c01f895511ee011449e404b9282254c54688f88077001c64486150002018c5a8893f066e354401d8946804715dc64388508033008c05e8bd48013013c63c400380ae00640018009191201740288019000600246448057005200042e6806b01b2332407281e9114e0e4407c8869118a055c0a78037103e0cac02581ec80af000c00c800919120052028c0510032000c0048c8900ae2e8c60940578032000c0048c8900a2015c02ec0ed1825015e00c80030012322402885cd01f2095460980d9199203940f688a700ae0d8c60d40518032000c0048c8900a203b4003405180ba006400180091912000402f80e5134e267c4cd895d008b0cb4653402f88162d1200cc04515ba000c022801901da11e4017819702022c644d685cd01da03e41b183770cea1a1c33080eb15a201446368a2901ae27ba017c479008a26b400c836301d6011400185cd003203b407c8ad10b4215cc466802f083601a4195825508ba0da4046842711ad01a66b9837680a701744e5404588f20052017cc87060e235a001c02f0006012464489a8800701ac076802f1912000c06c80e50092014c022806d065601a2029c06f0093017456a4003805e105c029800300520da419a80490649000e001806f805e32244df806b01b20394076806880a7000c03580ed005e0394644805300da0cac06c8069933e25c44b1807d00f60bdc4dc4053800601ac076802f01ca322419b80690722271462088b0800700bc20b800306d2014c03740498092063a037c06b01da01740018b1900d600bc072806d0656322458e861913fe10cc00580eb15a101b60148369082e343401b80c1017606140cf8d65176a16ec665400380d603b401780e501b201cc02e806f114e0d8c20b80750cda01b458c8071163a28e44ff8497000501d63308ceb13fd01ce02e825480d30cb40344071940e049c51f406f962228dc4fe807d00f60bdc568406d863e0e64064406b80be24640178c8900be19c2022c369082e0112034c3331381017e0178c89000d001619180050291014e19a818f1a1a01262dd82ed09021842022c335086a34341d1839f08b6117c5da805f03ad00be01780d901ca03b40228af707220122027c1811a7101264f98af9145a0e2c2008109118a340c4ce4045805e03ac07680e501b22bdc020c04115ce10045718a2b013227c2020c9f315e20cb4546801a807f34ec01dc94511ea100469e402f923e018c56a4017802e)) (q (ReplayFast.packedGroup 4 0x46199801115ee0ccc00e8cf30cc619dc6ad80e1143a00844bb4013800611e44d0805b14d9000e009819101d62ba40728a9d0036000c508401b81da2c02001c1b10716000a009c01301d603b423c80d901ca2b94199800d13ea267c0108a2e80272c0c07580ed01b20394199801b15cd003e30a800e800b0014013400f80160004021400b800229da002c1910009001e02d8960800b066c643891f0056003c0028023001629a4012800700ee016c0094007965e284406f838b000e291a012c40d00560ccc02d8ae501be03c44b88d9712c5002e643800b01ba00946c8837506660134523402594b2016c01c400b8056002c0d8800313be0e2c02d89628017321c54e83330015008e540805b0355005e0c9805b14b5001648f800f01d6005c57280e5072203ac1838c87007a009402380d9068200a40cc821d000a105c0ac85a110ee008a014cc8718660cdc4578d910716279a012c0e503420c1c6438391005a00a401a832b066600dc5088a9d015a009201acc8718ae002e00589e6805b321c6198337115e0e2c4f94017801e2bda002c18d06d200a400b803516f60744002401786d20c740ae83f505d20e8c356400f801e005c0078a690033016c00ac02b1339003e076891e80130194016400780ce00741d780550d8a209c09d86208007) (q (ReplayFast.packedGroup 3 0x22006c003066600260cd8b4c800f0f1c001802f06ea0364524814501ca284a002c003150a252c0768b448007000c0308003000e11e4002897c800f06cc000400580b2000e00180011aba00140018030800b0124001c19b000a11e448f80030012001448f800f0007000c00381f114de016c061400783220ccc001847900260d7c0068017000e0044078809b1aea2a4a008c35f066600842008d7513b6016c4ad400781ea03cc0038010802f0ccc00e8cf30cc619dc6ad8ca91502004607a8a64801b004c1af8333000611e4008801b013635d4006801680430d7c19989e90812278200dc00308f203cc4ae805b13b9) (ReplayFast.packedGroup 2 0x300ca000c0f8800114d1000e56a80190016005402d8059000a000c0198900800b000c53380008007000c23c8053000a11e4001805b13490016001800500b202c2002c00703220014003c003000229ea002c003000a2a14058894b15760d8c00f8007001a0ddc33a8661027a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20278 : (runProg 6 (evenMask 217) (s20278,get4 s20278 0) p20278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h44 h56 h66 h68 h78 h84 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u34 := (R (R (R (R (R Z7590 u21 21) u44 44) u85 85) u98 98) u108 108)
  have u40 := (R (R (R (R (R Z7605 u21 21) u44 44) u85 85) u104 104) u108 108)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u38 := (R u40 (R u37 (R u34 Z1906 34) 37) 40)
  have good : Claims4 f s20278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1234 84),Z7232,(R u84 Z1234 84),(R u84 Z1234 84)⟩,(R u40 Z2437 40),Z3307⟩,⟨⟨(R u78 Z486 78),Z5616,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1513,(R (R Z7468 u44 44) u108 108),Z1513,Z1513⟩,(R u84 Z2682 84),Z3722⟩,⟨⟨Z724,(R (R Z6933 u21 21) u85 85),Z724,Z724⟩,⟨Z1655,(R (R Z7619 u21 21) u85 85),Z1655,Z1655⟩,(R Z2909 u104 104),Z4244⟩,⟨⟨(R u91 (R u84 Z967 84) 91),Z7079,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,(R u121 Z2109 121),Z3188,Z4516⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5296,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1356 u89 89),Z7308,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R (R Z2486 u104 104) u108 108),Z3417⟩,⟨⟨(R u91 Z550 91),Z5735,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1544,(R (R Z7499 u21 21) u85 85),Z1544,Z1544⟩,(R u101 Z2740 101),Z3813⟩,⟨⟨Z761,(R (R Z6965 u21 21) u85 85),Z761,Z761⟩,⟨Z1799,Z7673,Z1799,Z1799⟩,(R u57 Z2951 57),Z4364⟩,⟨⟨Z1095,(R (R Z7102 u21 21) u85 85),Z1095,Z1095⟩,Z2211,Z3208,Z4560⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5466,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1398 27),(R (R Z7363 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2585,Z3575⟩,⟨⟨(R u68 Z608 68),Z5787,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1584 91),Z7554,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2800,Z3868⟩,⟨⟨Z787,Z7007,Z787,Z787⟩,⟨(R u101 Z1891 101),Z7793,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3052,Z4414⟩,⟨⟨Z1140,Z7141,Z1140,Z1140⟩,(R u101 Z2320 101),Z3257,(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z5535,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R Z1470 u25 25),Z7409,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2632,Z3633⟩,⟨⟨(R u78 Z706 78),Z6890,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1630,(R (R Z7577 u21 21) u85 85),Z1630,Z1630⟩,Z2855,Z4112⟩,⟨⟨(R u65 Z866 65),Z7042,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u40 (R u37 Z1961 37) 40),(R u121 Z3132 121),Z4464⟩,⟨⟨Z1193,Z7196,Z1193,Z1193⟩,Z2382,Z3283,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4962 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1242,(R (R Z7258 u44 44) u108 108),Z1242,Z1242⟩,(R u40 Z2444 40),Z3311⟩,⟨⟨(R u78 Z497 78),Z5656,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1528,Z7474,Z1528,Z1528⟩,(R u84 Z2688 84),Z3745⟩,⟨⟨Z739,(R (R Z6946 u21 21) u85 85),Z739,Z739⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7627 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2931 121),Z4316⟩,⟨⟨(R u91 Z980 91),Z7084,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u34 Z2134 34),Z3195,Z4528⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5436,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z1372 27),(R (R Z7320 u21 21) u85 85),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u121 Z2529 121),Z3437⟩,⟨⟨(R u91 Z558 91),Z5745,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1553,Z7506,Z1553,Z1553⟩,(R (R Z2776 u38 38) u56 56),Z3833⟩,⟨⟨Z768,(R (R Z6969 u21 21) u85 85),Z768,Z768⟩,⟨Z1817,Z7680,Z1817,Z1817⟩,(R u57 Z2956 57),Z4378⟩,⟨⟨Z1109,(R (R Z7106 u21 21) u85 85),Z1109,Z1109⟩,(R (R Z2220 u108 108) u123 123),Z3219,(R Z4576 u56 56)⟩⟩,⟨⟨⟨Z300,Z5487,Z300,Z300⟩,⟨(R u91 Z1421 91),(R (R Z7380 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2592 u98 98),Z3589⟩,⟨⟨(R Z643 u14 14),Z5841,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1591 91),Z7562,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2804,Z3879⟩,⟨⟨(R u8 Z797 8),(R (R Z7018 u44 44) u108 108),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u101 Z1895 101),(R (R Z7822 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z3076 u44 44) u59 59),Z4424⟩,⟨⟨(R Z1144 u85 85),(R (R Z7154 u44 44) u108 108),(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2341,(R Z3262 u123 123),Z4648⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5555 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R Z2644 u123 123),Z3641⟩,⟨⟨(R u78 Z710 78),Z6897,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1640,(R (R Z7584 u21 21) u85 85),Z1640,Z1640⟩,Z2887,Z4200⟩,⟨⟨(R Z909 u20 20),Z7051,(R Z909 u20 20),(R Z909 u20 20)⟩,(R u101 Z1995 101),(R u121 Z3143 121),Z4476⟩,⟨⟨(R Z1197 u85 85),Z7209,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2401,Z3294,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5040,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1324,(R (R Z7274 u44 44) u108 108),Z1324,Z1324⟩,(R u40 Z2455 40),Z3315⟩,⟨⟨(R Z509 u66 66),Z5671,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u78 Z1536 78),(R (R Z7489 u21 21) u85 85),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u84 Z2692 84),Z3756⟩,⟨⟨Z752,Z6953,Z752,Z752⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z7654,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,(R u121 Z2940 121),Z4332⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z7091,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,(R (R Z2165 u98 98) u108 108),Z3199,(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5447,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1380 91),(R (R Z7327 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u34 Z2544 34),Z3463⟩,⟨⟨(R Z588 u44 44),(R Z5757 u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1560 27),Z7535,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2791,Z3858⟩,⟨⟨Z774,Z6976,Z774,Z774⟩,⟨(R u40 Z1824 40),(R (R Z7716 u44 44) u108 108),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u121 Z2976 121),Z4392⟩,⟨⟨Z1113,Z7113,Z1113,Z1113⟩,(R u37 Z2291 37),(R Z3237 u59 59),Z4588⟩⟩,⟨⟨⟨(R Z349 u72 72),Z5497,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R (R Z7398 u21 21) u85 85),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,Z2600,Z3604⟩,⟨⟨(R u78 Z650 78),Z5850,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R u91 Z1598 91),(R (R Z7567 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2834,Z3883⟩,⟨⟨Z810,Z7024,Z810,Z810⟩,⟨(R u101 Z1901 101),Z7836,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z3100 u123 123),Z4436⟩,⟨⟨Z1155,Z7162,Z1155,Z1155⟩,(R (R Z2355 u14 14) u38 38),Z3267,(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5594 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,(R (R Z7420 u21 21) u85 85),Z1500,Z1500⟩,Z2649,Z3663⟩,⟨⟨(R u78 Z714 78),(R (R Z6904 u21 21) u85 85),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1645,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z1645,Z1645⟩,Z2894,Z4216⟩,⟨⟨(R u84 Z920 84),(R (R Z7061 u44 44) u108 108),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u101 Z1999 101),Z3158,Z4492⟩,⟨⟨Z1201,(R (R Z7216 u21 21) u85 85),Z1201,Z1201⟩,Z2427,Z3299,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5240,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1347,Z7289,Z1347,Z1347⟩,Z2477,Z3339⟩,⟨⟨(R u27 Z531 27),Z5716,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u78 Z1540 78),(R (R Z7495 u21 21) u85 85),(R u78 Z1540 78),(R u78 Z1540 78)⟩,(R u101 Z2729 101),Z3789⟩,⟨⟨Z757,(R (R Z6959 u21 21) u85 85),Z757,Z757⟩,⟨Z1765,(R (R Z7667 u44 44) u108 108),Z1765,Z1765⟩,(R u57 Z2947 57),Z4348⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),(R (R Z7096 u21 21) u85 85),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,Z2170,Z3204,Z4548⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5460 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7336 u44 44) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u34 Z2560 34),Z3566⟩,⟨⟨(R u68 Z593 68),Z5778,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1570 27),(R (R Z7548 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2795,Z3862⟩,⟨⟨Z783,(R (R Z6985 u44 44) u108 108),Z783,Z783⟩,⟨(R u37 Z1885 37),(R (R Z7779 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2980 121),(R Z4406 u56 56)⟩,⟨⟨Z1134,(R (R Z7121 u44 44) u108 108),Z1134,Z1134⟩,(R u101 Z2311 101),Z3246,Z4612⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z5508,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R (R Z7404 u44 44) u108 108),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,Z2621,Z3616⟩,⟨⟨(R u78 Z699 78),Z6884,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1626,(R (R Z7573 u21 21) u85 85),Z1626,Z1626⟩,Z2840,Z4080⟩,⟨⟨(R u78 Z819 78),Z7033,(R u78 Z819 78),(R u78 Z819 78)⟩,(R u101 Z1939 101),Z3105,Z4448⟩,⟨⟨Z1181,Z7172,Z1181,Z1181⟩,(R u78 Z2368 78),Z3274,Z4668⟩⟩,⟨⟨⟨Z475,(R Z5604 u56 56),Z475,Z475⟩,⟨Z1505,Z7430,Z1505,Z1505⟩,(R (R Z2670 u20 20) u56 56),Z3692⟩,⟨⟨(R u78 Z720 78),Z6915,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1651,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z1651,Z1651⟩,Z2903,Z4228⟩,⟨⟨(R Z934 u66 66),Z7070,(R Z934 u66 66),(R Z934 u66 66)⟩,(R u57 Z2067 57),Z3180,Z4504⟩,⟨⟨(R u8 Z1215 8),(R (R Z7225 u21 21) u85 85),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2432,Z3303,(R Z4716 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4728,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1236,Z7233,Z1236,Z1236⟩,Z2438,Z3308⟩,⟨⟨(R u78 Z491 78),Z5636,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1515,(R (R Z7469 u44 44) u108 108),Z1515,Z1515⟩,(R u84 Z2683 84),Z3724⟩,⟨⟨Z726,Z6934,Z726,Z726⟩,⟨Z1656,(R (R Z7623 u21 21) u85 85),Z1656,Z1656⟩,(R Z2910 u104 104),Z4248⟩,⟨⟨(R u91 (R u84 Z970 84) 91),Z7081,(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,Z2112,Z3192,Z4520⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5427 u56 56),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1357 u89 89),(R (R Z7313 u44 44) u108 108),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R (R Z2487 u104 104) u108 108),Z3432⟩,⟨⟨(R u91 Z554 91),Z5736,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u78 Z1545 78),Z7501,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2753,Z3816⟩,⟨⟨Z763,(R (R Z6966 u21 21) u85 85),Z763,Z763⟩,⟨Z1813,Z7674,Z1813,Z1813⟩,(R u57 Z2952 57),Z4368⟩,⟨⟨Z1106,(R (R Z7103 u21 21) u85 85),Z1106,Z1106⟩,Z2214,Z3209,Z4564⟩⟩,⟨⟨⟨Z247,Z5472,Z247,Z247⟩,⟨(R u27 Z1400 27),Z7369,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2588 u98 98),Z3577⟩,⟨⟨(R Z614 u108 108),Z5788,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1585 91),Z7556,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2801,Z3874⟩,⟨⟨(R u8 Z794 8),Z7008,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u101 Z1892 101),(R (R Z7818 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z3073 u44 44) u59 59),Z4416⟩,⟨⟨Z1141,Z7144,Z1141,Z1141⟩,(R u101 Z2322 101),(R Z3258 u123 123),Z4640⟩⟩,⟨⟨⟨(R u40 (R u8 Z369 8) 40),(R Z5538 u56 56),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1477,(R (R Z7411 u21 21) u85 85),Z1477,Z1477⟩,Z2639,Z3635⟩,⟨⟨(R u78 Z707 78),Z6892,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1631,(R (R Z7579 u21 21) u85 85),Z1631,Z1631⟩,Z2856,Z4116⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z7046 u44 44) u108 108),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u40 (R u37 Z1962 37) 40),(R u121 Z3136 121),Z4468⟩,⟨⟨Z1194,(R (R Z7202 u21 21) u85 85),Z1194,Z1194⟩,Z2388,Z3291,(R Z4680 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4988,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1245 84),Z7259,(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u40 Z2449 40),Z3312⟩,⟨⟨(R u78 Z498 78),(R Z5659 u56 56),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u78 Z1532 78),Z7478,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u84 Z2689 84),Z3746⟩,⟨⟨Z748,Z6947,Z748,Z748⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7630 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2932 121),Z4320⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z7086,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,(R u34 Z2135 34),Z3196,Z4532⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5439 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1374 27),(R (R Z7321 u21 21) u85 85),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u121 Z2532 121),Z3441⟩,⟨⟨Z560,(R Z5748 u56 56),Z560,Z560⟩,⟨(R u27 Z1554 27),Z7509,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2778 u38 38),Z3835⟩,⟨⟨Z770,(R (R Z6970 u21 21) u85 85),Z770,Z770⟩,⟨Z1818,Z7683,Z1818,Z1818⟩,(R u121 Z2973 121),Z4380⟩,⟨⟨Z1110,Z7109,Z1110,Z1110⟩,(R Z2222 u123 123),(R Z3233 u59 59),Z4580⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5491,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z7390,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R Z2593 u98 98),Z3591⟩,⟨⟨(R u78 Z645 78),(R Z5847 u56 56),(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u91 Z1592 91),Z7564,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2805,Z3880⟩,⟨⟨(R u78 Z804 78),(R (R Z7019 u44 44) u108 108),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u101 Z1896 101),(R (R Z7826 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z3077 u44 44) u59 59),Z4426⟩,⟨⟨(R Z1145 u85 85),(R (R Z7155 u44 44) u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R (R Z2351 u14 14) u38 38),(R Z3263 u123 123),Z4652⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5570,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1496 u89 89),(R (R Z7417 u21 21) u85 85),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R Z2645 u123 123),Z3642⟩,⟨⟨(R u78 Z711 78),Z6898,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1641,(R (R Z7585 u21 21) u85 85),Z1641,Z1641⟩,Z2889,Z4204⟩,⟨⟨(R u84 Z910 84),Z7052,(R u84 Z910 84),(R u84 Z910 84)⟩,(R u101 Z1996 101),(R u121 Z3144 121),Z4480⟩,⟨⟨(R Z1198 u85 85),Z7212,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2414,Z3295,(R Z4696 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5214,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1329 u25 25),(R (R Z7275 u44 44) u108 108),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2464,Z3316⟩,⟨⟨Z512,Z5691,Z512,Z512⟩,⟨Z1537,(R (R Z7490 u21 21) u85 85),Z1537,Z1537⟩,(R u84 Z2693 84),Z3763⟩,⟨⟨Z753,Z6955,Z753,Z753⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z7655,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,(R u121 Z2942 121),Z4336⟩,⟨⟨(R u84 Z1028 84),Z7092,(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R (R Z2167 u98 98) u108 108),Z3201,Z4542⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5450 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1381 91),(R (R Z7330 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u34 Z2553 34),Z3495⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5760,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1564 27),Z7536,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2792,Z3859⟩,⟨⟨Z775,Z6978,Z775,Z775⟩,⟨(R u40 (R u34 Z1830 34) 40),(R (R Z7776 u44 44) u108 108),(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,(R u121 Z2977 121),Z4396⟩,⟨⟨Z1114,Z7114,Z1114,Z1114⟩,(R u101 Z2304 101),Z3239,Z4596⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z5503 u56 56),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1426 91),Z7399,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2615 u59 59),Z3613⟩,⟨⟨(R u78 Z651 78),Z5851,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨Z1606,(R (R Z7569 u21 21) u85 85),Z1606,Z1606⟩,Z2836,Z3885⟩,⟨⟨Z813,Z7029,Z813,Z813⟩,⟨(R u101 Z1902 101),Z7839,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z3101 u108 108) u123 123),Z4440⟩,⟨⟨Z1157,Z7163,Z1157,Z1157⟩,(R u78 Z2362 78),Z3268,Z4662⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5596,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,(R (R Z7421 u21 21) u85 85),Z1501,Z1501⟩,Z2650,Z3666⟩,⟨⟨(R u78 Z715 78),Z6905,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1646,(R (R Z7600 u21 21) u85 85),Z1646,Z1646⟩,Z2896,Z4220⟩,⟨⟨(R u84 Z922 84),Z7066,(R u84 Z922 84),(R u84 Z922 84)⟩,(R u101 Z2000 101),Z3173,Z4496⟩,⟨⟨Z1203,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z1203,Z1203⟩,Z2429,Z3300,(R Z4710 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5264 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1351,Z7292,Z1351,Z1351⟩,(R (R Z2482 u104 104) u108 108),Z3341⟩,⟨⟨(R u91 Z544 91),(R Z5721 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1541,(R (R Z7496 u21 21) u85 85),Z1541,Z1541⟩,(R u101 Z2732 101),Z3795⟩,⟨⟨Z758,(R (R Z6960 u21 21) u85 85),Z758,Z758⟩,⟨Z1773,(R (R Z7669 u44 44) u108 108),Z1773,Z1773⟩,(R u57 Z2948 57),Z4352⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),(R (R Z7098 u21 21) u85 85),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,(R (R Z2193 u44 44) u59 59),Z3205,Z4550⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5461,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1394,Z7337,Z1394,Z1394⟩,Z2568,Z3569⟩,⟨⟨(R u68 Z596 68),(R Z5779 u56 56),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1571 27),(R (R Z7549 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2796,Z3863⟩,⟨⟨Z784,Z6988,Z784,Z784⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z7780 u44 44) u108 108),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u121 Z2981 121),(R Z4408 u56 56)⟩,⟨⟨Z1136,Z7124,Z1136,Z1136⟩,(R u101 Z2313 101),Z3247,Z4616⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),Z5514,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u91 Z1430 91),Z7405,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2623,Z3619⟩,⟨⟨(R u78 Z700 78),Z6886,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1627,(R (R Z7574 u21 21) u85 85),Z1627,Z1627⟩,Z2841,Z4084⟩,⟨⟨Z822,Z7039,Z822,Z822⟩,(R u101 Z1940 101),(R u57 Z3106 57),(R Z4454 u56 56)⟩,⟨⟨Z1182,Z7188,Z1182,Z1182⟩,(R u78 Z2371 78),Z3276,Z4670⟩⟩,⟨⟨⟨(R Z481 u14 14),Z5605,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1507,Z7431,Z1507,Z1507⟩,(R u84 Z2677 84),Z3708⟩,⟨⟨(R u78 Z721 78),(R (R Z6919 u21 21) u85 85),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1652,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z1652,Z1652⟩,(R Z2906 u104 104),Z4232⟩,⟨⟨Z936,Z7071,Z936,Z936⟩,(R u121 Z2093 121),Z3181,Z4506⟩,⟨⟨(R u84 Z1228 84),(R (R Z7226 u21 21) u85 85),(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2433,Z3304,(R Z4720 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4730,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1238 84),Z7234,(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2439,Z3309⟩,⟨⟨(R u78 Z492 78),Z5641,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1518,(R (R Z7471 u44 44) u108 108),Z1518,Z1518⟩,Z2685,Z3742⟩,⟨⟨Z728,Z6935,Z728,Z728⟩,⟨Z1657,(R (R Z7624 u21 21) u85 85),Z1657,Z1657⟩,(R Z2911 u104 104),Z4250⟩,⟨⟨(R u91 (R u84 Z971 84) 91),(R (R Z7082 u21 21) u85 85),(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,Z2117,Z3193,Z4524⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5431,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1363 27),Z7317,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u57 Z2490 57),Z3433⟩,⟨⟨(R u91 Z555 91),Z5737,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u78 Z1546 78),Z7503,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2771,Z3823⟩,⟨⟨Z764,(R (R Z6967 u21 21) u85 85),Z764,Z764⟩,⟨Z1814,Z7676,Z1814,Z1814⟩,(R u57 Z2953 57),Z4372⟩,⟨⟨Z1107,(R (R Z7104 u21 21) u85 85),Z1107,Z1107⟩,(R (R Z2217 u108 108) u123 123),Z3210,Z4568⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z5481,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u27 Z1401 27),(R (R Z7378 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2590 u98 98),Z3578⟩,⟨⟨Z618,(R Z5798 u56 56),Z618,Z618⟩,⟨(R u91 Z1586 91),Z7558,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2802,Z3875⟩,⟨⟨(R u8 Z795 8),(R (R Z7016 u44 44) u108 108),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 Z1893 101),(R (R Z7820 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z3074 u59 59),Z4420⟩,⟨⟨(R Z1142 u85 85),(R (R Z7152 u44 44) u108 108),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2325,(R Z3259 u123 123),Z4644⟩⟩,⟨⟨⟨(R u40 (R u8 Z373 8) 40),Z5544,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨Z1489,(R (R Z7412 u21 21) u85 85),Z1489,Z1489⟩,(R Z2641 u123 123),Z3637⟩,⟨⟨(R u78 Z708 78),(R (R Z6894 u44 44) u108 108),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1632,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z1632,Z1632⟩,Z2858,Z4120⟩,⟨⟨Z883,Z7047,Z883,Z883⟩,(R u37 Z1970 37),(R u121 Z3137 121),Z4470⟩,⟨⟨(R Z1195 u85 85),Z7203,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2389,Z3292,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5008 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1251 u72 72),Z7264,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u40 Z2450 40),Z3313⟩,⟨⟨Z501,Z5660,Z501,Z501⟩,⟨(R u78 Z1534 78),Z7482,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2690,Z3747⟩,⟨⟨Z749,Z6948,Z749,Z749⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7640,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2933 121),Z4324⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),(R (R Z7088 u44 44) u108 108),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,(R Z2140 u44 44),Z3197,Z4536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5441,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2537,Z3446⟩,⟨⟨Z565,(R Z5749 u56 56),Z565,Z565⟩,⟨(R u27 Z1558 27),Z7519,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2779 u38 38) u56 56),Z3841⟩,⟨⟨Z772,Z6971,Z772,Z772⟩,⟨(R u40 (R u34 Z1819 34) 40),Z7685,(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,(R u121 Z2974 121),Z4384⟩,⟨⟨Z1111,(R (R Z7111 u44 44) u108 108),Z1111,Z1111⟩,(R u37 Z2278 37),(R Z3234 u59 59),Z4584⟩⟩,⟨⟨⟨(R Z347 u72 72),Z5492,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1423 91),Z7394,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2594,Z3593⟩,⟨⟨(R u78 Z647 78),(R Z5848 u56 56),(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1596 91),Z7565,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2806,Z3881⟩,⟨⟨(R u78 Z806 78),(R (R Z7020 u44 44) u108 108),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u101 Z1898 101),(R (R Z7827 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3089,Z4428⟩,⟨⟨Z1147,(R (R Z7157 u44 44) u108 108),Z1147,Z1147⟩,(R (R Z2353 u14 14) u38 38),Z3264,Z4656⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5587,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7418 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R Z2646 u123 123),Z3644⟩,⟨⟨(R u78 Z712 78),Z6899,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1642,(R (R Z7586 u21 21) u85 85),Z1642,Z1642⟩,Z2890,Z4208⟩,⟨⟨(R u84 Z911 84),(R (R Z7055 u21 21) u85 85),(R u84 Z911 84),(R u84 Z911 84)⟩,(R u101 Z1997 101),(R u121 Z3150 121),Z4484⟩,⟨⟨Z1199,Z7214,Z1199,Z1199⟩,Z2418,Z3297,Z4700⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z5215,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z1330 u25 25),(R (R Z7277 u44 44) u108 108),(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2465,Z3326⟩,⟨⟨(R u27 Z518 27),(R Z5703 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u78 Z1538 78),(R (R Z7492 u21 21) u85 85),(R u78 Z1538 78),(R u78 Z1538 78)⟩,Z2700,Z3784⟩,⟨⟨Z754,Z6956,Z754,Z754⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z7656,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4340⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z7094,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,(R Z2168 u98 98),Z3202,Z4544⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z5452,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u91 Z1387 91),(R (R Z7331 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2554,Z3539⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5768,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1565 27),(R (R Z7546 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2793,Z3860⟩,⟨⟨Z776,Z6979,Z776,Z776⟩,⟨(R u68 Z1854 68),(R (R Z7777 u44 44) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2978 121),Z4400⟩,⟨⟨Z1115,Z7115,Z1115,Z1115⟩,(R u101 Z2307 101),Z3240,Z4604⟩⟩,⟨⟨⟨Z352,Z5506,Z352,Z352⟩,⟨(R u91 Z1427 91),Z7400,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2616 u59 59),Z3614⟩,⟨⟨Z670,Z5852,Z670,Z670⟩,⟨Z1621,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z1621,Z1621⟩,Z2837,Z3886⟩,⟨⟨(R u78 Z815 78),Z7030,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u101 Z1903 101),Z7842,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R (R Z3102 u108 108) u123 123),Z4442⟩,⟨⟨Z1173,Z7167,Z1173,Z1173⟩,Z2366,Z3270,Z4664⟩⟩,⟨⟨⟨(R Z455 u89 89),Z5601,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1502,(R (R Z7422 u21 21) u85 85),Z1502,Z1502⟩,Z2655,Z3690⟩,⟨⟨(R u78 Z717 78),(R (R Z6910 u44 44) u108 108),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1647,(R (R Z7602 u21 21) u85 85),Z1647,Z1647⟩,Z2898,Z4222⟩,⟨⟨(R u84 Z924 84),Z7067,(R u84 Z924 84),(R u84 Z924 84)⟩,(R u40 (R u8 Z2029 8) 40),Z3174,(R Z4498 u56 56)⟩,⟨⟨(R u8 Z1204 8),(R (R Z7221 u21 21) u85 85),(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2430,Z3301,(R Z4712 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z5276,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1354 u89 89),(R (R Z7294 u21 21) u85 85),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R (R Z2483 u104 104) u108 108),Z3372⟩,⟨⟨(R u91 Z546 91),(R Z5728 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u78 Z1542 78),(R (R Z7497 u21 21) u85 85),(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R u101 Z2734 101),Z3799⟩,⟨⟨Z759,(R (R Z6962 u21 21) u85 85),Z759,Z759⟩,⟨(R Z1787 u33 33),(R (R Z7670 u44 44) u108 108),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u57 Z2949 57),(R Z4356 u56 56)⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,(R (R Z2195 u44 44) u59 59),Z3206,Z4552⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5462,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1395 27),Z7339,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2574,Z3570⟩,⟨⟨(R u68 Z602 68),Z5782,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u27 Z1572 27),Z7552,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2797,Z3864⟩,⟨⟨(R u8 Z785 8),Z7004,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 Z1889 101),(R (R Z7781 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2982 121),Z4410⟩,⟨⟨Z1137,Z7126,Z1137,Z1137⟩,(R u101 Z2316 101),Z3251,Z4620⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),Z5525,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1447,Z7407,Z1447,Z1447⟩,Z2626,Z3620⟩,⟨⟨(R u78 Z702 78),(R (R Z6888 u21 21) u85 85),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1628,(R (R Z7575 u21 21) u85 85),Z1628,Z1628⟩,Z2850,Z4096⟩,⟨⟨(R Z828 u72 72),(R (R Z7040 u21 21) u85 85),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u101 Z1941 101),(R u57 Z3112 57),(R Z4456 u56 56)⟩,⟨⟨Z1183,(R (R Z7189 u21 21) u85 85),Z1183,Z1183⟩,(R u78 Z2374 78),Z3277,Z4672⟩⟩,⟨⟨⟨(R Z484 u14 14),Z5606,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1509,Z7432,Z1509,Z1509⟩,(R u84 Z2680 84),Z3716⟩,⟨⟨(R u78 Z722 78),Z6920,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1653,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z1653,Z1653⟩,Z2907,Z4236⟩,⟨⟨(R u27 Z954 27),(R (R Z7075 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u121 Z2102 121),Z3186,Z4508⟩,⟨⟨Z1231,Z7229,Z1231,Z1231⟩,Z2434,Z3305,Z4722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1240 84),Z7236,(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u40 Z2443 40),Z3310⟩,⟨⟨Z495,(R Z5648 u56 56),Z495,Z495⟩,⟨(R Z1526 u14 14),(R (R Z7473 u44 44) u108 108),(R Z1526 u14 14),(R Z1526 u14 14)⟩,(R u84 Z2686 84),Z3743⟩,⟨⟨Z733,Z6945,Z733,Z733⟩,⟨Z1658,(R (R Z7625 u21 21) u85 85),Z1658,Z1658⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4252⟩,⟨⟨(R u91 Z977 91),Z7083,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u34 Z2122 34),Z3194,Z4526⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5432,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1365 27),Z7319,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u121 Z2516 121),Z3434⟩,⟨⟨(R u91 Z557 91),Z5741,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1548,(R (R Z7505 u44 44) u108 108),Z1548,Z1548⟩,(R (R Z2774 u38 38) u56 56),Z3830⟩,⟨⟨Z765,(R (R Z6968 u21 21) u85 85),Z765,Z765⟩,⟨Z1815,Z7678,Z1815,Z1815⟩,(R u57 Z2955 57),Z4376⟩,⟨⟨Z1108,(R (R Z7105 u21 21) u85 85),Z1108,Z1108⟩,(R (R Z2219 u108 108) u123 123),Z3211,Z4572⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z5484 u56 56),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u27 Z1404 27),(R (R Z7379 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2591 u98 98),Z3579⟩,⟨⟨(R Z640 u14 14),Z5800,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1590 91),Z7559,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2803,Z3876⟩,⟨⟨Z796,(R (R Z7017 u44 44) u108 108),Z796,Z796⟩,⟨(R u101 Z1894 101),(R (R Z7821 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R Z3075 u44 44) u59 59),Z4422⟩,⟨⟨(R Z1143 u85 85),(R (R Z7153 u44 44) u108 108),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2329,(R Z3260 u123 123),Z4646⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5550,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7414 u21 21) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R Z2642 u123 123),Z3639⟩,⟨⟨(R u78 Z709 78),Z6896,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1635,(R (R Z7583 u21 21) u85 85),Z1635,Z1635⟩,Z2886,Z4196⟩,⟨⟨Z901,Z7049,Z901,Z901⟩,(R u37 Z1971 37),(R u121 Z3138 121),Z4472⟩,⟨⟨(R Z1196 u85 85),(R (R Z7208 u44 44) u108 108),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2392,Z3293,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5020,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R (R Z7272 u44 44) u108 108),Z1307,Z1307⟩,Z2451,Z3314⟩,⟨⟨(R u78 Z504 78),Z5661,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1535,Z7483,Z1535,Z1535⟩,(R u84 Z2691 84),Z3749⟩,⟨⟨Z751,(R (R Z6952 u44 44) u108 108),Z751,Z751⟩,⟨(R u34 Z1726 34),(R (R Z7653 u44 44) u108 108),(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u121 Z2939 121),Z4328⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z7089,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,(R (R Z2164 u98 98) u108 108),Z3198,(R Z4538 u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5443,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1379 91),(R (R Z7326 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2541,Z3449⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z5755,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1559 27),Z7533,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2790,Z3854⟩,⟨⟨Z773,Z6973,Z773,Z773⟩,⟨(R u34 Z1821 34),(R (R Z7714 u44 44) u108 108),(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R u121 Z2975 121),Z4388⟩,⟨⟨Z1112,Z7112,Z1112,Z1112⟩,(R u37 Z2285 37),(R Z3236 u59 59),Z4586⟩⟩,⟨⟨⟨(R Z348 u72 72),Z5493,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1424 91),Z7397,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2598,Z3596⟩,⟨⟨(R u78 Z648 78),(R Z5849 u56 56),(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u91 Z1597 91),Z7566,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2824,Z3882⟩,⟨⟨(R u78 Z807 78),(R (R Z7021 u44 44) u108 108),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u101 Z1899 101),Z7835,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3096,Z4432⟩,⟨⟨Z1148,Z7161,Z1148,Z1148⟩,(R (R Z2354 u14 14) u38 38),Z3265,(R Z4658 u56 56)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5591,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7419 u21 21) u85 85),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2647,Z3661⟩,⟨⟨(R u78 Z713 78),Z6900,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1643,(R (R Z7587 u21 21) u85 85),Z1643,Z1643⟩,Z2892,Z4212⟩,⟨⟨(R u84 Z913 84),Z7056,(R u84 Z913 84),(R u84 Z913 84)⟩,(R u101 Z1998 101),Z3155,Z4488⟩,⟨⟨(R Z1200 u85 85),(R (R Z7215 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2420,Z3298,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5221,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1331 u25 25),Z7285,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2471,Z3337⟩,⟨⟨(R u27 Z522 27),Z5710,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1539,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z1539,Z1539⟩,(R u37 Z2703 37),Z3787⟩,⟨⟨Z755,Z6958,Z755,Z755⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z7657,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2946,Z4344⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R (R Z7095 u21 21) u85 85),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,(R (R Z2169 u98 98) u108 108),Z3203,Z4546⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z5457,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u91 Z1388 91),Z7334,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u34 Z2557 34),Z3564⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z5773,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1566 27),(R (R Z7547 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2794,Z3861⟩,⟨⟨Z777,Z6980,Z777,Z777⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7778 u44 44) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u121 Z2979 121),Z4404⟩,⟨⟨Z1133,Z7116,Z1133,Z1133⟩,(R u101 Z2310 101),Z3245,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u8 Z355 8),Z5507,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z7402,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,(R Z2618 u59 59),Z3615⟩,⟨⟨(R u78 Z698 78),(R Z5858 u56 56),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1622,(R (R Z7572 u21 21) u85 85),Z1622,Z1622⟩,Z2839,Z4064⟩,⟨⟨(R u78 Z816 78),Z7031,(R u78 Z816 78),(R u78 Z816 78)⟩,(R u101 Z1904 101),(R (R Z3103 u108 108) u123 123),Z4444⟩,⟨⟨Z1180,Z7168,Z1180,Z1180⟩,Z2367,Z3271,Z4666⟩⟩,⟨⟨⟨Z459,Z5602,Z459,Z459⟩,⟨Z1504,(R (R Z7427 u44 44) u108 108),Z1504,Z1504⟩,Z2661,Z3691⟩,⟨⟨(R u78 Z719 78),Z6912,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1648,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z1648,Z1648⟩,Z2900,Z4226⟩,⟨⟨Z927,(R (R Z7069 u21 21) u85 85),Z927,Z927⟩,(R (R u40 (R Z2032 u38 38) 40) u56 56),Z3178,(R Z4500 u56 56)⟩,⟨⟨(R u8 Z1209 8),(R (R Z7222 u21 21) u85 85),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2431,Z3302,(R Z4714 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z5281 u56 56),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1355 u89 89),(R (R Z7300 u44 44) u108 108),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2485 u104 104),Z3380⟩,⟨⟨(R u91 Z548 91),(R Z5734 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u78 Z1543 78),(R (R Z7498 u21 21) u85 85),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u101 Z2738 101),Z3810⟩,⟨⟨Z760,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z760,Z760⟩,⟨(R Z1788 u33 33),(R (R Z7671 u44 44) u108 108),(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u57 Z2950 57),Z4360⟩,⟨⟨(R u84 Z1037 84),(R (R Z7101 u21 21) u85 85),(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z2207,Z3207,Z4556⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5463,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1397 27),Z7341,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2578,Z3572⟩,⟨⟨(R u68 Z605 68),(R Z5785 u56 56),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1580 91),Z7553,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2799,Z3866⟩,⟨⟨(R u8 Z786 8),Z7005,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u101 Z1890 101),Z7786,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2998,Z4412⟩,⟨⟨Z1139,(R (R Z7138 u44 44) u108 108),Z1139,Z1139⟩,(R u101 Z2317 101),Z3252,Z4622⟩⟩,⟨⟨⟨(R u8 Z367 8),Z5529,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7408,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2630,Z3632⟩,⟨⟨(R u78 Z705 78),Z6889,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1629,(R (R Z7576 u21 21) u85 85),Z1629,Z1629⟩,Z2853,(R Z4108 u56 56)⟩,⟨⟨(R u65 Z859 65),Z7041,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u40 (R u37 Z1960 37) 40),(R u57 Z3118 57),Z4460⟩,⟨⟨Z1184,(R (R Z7195 u44 44) u108 108),Z1184,Z1184⟩,Z2376,Z3280,Z4673⟩⟩,⟨⟨⟨(R Z485 u14 14),Z5610,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1511,Z7458,Z1511,Z1511⟩,Z2681,Z3718⟩,⟨⟨(R u78 Z723 78),Z6927,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1654,(R (R Z7618 u21 21) u85 85),Z1654,Z1654⟩,(R Z2908 u104 104),(R Z4240 u56 56)⟩,⟨⟨(R u91 (R u84 Z964 84) 91),Z7078,(R u91 (R u84 Z964 84) 91),(R u91 (R u84 Z964 84) 91)⟩,(R u121 Z2106 121),Z3187,Z4512⟩,⟨⟨(R u84 Z1232 84),(R (R Z7231 u44 44) u108 108),(R u84 Z1232 84),(R u84 Z1232 84)⟩,Z2435,Z3306,Z4724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20278 ok20278)
