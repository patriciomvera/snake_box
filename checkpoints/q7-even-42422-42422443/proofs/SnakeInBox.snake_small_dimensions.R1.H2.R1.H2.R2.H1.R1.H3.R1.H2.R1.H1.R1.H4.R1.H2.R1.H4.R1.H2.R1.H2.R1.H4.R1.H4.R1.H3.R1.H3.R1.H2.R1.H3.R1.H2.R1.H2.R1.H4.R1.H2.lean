import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s10840 : Store4 := (node (node (node (node (node (lf 90119) (lf 1564859) (lf 3195149) (lf 1153022671488221232)) (node (lf 1140973581) (lf 114912724082829) (lf 1135001673023848492) (lf 1140973581)) (node (lf 12819062935) (lf 745551) (lf 1144026463994560588) (lf 12819062935)) (node (lf 34637904994343) (lf 1974385) (lf 1044916484389994516) (lf 34637904994343))) (node (node (lf 565253) (lf 104466222612656) (lf 3277089) (lf 7969930291925018607676)) (node (lf 1812127763) (lf 62127843434573) (lf 8926183502) (lf 1812127763)) (node (lf 10773132748219717271556) (lf 15839592612) (lf 1135033558256894038) (lf 10773132748219717271556)) (node (lf 12550856883) (lf 8121147447) (lf 1044917583901622294) (lf 12550856883))) (node (node (lf 1187973) (lf 1035937878814244998) (lf 3342661) (lf 1187973)) (node (lf 2214797335) (lf 14832787653) (lf 918828887755554860) (lf 2214797335)) (node (lf 7046897705) (lf 1958125) (lf 7674485122781442850828) (lf 7046897705)) (node (lf 105015777091735) (lf 1153058410315186392) (lf 1044931877552914464) (lf 105015777091735))) (node (node (lf 11476770955) (lf 14564270277) (lf 3408249) (lf 11476770955)) (node (lf 10403094669) (lf 1794139) (lf 1144050653250650164) (lf 10403094669)) (node (lf 1417261) (lf 1941709) (lf 7674701295563557027852) (lf 1417261)) (node (lf 9224227824150620029082) (lf 141304358953199) (lf 990906273405468704) (lf 9224227824150620029082)))) (node (node (node (lf 286739) (lf 2089151) (lf 3162383) (lf 1153029268558086192)) (node (lf 3288473613) (lf 130306155323533) (lf 1135002772535476270) (lf 3288473613)) (node (lf 12751945870) (lf 1040463) (lf 138546787303502) (lf 12751945870)) (node (lf 34637770711055) (lf 13577312605488510795824) (lf 7674674278363839266836) (lf 34637770711055))) (node (node (lf 1613957) (lf 4765294659) (lf 3309863) (lf 1153042463503122492)) (node (lf 14161207443) (lf 131955422757064) (lf 139646903238734) (lf 14161207443)) (node (lf 88859811084653856798556166) (lf 1892455) (lf 936826794463068174) (lf 88859811084653856798556166)) (node (lf 33538930286613) (lf 16712130743) (lf 7674674279463350894614) (lf 33538930286613))) (node (node (lf 1253521) (lf 4899528773) (lf 3318163) (lf 1253521)) (node (lf 3825410069) (lf 14564237461) (lf 1035923578652573742) (lf 3825410069)) (node (lf 11879653541) (lf 1958091) (lf 675616912067182604) (lf 11879653541)) (node (lf 9076653869361651925158) (lf 1007707) (lf 936852081955274784) (lf 9076653869361651925158))) (node (node (lf 13624369291) (lf 5302231115) (lf 3219847) (lf 13624369291)) (node (lf 14832328845) (lf 1126020867820175514) (lf 981886979388588090) (lf 14832328845)) (node (lf 33538393350157) (lf 7584211047) (lf 7674593210272011567118) (lf 33538393350157)) (node (lf 68723570860085) (lf 1148555360443678910) (lf 140751984590880) (lf 68723570860085)))) (node (node (node (lf 1204363) (lf 17114325175) (lf 3211543) (lf 1153035865627951152)) (node (lf 9731956877) (lf 8707800064226900869260) (lf 918834388467810358) (lf 9731956877)) (node (lf 2617548835) (lf 761889) (lf 1117012562409111630) (lf 2617548835)) (node (lf 8781505959783715651726) (lf 2023603) (lf 7674728321559367811092) (lf 8781505959783715651726))) (node (node (lf 581639) (lf 1613893) (lf 3162431) (lf 8560280156475442823248)) (node (lf 10182836929063844724740) (lf 131955422724240) (lf 1135039056419192944) (lf 10182836929063844724740)) (node (lf 8486322021408760414342) (lf 1108016365720617126) (lf 936839988602601510) (lf 8486322021408760414342)) (node (lf 93091568025198314593337380) (lf 2039929) (lf 1153018271965249562) (lf 93091568025198314593337380))) (node (node (lf 1646745) (lf 5436416069) (lf 3457387) (lf 1646745)) (node (lf 12416393367) (lf 118761350267028) (lf 112155958018100) (lf 12416393367)) (node (lf 15637815465) (lf 1941613) (lf 1044912086343483404) (lf 15637815465)) (node (lf 66524279136309) (lf 2056411) (lf 936853181466918944) (lf 66524279136309))) (node (node (lf 112711552835723) (lf 14698520779) (lf 3441021) (lf 112711552835723)) (node (lf 14832607381) (lf 68725718605901) (lf 981896874993238092) (lf 14832607381)) (node (lf 130304007577741) (lf 8523735087) (lf 1153024868229808142) (lf 130304007577741)) (node (lf 1548475) (lf 3416479) (lf 1153018272636338212) (lf 1548475)))) (node (node (node (lf 7158066364012550996100) (lf 17248542897) (lf 3162395) (lf 7674692312553558081592)) (node (lf 14026940557) (lf 5302181903) (lf 1080976069681348684) (lf 14026940557)) (node (lf 12013854883) (lf 6241787937) (lf 1080983764853276758) (lf 12013854883)) (node (lf 16174686383) (lf 8121131061) (lf 792716001010778134) (lf 16174686383))) (node (node (lf 1630343) (lf 1679557) (lf 3195205) (lf 1630343)) (node (lf 10256777044238889312262) (lf 1728659) (lf 94563771777068) (lf 10256777044238889312262)) (node (lf 7046766631) (lf 13282160193960348811304) (lf 936852083230507068) (lf 7046766631)) (node (lf 31339772698647) (lf 136905775325369) (lf 1044926379994693664) (lf 31339772698647))) (node (node (lf 1812045835) (lf 13490512069) (lf 3441009) (lf 1812045835)) (node (lf 1270064574753816586) (lf 5839052823) (lf 136347495546932) (lf 1270064574753816586)) (node (lf 11745468587) (lf 8389500973) (lf 7674638245168773726220) (lf 11745468587)) (node (lf 1116994424628641944) (lf 114852565098911132447113276) (lf 1044942872669356064) (lf 1116994424628641944))) (node (node (lf 9961448974183116652550) (lf 44535388872717) (lf 783720902088310828) (lf 9961448974183116652550)) (node (lf 120958896783508) (lf 16980353243) (lf 1035940071327055948) (lf 120958896783508)) (node (lf 8707709976289488437388) (lf 16175194287) (lf 792714901499150356) (lf 8707709976289488437388)) (node (lf 69823216672815) (lf 3227913) (lf 1153018272770555942) (lf 69823216672815))))) (node (node (node (node (lf 548871) (lf 17114325175) (lf 3244301) (lf 1153024870511509552)) (node (lf 2214731791) (lf 121510062301381) (lf 1144008872278605868) (lf 2214731791)) (node (lf 12819062927) (lf 1040475) (lf 119852807929934) (lf 12819062927)) (node (lf 26941189316623) (lf 62129454063665) (lf 7674584206371291693076) (lf 26941189316623))) (node (node (lf 1155205) (lf 140750240579760) (lf 3195173) (lf 1153035866433257532)) (node (lf 10134659219) (lf 7583965263) (lf 131950321729614) (lf 10134659219)) (node (lf 11611185315) (lf 129757942939812) (lf 1117024657037197398) (lf 11611185315)) (node (lf 12282388643) (lf 8523800631) (lf 7305658333195195957270) (lf 12282388643))) (node (node (lf 1253509) (lf 126457260597382) (lf 3162439) (lf 1253509)) (node (lf 3825410071) (lf 14832787605) (lf 1135001672419557420) (lf 3825410071)) (node (lf 11342766245) (lf 2056429) (lf 1152999579327774732) (lf 11342766245)) (node (lf 101717107859607) (lf 1153058410315186360) (lf 140749299908640) (lf 101717107859607))) (node (node (lf 13624254603) (lf 14564335817) (lf 3424633) (lf 13624254603)) (node (lf 12684845205) (lf 6241869851) (lf 918834385313693750) (lf 12684845205)) (node (lf 26941055131661) (lf 1941677) (lf 8117504218126684389388) (lf 26941055131661)) (node (lf 9224227824150619963546) (lf 9445881521099734106302) (lf 1044949469739221024) (lf 9224227824150619963546)))) (node (node (node (lf 548883) (lf 12819325111) (lf 3244303) (lf 1153030368069730352)) (node (lf 5435957261) (lf 121509793800333) (lf 1144009971790233646) (lf 5435957261)) (node (lf 12751913102) (lf 8523538511) (lf 139646433149006) (lf 12751913102)) (node (lf 97318524510351) (lf 9445818464107210014896) (lf 7674692292762348781588) (lf 97318524510351))) (node (node (lf 122887) (lf 13356277955) (lf 3424565) (lf 1153049060572987452)) (node (lf 12013756563) (lf 114912656949392) (lf 138547391594582) (lf 12013756563)) (node (lf 127005875364007) (lf 57731273252903) (lf 936830092997951508) (lf 127005875364007)) (node (lf 31339638464533) (lf 17114783975) (lf 1153024868766679062) (lf 31339638464533))) (node (node (lf 1384593) (lf 5436416071) (lf 3211625) (lf 1384593)) (node (lf 3825475609) (lf 14832672917) (lf 1135002771931185198) (lf 3825475609)) (node (lf 12416524453) (lf 1958059) (lf 792710503452639244) (lf 12416524453)) (node (lf 9076653869361651826838) (lf 1007675) (lf 972880879511109664) (lf 9076653869361651826838))) (node (node (lf 1155085) (lf 6107537483) (lf 3375485) (lf 1155085)) (node (lf 14832607387) (lf 1126020317460381850) (lf 1135009369000951866) (lf 14832607387)) (node (lf 33538124849165) (lf 7584211023) (lf 1153018271159943182) (lf 33538124849165)) (node (lf 68723570860077) (lf 17249067257) (lf 1044956066809085984) (lf 68723570860077)))) (node (node (node (lf 1335435) (lf 12819341489) (lf 3227927) (lf 1153040263674527792)) (node (lf 11879456911) (lf 8707854107422429315212) (lf 918836587491065914) (lf 11879456911)) (node (lf 11208532131) (lf 729169) (lf 1135026961187029070) (lf 11208532131)) (node (lf 1450033) (lf 1728691) (lf 1153029266679037972) (lf 1450033))) (node (node (lf 1171591) (lf 11953832472922519257092) (lf 3244351) (lf 1153042464845299792)) (node (lf 1220755) (lf 1080978823225868432) (lf 1144046255673950320) (lf 1220755)) (node (lf 1384489) (lf 1908841) (lf 936845486160740400) (lf 1384489)) (node (lf 1499191) (lf 13872496543863466164312) (lf 1153024869035114522) (lf 1499191))) (node (node (lf 1646761) (lf 7047028805) (lf 3285391) (lf 1646761)) (node (lf 14563877015) (lf 120960373522580) (lf 1117004865827602484) (lf 14563877015)) (node (lf 15637881001) (lf 8389533805) (lf 7674584201973245181964) (lf 15637881001)) (node (lf 11511308765289750265880) (lf 2056379) (lf 972881979022753824) (lf 11511308765289750265880))) (node (node (lf 11611021453) (lf 13758980235) (lf 3473789) (lf 11611021453)) (node (lf 14832607373) (lf 8389369933) (lf 1035940071326990412) (lf 14832607373)) (node (lf 103915460010125) (lf 7449731119) (lf 1153035863346249742) (lf 103915460010125)) (node (lf 1548461) (lf 3383707) (lf 1153024869706203172) (lf 1548461)))) (node (node (node (lf 106501) (lf 17248526521) (lf 3178785) (lf 1153024871048380472)) (node (lf 14027202705) (lf 100949364581849158054887438) (lf 1117004866700378188) (lf 14027202705)) (node (lf 1351717) (lf 843875) (lf 1117012562409111638) (lf 1351717)) (node (lf 16174686381) (lf 8389566517) (lf 828744798566613014) (lf 16174686381))) (node (node (lf 335889) (lf 1630279) (lf 3227973) (lf 335889)) (node (lf 819738705199775878) (lf 14832836819) (lf 981879282806980652) (lf 819738705199775878)) (node (lf 7046766629) (lf 132506789404841) (lf 140754334220348) (lf 7046766629)) (node (lf 34638307581975) (lf 141303956185305) (lf 828759092217905184) (lf 34638307581975))) (node (node (lf 1812062219) (lf 14027399367) (lf 3457393) (lf 1812062219)) (node (lf 1269907) (lf 8120901719) (lf 136347495612468) (lf 1269907)) (node (lf 12550774955) (lf 7315497005) (lf 1153018271025725452) (lf 12550774955)) (node (lf 94905178124558541550665770) (lf 1139548160517701820) (lf 936857579513495584) (lf 94905178124558541550665770))) (node (node (lf 9961593089371192508422) (lf 51132458639373) (lf 918828890909671468) (lf 9961593089371192508422)) (node (lf 120958896783500) (lf 1810637) (lf 1080976068271849548) (lf 120958896783500)) (node (lf 1433647) (lf 17114718439) (lf 828743699054985236) (lf 1433647)) (node (lf 1432213954964668462) (lf 3260681) (lf 7674674288259443916838) (lf 1432213954964668462))))) (node (node (node (node (lf 155659) (lf 1564847) (lf 3260685) (lf 1153025970023153712)) (node (lf 5435957263) (lf 114912724033677) (lf 95666437734446) (lf 5435957263)) (node (lf 10335993998) (lf 712783) (lf 131948912230478) (lf 10335993998)) (node (lf 34637904994319) (lf 13577312605488510992464) (lf 7674638249566820237332) (lf 34637904994319))) (node (node (lf 1220741) (lf 140750240546992) (lf 3227941) (lf 8117540273311982485564)) (node (lf 10403111059) (lf 7583965261) (lf 136348368306254) (lf 10403111059)) (node (lf 774711505958748292) (lf 15570862244) (lf 1135039055815114838) (lf 774711505958748292)) (node (lf 837769598262853778) (lf 17114800375) (lf 7674593214670058078230) (lf 837769598262853778))) (node (node (lf 1384581) (lf 126457193447558) (lf 3457357) (lf 1384581)) (node (lf 5972893719) (lf 14832836805) (lf 9298140892434703007788) (lf 5972893719)) (node (lf 12416524455) (lf 1941707) (lf 666609712812425228) (lf 12416524455)) (node (lf 135802102669463) (lf 1024123) (lf 936849882931986464) (lf 135802102669463))) (node (node (lf 10403045515) (lf 15638077641) (lf 3449251) (lf 10403045515)) (node (lf 14832328853) (lf 1126020867820241098) (lf 918836584336949306) (lf 14832328853)) (node (lf 33538393350181) (lf 15906480301) (lf 7674512145478718750734) (lf 33538393350181)) (node (lf 1548349) (lf 1153061709118619838) (lf 140751447654432) (lf 1548349)))) (node (node (node (lf 1138821) (lf 17114325179) (lf 3195157) (lf 7969930285327948841008)) (node (lf 3288604689) (lf 8707854109071898132676) (lf 8926117940) (lf 3288604689)) (node (lf 158331889188880) (lf 761945) (lf 1035947767908483150) (lf 158331889188880)) (node (lf 131403519221903) (lf 9445818464107209818288) (lf 1153024868632461332) (lf 131403519221903))) (node (node (lf 188423) (lf 13624729795) (lf 3227961) (lf 7969930293024530235454)) (node (lf 14161240211) (lf 1080978823225868432) (lf 139646903238742) (lf 14161240211)) (node (lf 6715398561535624495238) (lf 1108016365787996358) (lf 936838889090973732) (lf 6715398561535624495238)) (node (lf 33538661720085) (lf 17114783927) (lf 7674701301061115166742) (lf 33538661720085))) (node (node (lf 1646737) (lf 5973286983) (lf 3359083) (lf 1646737)) (node (lf 5972959257) (lf 120960776290500) (lf 102260353220660) (lf 5972959257)) (node (lf 15637749925) (lf 1663147) (lf 882782497342226444) (lf 15637749925)) (node (lf 9076653868811560468630) (lf 2072827) (lf 990895278289027104) (lf 9076653868811560468630))) (node (node (lf 9887652990688889487364) (lf 6107553867) (lf 3391869) (lf 9887652990688889487364)) (node (lf 12684796045) (lf 1810525) (lf 9298140900131284402234) (lf 12684796045)) (node (lf 97318390292621) (lf 7584210991) (lf 7674674275065304383502) (lf 97318390292621)) (node (lf 68723570810925) (lf 17249067249) (lf 140752253059104) (lf 68723570810925)))) (node (node (node (lf 1335443) (lf 17248542909) (lf 3277079) (lf 1153042462697816112)) (node (lf 14026940559) (lf 8707854109071898083468) (lf 1080966174076698682) (lf 14026940559)) (node (lf 11476967587) (lf 729121) (lf 1144034160575987790) (lf 11476967587)) (node (lf 62125695688749) (lf 137455463973042) (lf 7674737328758622568468) (lf 62125695688749))) (node (node (lf 1237127) (lf 1459205866317692932) (lf 3350935) (lf 1153042465382170712)) (node (lf 10256632912558071889926) (lf 1794259) (lf 1135043454465704056) (lf 10256632912558071889926)) (node (lf 2751782949) (lf 66528037642343) (lf 936845487771353136) (lf 2751782949)) (node (lf 34638441930791) (lf 13872496543863466164280) (lf 828753594659684384) (lf 34638441930791))) (node (node (lf 7379454317793767374980) (lf 7047094345) (lf 3375473) (lf 7379454317793767374980)) (node (lf 14563877013) (lf 120960776175764) (lf 5772001332) (lf 14563877013)) (node (lf 3154485291) (lf 7584194637) (lf 1153011673955860492) (lf 3154485291)) (node (lf 136901614297257) (lf 14020088513050675347548) (lf 891820483057057824) (lf 136901614297257))) (node (node (lf 13758734477) (lf 1679437) (lf 3359103) (lf 13758734477)) (node (lf 103364428988556) (lf 14832853197) (lf 1117004865827618892) (lf 103364428988556)) (node (lf 6936768500368374268044) (lf 16175194343) (lf 675621310113693716) (lf 6936768500368374268044)) (node (lf 2072765) (lf 3178761) (lf 7674701308757696561188) (lf 2072765)))) (node (node (node (lf 172037) (lf 17248526513) (lf 3211553) (lf 7674701319752812838968)) (node (lf 1543675923) (lf 1712209) (lf 1135019265209892940) (lf 1543675923)) (node (lf 88253503491431971867082756) (lf 15906414757) (lf 1135026961187029078) (lf 88253503491431971867082756)) (node (lf 8855234388183685070992) (lf 8121147495) (lf 882787994900365334) (lf 8855234388183685070992))) (node (node (lf 79791760605869320014184452) (lf 98531217785703672605851654) (lf 3260741) (lf 79791760605869320014184452)) (node (lf 1253401) (lf 14564352197) (lf 837764094462738476) (lf 1253401)) (node (lf 3825606697) (lf 9150666052579047833768) (lf 936853182742134846) (lf 3825606697)) (node (lf 101717107957911) (lf 141303956054201) (lf 936845484885409824) (lf 101717107957911))) (node (node (lf 9597722763) (lf 14564270279) (lf 3482023) (lf 9597722763)) (node (lf 1532059) (lf 16711885001) (lf 1117012562409111604) (lf 1532059)) (node (lf 12550791339) (lf 1974509) (lf 7674674273965792755724) (lf 12550791339)) (node (lf 103916399648923) (lf 2089087) (lf 1044943972181000224) (lf 103916399648923))) (node (node (lf 783705509597364358) (lf 100344827939109294114947140) (lf 94566926106668) (lf 783705509597364358)) (node (lf 120958896734348) (lf 2072797) (lf 1117004865827684428) (lf 120958896734348)) (node (lf 26941189349415) (lf 16040911023) (lf 882786895388737556) (lf 26941189349415)) (node (lf 12819325111) (lf 3326217) (lf 7674701309857208188966) (lf 12819325111))))) (node (node (node (node (lf 548875) (lf 17114325167) (lf 3326221) (lf 7674728336952530599984)) (node (lf 2214731789) (lf 121510062301325) (lf 1080959577006932014) (lf 2214731789)) (node (lf 12751945878) (lf 1040471) (lf 136347495612494) (lf 12751945878)) (node (lf 34637770743823) (lf 13577312605488510992432) (lf 1153018271562596372) (lf 34637770743823))) (node (node (lf 1351813) (lf 140750106329264) (lf 3227943) (lf 1153040264479834172)) (node (lf 12013723795) (lf 7583965201) (lf 138547391594574) (lf 12013723795)) (node (lf 88858040197222780681601030) (lf 15839297700) (lf 9298239996915272777818) (lf 88858040197222780681601030)) (node (lf 33538930286629) (lf 16712130791) (lf 1153018271696814102) (lf 33538930286629))) (node (node (lf 1646725) (lf 1646665) (lf 3457359) (lf 1646725)) (node (lf 2214797333) (lf 14832836757) (lf 918829987267182638) (lf 2214797333)) (node (lf 15637749927) (lf 1941675) (lf 7674512144379207122956) (lf 15637749927)) (node (lf 7010591510958326464662) (lf 1040507) (lf 1044936275599491104) (lf 7010591510958326464662))) (node (node (lf 11476885643) (lf 15638143177) (lf 3187075) (lf 11476885643)) (node (lf 12684845197) (lf 1126020867820241050) (lf 102260353384506) (lf 12684845197)) (node (lf 26941055082509) (lf 1957999) (lf 7674584203072756809742) (lf 26941055082509)) (node (lf 33539064504365) (lf 1153061709118554302) (lf 990910671452045344) (lf 33539064504365)))) (node (node (node (lf 1335429) (lf 140200551833775) (lf 3277077) (lf 8117504237917893689392)) (node (lf 5436088337) (lf 8117504253868195217548) (lf 8926183476) (lf 5436088337)) (node (lf 1335331) (lf 761937) (lf 1080983764853276750) (lf 1335331)) (node (lf 8781505959783715651750) (lf 2023635) (lf 7674701299961603538964) (lf 8781505959783715651750))) (node (node (lf 319495) (lf 14161600707) (lf 3359035) (lf 8117540284307098763344)) (node (lf 1243006692703223812) (lf 131955422757008) (lf 1144034161046044762) (lf 1243006692703223812)) (node (lf 8486285992611741450374) (lf 1108016365787996326) (lf 936838890701586468) (lf 8486285992611741450374)) (node (lf 64324987297813) (lf 16577781943) (lf 7674737329858134196246) (lf 64324987297813))) (node (node (lf 1384601) (lf 7047028807) (lf 3391851) (lf 1384601)) (node (lf 10268893333) (lf 120960776290452) (lf 981886979388424244) (lf 10268893333)) (node (lf 12416589993) (lf 1126030764565676202) (lf 936825693675978764) (lf 12416589993)) (node (lf 1515577) (lf 2089211) (lf 140750105313312) (lf 1515577))) (node (node (lf 9887797105876965343236) (lf 13758980291) (lf 3416479) (lf 9887797105876965343236)) (node (lf 14832279693) (lf 8389369947) (lf 112155958034508) (lf 14832279693)) (node (lf 97318390243469) (lf 7449927759) (lf 7674692289463813898254) (lf 97318390243469)) (node (lf 12685107373) (lf 1157564759124410608) (lf 7674638258362913259556) (lf 12685107373)))) (node (node (node (lf 1597587) (lf 17248542905) (lf 3293463) (lf 1153049059767681072)) (node (lf 11879456909) (lf 44535523106831) (lf 112159112151116) (lf 11879456909)) (node (lf 12013838499) (lf 663585) (lf 1117024657037197390) (lf 12013838499)) (node (lf 11879702701) (lf 8389599349) (lf 1153035863748902932) (lf 11879702701))) (node (node (lf 1368199) (lf 1614019) (lf 3178821) (lf 1368199)) (node (lf 10256777027746147745798) (lf 1728707) (lf 1144052852743716988) (lf 10256777027746147745798)) (node (lf 3825541159) (lf 66528037642281) (lf 936849884207251512) (lf 3825541159)) (node (lf 34638441930775) (lf 136905775456473) (lf 936839987327189024) (lf 34638441930775))) (node (node (lf 1006739467) (lf 7047159881) (lf 3408241) (lf 1006739467)) (node (lf 14564139161) (lf 5973401623) (lf 119852807864372) (lf 14564139161)) (node (lf 3959808043) (lf 8389501005) (lf 7674593209172499939340) (lf 3959808043)) (node (lf 136901614297241) (lf 14020088513050675347516) (lf 936856480001851424) (lf 136901614297241))) (node (node (lf 7527046280383705464964) (lf 42336231399437) (lf 3383707) (lf 7527046280383705464964)) (node (lf 120956615032972) (lf 1810651) (lf 1135019264605536332) (lf 120956615032972)) (node (lf 8707655931444491223180) (lf 17114734831) (lf 6789077440436839301140) (lf 8707655931444491223180)) (node (lf 34638576148527) (lf 3211529) (lf 7674728330355460833316) (lf 34638576148527)))) (node (node (node (lf 303109) (lf 17248493745) (lf 3244321) (lf 1153030368875036732)) (node (lf 1812111379) (lf 5436465229) (lf 1144026464464650316) (lf 1812111379)) (node (lf 10773096719422698307588) (lf 15839592644) (lf 1144034160575987798) (lf 10773096719422698307588)) (node (lf 3959857203) (lf 8121147479) (lf 936831191234117654) (lf 3959857203))) (node (node (lf 1384583) (lf 109964519030918) (lf 3293509) (lf 1384583)) (node (lf 1677910037) (lf 14564352149) (lf 8043618180232095678508) (lf 1677910037)) (node (lf 7046832169) (lf 109412288176133264657432618) (lf 140751447810128) (lf 7046832169)) (node (lf 105015777091751) (lf 136904835801273) (lf 972874282441244704) (lf 105015777091751))) (node (node (lf 10403029131) (lf 14027399365) (lf 3252619) (lf 10403029131)) (node (lf 1794203) (lf 136354006106264) (lf 1135026961187029044) (lf 1794203)) (node (lf 12550758539) (lf 2072813) (lf 1153024868095590412) (lf 12550758539)) (node (lf 9224227824150620029098) (lf 14093884496544902529086) (lf 972891874627551264) (lf 9224227824150620029098))) (node (node (lf 1187857) (lf 100344827939109294114947084) (lf 1080958477495304236) (lf 1187857)) (node (lf 10403111055) (lf 745559) (lf 1135019264605601868) (lf 10403111055)) (node (lf 26941189349391) (lf 17114718383) (lf 936830091722489876) (lf 26941189349391)) (node (lf 12819325103) (lf 3178765) (lf 7969930279830390702118) (lf 12819325103))))))
set_option maxRecDepth 524288 in
private def p10840 : Prog := (q (q (ReplayFast.packedGroup 6 0xfe4001823280d30544132406780d2019c1a7427d812a0aaa135c35704d60bc413e41fd84d209f20d0c04d075d056e0d081fd02b519461a9865e81030274040463d817e1942217c3ed085d02b63268666815702b405543fb86c218f202dc05b07f5096612c823e82f30e04154417582ea0d1c0bc466d87b60492142c2850555199e02c806e810302fc31c866680f7015c040807a885b027405741d3821a10b40e940af815e0b9e206841d02190ad615a82e6880f098c16f41cb8062072a005c11703490016005800504f6101c03743a784f601ba0a1c3a70481027e01882290079018e063809e80c30184031834e8057062401541138286044a1fdc29700f50ace00e83fa847b08a4195823c831b098c159418b831606341a740c5803e031401682570275048609a8111024119ae12c822a84cb026c1324669817e199e04e80b0823b06b408e406d810e0164036466580ba01f205bc0c1016d118604c82aa83230d041a3819087b70d8c18f43b381a602ea089c11302490536193814d063d0bbe1f583da85b70e7c17782db07aa11841d9466388e611041c241ef87a607ba330c26705bd197e1cd81e907150ede11c82d28153084405d40a7814e02a41db83948cbb0624093434581760a5605480a707290a3e14a8345051d196e19581288cb3000403741c381a205140e181d8886b0dec1e84407846610d42034657867a0efe02782de875f012416f438781320ac2004c0b10012049a172c2b505ee037c173427184e20b92167c38f059d0df61df833c865f0d4c1c341cb849e0fe2095c3af06fa04ac19741c783960e440e34655857a0e52323c0910c8d02ae05583948ca3027405741c5838a06f41ca409f813e02ba31cc411081a02ba03cc0790c7202da327c17b00f90e1e1c383d48c8f017403b46218c420c5c2e543e584b20f9208ec111023918ee17d82ce8c7310342084637853e13ea09dc13b0c911016202840e83df06841ca41db83d2076a0adc1ef02b5175e1f58555874a0f8a0fac37f03e9142e328810c88eb0e5c22f446388c60f420fac20707a1077e1b1832682b7056c0ef41d783ea075a234c4750715119e08b8124845708ac11f403d846610d401e446586be0c7a230c3f108c1118e1a581e285eb0d0418f42e585ea0ad417243d7840e0dfc1eb445f85e611761ab83d488b70d8411c831e88a70b6c1d9444982a20cf2121c0390485076e1e581da846b00b4285411f803e047a090c01f0241047600f811c8467008411940b9804208d2036c01b00d901be00d806e816f00b405b40b5805a02e2058c02d016901e600e80b0805700ac03c407b805601ea094c02f0251049e0178126815f0074057423d806208f221ec4530879101622984048877117c21d442788be109a209c45f08250cfe22e833e8883117422d443988ca118a215c465085510d621a844088531124214443188d210e21fec467086100f61fe803c87ef0fdc01e43f587ea00f21eac3c507a90f661e283d889b70f1431c442f879e175a1f4c3d309b50f9e1e7864e87cb00e4323412d806e04b2097c037025d090601c8240847f00e411f43e3879e0f921edc3cf07c50f5e1e783e687a30f3c1f443cd879e18da173c3d105cd0b961e882e480fb00cc03e40bb806a02ea03bc02300ed0496013812483bf0f4c0ef41e187a607820f1c3d303c50f061e2863a83af0f341ed416987d610ba0b2c16902ca15520eac0fd01f2017c03b405583ae075402a42dd85ba0f021c5c3c507ad076e0ab81da86eb0dd41c5444788ba111a2ebc37707c5147e15a82f705a50de61bc819907150fe622f83f900790fee1fd803c8a2b1954209440d88d21032285c09d016d0c0e17f83010606142a281c5030a3e0c1428a4503860e0c2428144018bae1002204c4670811195622f841e8c9b11a420043fb87f602bc229840e884b117c212463f812a0152270c0d700a90d260cc822485d30f4417482e70692195226dc0dd0c7d13661e783ab06f60f8a1a1c197031d0c2e32684e085d7136c17584e106161362175c47705d61372157c2af08d50bae1a283430682037c10482eb0cab0e3c1f4465386860d0410886368833119c20c465188421926324803c885b107c22f842c841707c4105446d829a0cf2228c1f101ba057219fc451067d0fc61f8846c83ff0a841c4415d87a605740ff81e284170374105464f86ee0f9a105c3d30342082c0f042b7856e0ae400c464b89ba11de17f84da889b11541c443f387e6113419f427387b20cfc2358477089909be139826f003111be239844588ba11121c3c38707bf11b42378456878f0f1c1ef44758c9611d20a3c14702860c82227c44f067d193618484d88c9711dc235464988a60fea323c22b0481191620685d788d210722eac087021916ee2ea85bb028217022eac13d027e171a116c0390459091612285d904a2178a146c28d0bba09242ec428d849e094c2ea422d845a08fa122c25504a6175a121c2450486096412d828c8c8700dc0a280548c830f3c1d58394884711a42114131828600dc08981308887119c221442f879e0e941bf820707c509961328054855f11dc21742a985520134157463f82b607bc0f142fd83ea0bf41e6835f07b518f611c83268c770e6c1ac81ed07ad076e0cf81da889f11bc2274639872e0d5c1eb4245845a091231bc3ad07d1) (q (ReplayFast.packedGroup 6 0x8240bb400d801a0c9c013847b00860104023832702ee0ac41f5800d078e0d7c0118029025e12d424d839b06a60a3c012812c825f009c0148145095a04ba0a2c00d06be009c1a983fb093904be021800d078e0d7c097849d0a2a116422b843907e208f41e0865102b61242097c3c70732010c0208047064e0ac41af802300520a3c096851508b210e41cf84aa825b0bb41ef83d480870104023832702ee0ac41f5800d078e0d7c0118029094e128c24b84a507360d4c14782ed07aa11c421c8025073e1282012c333052100361e3832706be010c0138029001a129c24284a307360d5c1b682a508be04b4239847d088200941c2412d80860034242832709460db41af84a706ae0f1c1cd83c50082011c13a82ad004600a4022816102aa07b40ca819d0ab2181c299827b04ee09ca006c00d00860c9c243836b078e0d7c24482a103be11e41ab83c504d201040238275055a009c1e0847305e61114220827f0712058c0b3852d067d00961998322801b04b414f8041064e010c022812f033a011c13a82ad001a01f41e38023004a06540ba8167028a1502012c35b02aa01041938043008a04bc0ce837304d2011c13a82ad078e0d7c01280270a6a16142f78533035e06b422783a108ae11cc1c4838b096104b6097832706be11fc0968480828b010c0128023001e009c2a385530ab206ac0c28183028904be14f8327025e0f1c020804704ea0ab4006804300fa00940ba817d0ae615940d681ab0ade086c2b6417d825e05d4193835f09620d5c1e3839b078a01040238275055a05f40c2818702fe0dc4235845e82ff0f1c012852b0a7e14cc0d6821d0a7105f6193835f09620d5c0bb83c703b610c424a4175864e0d7c2588357078e0e6c1e283730082011c13a82ad02ee0034021807d0046009c014852d0bee159c2a9827b08ba11cc235834d0796061c24a820d0be904be0208047064e09d41568177001a010c03e8027054204bc296852f0ace05d410485f482eb0d540c2818703fe0dc422a412f801a0104021807d078e00940118027025e15942cb817d02ea162c10f81a70b1105f610a821d0b1e06142c2412f878e06b40d5812f03e61862097c3c7035a008c01381f302ea087c311412d85420d540208047064e09d415683c7004a009c01483c5073604b41c583d5025e09ec2fb81ad0b2104be0128023004e151c0d68552825b0a841aa837304d20104023832704ea0ab40bb800d008601f41e3800f008a11cc235844708820e241c28333025a0a6c294823b06e210ec0be812f0ad104b61508355008600940078027008a06140bf818306e214c429e852b0a5a04b40df81ab0a6d05de1e3832706be0c1c0218041008e122c25b84b309520db41cd835305620a8c0bb849f08be11cc2208389032a077c241417786be0c1c25b83530086122c1b68023004e00a414782ed085e11cc220838903260654241836502ed12362c381ad0c050e961c881e083ef07dc0ed42ef874a0bba1e3c48d060a123a0b5c6030ab605ac2f84291804e00a41e3417782ee0a42249c2f3054a18ca23dc3fb0931056e249815b08f5077e013802903bd0ace01682b280870c1c021451f854a198a257c029004e0c92256c33306490c9e013802906ba0c9a021c0250052147c02184ad05fe12ba021c043071e07d2021c16900860094014804705be0b4233ac38f05a50b6e1cb82da860f0c2418384a0857f0afc1ca4405810e018c20286668ce7092c3244671849e1922056c0ad07ed19be04881970c8d01e605f8078856702fc159463f81aa101a166c1370372049a0d8c0f10599067e0cf81e9036118b613182b08ac3031c086455d84c618fa291c5ed062e18ca01bc37b075600da0a2c5570ac215740df81450259145e18985d08093012411042e985ee0ba21a4c517060a148a1a1c207069105660ac837f0685144e10083e888a70c5c31643e385fe0c1428943df87be14521cfc39f08a50f2e1e583e2840b081411046658196142a2aac2090bad0f2610485548013104c213800885670274159426d879209b21f3c3ed07cd078610081e085e3099c178465b80ca024c08546578176004403e43e784120f9a21dc3ab087510d61f683e686bf0d7c21a41fd853e07f228ac36b05460e12270c369070901e604e807883ff0d540ff42b585ee0ad21a6c357069908f61cc823c84af095c1fc4049809601240ec4469839e089a225c0cf017510be1a983d487e701240ce43e382ae0dc21d0c26907410dc61b9826907e5066e0f9819b04450dbe28a80b483c307c40f0431b875a080c21742af86e20aba032c10b020e019403e426d863609b41b74211875a08441f141cd84220f320d1c1250346073221dc37b065910d60148027064d10c610683e8876b191c07a434d84d20cfa01cc0df05d100de01b8039066105de1a6817686470d8c191439d866a0e741da43c786c20c8a1d7c2a103f90dbe1b783f2841f0dfc10783cc87430d6c19f41ff86d607fa01ac0350066042a0a3c147025d078606e81e0829b0c9c0a68124855f11a41e341db8cbe0abc0ed423d83a20e841da409f8492027a042c2670cad016e042805a826b094c11e411d826a04721bec1390cb50bc60a9837c846b02fc11a409181221992132c3ab0869053e0a784e08293052409241518862112a08fc1390222047a001c0210876) (ReplayFast.packedGroup 6 0x1042ea40a9872e0cba04bc1f30259022e1a98514804f098c0134047810e011a003c1b3000d019e291831100cd02260808224810b18142d381b70c01020604a862c80e704f40034067861e1792014c11308ce0722008c00104220f5c0338209002200cc032810b009600a2008c00104220f5c03381070212034c05d8011034201f2033c001079100a6014818480c3020c043854280831004020405f8c2e17e4195860a809b0a540f780ba8077028c225403381a60292014c0d703b1006610481068013073405d400180120e04000821704ca0bc2000c009077a00040698019043600a410b810902ce0f3c0de83ad006e0afc07a402981a60404014814b03b2194c18f4015818e142a004c001002a0004069803300120c92019c3bb0cc100561f580d30cc20b7c029826100be19b400a80a9002a045c05d83ad039100a61c08028805b19140314019800200261f582610339001e06581d280030fac00380190002035c0a581d9075a080c01980968007014c1df400180020354163820900ce00641c083eb04ca022402f800707ba0c7c1ed845b06820d1c31f81a105be091c12e8003031e0192001c02d07020224026817b0006002406480610076006c043850b028204e42fd403b8622158a004c38100c20a8c152816b066a13ca001c1370006171403985d10b3e16dc0fd80c3001210ca001c381054e0a8c152816b09e60cd4001400180ce00641c083eb04120994044805f000e0f740428465063e0f6c22d82f706a205140458221009a05240bd810f0002056c055803b021a106c1fe80bd00e607ec04040bd87020a8c152816b09e213bc27b833705b502ae18b8073010207ec21983fd084e106c09385d50aad000609b800100e60462045c38107d6019c104808501d6041a044c26708d90216132867507a20d04042831e80cf0b24003801907d60b1407e821d01c2099407b8089075a04c418e83cf07c2019c13081a105be013c04581f3024a04540c7807c811703840854089863a09941e783d10caa02ac1bf811703ba05d40d240038bb217ac2a885a10b8e0a3406180028033001c1c080190066022413282f10649022610b801880670b24162821b01f900661c083eb041200a416482c5003100a6132802880330e041f5820904ca001c07e821d003200a6042832480330e0413283fb04c20b7c0a283e5010a02f400c8033011a04340148061862e077a014c421027e0e0c014841d081a107c00e863d039616ba019c3810b7600cc153808880330e041328085028a01842dd80190b7a022c2a540e1800e0b24162821501f9025e06b814b03b219841ed805f034501ce039861d0b5a06e42fe407380e616a40da85a480e706dc0dd85fa800f001c03980e101d219d40fa8097042e02440854097800e01cc07080e90cea07d407382090442025c0324073800e0fac039821702d902062c780810b5905b61c0826505e205b417a83cc82db035c0b3c1d900a60b7a039c073032e086408340c98182032c2d4404d809a061c16f4073842a041a01bc3ad006d017e1ed8112805b00b406440298052160a00cc1af0afd001e11c826107d60b7c02f838107d608240f9807301ae088400c800682b7031c102407781820dbc086405f87d60684323807700be041208cc59f010215fa019c0330bb6167c2bf81d50bc500ce1c181ac8033098415e82c505920f3c224821d07560dec32080f902b602ac0b68171046e00cc00c822d0231001e0b781710641000e0018167000d00f60ed863c800f00841fc840304f60e9c003803c82cf100c32c408980fe02240b3854e835b06b412585dc81170a740458206835f15e41c18580819300c401785a280030a9c14e8245035a083406481af056600042ce41978412088204fc09f0121032606480c7017e166a09bc197026d08362bf82450af615d42a285810afa030c0a08000840f16f42e0859904aa0aca102c0cb018215da030c311062e183a01bc1f50121006601b837b00c200620ffc3190c210186030806701ed077e1888630805300a42ca41db818e0b9a0eac24f0565071e335823f045e0b4a0dfc0310ce106be2a4854d04a60aca052c0a5017506b62c082b30b4106461bc81990321069e04e8638833f09740cec0d305bd065e09c81410b6904de2dc81370b8d05ae1a482a5054613d20b2c56b052e182a0a7c16b02ca053a0c6c237064900ce1b1834e801b00cc00640998132097c14240b7813a02da0c3c04f07e5046608c8330830b024c112404d809a014c0ce41838606140a0bfc355054a13820bec4bb03d6133a0bbc25b04f905d60a381c682cf097c156416388de0f62006c00d0ab901a6006806882b700340ea4055801a01520acc00d04dd055600686428033003400c414f8abe059c2f9414583420632024c093009104be018812e805300c4014413b8736067a012c25d0049027e103815880df008404f400f86aa0eba000c2790006100c0378001000e003a097c08f0ce504b60cb820480e3003411c82b9056e09bc038829281730cec1ba4029849e00a2056c2610455011e00d80ac808b08a412480b880870134025833c8083021c3334029803e04ea013c00d013601a40a783c2804b0ecc00b8240804706dc334400f804209e4128803c801b12bc006817700461364193800f00520114023833d03be0bbc1a0814c8047))) (q (ReplayFast.packedGroup 6 0x189a017c08d0106180c2b8866f010615c402e808d0c06023c311807f0a760a04144818b00f900b61d48406800b0e6c1cb8004802b00540384027802a009a015c01500d1009600a8054804700540ac401f862e183200ec31508a5003600685bc80370ccc18f4015802a082401a401585ca060a006c317024d0016006834908ee1374002801509a60bdc1548492802b11dc13884dc801b0f9c185400786d20a8c136844c800b192c06f8005000e0fbc10482e8800f0fb4185400585f20bac0eb40038b86001c2e1801b0b8600142d380c1003a15ac001800d01aa035c2c38601002a18140d38022802b161c00e856b0b86040c2d883110c2a00540bb8275050e10142ad4015803a15ac04a80050b4e170c001860b05b208d403c8417082206a40d584290c9a180c2f88015022604942fc8013021e193c1664005803a15ac2e18003003e161c0678005001a006a00fc5c3003e001c2e1800301a6045a00fc01f0ac2170a00fc5c3003a15ac07f802d0b6100762e1801d0b62007c08085a701060094072803c803f00742d885c3044603ac00f401d803a170c00f85c3058e001a00ec5c30106161c0ed858700c6170a00ac16102e601b42ad4007862a184a001c003000b184c18a85c2800700542d880050006156c0738468800701ac00183b1000e00742d34007802a16c406d8005026603fc1d985c300c2001a00ec005039e00542d885c3010e089c071803c802b170c00e8275000a032c00a80410ab5005600e8015000a073c02982fb0162071a00ec04b00a6170c18b802a80370c5c30840158b8604cc002860b003a156c00a8031007e021c00d8664802b0054025805300ae00ae1558610803b001401585b10c16032c0e78133044e03b42c3801d00c6103c21e812f0c220264022860880570094015860b01d200bc2e1403f849a092430982c50c1100be2ad80870b4e0b6401781030ad60a6403d840b082602dc0728586805f00142d381cf010a01da015c005039e022200ac015004b170c00fc3110c2900562e1801f0ab6006c13a860b0062001409980cb010e0c5c30882830c12092402385b101ca00542c3401f84ea182c00282870516184430485c30196023c099806e800b013c02580530c0205540a581530bf217c430b81110b860014012802b0c2200fc305801f04ea00bc1458609045208cc21f84370852110c1be813502f602440b2401f8c22054c012814b0be2012c029804f02aa17e400f802f83fe185200fc13301d216c400f80c701de161a00fc08f003e00bc1fb83f50846102402d856b0c8e03bc07981610b0e0474301403f8c02170c0158611011e054c0028025029617c400f804b00a6013c0aa85f9005e04cc01f83f70846015c2f8812101e603bc24640578632185201fc04b007e014c06080cd018e169c3098587033e028c02a83b2805718040a98005004a012c029804f02aa04cc04c860908c20e1c096827505120e0405c82430c2e182c02f82290672054411940258c2e0954129861101321822002c6010b86054c30b83150c26009412986090592001416280f6800b0b2400285c30ab6021c080803d0b4d009609986010096014c02781550bf200bc0a585f1003e170c2ad8087000a142c2e180c1018e169c2c381c1007500162e1855b010e052c2f8801f0096014c02781550bf204440a9861702661814012856b00ae169c07f85b100b20c5430980ad0142031c2c382c90c1200ac20183ff084a106408f814f01e2185400280d8815b094c12780ac8143021c2fc802f0a15015e0258053009e05540a9814b0be217e42e1855b0c0a021c30b80c10376015c30980c5082a0b5c05a4057818218142ad808702a6185c0258053009e05542fc814b0266015c216858680af17c400f802f05921824129864907ee105421180a1023e16c4071814e8057156c02c808700da0e9c0a780f10c29009604385f9005e185c02b81890056102c213865d025206cc0dd832900be169c0128613019a095a06cc5b105c6036208dc141037d00f601e8586822f023c0418611001a15aa056c60b015a1822058c0ed044d028605081bb01610436086817d03da07a425f410d89da13140f384de81170bf40458501061213ba045c4ff041204fc268813909ca07a432f847308e211042158439021a0c6c2778117055213ec045836b0712004408d84c7032a13040f9811882370ccc18d84fb02d204ac09b84fc821b13441cd84e3027a131c0b4837f09fa074409d823d02360ccc08684fb073a13e40c6832507560964196410d82d208241f6819106860434098827c827f0d4c1ac84fb09820fb40cd413d83ee0d4c1f384fa827313fc268839b01ba08040f881e104160fa40f1815d0722138c260834b098e0d640f6813907a2140209cc1f907460aba09bc33509f104360cc810c80e70234039410d86ee0432098c05100a60762096c28708c1008600e80210b25046608c8620824f0c4c2df4119862a0c4c2e44117822e13bc1528504822f0a8c31b4115866a05fa086c35d0719029608580a5021103f61c782d081a303441a2407186ca01c2070c36104720532064c1870441030e06180e0817b02f407e40ab8156032207ec625062a1732070c0e1062a0c5c31740e18bce0c4c2f040c98bda0c5431a40c3861a0c4418785de817b0c3418885ca81570c3418885e88083) (q (ReplayFast.packedGroup 5 0xbc01584db000a11cc22284410016006401d80f705da003c00bc2a5022a09ac286400b81d600b2001c5550412099404880010022005c1e783d10682000c22d81790016041c07580c280170c8407f803b052a03dc00580568007009c001834500c90026010800080070144027801a8003000400380bd02320bec0bc40018002000c003c00705ee001c1048038800f00ac0038555000a007c00b803100120dac1a9802f006a0bcc01e84730666111401981fc806300c40f484d505fe135a018c4e705fe13a2003c017005600c400b81e505fe015406f8006806300c40f681eb099900d6017847500570b940158053008100ae17f802a805f0b94017808b060a13c2017c2ff0115008e01785b6800f0824003400985f601d41b2800907f608e40598123004500ce11883da802f0e0400b40278702010a00ac3e70029006e1c0833c802b00541708026802f0e941048555079e082c06e851308a207840f881e30726057c0198105002e0344064401585ca1464182850e80130fec0918015076d001e084800701ea02442eb810701ea03e4024809f0386025a003c5d70212041c01d803701f60bb41328435041e033c051800906ce194c02c83cf05ca0bec16582c3038a08840c9801f0036001c0548026800f00d402980470116013401f804500820d540ab800680b30e94231404985f60ed2019c04900f900ae1808046804b0e3c0d880fc80430874109802107ce0f5c10881f30cb601640c380930cad00861098021004a066432d4025804a084c010810702160874075808100cd00961098021020e08740124021843a016c010802581d602aa010c033004203ac033402181a6026c203802b0042009202dc2b5030501661f38211030e0292018c031097a07a425c400f86a6058c0074057863e0b041ca403d8a3e117a011c023052500d601a82ff0079015617e810c80a70bf41f1404d85fa132a023c2fd0a11011617e84ea80830bf428e403f85fa148201ec2fd0a4900d617e852680630bf4261402f862a17fa00fc02f0a220bfc283400d801a0c5400f402587860b74012402f860a0c0428d402d81c60b3a00ec01d0a2e174a013c0270a1e0bfc2824027860a0c0428c402181a600b200bc3d30099000e00185ab002e163404e80bf0b9e009c05740178062173a001c5cf0a760c5c18883150c4618a4313826301a6067415d8017005a0714001861a802f173c1888629062a189c18b862304c6034c163858d018e0b14010819d004e14ec01980bb068a16cc00b80a70772018c0a1862b0c36103c08d861e804f021c017855e800706cc1d880d30b9e009c039800280630c4418a8629058e) (ReplayFast.packedGroup 3 0x1728183002a000400882090006042407580e305aa030c11c81788007000c0fa838f041e082413280010022155400382e5004a002c00f8231003200ec31d82cf005e00ac17684db000a11cc00784450882005a001c20904ca000c2aa80090096009c1d6800103e6084410d82090052194c19040098412099400080030ca607cc03e801301c2051c0a6802f005605e411882f3000e155410482650036136c2398441000a0044004800f054a00740068023022a0604264401b8aaa0b9400f40038122082413280010022155400382e5003e000c01282310472))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10840 : (runProg 5 (evenMask 217) (s10840,get4 s10840 0) p10840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h47 h48 h64 h78 h79 h90 h96 h103 h106 h107 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u112 := (R u48 Z2454 48)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s10840 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 (R u79 Z1582 79) 96),Z3373,(R Z7642 u64 64)⟩,⟨(R u4 Z335 4),Z1954,Z4182,(R u4 Z335 4)⟩,⟨(R u79 Z743 79),(R u48 (R u47 Z2403 47) 48),(R Z5679 u107 107),(R u79 Z743 79)⟩,⟨Z1134,Z2859,(R Z7080 u80 80),Z1134⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),(R u96 (R Z1653 u80 80) 96),Z3472,Z7754⟩,⟨(R u1 Z398 1),Z2033,(R (R Z4518 u103 103) u107 107),(R u1 Z398 1)⟩,⟨(R Z888 u50 50),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z5809 u107 107),(R Z888 u50 50)⟩,⟨(R u121 Z1274 121),(R u57 Z3003 57),(R Z7200 u80 80),(R u121 Z1274 121)⟩⟩,⟨⟨(R u68 Z164 68),(R Z1814 u103 103),Z3641,(R u68 Z164 68)⟩,⟨(R u4 Z551 4),(R u106 Z2167 106),(R Z5129 u107 107),(R u4 Z551 4)⟩,⟨(R u4 Z990 4),(R u117 Z2737 117),Z6725,(R u4 Z990 4)⟩,⟨Z1373,(R Z3099 u122 122),(R Z7432 u80 80),Z1373⟩⟩,⟨⟨(R u65 Z207 65),(R u68 Z1859 68),Z3859,(R u65 Z207 65)⟩,⟨(R u78 Z683 78),Z2295,(R Z5416 u90 90),(R u78 Z683 78)⟩,⟨Z1076,(R u117 (R u114 Z2785 114) 117),Z6850,Z1076⟩,⟨Z1496,Z3242,(R Z7475 u80 80),Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u96 (R u79 Z1589 79) 96),Z3382,(R Z7666 u64 64)⟩,⟨(R u4 Z346 4),Z1966,Z4246,(R u4 Z346 4)⟩,⟨(R (R (R u79 Z755 79) u80 80) u111 111),(R u48 (R u47 Z2409 47) 48),(R (R Z5723 u103 103) u107 107),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨Z1146,(R Z2883 u64 64),Z7122,Z1146⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u1 Z1663 1),Z3505,(R Z7765 u64 64)⟩,⟨(R u65 Z428 65),(R (R Z2077 u103 103) u112 112),(R Z4550 u103 103),(R u65 Z428 65)⟩,⟨Z940,Z2613,Z6077,Z940⟩,⟨Z1300,(R u121 Z3029 121),Z7242,Z1300⟩⟩,⟨⟨(R u68 Z168 68),(R u4 Z1822 4),Z3756,(R u68 Z168 68)⟩,⟨(R u4 Z560 4),(R u106 Z2177 106),(R Z5263 u103 103),(R u4 Z560 4)⟩,⟨(R u68 Z1008 68),(R u117 Z2744 117),(R Z6749 u80 80),(R u68 Z1008 68)⟩,⟨Z1389,(R u57 (R u53 Z3122 53) 57),(R Z7447 u80 80),Z1389⟩⟩,⟨⟨(R u65 Z219 65),(R u53 Z1874 53),Z3868,(R u65 Z219 65)⟩,⟨(R u78 Z687 78),(R Z2345 u111 111),(R Z5534 u103 103),(R u78 Z687 78)⟩,⟨Z1090,(R u53 Z2807 53),Z6965,Z1090⟩,⟨Z1507,(R Z3263 u111 111),(R (R Z7482 u64 64) u80 80),Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u79 Z1598 79),Z3424,(R Z7677 u64 64)⟩,⟨(R u68 Z361 68),Z1973,Z4322,(R u68 Z361 68)⟩,⟨(R u1 Z814 1),(R u48 (R u47 Z2458 47) 48),(R Z5729 u103 103),(R u1 Z814 1)⟩,⟨Z1179,(R u121 Z2938 121),Z7146,Z1179⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1712,Z3606,Z7838⟩,⟨(R Z464 u42 42),(R (R Z2081 u103 103) u112 112),Z4714,(R Z464 u42 42)⟩,⟨Z967,(R Z2665 u113 113),Z6425,Z967⟩,⟨Z1310,Z3052,(R Z7342 u64 64),Z1310⟩⟩,⟨⟨(R u68 Z172 68),(R u4 Z1831 4),Z3806,(R u68 Z172 68)⟩,⟨(R u68 Z580 68),(R (R u106 Z2186 106) u122 122),(R (R Z5354 u90 90) u107 107),(R u68 Z580 68)⟩,⟨(R u68 Z1015 68),Z2753,(R Z6791 u80 80),(R u68 Z1015 68)⟩,⟨Z1398,(R u121 (R u117 Z3148 117) 121),(R Z7455 u80 80),Z1398⟩⟩,⟨⟨Z264,(R u117 Z1905 117),Z3876,Z264⟩,⟨(R u78 Z697 78),Z2356,(R Z5655 u103 103),(R u78 Z697 78)⟩,⟨Z1118,(R u53 Z2821 53),(R Z7000 u64 64),Z1118⟩,⟨(R u96 (R u78 Z1529 78) 96),Z3331,(R Z7511 u64 64),(R u96 (R u78 Z1529 78) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u96 Z1641 96),Z3441,Z7691⟩,⟨(R u68 Z373 68),(R u47 Z1995 47),Z4498,(R u68 Z373 68)⟩,⟨(R u65 Z851 65),(R u48 Z2469 48),(R Z5792 u107 107),(R u65 Z851 65)⟩,⟨(R u96 Z1217 96),(R u57 Z2950 57),(R Z7190 u80 80),(R u96 Z1217 96)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u114 (R u106 Z1755 106) 114),Z3633,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z518 u15 15),(R u121 (R u106 Z2119 106) 121),(R (R Z5079 u90 90) u107 107),(R Z518 u15 15)⟩,⟨(R u4 Z980 4),(R Z2689 u50 50),Z6545,(R u4 Z980 4)⟩,⟨Z1349,Z3088,(R Z7421 u80 80),Z1349⟩⟩,⟨⟨(R u1 Z180 1),(R u68 Z1848 68),Z3828,(R u1 Z180 1)⟩,⟨(R (R Z621 u14 14) u15 15),(R u47 Z2207 47),(R (R Z5370 u90 90) u103 103),(R (R Z621 u14 14) u15 15)⟩,⟨(R u117 Z1053 117),(R u53 Z2762 53),Z6823,(R u117 Z1053 117)⟩,⟨(R Z1444 u90 90),Z3183,(R Z7466 u80 80),(R Z1444 u90 90)⟩⟩,⟨⟨(R Z302 u15 15),Z1937,Z4122,(R Z302 u15 15)⟩,⟨(R (R u78 Z701 78) u80 80),(R u78 Z2384 78),(R Z5675 u107 107),(R (R u78 Z701 78) u80 80)⟩,⟨Z1128,(R u117 Z2836 117),(R Z7070 u80 80),Z1128⟩,⟨Z1571,Z3353,(R Z7577 u64 64),Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u96 Z1586 96),Z3375,(R Z7651 u64 64)⟩,⟨(R u4 Z339 4),Z1961,Z4186,(R u4 Z339 4)⟩,⟨(R u79 Z745 79),(R u48 (R u47 Z2404 47) 48),(R (R Z5717 u103 103) u107 107),(R u79 Z745 79)⟩,⟨Z1135,Z2878,Z7089,Z1135⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R u96 (R Z1656 u80 80) 96),Z3489,(R Z7758 u64 64)⟩,⟨(R u65 Z415 65),(R u48 Z2038 48),(R Z4538 u103 103),(R u65 Z415 65)⟩,⟨(R u114 Z897 114),(R u114 (R Z2609 u113 113) 114),(R Z5811 u107 107),(R u114 Z897 114)⟩,⟨(R u121 Z1276 121),(R u57 Z3012 57),Z7220,(R u121 Z1276 121)⟩⟩,⟨⟨(R u68 Z165 68),(R (R Z1816 u103 103) u107 107),Z3642,(R u68 Z165 68)⟩,⟨(R u4 Z554 4),(R u106 Z2169 106),(R Z5163 u107 107),(R u4 Z554 4)⟩,⟨(R u68 Z999 68),(R u117 Z2739 117),(R Z6730 u64 64),(R u68 Z999 68)⟩,⟨Z1375,(R Z3100 u122 122),(R (R Z7433 u64 64) u80 80),Z1375⟩⟩,⟨⟨(R u65 Z208 65),(R u68 Z1862 68),Z3860,(R u65 Z208 65)⟩,⟨(R u78 Z684 78),(R u47 Z2299 47),(R Z5445 u107 107),(R u78 Z684 78)⟩,⟨Z1079,(R u117 (R u114 Z2786 114) 117),Z6870,Z1079⟩,⟨Z1497,Z3259,(R Z7477 u80 80),Z1497⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u79 Z1591 79),Z3385,(R Z7672 u64 64)⟩,⟨(R u4 Z347 4),Z1968,Z4250,(R u4 Z347 4)⟩,⟨(R (R (R u79 Z756 79) u80 80) u111 111),(R u47 Z2418 47),(R (R Z5724 u103 103) u107 107),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨Z1158,Z2907,Z7131,Z1158⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u65 Z1689 65),Z3566,(R Z7768 u64 64)⟩,⟨(R u65 Z430 65),(R (R Z2078 u103 103) u112 112),(R Z4614 u107 107),(R u65 Z430 65)⟩,⟨Z961,Z2623,Z6145,Z961⟩,⟨Z1302,(R u121 Z3036 121),(R Z7256 u64 64),Z1302⟩⟩,⟨⟨(R u68 Z169 68),(R u4 Z1825 4),Z3794,(R u68 Z169 68)⟩,⟨(R u4 Z563 4),(R u106 Z2180 106),(R Z5283 u107 107),(R u4 Z563 4)⟩,⟨(R u68 Z1010 68),(R u117 Z2745 117),(R Z6781 u80 80),(R u68 Z1010 68)⟩,⟨Z1392,(R u57 (R u53 Z3123 53) 57),(R Z7448 u80 80),Z1392⟩⟩,⟨⟨Z228,(R u53 Z1879 53),Z3873,Z228⟩,⟨(R u78 Z688 78),(R Z2347 u111 111),(R Z5557 u107 107),(R u78 Z688 78)⟩,⟨Z1093,(R u53 Z2809 53),(R Z6981 u64 64),Z1093⟩,⟨Z1509,(R u96 Z3297 96),(R Z7484 u80 80),Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1634 96),Z3425,(R Z7681 u64 64)⟩,⟨(R u68 Z366 68),Z1975,Z4374,(R u68 Z366 68)⟩,⟨(R u65 Z840 65),(R u48 (R u47 Z2459 47) 48),(R Z5730 u103 103),(R u65 Z840 65)⟩,⟨Z1182,(R u121 Z2944 121),(R Z7151 u64 64),Z1182⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R Z1734 u42 42),Z3609,(R Z7839 u64 64)⟩,⟨(R u106 (R u78 Z473 78) 106),(R Z2082 u112 112),Z4718,(R u106 (R u78 Z473 78) 106)⟩,⟨Z970,Z2666,Z6469,Z970⟩,⟨Z1341,(R Z3073 u64 64),(R Z7361 u64 64),Z1341⟩⟩,⟨⟨(R u68 Z173 68),(R u4 Z1834 4),Z3823,(R u68 Z173 68)⟩,⟨(R u68 Z581 68),(R (R u106 Z2187 106) u122 122),(R Z5360 u90 90),(R u68 Z581 68)⟩,⟨(R u68 Z1016 68),(R u53 Z2755 53),Z6800,(R u68 Z1016 68)⟩,⟨(R Z1419 u32 32),(R u121 (R u117 Z3149 117) 121),(R Z7456 u80 80),(R Z1419 u32 32)⟩⟩,⟨⟨(R u78 Z268 78),(R u117 Z1907 117),Z3877,(R u78 Z268 78)⟩,⟨(R u78 Z698 78),(R u48 Z2362 48),(R Z5658 u103 103),(R u78 Z698 78)⟩,⟨Z1119,(R u53 Z2822 53),(R Z7026 u64 64),Z1119⟩,⟨(R u96 (R u78 Z1540 78) 96),Z3341,(R Z7530 u64 64),(R u96 (R u78 Z1540 78) 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u96 Z1645 96),Z3469,(R Z7696 u64 64)⟩,⟨(R u68 Z379 68),Z2000,Z4502,(R u68 Z379 68)⟩,⟨Z864,(R u57 (R u53 Z2518 53) 57),(R Z5793 u107 107),Z864⟩,⟨(R u96 Z1223 96),(R u57 Z2953 57),(R Z7191 u80 80),(R u96 Z1223 96)⟩⟩,⟨⟨(R u4 Z153 4),Z1765,Z3635,(R u4 Z153 4)⟩,⟨(R Z543 u107 107),(R u106 Z2163 106),(R Z5080 u90 90),(R Z543 u107 107)⟩,⟨(R u4 Z986 4),Z2699,(R Z6568 u64 64),(R u4 Z986 4)⟩,⟨Z1358,Z3095,(R Z7423 u80 80),Z1358⟩⟩,⟨⟨(R u1 Z186 1),(R u68 Z1851 68),Z3829,(R u1 Z186 1)⟩,⟨(R u79 (R u78 Z626 78) 79),(R u48 Z2248 48),(R (R Z5387 u90 90) u107 107),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u117 Z1058 117),(R u53 Z2763 53),(R Z6828 u64 64),(R u117 Z1058 117)⟩,⟨Z1469,(R Z3209 u122 122),(R Z7468 u80 80),Z1469⟩⟩,⟨⟨(R Z303 u15 15),Z1942,Z4142,(R Z303 u15 15)⟩,⟨(R (R u78 Z702 78) u80 80),(R u106 (R u78 Z2392 78) 106),(R Z5676 u107 107),(R (R u78 Z702 78) u80 80)⟩,⟨Z1129,(R u117 Z2843 117),(R Z7071 u80 80),Z1129⟩,⟨(R (R Z1578 u15 15) u32 32),Z3355,Z7582,(R (R Z1578 u15 15) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u96 (R u79 Z1587 79) 96),Z3376,(R Z7659 u64 64)⟩,⟨(R u4 Z341 4),Z1963,(R Z4210 u103 103),(R u4 Z341 4)⟩,⟨(R (R (R u79 Z753 79) u80 80) u111 111),(R u48 (R u47 Z2406 47) 48),(R (R Z5721 u103 103) u107 107),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨Z1137,(R Z2880 u64 64),Z7112,Z1137⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u96 (R Z1657 u80 80) 96),Z3491,Z7759⟩,⟨(R u65 Z424 65),(R u48 Z2044 48),(R Z4542 u103 103),(R u65 Z424 65)⟩,⟨(R Z911 u90 90),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z5812 u107 107),(R Z911 u90 90)⟩,⟨(R Z1282 u90 90),(R u121 Z3026 121),Z7221,(R Z1282 u90 90)⟩⟩,⟨⟨(R u68 Z166 68),(R (R Z1817 u103 103) u107 107),Z3675,(R u68 Z166 68)⟩,⟨(R u4 Z555 4),(R u106 Z2173 106),Z5170,(R u4 Z555 4)⟩,⟨(R u68 Z1004 68),(R u117 Z2740 117),(R Z6733 u80 80),(R u68 Z1004 68)⟩,⟨Z1377,(R u57 (R u53 Z3110 53) 57),(R Z7438 u80 80),Z1377⟩⟩,⟨⟨(R u65 Z212 65),(R u68 Z1863 68),Z3861,(R u65 Z212 65)⟩,⟨(R u78 Z685 78),(R Z2342 u111 111),(R Z5523 u107 107),(R u78 Z685 78)⟩,⟨Z1087,(R u117 Z2789 117),Z6895,Z1087⟩,⟨Z1500,(R Z3260 u111 111),(R (R Z7478 u64 64) u80 80),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u79 Z1595 79),Z3413,Z7673⟩,⟨(R u4 Z351 4),Z1971,(R (R Z4270 u90 90) u103 103),(R u4 Z351 4)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R u48 (R u47 Z2455 47) 48),(R Z5727 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1165,Z2909,(R Z7136 u64 64),Z1165⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u65 Z1698 65),Z3583,Z7782⟩,⟨(R u65 Z431 65),(R Z2079 u103 103),(R Z4618 u107 107),(R u65 Z431 65)⟩,⟨Z964,(R Z2660 u113 113),Z6377,Z964⟩,⟨Z1305,(R u121 Z3038 121),Z7259,Z1305⟩⟩,⟨⟨(R u68 Z170 68),(R u4 Z1827 4),Z3801,(R u68 Z170 68)⟩,⟨(R u4 Z564 4),(R (R u106 Z2183 106) u122 122),(R (R Z5331 u90 90) u107 107),(R u4 Z564 4)⟩,⟨(R u68 Z1012 68),(R u117 Z2751 117),(R Z6785 u80 80),(R u68 Z1012 68)⟩,⟨Z1393,(R u121 (R u117 Z3136 117) 121),(R Z7449 u80 80),Z1393⟩⟩,⟨⟨(R Z249 u14 14),(R u53 Z1885 53),Z3874,(R Z249 u14 14)⟩,⟨(R u78 Z695 78),Z2348,Z5564,(R u78 Z695 78)⟩,⟨Z1105,(R u53 Z2810 53),Z6986,Z1105⟩,⟨Z1518,(R u96 Z3299 96),(R (R Z7485 u64 64) u80 80),Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1636 96),Z3427,(R Z7684 u64 64)⟩,⟨(R u68 Z367 68),Z1976,Z4406,(R u68 Z367 68)⟩,⟨(R u65 Z843 65),(R u48 (R u47 Z2461 47) 48),(R Z5731 u103 103),(R u65 Z843 65)⟩,⟨Z1186,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7152,Z1186⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z1736 u42 42) u50 50),Z3613,(R Z7845 u64 64)⟩,⟨(R Z514 u15 15),(R u121 (R u106 Z2115 106) 121),Z4722,(R Z514 u15 15)⟩,⟨(R u4 Z973 4),Z2671,Z6471,(R u4 Z973 4)⟩,⟨Z1346,(R Z3074 u64 64),(R Z7412 u80 80),Z1346⟩⟩,⟨⟨(R u68 Z174 68),(R u4 Z1837 4),Z3826,(R u68 Z174 68)⟩,⟨(R u68 Z587 68),(R (R u106 Z2188 106) u122 122),(R (R (R Z5364 u90 90) u103 103) u107 107),(R u68 Z587 68)⟩,⟨(R u53 Z1027 53),(R u53 Z2756 53),(R Z6805 u64 64),(R u53 Z1027 53)⟩,⟨Z1429,(R Z3179 u64 64),(R Z7461 u80 80),Z1429⟩⟩,⟨⟨(R u78 Z274 78),Z1924,Z3880,(R u78 Z274 78)⟩,⟨(R (R u78 Z699 78) u80 80),(R u106 Z2379 106),(R Z5660 u103 103),(R (R u78 Z699 78) u80 80)⟩,⟨Z1123,(R u117 Z2833 117),(R Z7038 u80 80),Z1123⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3351,Z7533,(R u96 (R u78 Z1542 78) 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u96 Z1647 96),Z3470,Z7699⟩,⟨(R u1 Z389 1),Z2030,Z4506,(R u1 Z389 1)⟩,⟨Z885,(R u114 Z2605 114),(R Z5794 u107 107),Z885⟩,⟨Z1231,(R u57 Z3001 57),(R Z7194 u80 80),Z1231⟩⟩,⟨⟨(R u4 Z158 4),Z1788,Z3637,(R u4 Z158 4)⟩,⟨Z546,(R u106 Z2164 106),(R Z5106 u107 107),Z546⟩,⟨(R u4 Z987 4),Z2717,Z6577,(R u4 Z987 4)⟩,⟨Z1370,Z3097,(R Z7428 u80 80),Z1370⟩⟩,⟨⟨(R u65 Z202 65),(R u68 Z1853 68),Z3830,(R u65 Z202 65)⟩,⟨(R u79 (R u78 Z628 78) 79),(R u106 Z2282 106),(R Z5394 u90 90),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u117 Z1064 117),(R u117 (R u114 Z2780 114) 117),Z6833,(R u117 Z1064 117)⟩,⟨Z1479,Z3211,(R Z7472 u80 80),Z1479⟩⟩,⟨⟨(R Z330 u103 103),Z1945,(R Z4146 u103 103),(R Z330 u103 103)⟩,⟨(R (R u78 Z704 78) u80 80),(R u106 (R u78 Z2393 78) 106),(R Z5677 u107 107),(R (R u78 Z704 78) u80 80)⟩,⟨Z1130,(R u117 Z2845 117),(R Z7074 u80 80),Z1130⟩,⟨(R u96 Z1580 96),Z3359,Z7599,(R u96 Z1580 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u96 Z1588 96),Z3380,Z7661⟩,⟨(R u4 Z345 4),Z1965,Z4238,(R u4 Z345 4)⟩,⟨(R (R (R u79 Z754 79) u80 80) u111 111),(R u48 (R u47 Z2407 47) 48),(R (R Z5722 u103 103) u107 107),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨Z1143,(R Z2881 u64 64),(R Z7117 u64 64),Z1143⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u96 (R Z1658 u80 80) 96),Z3501,(R Z7762 u64 64)⟩,⟨(R u65 Z427 65),(R u48 Z2050 48),(R Z4546 u103 103),(R u65 Z427 65)⟩,⟨Z938,(R (R u114 (R Z2611 u113 113) 114) u122 122),Z5833,Z938⟩,⟨Z1299,(R u121 Z3027 121),(R Z7237 u64 64),Z1299⟩⟩,⟨⟨(R u68 Z167 68),Z1818,Z3684,(R u68 Z167 68)⟩,⟨(R u4 Z557 4),(R u106 Z2175 106),(R Z5249 u107 107),(R u4 Z557 4)⟩,⟨(R u68 Z1006 68),(R u117 Z2741 117),Z6742,(R u68 Z1006 68)⟩,⟨Z1388,(R u57 (R u53 Z3116 53) 57),(R Z7442 u80 80),Z1388⟩⟩,⟨⟨(R u65 Z218 65),(R u68 Z1864 68),Z3866,(R u65 Z218 65)⟩,⟨(R u78 Z686 78),(R Z2344 u111 111),(R (R Z5533 u103 103) u107 107),(R u78 Z686 78)⟩,⟨Z1088,Z2806,Z6953,Z1088⟩,⟨Z1505,(R Z3261 u111 111),(R Z7479 u80 80),Z1505⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1597,Z3417,Z7674⟩,⟨(R u4 Z352 4),Z1972,(R (R Z4278 u90 90) u107 107),(R u4 Z352 4)⟩,⟨Z811,(R u48 (R u47 Z2456 47) 48),(R Z5728 u103 103),Z811⟩,⟨Z1177,(R u121 Z2937 121),Z7139,Z1177⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u65 Z1700 65),Z3589,Z7833⟩,⟨(R (R Z462 u14 14) u42 42),(R (R Z2080 u103 103) u112 112),Z4646,(R (R Z462 u14 14) u42 42)⟩,⟨Z966,(R Z2661 u113 113),Z6379,Z966⟩,⟨Z1308,(R u121 Z3040 121),Z7272,Z1308⟩⟩,⟨⟨(R u68 Z171 68),(R u4 Z1828 4),Z3803,(R u68 Z171 68)⟩,⟨(R u68 Z574 68),(R (R u106 Z2185 106) u122 122),(R Z5332 u90 90),(R u68 Z574 68)⟩,⟨(R u68 Z1013 68),(R u117 (R Z2752 u113 113) 117),(R Z6787 u80 80),(R u68 Z1013 68)⟩,⟨Z1394,(R u121 (R u117 Z3142 117) 121),(R (R Z7452 u64 64) u80 80),Z1394⟩⟩,⟨⟨(R Z250 u14 14),(R u117 Z1903 117),Z3875,(R Z250 u14 14)⟩,⟨(R u78 Z696 78),(R u48 Z2351 48),(R (R Z5654 u103 103) u107 107),(R u78 Z696 78)⟩,⟨Z1114,(R u53 Z2818 53),Z6995,Z1114⟩,⟨(R u96 Z1528 96),(R Z3311 u112 112),Z7506,(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1639 96),Z3428,(R Z7687 u64 64)⟩,⟨(R u68 Z372 68),Z1984,(R Z4470 u103 103),(R u68 Z372 68)⟩,⟨(R u65 Z845 65),(R u48 (R u47 Z2463 47) 48),(R Z5747 u103 103),(R u65 Z845 65)⟩,⟨(R u96 Z1210 96),(R u57 Z2947 57),(R Z7162 u64 64),(R u96 Z1210 96)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u114 (R u106 Z1746 106) 114),Z3632,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z515 u15 15),(R u121 (R u106 Z2117 106) 121),Z4730,(R Z515 u15 15)⟩,⟨(R u4 Z978 4),Z2684,Z6509,(R u4 Z978 4)⟩,⟨Z1347,Z3086,(R Z7417 u80 80),Z1347⟩⟩,⟨⟨(R u1 Z176 1),(R u4 Z1838 4),Z3827,(R u1 Z176 1)⟩,⟨(R u68 Z592 68),(R u47 Z2196 47),(R (R Z5365 u90 90) u103 103),(R u68 Z592 68)⟩,⟨(R u53 Z1038 53),(R u53 Z2761 53),Z6812,(R u53 Z1038 53)⟩,⟨Z1430,(R Z3180 u64 64),(R Z7462 u80 80),Z1430⟩⟩,⟨⟨Z277,Z1931,Z3881,Z277⟩,⟨(R (R u78 Z700 78) u80 80),(R u106 (R u78 Z2381 78) 106),(R Z5661 u103 103),(R (R u78 Z700 78) u80 80)⟩,⟨Z1125,(R u117 Z2834 117),Z7042,Z1125⟩,⟨Z1564,Z3352,Z7540,Z1564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u96 Z1650 96),Z3471,(R Z7753 u64 64)⟩,⟨(R u1 Z392 1),(R u48 Z2032 48),Z4510,(R u1 Z392 1)⟩,⟨(R Z887 u50 50),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z5795 u107 107),(R Z887 u50 50)⟩,⟨(R u57 Z1242 57),(R u57 Z3002 57),(R Z7196 u80 80),(R u57 Z1242 57)⟩⟩,⟨⟨(R u68 Z162 68),(R (R Z1813 u103 103) u107 107),Z3639,(R u68 Z162 68)⟩,⟨(R u4 Z548 4),(R u106 Z2166 106),Z5107,(R u4 Z548 4)⟩,⟨(R u4 Z989 4),(R u53 Z2736 53),(R Z6669 u64 64),(R u4 Z989 4)⟩,⟨Z1372,Z3098,(R Z7429 u80 80),Z1372⟩⟩,⟨⟨(R u65 Z206 65),(R u68 Z1857 68),Z3854,(R u65 Z206 65)⟩,⟨(R u79 (R u78 Z629 78) 79),(R (R Z2293 u107 107) u112 112),(R Z5395 u90 90),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u117 Z1069 117),(R u117 (R u114 Z2784 114) 117),(R Z6847 u64 64),(R u117 Z1069 117)⟩,⟨Z1495,(R Z3233 u64 64),(R Z7474 u80 80),Z1495⟩⟩,⟨⟨Z334,Z1948,Z4174,Z334⟩,⟨(R u79 Z742 79),(R u48 (R u47 Z2402 47) 48),(R Z5678 u107 107),(R u79 Z742 79)⟩,⟨Z1132,(R u117 Z2847 117),(R Z7076 u80 80),Z1132⟩,⟨(R u96 Z1581 96),Z3372,Z7618,(R u96 Z1581 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10840 ok10840)
