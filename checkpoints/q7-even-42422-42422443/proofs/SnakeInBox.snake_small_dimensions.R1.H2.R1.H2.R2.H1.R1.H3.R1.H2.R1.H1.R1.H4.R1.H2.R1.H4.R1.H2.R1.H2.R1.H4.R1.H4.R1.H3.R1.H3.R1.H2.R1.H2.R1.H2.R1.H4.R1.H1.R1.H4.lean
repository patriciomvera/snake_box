import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s24236 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139654889250940) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 1022431474018287628) (lf 7046766631) (lf 7046766631)) (node (lf 1008921229187940496) (lf 7305631311597431685142) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7852564533)) (node (node (lf 1646745) (lf 139650460450868) (lf 1646745) (lf 1646745)) (node (lf 11879702673) (lf 1044959918455324698) (lf 11879702673) (lf 11879702673)) (node (lf 122610245066955) (lf 8560081971703559094304) (lf 122610245066955) (lf 122610245066955)) (lf 3195149)) (node (node (lf 14161207443) (lf 1008918479200059468) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486385306) (lf 1022438074846249028) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8302034753247350751392) (lf 7969930291925018607676) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408225)) (node (node (lf 14832378005) (lf 1144046260438564940) (lf 14832378005) (lf 14832378005)) (node (lf 5973286981) (lf 8117261024846317568014) (lf 5973286981) (lf 5973286981)) (lf 7584194637) (lf 138550948438140))) (node (node (node (lf 1204359) (lf 12483674190) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 1022431474152505358) (lf 15637881001) (lf 15637881001)) (node (lf 51133264076821) (lf 999900282412793878) (lf 51133264076821) (lf 51133264076821)) (lf 16577781943)) (node (node (lf 1155085) (lf 1144034164199866420) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 1022418281489170468) (lf 12550824083) (lf 12550824083)) (node (lf 53332555767885) (lf 8117459193125526880288) (lf 53332555767885) (lf 53332555767885)) (lf 3162395)) (node (node (lf 118209782145171) (lf 125356808634452) (lf 118209782145171) (lf 118209782145171)) (node (lf 499769) (lf 124809469689944) (lf 499769) (lf 499769)) (node (lf 57731273252903) (lf 999920076843614278) (lf 57731273252903) (lf 57731273252903)) (lf 3375473)) (node (node (lf 270363) (lf 139652338729044) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 8117414147233648443406) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 123154362794062))) (node (node (node (lf 1220741) (lf 125356003328078) (lf 1220741) (lf 1220741)) (node (lf 12685025445) (lf 1022431474555158548) (lf 12685025445) (lf 12685025445)) (node (lf 122609976631447) (lf 6493974574551758274586) (lf 122609976631447) (lf 122609976631447)) (lf 2056379)) (node (node (lf 95667109314694) (lf 112162400534604) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 1022438072832983078) (lf 101716973625493) (lf 101716973625493)) (node (lf 123160269373654) (lf 8117396144929766834212) (lf 123160269373654) (lf 123160269373654)) (lf 3309885)) (node (node (lf 5973155865) (lf 1080987068354396256) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 7674521151578461880332) (lf 14161600707) (lf 14161600707)) (lf 13282128667113555558440) (lf 3539325)) (node (node (lf 11208532131) (lf 8486529212276024311894) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 6493974571253223391252) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507191877809) (lf 1080981567373705302))) (node (node (node (lf 598033) (lf 1135030263077634144) (lf 598033) (lf 598033)) (node (lf 97318524510351) (lf 1022438071759241238) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101272279) (lf 6493992592248802672672) (lf 15101272279) (lf 15101272279)) (lf 2072817)) (node (node (lf 10805715085) (lf 139652607950938) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685277862) (lf 1022435875017654328) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025212065) (lf 999917876343930928) (lf 123710025212065) (lf 123710025212065)) (lf 3424597)) (node (node (lf 14698111115) (lf 1008918473160163404) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 999913475881435148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941731) (lf 139650056749061)) (node (node (lf 15369412773) (lf 1144052858850607200) (lf 15369412773) (lf 15369412773)) (node (lf 1712209) (lf 999902481301864468) (lf 1712209) (lf 1712209)) (lf 2007251) (lf 1135030260326170720)))) (node (node (node (node (lf 548871) (lf 918833291707646004) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 138003608600588) (lf 3825606697) (lf 3825606697)) (node (lf 8855446076609772716176) (lf 999887088273063958) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16980549861)) (node (node (lf 1006739467) (lf 8265060178308352278580) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 1022418281220735008) (lf 16174686377) (lf 16174686377)) (node (lf 9224371956933029675210) (lf 999900283083882528) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326221)) (node (node (lf 1220629) (lf 139651668459596) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 1022431477910601798) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 999917877149237308) (lf 1892579) (lf 1892579)) (lf 3391845)) (node (node (lf 12684796045) (lf 139652338729038) (lf 12684796045) (lf 12684796045)) (node (lf 7047159881) (lf 7674566188674247294990) (lf 7047159881) (lf 7047159881)) (lf 16175177957) (lf 17047175303))) (node (node (node (lf 1335435) (lf 123157785985120) (lf 1335435) (lf 1335435)) (node (lf 1400971) (lf 138003608616974) (lf 1400971) (lf 1400971)) (node (lf 102762974726246480931749908) (lf 999902481436082198) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007257)) (node (node (lf 1207006482650996740) (lf 9298167918430513791028) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33538930286613) (lf 1022431475628900388) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709890977997) (lf 999913477223612448) (lf 123709890977997) (lf 123709890977997)) (lf 3260709)) (node (node (lf 963870386017198214) (lf 17047175252) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 466977) (lf 1044959922884509788) (lf 466977) (lf 466977)) (node (lf 128108608413863) (lf 1044957173300133968) (lf 128108608413863) (lf 128108608413863)) (lf 3482023)) (node (node (lf 1812127759) (lf 139652607197268) (lf 1812127759) (lf 1812127759)) (node (lf 13758980291) (lf 8117504219226196017166) (lf 13758980291) (lf 13758980291)) (lf 16040911023) (lf 138547525812302))) (node (node (node (lf 122887) (lf 119858445107284) (lf 122887) (lf 122887)) (node (lf 15906349233) (lf 138003608666132) (lf 15906349233) (lf 15906349233)) (node (lf 9076798002144061571270) (lf 999887088541499418) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020088513050675216444)) (node (node (lf 3288473615) (lf 1080976072969683020) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 1022420481317765168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843297) (lf 8560280132286187012132) (lf 1843297) (lf 1843297)) (lf 3260741)) (node (node (lf 14563877015) (lf 1080989267377651812) (lf 14563877015) (lf 14563877015)) (node (lf 55531042086981) (lf 6125012663782550487052) (lf 55531042086981) (lf 55531042086981)) (lf 16175145191) (lf 112161864065100)) (node (node (lf 12013854883) (lf 8486511200076538052698) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 7674566191972782178324) (lf 114912724033677) (lf 114912724033677)) (lf 132507057660081) (lf 1080983766262743130))) (node (node (node (lf 1187975) (lf 100067638411316) (lf 1187975) (lf 1187975)) (node (lf 131403384938639) (lf 1022405086678351898) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008925627905540248) (lf 999889287967440928) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 139654890127584)) (node (node (lf 14027071633) (lf 1035953270835429476) (lf 14027071633) (lf 14027071633)) (node (lf 1107986125593821334) (lf 1044959920468590648) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321425) (lf 7674728341350577111096) (lf 15101321425) (lf 15101321425)) (lf 3211609)) (node (node (lf 10805797013) (lf 1135019264605585484) (lf 10805797013) (lf 10805797013)) (node (lf 127008023044291) (lf 5682272792713718054926) (lf 127008023044291) (lf 127008023044291)) (lf 1958115) (lf 12214919246)) (node (node (lf 10847144904496058220550) (lf 1144052859924349040) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62128917192781) (lf 5903651740395191353366) (lf 62128917192781) (lf 62128917192781)) (lf 2023635) (lf 139653010219104)))) (node (node (node (node (lf 286739) (lf 1135006073821823028) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 1022401787338113038) (lf 11879653543) (lf 11879653543)) (node (lf 6107619411) (lf 6936723451720333836310) (lf 6107619411) (lf 6107619411)) (lf 2089207)) (node (node (lf 11476770955) (lf 1035926877187457076) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 1022431475360464928) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956382669815962) (lf 8117414157129253093408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227925)) (node (node (lf 10182981059645083369476) (lf 123157785346126) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 139100906021045) (lf 138003609075782) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 7969930296323065118788) (lf 57731139018789) (lf 57731139018789)) (lf 3359079)) (node (node (lf 846764701211852940) (lf 1035953265466703950) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15638012103) (lf 8560009904213916385294) (lf 15638012103) (lf 15638012103)) (lf 15906676941) (lf 1080976068271767559))) (node (node (node (lf 1597603) (lf 17047175342) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 1022405086275698708) (lf 12550758563) (lf 12550758563)) (node (lf 122610110882003) (lf 7969930271034297679894) (lf 122610110882003) (lf 122610110882003)) (lf 1777849)) (node (node (lf 13758472331) (lf 1144052855897817140) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447603) (lf 1044959919126413348) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101305037) (lf 8560262115688654241824) (lf 15101305037) (lf 15101305037)) (lf 3227943)) (node (node (lf 2214797335) (lf 139652339548246) (lf 2214797335) (lf 2214797335)) (node (lf 4094042145) (lf 6493893502061884063756) (lf 4094042145) (lf 4094042145)) (lf 9076843046387410583718) (lf 3187075)) (node (node (lf 1318945) (lf 139653009899604) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 8560280120191559106574) (lf 14698504331) (lf 14698504331)) (lf 62129856913489) (lf 123154362794068))) (node (node (node (lf 1171591) (lf 1008923975952891990) (lf 1171591) (lf 1171591)) (node (lf 15906152589) (lf 1022407285433204758) (lf 15906152589) (lf 15906152589)) (node (lf 9076798002144061472918) (lf 999902481704517658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9335178535360133824700)) (node (node (lf 5435957261) (lf 119858981978196) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 1022435874480783408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287299617) (lf 8560118003799113007142) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)) (node (node (lf 12416458905) (lf 1135039059975962736) (lf 12416458905) (lf 12416458905)) (node (lf 125907840344261) (lf 7674566187574735667212) (lf 125907840344261) (lf 125907840344261)) (lf 15638241449) (lf 126455515226214)) (node (node (lf 10773132748219717271556) (lf 9298194960918998990938) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8117504253868195217548) (lf 8560009907512451268628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16174948529) (lf 139652607549530))) (node (node (node (lf 1187973) (lf 918836590645182516) (lf 1187973) (lf 1187973)) (node (lf 1071953480082866318) (lf 1022418280818081818) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12765696388745191309338) (lf 999890387479085088) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3383707)) (node (node (lf 1812111379) (lf 139653413257318) (lf 1812111379) (lf 1812111379)) (node (lf 12416639157) (lf 1022435875286089788) (lf 12416639157) (lf 12416639157)) (node (lf 15101305049) (lf 8117540271112959230008) (lf 15101305049) (lf 15101305049)) (lf 3342681)) (node (node (lf 10403094669) (lf 9298140910026889052236) (lf 10403094669) (lf 10403094669)) (node (lf 1035945575462789254) (lf 6493929531958414721038) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1859787) (lf 17047142535)) (node (node (lf 127005875364007) (lf 1022401787203895308) (lf 127005875364007) (lf 127005875364007)) (node (lf 101553901350691461164236816) (lf 8117261029244364079126) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1859795) (lf 139653278654564)))) (node (node (node (node (lf 1204357) (lf 119858982666330) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 1022413881966198798) (lf 12416524453) (lf 12416524453)) (node (lf 14698569923) (lf 6936768487716607623190) (lf 14698569923) (lf 14698569923)) (lf 17114783975)) (node (node (lf 13624270987) (lf 1026919677798547508) (lf 13624270987) (lf 13624270987)) (node (lf 12550856883) (lf 138003608764448) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057755) (lf 8117450185926272122912) (lf 68725987057755) (lf 68725987057755)) (lf 3162391)) (node (node (lf 810731505810817156) (lf 138550948364366) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548469) (lf 124809469624400) (lf 1548469) (lf 1548469)) (node (lf 9003074085041039229124) (lf 7969930297422576746566) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309929)) (node (node (lf 990895282450497676) (lf 139654889177166) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14564335817) (lf 6936768483318561112078) (lf 14564335817) (lf 14564335817)) (lf 1941709) (lf 9060384846))) (node (node (node (lf 172037) (lf 1008918478394753100) (lf 172037) (lf 172037)) (node (lf 11879669901) (lf 1022418280415428628) (lf 11879669901) (lf 11879669901)) (node (lf 122610110881943) (lf 999917874599100438) (lf 122610110881943) (lf 122610110881943)) (lf 1007707)) (node (node (lf 9961593089371192508422) (lf 131953879072880) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996995733) (lf 1022424878693253158) (lf 103915996995733) (lf 103915996995733)) (node (lf 123710025195735) (lf 7674593222366639472676) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)) (node (node (lf 3825410069) (lf 1135026965348057178) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 5903624713299868942348) (lf 13356277955) (lf 13356277955)) (lf 57731273498697) (lf 3416479)) (node (node (lf 15100813457) (lf 139653412601940) (lf 15100813457) (lf 15100813457)) (node (lf 51132727140365) (lf 6936651393026784149524) (lf 51132727140365) (lf 51132727140365)) (lf 13577312605488510795824) (lf 17046741076))) (node (node (node (lf 139271) (lf 139652607885402) (lf 139271) (lf 139271)) (node (lf 1062946280492531852) (lf 1022424877619511318) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 103971162662587912732344344) (lf 999920073890824218) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089213)) (node (node (lf 9731956877) (lf 17047142484) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 1022420481854636088) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401323032608) (lf 8117396151526836600880) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3490125)) (node (node (lf 1270064574753816586) (lf 1026932871938031692) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1026932878448541828) (lf 6936768482219049484300) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 893003) (lf 17047076999)) (node (node (lf 15369281699) (lf 1144039664710877280) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898083468) (lf 8117396136133673811988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974899) (lf 1035951066443415559))) (node (node (node (lf 1253521) (lf 1008908583192756276) (lf 1253521) (lf 1253521)) (node (lf 7583703081) (lf 1022431474957811738) (lf 7583703081) (lf 7583703081)) (node (lf 122610379350171) (lf 7231916398394055458848) (lf 122610379350171) (lf 122610379350171)) (lf 3260681)) (node (node (lf 12013707411) (lf 112162668920908) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 1044959920737026108) (lf 12416622745) (lf 12416622745)) (node (lf 15101272273) (lf 8117450201319434911804) (lf 15101272273) (lf 15101272273)) (lf 3473755)) (node (node (lf 14832328845) (lf 9298167931624653324364) (lf 14832328845) (lf 14832328845)) (node (lf 5436416071) (lf 8117243010447808053262) (lf 5436416071) (lf 5436416071)) (lf 9224444023323630321834) (lf 117660227510358)) (node (node (lf 1384489) (lf 1022413881831981068) (lf 1384489) (lf 1384489)) (node (lf 123709085556881) (lf 6125039690877872898070) (lf 123709085556881) (lf 123709085556881)) (lf 8389566565) (lf 1135039056419192944))))) (node (node (node (node (node (lf 90119) (lf 139654889177095) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 1022435872064864268) (lf 3288670245) (lf 3288670245)) (node (lf 1080978823225868432) (lf 7674566193072293806102) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2072821)) (node (node (lf 1646761) (lf 918833285265195060) (lf 1646761) (lf 1646761)) (node (lf 16174686383) (lf 1022407286104293408) (lf 16174686383) (lf 16174686383)) (node (lf 122610245066907) (lf 6936804522011184791584) (lf 122610245066907) (lf 122610245066907)) (lf 3244301)) (node (node (lf 12013756563) (lf 1035940076964331596) (lf 12013756563) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 124809469526084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 8117504244514963456060) (lf 827491) (lf 827491)) (lf 3473761)) (node (node (lf 12684894349) (lf 1144052857508429900) (lf 12684894349) (lf 12684894349)) (node (lf 7047028805) (lf 999883789201260558) (lf 7047028805) (lf 7047028805)) (lf 8389501029) (lf 17047175173))) (node (node (node (lf 1335431) (lf 12483674196) (lf 1335431) (lf 1335431)) (node (lf 1433771) (lf 1022435872199081998) (lf 1433771) (lf 1433771)) (node (lf 48933972254741) (lf 7674692293861860409366) (lf 48933972254741) (lf 48933972254741)) (lf 16577650871)) (node (node (lf 1206973497100812292) (lf 8412724202890844700724) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6863008549520194945170) (lf 1022420480512458788) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057749) (lf 999907979665391648) (lf 68725987057749) (lf 68725987057749)) (lf 3178789)) (node (node (lf 819738705199775878) (lf 126456320278612) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 499761) (lf 138003609223256) (lf 499761) (lf 499761)) (node (lf 108203214782563847118798918) (lf 999917878491414608) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408241)) (node (node (lf 2214780943) (lf 1008926169741606996) (lf 2214780943) (lf 2214780943)) (node (lf 5302231115) (lf 999902480899211278) (lf 5302231115) (lf 5302231115)) (lf 17114734831) (lf 131950321729614))) (node (node (node (lf 1351813) (lf 126455514972238) (lf 1351813) (lf 1351813)) (node (lf 11879620749) (lf 1022435872601735188) (lf 11879620749) (lf 11879620749)) (node (lf 135804653068487) (lf 6936696432321592819738) (lf 135804653068487) (lf 135804653068487)) (lf 2072701)) (node (node (lf 1187857) (lf 963882482657837132) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 138003608813606) (lf 134702591025317) (lf 134702591025317)) (node (lf 1144037465621479638) (lf 8560118002699601379364) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3350935)) (node (node (lf 10268893333) (lf 1135030263882940512) (lf 10268893333) (lf 10268893333)) (node (lf 14161633475) (lf 999881590043754508) (lf 14161633475) (lf 14161633475)) (lf 13282160193960348811304) (lf 3383707)) (node (node (lf 11476967587) (lf 1144039664039788630) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301387) (lf 6789122476433113088020) (lf 121510062301387) (lf 121510062301387)) (lf 16175177961) (lf 139652339130454))) (node (node (node (lf 598041) (lf 1135033561612517478) (lf 598041) (lf 598041)) (node (lf 97318524477583) (lf 124809469149206) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564384969) (lf 6789140497428692369440) (lf 14564384969) (lf 14564384969)) (lf 2072801)) (node (node (lf 11879456909) (lf 1080987068085960800) (lf 11879456909) (lf 11879456909)) (node (lf 1107986675685277846) (lf 1022438074040942648) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123710025179345) (lf 999920075367219248) (lf 123710025179345) (lf 123710025179345)) (lf 3490133)) (node (node (lf 14698373275) (lf 1026932871938080844) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 5534689832924518449166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056429) (lf 139650057412660)) (node (node (lf 8412526037914533249156) (lf 1144040764490956900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750412365) (lf 7674728321559367811092) (lf 53331750412365) (lf 53331750412365)) (lf 2007219) (lf 1135030260460388448)))) (node (node (node (node (lf 155659) (lf 98967724081204) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 1044959917515800588) (lf 7046832169) (lf 7046832169)) (node (lf 1728595) (lf 8560009908611962896406) (lf 1728595) (lf 1728595)) (lf 16980549813)) (node (node (lf 1812045835) (lf 8855355988668131672116) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 1022420480244023328) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956933029675162) (lf 8560118000500578123808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162383)) (node (node (lf 10182836929063844724740) (lf 12482936910) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 173731159187508) (lf 1022435875957178438) (lf 173731159187508) (lf 173731159187508)) (node (lf 1859779) (lf 999920076172525628) (lf 1859779) (lf 1859779)) (lf 3424613)) (node (node (lf 14832279693) (lf 139652607197262) (lf 14832279693) (lf 14832279693)) (node (lf 13490512069) (lf 7969714093854136991758) (lf 13490512069) (lf 13490512069)) (lf 16175177933) (lf 112159246417996))) (node (node (node (lf 1597579) (lf 125356809240676) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 1044959917650018318) (lf 11745452195) (lf 11745452195)) (node (lf 1761367) (lf 999906879482658838) (lf 1761367) (lf 1761367)) (lf 2007225)) (node (node (lf 9731940491) (lf 1144037462734798900) (lf 9731940491) (lf 9731940491)) (node (lf 31339638464533) (lf 1022435873675477028) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101305051) (lf 8560226086891635212320) (lf 15101305051) (lf 15101305051)) (lf 3309861)) (node (node (lf 963870385950048390) (lf 1026938375267713110) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 401441) (lf 127558584352872) (lf 401441) (lf 401441)) (node (lf 131407143297191) (lf 999920078051573848) (lf 131407143297191) (lf 131407143297191)) (lf 3424627)) (node (node (lf 221207) (lf 1035951066443415636) (lf 221207) (lf 221207)) (node (lf 14698520779) (lf 999913476015652878) (lf 14698520779) (lf 14698520779)) (lf 17114718383) (lf 17046757454))) (node (node (node (lf 188423) (lf 123156980039764) (lf 188423) (lf 188423)) (node (lf 15906250893) (lf 1044959918052671508) (lf 15906250893) (lf 15906250893)) (node (lf 8191327264458147414166) (lf 8560009910810986151962) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050138345532)) (node (node (lf 5435957263) (lf 139651668426828) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 1022424879364341808) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555800657) (lf 6789194543922755797030) (lf 53332555800657) (lf 53332555800657)) (lf 3342661)) (node (node (lf 10805780629) (lf 139653279072356) (lf 10805780629) (lf 10805780629)) (node (lf 97926090784102505085681668) (lf 6789095450437302304780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638257865) (lf 11678031950)) (node (node (lf 8338730055520019054755) (lf 9298167939321234718810) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301325) (lf 7969714097152671875092) (lf 121510062301325) (lf 121510062301325)) (lf 16175145169) (lf 1080983766396960858))) (node (node (node (lf 1253511) (lf 1008906384169500724) (lf 1253511) (lf 1253511)) (node (lf 792729753094504590) (lf 1022407285701640218) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1794139) (lf 8560027928508030550048) (lf 1794139) (lf 1794139)) (lf 3416479)) (node (node (lf 14027202705) (lf 1080989267109216356) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 1022424880169648188) (lf 1515577) (lf 1515577)) (node (lf 123710025113761) (lf 7969876246530466807864) (lf 123710025113761) (lf 123710025113761)) (lf 3227993)) (node (node (lf 10805797005) (lf 139651667624012) (lf 10805797005) (lf 10805797005)) (node (lf 963880284776317062) (lf 5903633721598635327502) (lf 963880284776317062) (lf 963880284776317062)) (lf 2056431) (lf 12214902868)) (node (node (lf 100617059377319) (lf 1022395190134030348) (lf 100617059377319) (lf 100617059377319)) (node (lf 101553310987325458780586000) (lf 6493947550754970746902) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023603) (lf 1035953267547095140)))) (node (node (node (node (lf 548883) (lf 12483739822) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 1022405085873045518) (lf 12416524455) (lf 12416524455)) (node (lf 14698602707) (lf 7305658333195195957270) (lf 14698602707) (lf 14698602707)) (lf 2023655)) (node (node (lf 13624254603) (lf 1080962874132250676) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 1022435873407041568) (lf 12550840499) (lf 12550840499)) (node (lf 1810525) (lf 999902482107170848) (lf 1810525) (lf 1810525)) (lf 3277077)) (node (node (lf 10182981059645284720644) (lf 125356808634446) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1548475) (lf 1044959921408114758) (lf 1548475) (lf 1548475)) (node (lf 107598678076773038304280644) (lf 999913479639531588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424615)) (node (node (lf 990879889287708812) (lf 139653278367822) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14027399365) (lf 6125057700878335901710) (lf 14027399365) (lf 14027399365)) (lf 1941733) (lf 1135019265344110668))) (node (node (node (lf 7158066364012550996100) (lf 112161863614540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1022407285298987028) (lf 12550758539) (lf 12550758539)) (node (lf 119311441748119) (lf 8117504223624242528278) (lf 119311441748119) (lf 119311441748119)) (lf 15638143161)) (node (node (lf 1187981) (lf 112162669772876) (lf 1187981) (lf 1187981)) (node (lf 101716973740197) (lf 1022413883576811558) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980386013) (lf 999920074293477408) (lf 16980386013) (lf 16980386013)) (lf 3309863)) (node (node (lf 3825410071) (lf 1008926175781453914) (lf 3825410071) (lf 3825410071)) (node (lf 3825606689) (lf 6936615359831718608908) (lf 3825606689) (lf 3825606689)) (lf 9076870067985174806694) (lf 3219847)) (node (node (lf 794657) (lf 1035953265466703956) (lf 794657) (lf 794657)) (node (lf 1679437) (lf 1044957168870948878) (lf 1679437) (lf 1679437)) (lf 62129454063665) (lf 125351037140999))) (node (node (node (lf 1237127) (lf 1135024765519495254) (lf 1237127) (lf 1237127)) (node (lf 15906349197) (lf 1022408384944848918) (lf 15906349197) (lf 15906349197)) (node (lf 9076798001593970114710) (lf 7674737332057157451802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783967)) (node (node (lf 3288604689) (lf 123157516910676) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424645268) (lf 1022438073504071728) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585320401323098192) (lf 7674728331454972461094) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3342663)) (node (node (lf 14563942553) (lf 139654084378736) (lf 14563942553) (lf 14563942553)) (node (lf 918844288368394372) (lf 8560009903114404757516) (lf 918844288368394372) (lf 918844288368394372)) (lf 16175145161) (lf 131953073365104)) (node (node (lf 10773348921001831055364) (lf 1144046261378089050) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707800064226900869260) (lf 7231862348601457147924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8892402629997261095088) (lf 139652607565914))) (node (node (node (lf 1253509) (lf 102266661617716) (lf 1253509) (lf 1253509)) (node (lf 1071953480082833550) (lf 1022420479841370138) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 104576584816600607743361050) (lf 8560036935707285307424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178761)) (node (node (lf 1812127763) (lf 1135039059707527280) (lf 1812127763) (lf 1812127763)) (node (lf 12416639145) (lf 1022438074309378108) (lf 12416639145) (lf 12416639145)) (node (lf 15101305041) (lf 999920075904090168) (lf 15101305041) (lf 15101305041)) (lf 3359067)) (node (node (lf 12684845205) (lf 1144034165810479180) (lf 12684845205) (lf 12684845205)) (node (lf 1035945575395639430) (lf 6789077437138304417806) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1859755) (lf 12483338318)) (node (node (lf 6715398561535624495238) (lf 1022405085738827788) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 123709085556937) (lf 999883789738131478) (lf 123709085556937) (lf 123709085556937)) (lf 1859763) (lf 1080990363466727526)))) (node (node (node (node (lf 1335429) (lf 123157517549664) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 1022420479036063758) (lf 15637749925) (lf 15637749925)) (node (lf 14698569875) (lf 7674638250666331865110) (lf 14698569875) (lf 14698569875)) (lf 17114783959)) (node (node (lf 11476885643) (lf 1080962874132299828) (lf 11476885643) (lf 11476885643)) (node (lf 12282388643) (lf 1044959918857977888) (lf 12282388643) (lf 12282388643)) (node (lf 51133398294605) (lf 8560172043696106668064) (lf 51133398294605) (lf 51133398294605)) (lf 3211543)) (node (node (lf 1237015) (lf 17047175246) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 138003609157712) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229092) (lf 999913479773749318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342697)) (node (node (lf 990895282853150860) (lf 981902372551442516) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 15638077641) (lf 8117360104038119899150) (lf 15638077641) (lf 15638077641)) (lf 7584211047) (lf 119855693643854))) (node (node (node (lf 303109) (lf 1135019267961356364) (lf 303109) (lf 303109)) (node (lf 12684976293) (lf 1022420479438716948) (lf 12684976293) (lf 12684976293)) (node (lf 119311441649815) (lf 8560262110191096102934) (lf 119311441649815) (lf 119311441649815)) (lf 2072827)) (node (node (lf 783705509597364358) (lf 138550948839548) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 99517816152213) (lf 1022425978204897318) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202833862875) (lf 8560036937906308562980) (lf 140202833862875) (lf 140202833862875)) (lf 3424565)) (node (node (lf 5972893717) (lf 139652607983706) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 6051198665889813790732) (lf 13624713411) (lf 13624713411)) (lf 57731273498665) (lf 3441021)) (node (node (lf 123156108083344) (lf 1135039055815114836) (lf 123156108083344) (lf 123156108083344)) (node (lf 51132458639373) (lf 7969669061156398088212) (lf 51132458639373) (lf 51132458639373)) (lf 16175194345) (lf 17046339591))) (node (node (node (lf 335879) (lf 1026943872020545632) (lf 335879) (lf 335879)) (node (lf 1062952877965000844) (lf 1022425977131155478) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12691760790363645214744) (lf 8560280126788628873242) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17114833121)) (node (node (lf 10805715087) (lf 1080981570527821910) (lf 10805715087) (lf 10805715087)) (node (lf 135802102669463) (lf 1022424879901212728) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401054597152) (lf 999900284157624368) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457359)) (node (node (lf 12550627475) (lf 139651667574860) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878649892996) (lf 7305703363693911605260) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 909387) (lf 102266662084660)) (node (node (lf 125906229436579) (lf 9298194964217533874272) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535523106831) (lf 7231970434992514236436) (lf 44535523106831) (lf 44535523106831)) (lf 111830139851395718072385586) (lf 1080987064797626464))) (node (node (node (lf 1384593) (lf 1026922981702271028) (lf 1384593) (lf 1384593)) (node (lf 7583703057) (lf 1022435873004388378) (lf 7583703057) (lf 7583703057)) (node (lf 121510733439179) (lf 7674638256163890004000) (lf 121510733439179) (lf 121510733439179)) (lf 3293449)) (node (node (lf 14161191059) (lf 112162668970060) (lf 14161191059) (lf 14161191059)) (node (lf 833265998702641304) (lf 1022425980218163268) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622460577) (lf 999906882032795708) (lf 123709622460577) (lf 123709622460577)) (lf 3490139)) (node (node (lf 14832607387) (lf 1144037464345411660) (lf 14832607387) (lf 14832607387)) (node (lf 5973286983) (lf 999881590177972238) (lf 5973286983) (lf 5973286983)) (lf 1941613) (lf 123157785649248)) (node (node (lf 2751782949) (lf 1022418279878557708) (lf 2751782949) (lf 2751782949)) (node (lf 132505178579089) (lf 6493974572352735019030) (lf 132505178579089) (lf 132505178579089)) (lf 8389566549) (lf 1135039056553410672))))) (node (node (node (node (node (lf 155655) (lf 139654889267324) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 1022438071088152588) (lf 3825541157) (lf 3825541157)) (node (lf 1080987069898653840) (lf 7969714098252183502870) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2007269)) (node (node (lf 7379454317793767374980) (lf 918833285667848244) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030849705) (lf 1022408385615937568) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610245001371) (lf 7674674284960909033504) (lf 122610245001371) (lf 122610245001371)) (lf 3260685)) (node (node (lf 14161240211) (lf 1080976073238118476) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 138003609059396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843875) (lf 999913479102660668) (lf 843875) (lf 843875)) (lf 3490145)) (node (node (lf 14832377997) (lf 131948912214094) (lf 14832377997) (lf 14832377997)) (node (lf 5973352521) (lf 6493974567954688507918) (lf 5973352521) (lf 5973352521)) (lf 7315693645) (lf 17047175301))) (node (node (node (lf 1597575) (lf 117660227846230) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 1022438071222370318) (lf 1400995) (lf 1400995)) (node (lf 51132995510293) (lf 7969840199041750106134) (lf 51132995510293) (lf 51132995510293)) (lf 2023641)) (node (node (lf 9887797105876965343236) (lf 8486511179185817124916) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 1022424878559035428) (lf 1482805) (lf 1482805)) (node (lf 68725987057741) (lf 7969930276531855818784) (lf 68725987057741) (lf 68725987057741)) (lf 3195173)) (node (node (lf 963853893275631750) (lf 131953878499412) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499745) (lf 1044959922616074328) (lf 499745) (lf 499745)) (node (lf 108203214782563847118798886) (lf 8560262142076933308496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441009)) (node (node (lf 270359) (lf 1035947767908483156) (lf 270359) (lf 270359)) (node (lf 6107537483) (lf 999906878945787918) (lf 6107537483) (lf 6107537483)) (lf 16175194287) (lf 131950455947342))) (node (node (node (lf 1613957) (lf 131953073193038) (lf 1613957) (lf 1613957)) (node (lf 15906250917) (lf 1022438071625023508) (lf 15906250917) (lf 15906250917)) (node (lf 122609976533143) (lf 7674566195271317061658) (lf 122609976533143) (lf 122609976533143)) (lf 14020088513050675347548)) (node (node (lf 1140973581) (lf 1008918478931624012) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 1044959919260631078) (lf 134702591025301) (lf 134702591025301)) (node (lf 139653010940122) (lf 7674728330355460833316) (lf 139653010940122) (lf 139653010940122)) (lf 3522881)) (node (node (lf 10805780631) (lf 139653010636896) (lf 10805780631) (lf 10805780631)) (node (lf 8338874188302428700867) (lf 8559964867118130970636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13282160193960214593576) (lf 17046740999)) (node (node (lf 12013838499) (lf 1144040763551432790) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849541) (lf 6936696429023057936404) (lf 121509793849541) (lf 121509793849541)) (lf 16175177937) (lf 1008926172224684122))) (node (node (node (lf 598057) (lf 139654084280432) (lf 598057) (lf 598057)) (node (lf 131403519221927) (lf 138003608682518) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564384921) (lf 6936714450018637217824) (lf 14564384921) (lf 14564384921)) (lf 16980517089)) (node (node (lf 14026940557) (lf 1135030263614505056) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 124809469427768) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321433) (lf 8560280138883256778800) (lf 15101321433) (lf 15101321433)) (lf 3424599)) (node (node (lf 120409073868947) (lf 1035940071327039564) (lf 120409073868947) (lf 120409073868947)) (node (lf 118210990497987) (lf 5903624714399380570126) (lf 118210990497987) (lf 118210990497987)) (lf 1941707) (lf 139650056749063)) (node (node (lf 1368103) (lf 1144052859119042660) (lf 1368103) (lf 1368103)) (node (lf 62127843434573) (lf 999907978860085268) (lf 62127843434573) (lf 62127843434573)) (lf 2056439) (lf 139653009899525)))) (node (node (node (node (lf 286731) (lf 981883686490947636) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 1022398488803180558) (lf 7046897705) (lf 7046897705)) (node (lf 5839167571) (lf 6125057705276382412822) (lf 5839167571) (lf 5839167571)) (lf 16443547829)) (node (node (lf 9597722763) (lf 1144026467618357300) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026295952) (lf 1022424878290599968) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9224371956933029609626) (lf 7674692299359418548256) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178773)) (node (node (lf 10182981044251920580612) (lf 117660227125326) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685107381) (lf 1022438074980466758) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 7674737355146901635140) (lf 1859747) (lf 1859747)) (lf 3457381)) (node (node (lf 14832607381) (lf 1026943867054456910) (lf 14832607381) (lf 14832607381)) (node (lf 14027399367) (lf 8117288046444081840142) (lf 14027399367) (lf 14027399367)) (lf 1974509) (lf 963882479503720524))) (node (node (node (lf 1335443) (lf 131953879007344) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 1022399588717477908) (lf 12550791339) (lf 12550791339)) (node (lf 48934106488855) (lf 7674737329858134196246) (lf 48934106488855) (lf 48934106488855)) (lf 1908953)) (node (node (lf 1155211) (lf 9298185932829023305780) (lf 1155211) (lf 1155211)) (node (lf 33538661720085) (lf 1022438072698765348) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853197) (lf 8117540257918819696672) (lf 14832853197) (lf 14832853197)) (lf 3162407)) (node (node (lf 1253401) (lf 1080981570796257366) (lf 1253401) (lf 1253401)) (node (lf 4094107697) (lf 138004280361064) (lf 4094107697) (lf 4094107697)) (node (lf 9076870068535266394310) (lf 1044957174105440348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3252619)) (node (node (lf 221199) (lf 1080987063388209236) (lf 221199) (lf 221199)) (node (lf 13758980235) (lf 999917874062229518) (lf 13758980235) (lf 13758980235)) (lf 1144046262788341934) (lf 117656804573268))) (node (node (node (lf 319495) (lf 138550143058004) (lf 319495) (lf 319495)) (node (lf 12684927117) (lf 1022401787874983958) (lf 12684927117) (lf 12684927117)) (node (lf 9076798002144061571222) (lf 8117360110635189665818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852565098911132447113276)) (node (node (lf 2214731789) (lf 123157516910670) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759956) (lf 1022425978875985968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332555800609) (lf 7674638259462424887334) (lf 53332555800609) (lf 53332555800609)) (lf 3162439)) (node (node (lf 12416393365) (lf 1135033562417823846) (lf 12416393365) (lf 12416393365)) (node (lf 125907571876035) (lf 7674539165976971395084) (lf 125907571876035) (lf 125907571876035)) (lf 15638257833) (lf 123156980359264)) (node (node (lf 1351717) (lf 1144037465284935770) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 8117288049742616723476) (lf 121509793800333) (lf 121509793800333)) (lf 16175145137) (lf 1135026961791287386))) (node (node (node (lf 1384583) (lf 1080963978207559732) (lf 1384583) (lf 1384583)) (node (lf 1071953480082866342) (lf 1022408385213284378) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12765696388745191374922) (lf 7674593220167616217120) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3514795)) (node (node (lf 1204243) (lf 139653279039588) (lf 1204243) (lf 1204243)) (node (lf 1405154423310975000) (lf 1022425979681292348) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101321377) (lf 8117450199120411656248) (lf 15101321377) (lf 15101321377)) (lf 3277145)) (node (node (lf 12684894363) (lf 8486466156383682871372) (lf 12684894363) (lf 12684894363)) (node (lf 1035937878814244998) (lf 6051207674188580175886) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1958091) (lf 123157517230176)) (node (node (lf 100617059360931) (lf 1022398488668962828) (lf 100617059360931) (lf 100617059360931)) (node (lf 101553901283135817486237712) (lf 6936669408524805292054) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2056419) (lf 1080989263820882020)))) (node (node (node (node (lf 548899) (lf 112162401271884) (lf 548899) (lf 548899)) (node (lf 15637749927) (lf 1022407284896333838) (lf 15637749927) (lf 15637749927)) (node (lf 14430134467) (lf 999890386807996438) (lf 14430134467) (lf 14430134467)) (lf 2023639)) (node (node (lf 10403045515) (lf 139650056962100) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 1022438072430329888) (lf 12148170915) (lf 12148170915)) (node (lf 53332555817045) (lf 7674728328156437577760) (lf 53332555817045) (lf 53332555817045)) (lf 3293461)) (node (node (lf 12147925139) (lf 126456320278606) (lf 12147925139) (lf 12147925139)) (node (lf 16980091067) (lf 1022435876628267088) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 8560226106682844512324) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457383)) (node (node (lf 990895282853200020) (lf 139653412601934) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14564270277) (lf 6936714440123032567822) (lf 14564270277) (lf 14564270277)) (lf 16980484301) (lf 139651668025420))) (node (node (node (lf 1089541) (lf 112161863663692) (lf 1089541) (lf 1089541)) (node (lf 11879669925) (lf 1022408384810631188) (lf 11879669925) (lf 11879669925)) (node (lf 122610110881991) (lf 999913476552523798) (lf 122610110881991) (lf 122610110881991)) (lf 1108019664322756792)) (node (node (lf 1679501) (lf 12483739726) (lf 1679501) (lf 1679501)) (node (lf 101716973740181) (lf 1022418281623388198) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353229) (lf 8560280130087163756576) (lf 16980353229) (lf 16980353229)) (lf 3211569)) (node (node (lf 5972893719) (lf 1035947773545726042) (lf 5972893719) (lf 5972893719)) (node (lf 1441184869865881632) (lf 7674485122781442850828) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 1908841) (lf 3375485)) (node (node (lf 6509830161) (lf 139653278367828) (lf 6509830161) (lf 6509830161)) (node (lf 51132727140421) (lf 5903633724897170210836) (lf 51132727140421) (lf 51132727140421)) (lf 13577312605488510992464) (lf 138547525812308))) (node (node (node (lf 1368199) (lf 1008926174976147546) (lf 1368199) (lf 1368199)) (node (lf 846773498378748044) (lf 1022413882503069718) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1777753) (lf 8117504225823265783834) (lf 1777753) (lf 1777753)) (lf 17114718431)) (node (node (lf 5436088337) (lf 126456051843156) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 124809469362224) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944727638820388896) (lf 999913477626265638) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375437)) (node (node (lf 14564139161) (lf 139654889685116) (lf 14564139161) (lf 14564139161)) (node (lf 8412634141899923931268) (lf 7674584201973245181964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175145129) (lf 138550143131772)) (node (node (lf 10773348927599102173188) (lf 1144052858447954010) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8707854109071898132620) (lf 7231952420594004721684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974965) (lf 1026943867054456839))) (node (node (node (lf 1384581) (lf 102266661666868) (lf 1384581) (lf 1384581)) (node (lf 1071952929991475342) (lf 1022424877887946778) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610379350227) (lf 6789194540624220913696) (lf 122610379350227) (lf 122610379350227)) (lf 3211529)) (node (node (lf 10134659219) (lf 139654084345968) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 124809469460540) (lf 12416639129) (lf 12416639129)) (node (lf 123709890896033) (lf 8560280143281303289912) (lf 123709890896033) (lf 123709890896033)) (lf 3391835)) (node (node (lf 14832328853) (lf 8412724216084984234060) (lf 14832328853) (lf 14832328853)) (node (lf 1646665) (lf 7674521152677973508110) (lf 1646665) (lf 1646665)) (lf 2056395) (lf 12483354702)) (node (node (lf 8486285992611741450374) (lf 1022407284762116108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 132505178579145) (lf 8559982887014198624278) (lf 132505178579145) (lf 132505178579145)) (lf 1728691) (lf 139653412855910)))) (node (node (node (node (lf 1597573) (lf 17047142574) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 1022424877082640398) (lf 12416589993) (lf 12416589993)) (node (lf 981902380672499858) (lf 8117360108436166410262) (lf 981902380672499858) (lf 981902380672499858)) (lf 17114783927)) (node (node (lf 13624369291) (lf 139650057011252) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 1022408385884373028) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605909) (lf 7674737335355692335136) (lf 68725718605909) (lf 68725718605909)) (lf 3277079)) (node (node (lf 10256777027746147745798) (lf 119859250413652) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091061) (lf 1044959922079203408) (lf 16980091061) (lf 16980091061)) (node (lf 8707908163813707907236) (lf 999917877820325958) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457387)) (node (node (lf 2214813719) (lf 1026938369496236116) (lf 2214813719) (lf 2214813719)) (node (lf 15638143177) (lf 999895883829346318) (lf 15638143177) (lf 15638143177)) (lf 7584211023) (lf 119855827861582))) (node (node (node (lf 565253) (lf 139651668361292) (lf 565253) (lf 565253)) (node (lf 11476967565) (lf 1022424877485293588) (lf 11476967565) (lf 11476967565)) (node (lf 135804250415255) (lf 999920073622388758) (lf 135804250415255) (lf 135804250415255)) (lf 2089211)) (node (node (lf 79174434898054) (lf 17047175350) (lf 79174434898054) (lf 79174434898054)) (node (lf 103916265447589) (lf 1022431475763118118) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699612375) (lf 6789194542823244169252) (lf 140202699612375) (lf 140202699612375)) (lf 3309881)) (node (node (lf 3825475609) (lf 1026943872825852000) (lf 3825475609) (lf 3825475609)) (node (lf 14161584323) (lf 7231790286609372577804) (lf 14161584323) (lf 14161584323)) (lf 62129454243913) (lf 3473789)) (node (node (lf 2617548835) (lf 139654083772500) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947140) (lf 999881590580625428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194321) (lf 17046757460))) (node (node (node (lf 204817) (lf 1035951071275303008) (lf 204817) (lf 204817)) (node (lf 1062952877562298508) (lf 1022431474689376278) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12691792317210438467608) (lf 1044957169676255258) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089201)) (node (node (lf 11879456911) (lf 1008926175513018458) (lf 11879456911) (lf 11879456911)) (node (lf 100617327796375) (lf 1022425979412856888) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944727638820388896) (lf 8560118009296671146032) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244369)) (node (node (lf 14698111123) (lf 963882476215369804) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 7674638245168773726220) (lf 1630279) (lf 1630279)) (lf 109412288176133264657432618) (lf 98965106835508)) (node (node (lf 12148088997) (lf 1144040764222521440) (lf 12148088997) (lf 12148088997)) (node (lf 12322920481182758551622) (lf 7969840197942238478356) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056437) (lf 1080987063388209159))) (node (node (node (lf 1646737) (lf 1035930180957028404) (lf 1646737) (lf 1646737)) (node (lf 1369155862660448272) (lf 1022438072027676698) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 121510733439131) (lf 8117360113933724549152) (lf 121510733439131) (lf 121510733439131)) (lf 3326217)) (node (node (lf 10403111059) (lf 963882482926272588) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648923) (lf 1022431477776384068) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272225) (lf 8117459208518689669180) (lf 15101272225) (lf 15101272225)) (lf 3318163)) (node (node (lf 10805747853) (lf 1144039663368699980) (lf 10805747853) (lf 10805747853)) (node (lf 7047028807) (lf 5903651735997144842254) (lf 7047028807) (lf 7047028807)) (lf 7584194661) (lf 126456320532582)) (node (node (lf 3288670247) (lf 1022424876948422668) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353737) (lf 6789122477532624715798) (lf 132506252353737) (lf 132506252353737)) (lf 8389566517) (lf 139654083944560))))) (node (node (node (node (node (lf 286727) (lf 102266662404148) (lf 286727) (lf 286727)) (node (lf 7046766629) (lf 124809469067276) (lf 7046766629) (lf 7046766629)) (node (lf 1080987069898621072) (lf 8117288050842128351254) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2007221)) (node (node (lf 1138699) (lf 8043699249423435006004) (lf 1138699) (lf 1138699)) (node (lf 132503030849681) (lf 1022413883174158368) (lf 132503030849681) (lf 132503030849681)) (node (lf 120410684874907) (lf 8117396142730743578656) (lf 120410684874907) (lf 120410684874907)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 1135019268766662732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 1044959921273897028) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 8117540273311982485564) (lf 1876195) (lf 1876195)) (lf 3514795)) (node (node (lf 14832607393) (lf 17046339662) (lf 14832607393) (lf 14832607393)) (node (lf 7047094345) (lf 7305631307199385174030) (lf 7047094345) (lf 7047094345)) (lf 8389501005) (lf 17047175175))) (node (node (node (lf 1204363) (lf 119859251101786) (lf 1204363) (lf 1204363)) (node (lf 1532075) (lf 124809469083662) (lf 1532075) (lf 1532075)) (node (lf 102762974726248130400632900) (lf 8117414151631694954518) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023609)) (node (node (lf 1207006482449645572) (lf 8855446060660679245876) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 33538930286629) (lf 1022425978070679588) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718556749) (lf 8117504229121800667168) (lf 68725718556749) (lf 68725718556749)) (lf 3227941)) (node (node (lf 7896026202252887867526) (lf 138550948364372) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 466993) (lf 138003609256028) (lf 466993) (lf 466993)) (node (lf 108203214782563297027211302) (lf 999920077514702928) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457393)) (node (node (lf 270351) (lf 1135026961187029076) (lf 270351) (lf 270351)) (node (lf 6107553867) (lf 8560181040999756775438) (lf 6107553867) (lf 6107553867)) (lf 17114718439) (lf 138547391594574))) (node (node (node (lf 1105927) (lf 138550143057998) (lf 1105927) (lf 1105927)) (node (lf 12685025421) (lf 124809469132820) (lf 12685025421) (lf 12685025421)) (node (lf 135804653068439) (lf 8117288053041151606810) (lf 135804653068439) (lf 135804653068439)) (lf 14020088513050675347516)) (node (node (lf 2214731791) (lf 1035940076695896140) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 1022418282294476848) (lf 103915996881045) (lf 103915996881045)) (node (lf 139653010940118) (lf 999913477492047908) (lf 139653010940118) (lf 139653010940118)) (lf 3227973)) (node (node (lf 12416393367) (lf 1035953271103864932) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 6051225687487578062860) (lf 1613893) (lf 1613893)) (lf 15638257893) (lf 98967724531764)) (node (node (lf 11476983971) (lf 1144052858179518550) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301381) (lf 7231844334202947633172) (lf 121510062301381) (lf 121510062301381)) (lf 16175177905) (lf 1008926172358901850))) (node (node (node (lf 79791760605869320014184452) (lf 139654889586812) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 1044959918186889238) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101272217) (lf 7674584212968361459744) (lf 15101272217) (lf 15101272217)) (lf 1974497)) (node (node (lf 11879587985) (lf 139653010604128) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685179542) (lf 138003608961080) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123710025179297) (lf 7674692312553558081592) (lf 123710025179297) (lf 123710025179297)) (lf 3178841)) (node (node (lf 981886983751221386) (lf 1080976068271833164) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127007083520195) (lf 999880490666328078) (lf 127007083520195) (lf 127007083520195)) (lf 1941675) (lf 139650057429044)) (node (node (lf 1324080283297005574) (lf 1144052859253260390) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 62128917192783) (lf 999913476418306068) (lf 62128917192783) (lf 62128917192783)) (lf 2023651) (lf 139653010202720)))) (node (node (node (node (lf 548875) (lf 1008905284255219764) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 1022399588314824718) (lf 11342766245) (lf 11342766245)) (node (lf 6107603027) (lf 6936714444521079078934) (lf 6107603027) (lf 6107603027)) (lf 7986798679)) (node (node (lf 10403029131) (lf 1008905279020580916) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 1022425977802244128) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 7969840204539308245024) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195157)) (node (node (lf 83418980840614172431630340) (lf 119859250413646) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685107381) (lf 124809469542470) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 999907982081310788) (lf 1876069) (lf 1876069)) (lf 3506533)) (node (node (lf 14832607373) (lf 139653009899598) (lf 14832607373) (lf 14832607373)) (node (lf 14564270279) (lf 999887087736193038) (lf 14564270279) (lf 14564270279)) (lf 16980484325) (lf 1008918475777507404))) (node (node (node (lf 1597587) (lf 138550948774012) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 1022401787740766228) (lf 11745452171) (lf 11745452171)) (node (lf 12618104419007622332438) (lf 999907978994302998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1908921)) (node (node (lf 13758472331) (lf 1144039661758087220) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 124809469263908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980353243) (lf 999917875270189088) (lf 16980353243) (lf 16980353243)) (lf 3211559)) (node (node (lf 1677910037) (lf 1135024766324801622) (lf 1677910037) (lf 1677910037)) (node (lf 4094107681) (lf 5903597691702104670220) (lf 4094107681) (lf 4094107681)) (lf 9076870068535266394278) (lf 3449251)) (node (node (lf 188431) (lf 1135030259721961556) (lf 188431) (lf 188431)) (node (lf 14698504387) (lf 999920073085517838) (lf 14698504387) (lf 14698504387)) (lf 1974385) (lf 119855827861588))) (node (node (node (lf 581639) (lf 17047076948) (lf 581639) (lf 581639)) (node (lf 15906349221) (lf 1022405086409916438) (lf 15906349221) (lf 15906349221)) (node (lf 9076770979996205891734) (lf 999895884634652698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16980353213)) (node (node (lf 3288473613) (lf 131953610063950) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 1022431476434206768) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555735073) (lf 8560081975002093977638) (lf 53332555735073) (lf 53332555735073)) (lf 3211591)) (node (node (lf 14563877013) (lf 139653413290086) (lf 14563877013) (lf 14563877013)) (node (lf 125907840311491) (lf 6493974566855176880140) (lf 125907840311491) (lf 125907840311491)) (lf 16175145189) (lf 125356003598436)) (node (node (lf 55528894308389) (lf 1144039664308224090) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898132676) (lf 999887088138846228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132506789224625) (lf 1135026961925505114))) (node (node (node (lf 1646727) (lf 139650192015412) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 1022413882771505178) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12765696388745191374874) (lf 7969741125347505913888) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3547567)) (node (node (lf 1543675923) (lf 1135033562149388390) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974297) (lf 1022431477239513148) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709890961617) (lf 999913478834225208) (lf 123709890961617) (lf 123709890961617)) (lf 3293529)) (node (node (lf 14832378011) (lf 8265123241897275113548) (lf 14832378011) (lf 14832378011)) (node (lf 8486466154191170060422) (lf 6124994650483552600078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958059) (lf 17047142533)) (node (node (lf 127005338427555) (lf 1022399588180606988) (lf 127005338427555) (lf 127005338427555)) (node (lf 101553901350691461298454544) (lf 7674539171474529533974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2056403) (lf 139653278638180)))) (node (node (node (node (lf 1138821) (lf 12215238734) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 1022408384407977998) (lf 11879653541) (lf 11879653541)) (node (lf 14430134419) (lf 8560036930209727168534) (lf 14430134419) (lf 14430134419)) (lf 2023607)) (node (node (lf 11476787339) (lf 1008905279020630068) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 124809469231136) (lf 12148170899) (lf 12148170899)) (node (lf 53332555817037) (lf 7969876233336327274528) (lf 53332555817037) (lf 53332555817037)) (lf 3326229)) (node (node (lf 12147957909) (lf 131953878499406) (lf 12147957909) (lf 12147957909)) (node (lf 16980091067) (lf 1022438075651555408) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076771388835266596) (lf 8560262135479863541828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211625)) (node (node (lf 990895282853200012) (lf 139654083772494) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 15638012101) (lf 6936723447322287325198) (lf 15638012101) (lf 15638012101)) (lf 2072813) (lf 139651668041804))) (node (node (node (lf 106501) (lf 981896880630480972) (lf 106501) (lf 106501)) (node (lf 12685025451) (lf 1022413882368851988) (lf 12685025451) (lf 12685025451)) (node (lf 135804653084887) (lf 8560226081394077073430) (lf 135804653084887) (lf 135804653084887)) (lf 1024123)) (node (node (lf 1171471) (lf 12483739732) (lf 1171471) (lf 1171471)) (node (lf 103915996995749) (lf 1022420480646676518) (lf 103915996995749) (lf 103915996995749)) (node (lf 1135030266232520908) (lf 1044957170078908448) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3244337)) (node (node (lf 2214797333) (lf 1080983769819512922) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 8559928838321111941132) (lf 4765294659) (lf 4765294659)) (lf 62129454243941) (lf 3391869)) (node (node (lf 15100813465) (lf 1135033558256894036) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 6789077440436839301140) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488510992432) (lf 17046339589))) (node (node (node (lf 1630343) (lf 1135026964542750810) (lf 1630343) (lf 1630343)) (node (lf 1062952877965000868) (lf 1022420479572934678) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 53332287348821) (lf 999913476820959258) (lf 53332287348821) (lf 53332287348821)) (lf 1148555360443678942)) (node (node (lf 5436219409) (lf 131953610063956) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 1044959919931719728) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401323098144) (lf 6936804530807277813808) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3457357)) (node (node (lf 1269787) (lf 112155823816780) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 6494001588452941152268) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8855486620552901755048) (lf 17047076997)) (node (node (lf 12148056227) (lf 8855464099248444571744) (lf 12148056227) (lf 12148056227)) (node (lf 8707854107422429315212) (lf 7969822183543728963604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958547) (lf 1026943869403299936))) (node (node (node (lf 1646725) (lf 981886985428484148) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 1022425977399590938) (lf 1450033) (lf 1450033)) (node (lf 122610379350219) (lf 6936768493214165762080) (lf 122610379350219) (lf 122610379350219)) (lf 3227913)) (node (node (lf 10403094675) (lf 139654889652348) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 138003608993852) (lf 12416622761) (lf 12416622761)) (node (lf 15101304993) (lf 7969876248729490063420) (lf 15101304993) (lf 15101304993)) (lf 3440987)) (node (node (lf 12684845197) (lf 8855446073854818779212) (lf 12684845197) (lf 12684845197)) (node (lf 4899528773) (lf 7969669057857863204878) (lf 4899528773) (lf 4899528773)) (lf 1663147) (lf 12483338324)) (node (node (lf 8486322021408760414342) (lf 1022408384273760268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132506252353741) (lf 6051252714582900473878) (lf 132506252353741) (lf 132506252353741)) (lf 9224480056518695862450) (lf 139653412872294)))) (node (node (node (node (lf 1138823) (lf 112162669707340) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 1022425976594284558) (lf 15637815465) (lf 15637815465)) (node (lf 51133264076869) (lf 999895884366217238) (lf 51133264076869) (lf 51133264076869)) (lf 16577781975)) (node (node (lf 7453250302387237781643) (lf 8855419039062914973748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 1022413883442593828) (lf 12550824099) (lf 12550824099)) (node (lf 68725718605901) (lf 7969885240535582031904) (lf 68725718605901) (lf 68725718605901)) (lf 3326231)) (node (node (lf 100615582834835) (lf 123157785346132) (lf 100615582834835) (lf 100615582834835)) (node (lf 2072765) (lf 1022438076188426328) (lf 2072765) (lf 2072765)) (node (lf 9003074083391570215076) (lf 8560262136579375169606) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3285391)) (node (node (lf 2214813711) (lf 1135024762163740756) (lf 2214813711) (lf 2214813711)) (node (lf 8560262142083443769540) (lf 7674692289463813898254) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449927759) (lf 123154228576334))) (node (node (node (lf 1155205) (lf 123156980039758) (lf 1155205) (lf 1155205)) (node (lf 12684976269) (lf 1022425976996937748) (lf 12684976269) (lf 12684976269)) (node (lf 122609976631495) (lf 1044957169407819798) (lf 122609976631495) (lf 122609976631495)) (lf 2056411)) (node (node (lf 95667176464518) (lf 112162400485452) (lf 95667176464518) (lf 95667176464518)) (node (lf 103916265447573) (lf 1022435873809694758) (lf 103916265447573) (lf 103916265447573)) (node (lf 1144037465621479638) (lf 8560081973902582349860) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326265)) (node (node (lf 5972959257) (lf 1035951072080609376) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 7674512144379207122956) (lf 13624729795) (lf 13624729795)) (lf 62129454227529) (lf 3506557)) (node (node (lf 2885984291) (lf 139654889177172) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114947084) (lf 6051252713483388846100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175194289) (lf 1026938371845161046))) (node (node (node (lf 335889) (lf 1080987067549089888) (lf 335889) (lf 335889)) (node (lf 1062952877964951692) (lf 1022435872735952918) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12691792317210304249880) (lf 6125057710773940551712) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 2089185)) (node (node (lf 14026940559) (lf 1080983769551077466) (lf 14026940559) (lf 14026940559)) (node (lf 828762948696850582) (lf 1022431476971077688) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321437) (lf 8560226095687728234544) (lf 15101321437) (lf 15101321437)) (lf 3342673)) (node (node (lf 12550627467) (lf 981896874993287244) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 8560081960708442816524) (lf 56630687948871) (lf 56630687948871)) (lf 1958125) (lf 98965106884660)) (node (node (lf 15369314469) (lf 1144046261780742240) (lf 15369314469) (lf 15369314469)) (node (lf 12322920481182758551566) (lf 8117414150532183326740) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2007267) (lf 1080987064931844192))) (node (node (node (lf 1384601) (lf 1080966177230815284) (lf 1384601) (lf 1384601)) (node (lf 11879702697) (lf 138003608715290) (lf 11879702697) (lf 11879702697)) (node (lf 121510733373595) (lf 999895885037305888) (lf 121510733373595) (lf 121510733373595)) (lf 3178765)) (node (node (lf 12013723795) (lf 981896881435787340) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486450858) (lf 1022435875822960708) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101206689) (lf 999907981544439868) (lf 15101206689) (lf 15101206689)) (lf 3375457)) (node (node (lf 12684894357) (lf 9298239989218691383372) (lf 12684894357) (lf 12684894357)) (node (lf 5436416069) (lf 7674539167076483022862) (lf 5436416069) (lf 5436416069)) (lf 8389533805) (lf 126456320548966)) (node (node (lf 3825541159) (lf 1022425976460066828) (lf 3825541159) (lf 3825541159)) (node (lf 1080987069898653896) (lf 6936696430122569564182) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 7852564565) (lf 139654083960944))))))
set_option maxRecDepth 524288 in
private def p24236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdba1b9c05706e50db602b836c86d7015c1b5437180ae0dc2699c0571a65195e31e86569a6318f4698448d8c7e1232245c63f09150c163208304892318fc24844898c7e1222247c63f091d072e28681ca868b142c1a240c180a20302299c5090a6504960298124824f014c093412b80a604aa094c053025102fe02880be8177014405d40bd80a202f208cc0410231048e02981228a37141c28d45318a1214c2297c5090a5d14b6284852c83c7010c0f14355808a0d521a9c04506a50d66022835886af01141ab435b808a0d6a17fc64105fd0c06320830086071904181451d8a0e147228fc5070a3d194631d86509c6301447184e218086388228cc5890a31384e2c68e129b9b18fc6e64db780aa36da71fc0bb012e38f604c85789c77019c085868f0ce90d061b7850b068217da71cc5f7020e38ca71bc573046608c42fb8e35882a105c0194e338ae638ca702c13b007a3812719c571013e36b2718c0df1c5d0cfe19f836c9c5f026405e4e2d80a201541374e0d8a1207c47064e2b80ae112a714c50d0ae6078c12c4e2787460f8c1ef4e2385ea388a712c227062605ac12d4e2385e60212710c06d0046078a5f2cbe716ce0f6c5f24dd180a601541744c47988e301c0d48b8c8e6f374439b4e1f8bf2160c323c6370c8d38762848e0c9c370e9c69e4e1989ce06ea70bc03f00860972324c6370c9138362a486131c1908de11b85788db71ca436d4017808200fc00c80170336064423c81669c0b108c7024e15854617da709c03f00860a0c11182589c2307ec562497992f2019a707c06712f202a2706c5a10a5d382e2508d488de71bcc3a186ff09a5146628386050a9e1462386c7290e1919de396867700cd0fbe1f78df19be2019a6fcc0671bf20742704c70b0e5e1cea703c14701091a6639886989c03054470046798cf2019a702c9a7021a1cce374868f8e661a3a4e5c49d139926be24f897a934f0e0422f49a380ce028c4bcc6810ce925c624c897092df268c253896e92e3127c24e89608e571cac4b88979093626ba4b8c495092e25a2395c9cb12e212844d345db8e5e1cac2ed46eb8e5a1baa345c7310d151a0639986809c07054c700c0e7010937fe07480849bfb02cc12d487b861221ea6fdc06703a637e635286748cf319e4086871f0d2537de22f8d8d80ce36343764df580ce0fc46f8cdf10ced37ce1c2813f09a2117c1f886eb1be31cb436e4def85160212353c72d0d4d37b63f787f1010937ae0aa80849bd30a0c6f3c5a504e1156669e85fb0ab219126f2c41306820daa6f1c2e905c203f40a381249ba718fc246848b0ada374a6f0cdcd091e15e420d84190452377e11280329bbb03a40dd8081080d34fe1898d3e9bb70a8414f8db0880b136420286f29bb3039c0dd46e58e5e1b926ebc0eb01091c5639487149bab1c0426b4dd38bd2195a338c6f3036619c437f84d89ba31ce4380466b8e6e19ac380866c9b3b14146ce4dcf81ba02f26e6c5710be2123a6e5c35f0a4537261cb80849b8f190438e83031a760a7c1508db48d431cc43504d399b1a019a38ec6410aee08c41198d388d7b1bf435e455d8e3a15726e2c5a504d936ce32085f5053e0a846d984909b8719042558163091a122c2bb85f50609370633587369b7f0f942dc4dbb8b3236ea6dec227062636ee05a825a8e0b1d0c379466d83661362228c66d0e09112e22885e90895149e28285269b730854107851a9b6f142428681f48df719b437d4da38c82368a37ac7390de936d61d88db3875e00ca6d8c3ad075200ca6d7c09d068604140194dad8a1614340194dab8e7a1b5e39486d69b5316dc39b87390e45369e2cc8c729b4b103c24d846c9b470c5c3284da1845a09c26cfc5070b2631ca389c72f0e2536761af85269b37038c1464d99816a09726cbc14902451b5637987430da9365637987430e69364e0f985a903ed364607a81189b1f01540f985a906c1363638f86789b170a742fb810105c5362619c836c85a7010c10781c103c50b2616485e305a5361e209848a81f703ec07c85f69b0b0a4c17f4d838246188c0924d8185220b8a69ac6211a6935fe2f585f5089135e621884370bed32966bc8c9f06f232926becd7d18ea08346404d7d8412082c6454d7b820a120c20e4d7986f60e1464e452b8a1214ac2bc4d778c0e0b326b8c0571ae135d663985790c7e059a6b9c211041e095a6b8c33f06d535be1c5838d079d31ce32082270af1317e62f8c7303f631aa62fc201040e317a6b6c1fd041631ca6b5c055042602126b4c17102ee2f12221c2230b320eac2bc443f888610fc2fb4d67871a101a6b2c5cb0811358e02b83910109358617d8d5f8c0e0b426aec16902da0b426adc17d03060b42352c7330d490d8610783609ab305440dd436180aa07040fb4001801e000c000806706c219cc366c7310d99355e1f980849aab089c12e81790605354e03c84689aa318542318448880b1d0c37f43ff87fe01f42024d4f87c60e8c1df4d379a6e12426a6c3e309b1352e14982d09a93115c2694d478a0e1462362c6230bed19be33786c49a8b180c31d85970ca1350e0ee80849a83190411383029a7f089c1804d3d8c72103c24e846c9a77123c2fa83029a73123c69bc419083600ca69ac5090b5207c42994d33867e0dca698c61d0cad34be1d1835f07b926462cd859d1321) (q (ReplayFast.packedGroup 6 0x3c1e0f4867d0d453c1635586949e07164c2bc823d0a353c0627c84069dff023406c80bc9dfb17cc2f382e49df7085c0f14da99b52191277cc61705c119262fd84a30c9137260738d58939301146e443ef870a134406a83ee935712c474049a5939226ac24c89a49393128c24e89c89def104c2264bd3807200f401d8bd29deb0e1458e4ef396162afc2908b249de310840864eef8cf61b042a24eed820e00ca775c08d01753ba60de81d09dcf0ab45548aab15062a942688e049dcb292c1568ab09dc7011401f83d29dc30f8c4cb4edf844e0c0276ac2991da93b7614c82e29db7081c69c44d788ae135a757c5851d5d3b6634286929daf01e41464ed5845a0c12769c3a507813a9e14c8ea69da3161c3254ecf81fa0492766c15711b53a9e1168ea71cc13b2e764846c9d7f0bc475f4ec985323b1e113831305fd3b1648b83e312093b0e2b783049d830a642fb4ebf852235da75ec6050a3d3aee14d81f49d73088c12d4eb7844609c275ac0cd01513ace207846e9d6316ac32b4eaf8692145a756c1e105a1224e44583e311253aae1878e6a9d53085c1464ea782f60c1272dc60d1cb538de71b83029d4b187c2fb4ea3811a00ca750c1e10a353a762bb825a9d3705240944e8d81c20f4a236c8f50cb211b2714c079081130e614982cc91b70c4c6a048cf87c21362236ce8d08d9232661c81a31759093e127857890db0514091446d919211b447988d71c52238c25181b310da32cc6858e8f02da361c46d48c988da12ac23688f311ae238c25688c90bf6124c43686490e7e11440d984d907c6233a725c1e111bf164c28f446d91ae237c74d8e8d08d923ae2c8835688db23cc24e88e30ab21c0447588c9036613641f0846c91d717ec74e8e4a88db127420785fb11d61cd4382846d07423a0274dc8d711e6237c24e85fb1d3612c44648e9f8b0e191474ec7350e0a1c6274dc8d711e6237c24e85fb096e23ac39a87051c02233a739c1631b8d38a67148e73097623d274cc3ab1d013a5e2cb831f0ca13a1e20684269ce723d47438e290c8639cc3344e95844e0bfa749c3ab095a123a748c2930bed39ce47184bd1ce6236c47181b310da235c747c5fb08ae19246f8c73709ad0fb66f883ec9c5338a4746c65f11e938a671484c49d17160c2fc86449d1312d43284e299c523a1e32c88f29d0b025c0604e2991be238c71488d69c9f089c6c24e29893206cc6ea88db1c52393c46744a9875612a2741c33d06a53a062cc80b507a939f629a835d0a5914c629685310abe16a46dc8e7d03e539fe2d4852c8dc71b8c39f4e7d8382146a73dc33906d5390e2528e4b07c6390c39f4e798b4e18641c7839d0a5939de0a682fa9ceb181c17d4e738946235a738c34b0d86019a1a8c59106a2351a72bc58f1cad39761a48e5c9cdf025405d4e6d828e048a45cc2210aad21b6183830910da22e40b18e6b852635026eac49908ae15646ea4e69861e0c0a727c6fb0e0a1cfc37f84d907c6232472788eb8b32192432283070612160c45c886d11d602d411381e104b9399e10e82fa9ccb19ec35681e69cc709c4139822b03ed398611682fe996339642384c3b9962069461d4e5f812a0302637cc6f0a4232c26ccc5851b31397624d8de30e31396e0f082ca9cb3365432645598dea37042ac4e578c12351a72ac2230af1394e04a8dce9ca3025405e4e4f8bf6235a71fc4971c7d393628382230b2615e2725c4a51c93161c322472787c61c9a723c0df017d39160cf84d89c8711442694d4989463522720c411093e38fe1d2846c895312a42444e29897a233c70088de9c1f087c2ab4e01881e37ce1d3846c9bc7109c37086f69bc303f40914dcb874a11c26d2c4b9082612226ccc3490a2535ee2c1864c9ad3037405f4719874a1c626aac0371c1d34ee31f8de09a6f19046aa4d2f80a238fa3a1c5071c511ce66e88de28ab318dc2ac47318c7e34da397c0d51be51cb63078dca8e53190469d47278b3e34ba38fc21d1c011c6e2cc8d988e3318e46d2471182d635a2218c4311af5144e2818512821700e408545238a0a148a0e9c03b03a5074601d81d0869700f41a540a7806e029a051c0370145029601b80a4815300dc054411d80960472087c039021d02e602480b883d301340f441e7809a079a089c0390225075601d81d4822300e4088410d807204321b1c04f06c5149628285248e131ce438447078e861c42364c71f0d911aa638f86a88d0b1c7c34246c78e5a1b1a358c72d0d611a4639686908dc71c1c37146d98e0e1b622aec7290ab91c2e39487268d771cbc35d46e18e5e1b82365c72f0e151b0e36186ca8dfb1b0c38d46f18d861bc236fc6c30dbd1b4e36186d28d831bf438c46b98dfa1b02359c6fd0d711ab637e86b28d571bf4355467d8e621ab2033c67d00cd19ee33d80668ceb19d403346738ce6019a717c3490b0a17fc1e080a104ba073428b46458c6e1912326c6370c99192e31b864a88e318e4238446d8c7211b2237c63908dd11ce31c84728a2b140c28a45178a06145a19fc057067d37a60288e2e9b2f014c6cb4dcf80a2373a6dec5991b79379602b8de49a7f190469f4d8f844637a26c1c0531b05083e1078d8e9b2701546c94db98a0e36e26c8c0411b21362602b8d889b0f18fc6c34d858c8236120f9c05503e507d602a81f483ef01540fb436f80ae) (ReplayFast.packedGroup 6 0xa94185502ba05e1a0c34885070a160d642b985f30bbe28c4815817904ba096c80982a5059a18c45498fcf0276044a817c5070a160d645469033205605e4818502b9462141c2858359151a2a2c2f985df14d2064407880ad205e2a0c16882ad206a2a24317863115363f3c815503595160ab409c820502161a5435e82eca05f2a2c121901d150e2a1402681fd205e3ec41968a88a05f28c453480f10a0e142c1ac8a8d0be6177c15282cd0c5e18c454d8a93070604ec71d80d7205d40ce0c5903193e640b4817c3ff152140b61db80d1015140ae2888898a05335641665027855204e40854aa38a222a8a812c1071b59402e8038b0706fe2c72708d00b1c222ac2811c2ad1dd137ee7fc8af9154628ec5758ab715de402c80381370a2201340de80d51bf5408609f81371485407e1988a36a03b15cc70b85f10be6141c284850d0bbe01546b981f705a636b416682d9020d406e7fc85090a1a2be45648ad914e628ec575820b01a608647d8813701e20e0c152810b0d2634e4026804b156e295c80cc2d903ed3bae06c8eeaa02f033480ac08b0145404e283850d1df5404606b80c91441403e1568898a01b403451d82a71465403615482ab15453cfe2798f3ea017081c1008a9ca01300f401d8aa4a00f0e1c1c18afca00b06f46fc5003876e35527fecffd0ce9400606680d514013ffe33b86750d063c4e3478f129ffb1a3c0894ffb879a0d627fcc039007a28f27f9c0d5026e00e43498d39070e3fca71dc0391c753f761608fb09f6b015c2b985090a1613cc1c6836f1e7e097412d8043043203ac7da8fdd0109285e0268049142d3fde2d986b29feb3fd456b81fd15893fd6105820115653fce56b833115f11f5602687d515893f1e1c78fc69fe32a5c7f7cb1909a22c827f6ca4309a2290245cc5cf11713fae51f842d14593fa60788e049fcf2c5c2d98ad29fcb1bb422f4fb18a0e14347d84fe395be2b6c1db89fa9fc329c453582ab145d3f7e2888a8c94b7013c0258a5a9fbb051c7edc5e70be21424285836d089d3f6621288989faf179c2f985090a1a3f5617181f69f833f4c54a8fc115253f4e7e984d1099e2c7a7e9cb17099a2c527e8c5070a1a086c0f14fcf951a108c549446f882211ba7e6c5070a160d5a7e5c07100f6039407587429f8b3f145424fc98d8219ea7e3c5090a1610d41b74fc58a422a3a7e1c3c707260d527e0c4cb15213eae0208faa9f7f2ac452582ab15d13ef62838509136a26f429b89b89f77141c284806f00da155a7dccae906662b5a3eecaa10a222b6a3ecca9515c60ccc56947d58a0e14243ea87d90a6e1f7279fc0e51e7d3ed60aa8085043a3ed27dbc2d304d93ed610c82589f6719f43394fb18432078a7d7ca8915060aac5184fad961e2c842168a629f5703dc0478dac9f53141c284808100fe155a7d3c39b0b9e3e9607584068c130c7c30486509f4705840ae80329d4318347504d8d9b1a11627d0c1c905453e7e1698f9d8b26351a7cdc0e908013e6619c83569f2f1b243764f9581fe048a132c2650519360e10981f685bb360c16e81229b23050c6c842ff853e08c417f483387d20f9c4194f938b220d3c28f4f918b3209727c7c0e301d60f4a7c6c6271f1718ac2fb4e8d81d23a327c4c0e107a93e1e5c781af181117262e485c10af136ce2fa8db29f0b15dc11882330e613e0e1d584889f03185c171472d8a0a1cb27bfc5f508ea120c38ec71d060939166ca84729be719146ca8df28de71bcc6f943df87ce0e9c2ce857f0932191439e87350e7e1b6c382845107be3914238453d840e14f27bec4bd0cad3dee63d832719093de638387349eef1cf438585b49b6712441d88db29eeb104c2244f738c2e3b063208ec09ee312e46c34f6f897212a235ac27d0d021ad27b6c61f0a593dae14c82fe9ed31c3437c4f678a8e18d27b2c63d0c3a0a442fb47098e121c8a7b1c1531ec303a40dd4f5f852e04541664f5d84be096c0eb822900653d6e2f486349eb3185c1788d809eaf053c2344ea18b263a827aac4a30bf619127a9c2ab03a13d4609380ff820203fc2fb410f884603bc08743d98abe15b41e943d187b215941e84f4f852a0a6c17d4f3386ee0cdc0868f3306953d3629081e89e97033401b813702261a4c3428d39000602927a4c67d03cd3d1e2b3857707a93d1616081188da7183428f469f8da61a7a617c04f009630ba7a1c5a70cad1ace33d86b304f914f6026803b037a14f40f4867d0d4619cc29f81d28d870d2c36186889e8303ac2044f3f8796102279ec0e5080d3cee041807f08d13b5e03f8ed69e73054c0dd4e99895a3a6279bc55f0ada0f5272ac5991ca93cd604081ba9e671b0c34b4f318306096229ec03b0a7a14dc6fd4f2f81063cb603d84069e5701fc0dd4f2983160972793c18704b536a62bf8da89e4b0df433b4f2381d6101c041828c9e4315fc2fe83090c8d3c7e1488ef88c4318842d481f10a5d3c762b2857704ad3c6e2cb860b8c161942173c2050076012c0998d3885bf0b9c2f582de9e3304ec077842d02393c5e2cc83d69e2b040c2fb46ab81de0432032c1c503c5018e031806100ca074435586950d0e3c4e085800b01453b660318061001a004476c4f118c0a146a16dc2db05ae17da16ec2dd0bed3c3e35586869db3028c76c810c9e1b03c40864f0b888a0daa784c68f0219))) (q (ReplayFast.packedGroup 6 0x429e1a1841ca14b17d417e848ea14709b46e782749b7336e40fa50a18cbe219c82e88f6a13f3dac2b78d30a13b00ac20e509b828e04926c2c22d1b09426611581ed039534d63108d35072237946b8848ea12f160c2fc85149b6b17d414b8db5092142562559093a11e3e8c245848d083642461d88032a11f10641d784889e2f0eac05a8f169aaf0fe46ab508d8b1a089c12b508b844e3daa844c2230b1a15e2843c4ab1ce53dbe2098f6ea107058c14c83029df716647c88efb04b532c61d2849f196138de3208e36a03b15d48414f9787023e5a22dc13b08b5029e0fd80a69dcf080480e42b5829a0ad2036c06d1dcd3c0e2838f0287df04fc1f74e8f89463a3a1a0c05706813e4e18c8f929d0f17ec7434e5d8bfe39723a1c5610e8541d609c907487930e4c1e44dff80a637fa812c1392049419e06780a4a04707ec8114ffd81ba3ff2087c135021d3d361008f4c9ea708147a94559893a1562818c31d20cd02c61d680b0858b08641624fcb828640c278dc4e31e353c3627d8f0c9dd307ec77446098ac23f2a2c7c58f0c112abe2b08aae9e8b05347a24f1f85e23c7a396c59f0e593c2e1c68f0a88630cf42184f9987163e62842c3951f993d0e30c8f429c971834725420f8382083a6c4c38b1b11420e78a809d02cd41b614b906c9bbf36c46ed815b0605043609d810c9a7702d428383ab1a760f5c2bc815d02c20d3c6ef50818516388a7c9c60d03c21c6c7c98229044a00cc14b811505a141fe1d584ad091941f62a78ea09bd708746f55069899641a2829c35320a60d5a83dc04b026a19da0e9c1bd03a509a611782691c7941e606f8e509de303c409d8ef0a0ef16342e946c7807a1b1c33b800906953b6606e8e6e80c73b6403150758556044a1e4c04501ca0f24042802506a941ce30a8452a0e3027404d8578a0df0ecc820506d852a00ca0b2c165006541ae2c383a5093e0ef26ffc1451bfd41a61bf841f076a3e5e7cb834a9d2319047485067896a182a832c8db18e6418e0af815b1b5934be13080dd1a5d3a1e2538e86a0c30e8c1de4273871a0db2135c2730ade09aa82fc1d9039523ae47583d48a2f1cf43868516a0bb0a64730505b81b6394282cc413097a1222058c0b11a3b08a404f4bad975a348c1ed8d1c8d431a8434646ab825e1aaa34bc6970de2117a82bc68120752676288899c9e2b041478a5055811241525acc0c516b1415606280a4a0a7164428d5051837a079a827c38f0109413627581baa09734e4376845ca0930e4c1e483529e130ecc05246e981be02f212fc6290c4a03fa12ac2550ace097a11ec23d0af11a7e08e869f06c5116e22d8f090dd13e5e7cb8458a08f0f3c1335045872e0d5a821cf9d03c5410619c838b06a540fe1ca846892e303444b8503d89da06ea81dc08b014908861108084a073054c81bc0db037540d610982faa06703fc092503181ea0492792c04f1e49006600c802101090b0e0e282a285670b0c15985f69e271a04789501f877602927cdc0ff203d3c361cc8f9a9acb0e6c2798d64858b0acc0f142b582320ad416285f6812704dc78640918122024c2bc5029887225ba78dc399029210e42344679807219e24b8c3b7014925be0a48ece92bf0e6427c840886370c6c78d472b867a0d62133c2670e5625bc25184a512bd099e4b8872a84c3098413385789e1f03c42128f32814f029c7878ee8a04b03c4155810aa03f052421c8124a03b01341be85210cf6406e35681e88e6701f403d83570062078a086c10d0e661162220c44102020492806c0fd1b2d354e03e8d528b17101c200858b07ad39ee1c58e7a9ffb098c0fa802901753f5651a8521147d35ce6b98fd495933ed4564833315b13fce50084d114053ed61978331158d38ee04a8dac95eb29ec2688a78955f15cc8184a4785e23ec2343c6870b2e177c18f86590cc2198c2b986510a0e142c25a84af06b2291c557825d202638ec1608af49e7f014c02a8efc8de7103c3794ee780a201a413a828c95eb1314572832f15e938ee75f81b311cd2abe283850b06b2291c2f985df02f202b40c5824311b60b4455781b310f1388656f84d115c12abe12185731c2e17c42f985090a1a37ec10e862f155e01540fb82d9204937ee8068aa115b20ab451c4aafa052090c8068ff90ae6385c7088aaf149628f451a8a391466144402681bd0c62074c81086a30d4a19f433a8f4d01aa28fc7da8a40955f177c2f982d10bce17c46fd8f3f00de020404183991b5a18d408382fb0242130c55782ad15e937ee80681b11bf60ab45358aa101e218c47734a478ae6385c2f385f10be6141c28685df04b6095c0bc80ad031640747fc8e3b1f623f440f18e210c6a3fd4814808300fe36b479f846901da041c21c8a471dfe285c7f98ae505522bd27f9c13702161a4c7f98d39018e288271dc5f30bbe0a9416682eb0c5e18c480d8ff5204240a480f8ffd159629d455c80d301e2013471d502986ea3cfc8054ffda0423fe480f902914f629b45378423009a034c7fe502981e20cc45598ad1009a3fa40da8e3a8d0f165c2ef831f0ca215cc343818504b61a1c0738597063e177c3288663206617cc0c09028a06715cc0c2903184ba404c12d502f8b662a42815ca3102762a4a343c31f1516165c2ef86610cc615cc3288643096a40bc34386b92056062c12e825b2026) (q (ReplayFast.packedGroup 6 0x99449f4d4d83663532897c5fd07bd44b62fc86450e6e13626fec58d1bf944ae04a816684430e6c1104e0b87c6382a269c3e70afe134c39b8644a2531264745512784ca248a892c6110cad40160fd9004a247013469c51218252048c30a80fea23f0e54022805101ba37aa88ec1190321446e2ce8da8a23314d488bd0971c123a2a4bcc979202d444607786789d5f17fc75750e78bf6439a147c4b9051d36662ff8d98858b07141624729895e0c5c0b183030bc644443945115809a3992431c1370cf1214e429886306be211a830c58520c13a7e30c8e9ea21f0204887433f867e4162830c34920c143c6861863f095a43c2889c73d0dae41861f19060a2231594328510f80f2100a886c0b504a93e5631e861b0bee114c6bf81491f29442e1a385351cad4426141907686730ce41aa51078ada0f5a4acc3e707d22562441c3e91105441611185a5050609b2881c0d70ce91836111826e848b187c2d4852e846b08d4122857883b718340ed4ea58a123a927b6c5a91ed943c68788d3aa20315fc3224e898b2a3a2287fc045007e0f5a298cd47208214c2752c4131d4939f61d185b51cfa0f72254c4bd0951182e18e860aa1fb15bc12d4f83895a3e0a87dc58d04b143e62fa90c5075e1242848d08f2122122287bc1610762124287ac1ed214543ce2c6825aa1e315bc6dd50ef8756416278bc4ad1e2d42a66ca90a89ffb08447fe50ed81b602f2447c88f111143ae14c90e982c6236a873c4a71c91439625e90bca18b0a6c86250e39dfe09ba18dc4af0635223e45383e5111d438630d85f683b7147c0ed42b7856e17da86fc48902f6124286ec413097a124286dc5ab1efb186c7be487990f20c244a150d981b237a2221c63f0b4a110a869c3971f9942262d29088a19f18f42d58442a1830a0c852c2231b75417618c8293044e419438d81d71bbd412e18a8e949fff3c5483881669f170c5c82e4f79892a3802177c291022e0bbc1664e9f8b4e14b272ec39506b51b4e38587028a3f0114021851e83b7076c3694e5b881e39726e1c0b3033509963338264935701a401943f787ee26aa6dfc1c104b136d61d583d49b17053408c4d3582c60c3c0cb49ab875626aa66cc121082e041a3c4c0d11ffd1e16253849d12e51b961ea90c107ad119e23386378ae217da293c38920950996132865f12a6099476545058bf6127474f4467852a36d2217c3191cb5103683685f6853f13a44d5428f88c2185477b426584ca428432f829f117a185c4188cd90afe17ec31b84ab1b9a3dc4498840d08ce2204790873d0e761c54372891b1a6a16744a7860f0a0a0d7c147842f0a4e046c0f282e888cf24c430b863f0c0e0a441788f591e3e362c09281f108ce050c4a7871d1aee14d4183891b0e5a3de43234265a1420a7c32f8cd9117a20c46e188811e421cf438587890f0a15fc255815d02c236b47c5909509da13a448d8265094e36fc1f2832b194d3e2e30b863f053607b439c8ef908263e2a6e1c6170c7e1e243c2860705223d6478f80fd03da05847d18dad083217da66cc29f0cbe24ec850865f053e17ec2bf849d21a51c7630b860705e218d21d3d0c919b10a7e32f83a71b86058c25584ed219e0a7c40e86170532374438e429f845a0c14180829f054242942b683b1075e428c02a8032a19f00fc0208192a153127475943a78cbe0e9a7adc49d2151119e30b863108ce118409282e2874f42842bf85fb0626393c69f908b02ae238424e840f0c8a1cf439a870b0e0a392c23983a70ab6225418490cf07c213cc27f85b9065632422f0c5e11eb539a61498e68a1af0e1c33b50d586924182869c6450e6a1c14700891aa1a30e0482550cf881e055c23983a7074226ac4ad50998c2614b22f5c5e30bd618d2132c9090f0a1e24132453380aa015c29950878aee09621f9c3f30e9d3b0e04181f4874f103c1d34d3182c63aaa383c313210d147618790868953186c7ba43f38b2614721abc2991d8634c2132c3ab0c7e12c42cc80b51e2e3a0427483f907e612a4849908f06ae17842fa822503b234ec12c851b0396087c13245db8e5a1c1c2db45058a0a176a70ac29b213116c601780311c2915761f290608a070d242ff8503074a126c2c0870d0dae15746cc85b1077943361d883af20da00cc0eb82caa197189c15a50a1a142197c3318954a1930ca463e4cad884632b2863c4130bed3b4e24d8ed2a18b0a7401950bf8b3a42fa818c595206142fe1f285b48e131c242da45db8c1e176a5ebc4b1016a2f5c85f50b98b4e186429750b781ee0462725c49b216d33b67c98e4a97af0c640db811721712f565eb8bd519d90e9e1d38472a17f16642b78f371f22385c0ee8d56a16b15942bb825c9c97141c2c98e4b216a42fa84ed09d02cd430e021803f04a942f62d58d308da71b4c85e851aa1830fcc1ab50bf9c963a8485ec39706a53ab63068eaca17705c412e4ceb83ae09725ebcced084210946754ba39852068c5d14bd597aa107c5eb50b9896202d40cd4e4f861a393a6dfc59d1b7d3e1611683009b673e146d98302a16f103c85b4e2f8e1a1b5c71750b7874a11ca85ac33b0af142ce19d8358a1630e541ab50af8c2614ba0edc1db006542b619d8352a1430c4c33190a0a157053c08c472180ae0da401947078e0e1c82678ce5104d533b66788bd9084633b2854c40f08e5) (ReplayFast.packedGroup 6 0x1d143b187ef0fea0c2433386310ba214ec70f87e71dc61cf43a087b90f2a1b5c33784a30692418419a8aff07de2bf235fc5e70be637422a2ca4701b214d410e85af0a0e199c35f807d06ea0a0c6db8e110e26151438b86a522de356454181d315091c4e06c852305e2199c17585690ae217cc2b085830bf24194365c94504ee220418486470e8219bc0d983348d7f420406c46bba0c60c0a307c5e70be60b8a2edc3190ba917667ef8a828bab1c7417885df0be60b34165814f0baa085c6b9828b010a118c7e545d58be6177c166916520723d7c0be81691c6514962b9856104b20a0c1448db68a472554400880522c5144e2898499135d144e4e684a512e502be2b88561015d0abe286850b22e509e62cd859d1329036613c862f04f20bd452382f105e61bbc26482eb1dfa1754318866304ca15f42b485730ac214247de89bf0f721ef444e87bb13721edc5588b25061217e4790859b039e1cf439d870d0e2a1c2c35d85130b6a16dc1a38381109e0f8413b827b04b20abc292852303ca0d74137839f01b20212157c5d90c1e0abc09d8d8c8bab141c8ba4397946e108c56542ed8ac2177c0c181850ca109e68b686cb072e14242838fa91dfa18b42ea86ef099213cc27b827915a22b1c5438acf0282099406a838508be1bb4176855703f2086c10a8a9f156600ec89142ed8cc614d41c885da84f313dc27984c91e7e1c8c17680d304ca09e41998ac915c22b7c38983851fa2086c163824d139228e44fd8fe31e950bb62648a9115122a4c1c2820902820bb435f86f104ca117a391c4f709e613241528fd104ca09ec13c871306663ebc0c6832d15151c4e5508ae115122b7c01d813f070a117c3768d39009e01343a28add156a08546b146ef8d0e19a22eac6870ba91b2e28385090d7b01f403d85568bab19a435e8efd22da0e5c37785d50b3619a4283916d072e3bf413289b504ca15fc29a85710ae615842fc87130d96425c28981cd068e095c12c83071b3a1cf438585b507c20f3c4b583b503061f62389c5730be615842ef873b1c3e0c1c1968fb504ae096c5448fd102fa0b32377c6690a1209944dc45d58cd2175435ec265137d17562cd8ac70a12141c3168ad10a6a15cc2b0857f0b6e1c9439186cb0e263704377839b0aae086c12b83071b3a1754291837b0d791bbe29a859b0afe16dc3918dc10e4a1b2c563862d15a22b3c1c286bd82821324283853504ca3c8422f86ef0d7a0bb4102909713690e5e284850722da14d477e85710ac209dc707839b07220e5c34386690bb60f3c132896b137e26e44c383e516122c5c1af849f1632268425c89a88bb717c428385090926137c6a8872d13c627944c98991138615fc2ed472d8e5a279c4ca85f922351cb62be859b0b6e1c9439187131b823a2c4cc872d138d45d613289b4a2e73e8c6e65171836627728b7c1b313b145ae2f385df22d545b62f385df0d0e45ae31a866909ca455c59551698c6a11843344d738bce15cc2f985610a1214346b951678bce17cc13182e0a2cb2b245458a89065a2a1a7f3cfe7165140be54d902f150d458e2b485710be615848324efd8d0e458a6b9cd731df9458e334916184ca26f28afcaad0a222c028aec5710a0e1584285839322b70f541ac4979951a27f453a80cd026e25e28acc2f10ae615847d882569c7703f471d515784ca3ef28aac2650cd1454e1cc84069b2b365432451518b26151c788514f857e0bea362d0c50d8915562a98555010934866938baf07b63482839c05700a6104c83946f58c36104c8a345d78dea370471f85d71c914536037806b08d1452e1af877c8c33169c30c85329943068c65083db194d45262a49098a28f014c02b84528f4b1e943d18032a28b188c14d85f69d4b015c209863f0bee3a942858dad00ee0db2827c057209d43fe2bb856721fd450e0b18d3ea2831284830513fa1ba15b47be4ecf828e3b3a67cccf917be108c6834e49893e392289ec4bb212944ee1c6836e8b3f183c2cf440d8c0e18fc2b883b1081944e60c082d08c6f18fc31b849088cf181c31f8413097a186c23390dca26f373431f848b091e0ebc1d884c7218a18742fb41db8832106c2b281daa26b037414640af815e0f5a6b2c0e51ac936762bf86468b3f167c6ce5131811e00ca863c63f218d076e1d883ab03b533de5ee842519ed2e2e5c581af1809001e00381d09e0f06f47838ee8a25b0134802510d86324432893c583094a0f8c8964fc99f920f3a854c58317ad3f260c783d29c1338246cc48c7918e13626d2c4ab1b49231e39b8e8a8dc71b8c4634e87893a3a2a371c34921ce1b8c7434e099c12439a70dc1a7175d37c670d849d1cb136ae03e8f349a93103c1a4849b085125362be84a70692253487344d78e6e135a5ebc40f093a37ca4a7c3e71eaa1cdc6a4494d9b5615724a3d0a91ea924fe20784951be5248e2cc8922926b15fc7aa492397ae417248ac1b309ad240e0d988cf9be2192243ecfc90a851df64a7877d0cb225323bfc7191ed23aba3bed127127e248c3be86490e7e11440d984a32262240c3bf8935119e3a623bfd127127e248c32487350e0a24523bed127127e06cc49184a32262240c3be877f061221f47c989471d161cd43829135126a24567bc8914a26b160c74c83e1225944ce1c7836ea263248c873873f08a2129c48a89231a9a)))) (q (q (ReplayFast.packedGroup 6 0xbec2b985f30ac235843ee825c83631a5c317807b043a2b5c3728af906622a6c0d88d588dcb18bc34b8b25160e15cc2b0821d0432096431786e50312292a372c62f04262b14026821d15ae07e403d8381007a16bc09d86b30cce034c6ac8a9a83bb18bc5838b25070200f434b80190a1214340fb8ac5009a1b940ee88b905f6453c15282bd14962ac409d8423200a1ee40618084917318bc00c814d0e5b292c21188d883bb006431786e50ae6158470b81dd029a1bbe5258423079224a20eec1dd05f51b9600c877083bb15842b98e170ad20214145907703ba095a35dc6610d2f1aec3438fb1054a0b0431786e5160e292c334863109922c941c0813b08461a5c08946bb8d761b968ab86ee8d771a1c372862f160e15cc2b086690c621aec5928f2915f217cc2ef82d11dca292c211889c8dcb18bc372864f02f6063433486310992455c5838b2515023fa452546e58c5e1a1c334863122ae1aee2b885070ac2142c5838b251652107c3de87b9137e0abc4d4849f12d602d4372466f9f9e28c22a9c5d9153514ee2b9856104b914965788aeb084628ea1cbc39715a10ff67f48a6e879315cc2f986ba81b3141c284839b11710066343801881570cc4575403593fa0ee457e4019815618bc00c80ab05e222c417a82f3148e149401a80d90ad2141c2b083fd14963b9457c82470ba60f243188b070a762c921fec019100a14947d581890ae617cc181895480331494055803501b215cc2f9866f05e205c42a9801907fa21f41238af906061afe184888087fb01bc01f83fd07ea144c0c58b2880330bc4179814d01b215a42b086bf0ba6039400c81188d7f00fc07186bf1c45154e05580d90a4a19bc2a982f105e6053408c81890032038c39647dd807e02b408a8dac8cdf19bc29280ab01b2141c28582f305ea0f2443e8247208a1f7243ec5690ac218bc2e9466f8a4a028401f80ab006a03642b485070ac219bc5258b070fba0c1c12385d30c62199c0728b25084626d43de89b10b06387c711873d07ea1b5c389896b0fdf353c4c347dd8a4a00fc055803515f20c2417887678ad215c42f9856111021d9c832472da2b202aa365c5730ac2095a29dc423137d149629d866f0a4a2552337c62f0155149629d80ab05e215842b98a4701b200d412e82590a4a282c5588e110c6217443338b250cde04fc09d8a9b02fe292a337c035164a2c741c280d1158a013401b80ab05d644b46aa85fd0b0e1b2a2a2c50d0a1601c44d5453b862615cc0558561148e097208fca6f14e20ccc53440ab8a8a14ec05591651e7e17cc2ef872d059e1f7401f818f055e1f6408f88b1114202d424f888c823f00d405585450a76459406c8f3f0e5a1f7401f850d0a163efc33780b3015a00cc08f85548fbb02ac29d87bb8ae6158412c472da2ca15cc2b0818904b11c8e5268a11034629a2337c5f10ae617cc2b0850d0a1609640c480ad02ee3bb2304c0ad04b914ee29d80d88a8b0364284850d0c1215142f385f305c118263048561015615cc12b4609815615cc2b08f308bab08141048a9e836315a42b084ff0ba502ae2f385df036218d47e880ab0632177c17740ab81b2179c2ef81b10c6a17342a98fd100863cfc2f98319059a045405541b18362010c79f80d90ad2158431685d30cce404c12085d48363036429181b10bb713ec7b145238bce177c2e586348363036401a81b10b9617447dc41b18b962a6a01ac0d90bce14242ef85350a4600d431a84550cce0cd433783e10ba21c8c0d885db13ba3d8c5448a87065a387c39f845109b5176e06c85df0a6a179c31a86670362010c79f85db0732179c2f985070a1a078c169860900fe0b9439281bb1f8906c62f385350bbe18d41cc80d90ba2199c2f9850703620b4c17287250a121cb48b841b18bbe03642e885f303621d0618c82cc8e5b1cb41998acd0a422aca396cab50a422b720d8c1b1058e45920eec0430ae6158412d81dd01ca0212391c0d90bce177c29a80350cde199c31a8f6301b2179c2ef8535006a19bc2e883350c6a42143ee85d906662a7c2888aca8cdf0cd406c85e70bbe14d401a86670c6a3cfc2b485610ba6183c0a4866f0e4a1cb484287228e5b010c10b8dee8e4715a42b0853501b2174c2d785090a1a1c8c2a2c2110a891c8e3ee85352016376439147258a12142c21d836e8cdf00d4041866e8e47083480485d9027a1c74026872315522a9c06a852110f91c8e28881bd15fa2bec06a8ee68e3b2a742888ab88cdf15a42b0853501b2174c2f385f30a1214343374713894612944b5466f85c2151614181f48a77179c2f98283051236dc17040ab9b5a15842858f5d0156350a01ac561006a291c2b9853b007e096229dc0350a7615a42b98e2d0eb114ee29d85350ac203642b4803505e2174c3048e228a7714d42b080d90ad200d4333853b0ba6148c03783f50a261514745451389260abc28945458e7a1b5c06c85690ac214d401a85d307ea0e4c03e8667148e148c29d858307c235642ec81b3131e25ec86a89b08a7714d42b080d90ad200d42e985230a0e1fbc3f882f10cce22bc4ec8309136a1924251873f08a2151471183f50a75151628380d907f614ee4c98d4d12f90fbe1c98fcc866b141c3f887ef0ad215c42f9856120ca252a01ac27705d6148c06c85af0ae2141c2b0850905e21afc2a28045006a) (q (ReplayFast.packedGroup 6 0x80433a49c3809a012c55c82d914b126c610c89b1137318bc58349b18b16401c1be80eb209e2bea4d7c267160126ae0688afc8d471a8c096813d02822a3457f84fd1bb11a8e35189ab03fe01344d7824313fa00dc33a86730d0219f40f3800d014526be0268aa5201206f473249ab8a0e14241ba881d06ea2c1c805858b01d6174478049958a0e14241ba88f7103a2c1a47bc3750b160df4392c72515f523d62f985df04820b3480948ed89fa2bfa351c1ff11da2a940de88f515963d2447b8a8d0d4623b455281bd1dd23d4c1538a3d02fe2baa47bc32f019a2bac12389fc91db23b456588f581a6033c1968a8d13fa23c60c18aea91db0bac2f985df0482090c8098aeb13fa0b3419780d1151a2bf40a588af89fe376240ec21f0b9a155a401c34115f51f9e0ff81e68ee3031c0698a188c1315cc2b086088bb30c941948ad88363200c0ce819f141d00662ec80190d0e06c440e8283115d176600c86870362173433484dd84ca23620d8c0190a1223c428388ed036217644ca853711ea137433088f689bb15a42b085d900321424478850711da06c44ca853711ea174c1f08573103a09b41b085e70bbe1b2c1838e1f0e7e114431a87e708aa239c3b88ac7065213723b8c019036217644ca87e711ce179c2ef863508aa141c47685090ad215cc40e826d06c21b2c1838e1f0e7e11442b088f10a6e23d42e983e1065613763b884dc932b2ba41938ad68bb300642b485730bb209b440e49938b3636a23b8c0190ede1dc42498499055e23824c8c5090a1a08440fb48b982a63762457c1b122d5200e52781a914251fbe020850d0a16025407b80328fcf199c8ab45d98a12143410a81f683bb44642e941b18bb2006435d862f03ba38440d890851f9a0dd41c9866722ae2b145588b25163a013401d8b2b099213b454d813f01aa34e41328fe48e5f020404182fa8e273f5452545d98bb206c400c872f0102020c17d85070a1640c41ac45d98362141c28583590c5e006435d85090bb2279c0d8872f07260e2c3f28669210a3bcc1ba807d0b5e200c0ee8e1107661c4c6ac87dc8fcb1cb458447dd8e3a2a3a397cfcd036117660d890850362141c7cc85d88d2f1a5c1c4838716291a5e77a8b248bb31764284801911e1176633481b100321aec3178ef30bb21a5c39783ef0e591cbe1bd804f0b5e006435d862f03ba38440d885690ae217cc28385610a16177c1f085d3043a3f3404082fb06b20ecc1ea87131ab61c72389c13f09a203543f28df48d2f19a400c86bb0c5e06c43b3872d0d2e12dc2b485610c5e19a40d887670ba6087400c86bb0b5e1cb47e6808105f61a5c249837b009e077470883470be6141c2ef83b30e261c740c391388e27134439780d50fca1c4a3b3c5070a163f0a396cb1d0a422af234bc1dd00321aec31785690be615842ef83e10ba6087434b84d10e3a05440c3913905f51c76542852115351a5e0d885070a161a5c38bc3b306b11a5e256897a8bb319a42d785d903620114283850b1f9a0d641c98b090d2e12b40d88fcd07262c24285850706b201142ec8697079a27fc068849307660774553803b00321aec55d804d0c5e2c4c1c48e11068e1c5c38989b08e2f01f42688d59151d1c4e2fd89d9139a0fc4745840f0dba1cec33b86e1027610a234bcb0d09960abc4e589b08bb306c40378fcc866b02047e641dd80321a1c0e681b1068e0cd40ee88f70a2f160c2fc85171d1507762b885070a16124c7e6835907263a020d8c1dd03620af47d841b18032141c0d888ec8b170e0c1c48afe836314240d880190d761c740ee858b0e2e1764289852106fa1a5c2d785e70be218c44dc82650e5a277457f8457138a1c4c22782a5028e0bea38bc14d229d1c4e28480190d761c743178e11137218c42a1872d0e2e2a943528ee88b17162c0d880190d761c742ec85130a4214243178697137209944ee837d009a384480481dd0cc218c44f3872d094628f48af818f02f6061c4bc458b8a1206c400c86bb0e3a176428985210c5e158434b8569043a26e413285d300f6020c0ee8571031206342c546bb8a1214346c145d98d2e199c00c81dd03621aec02b87670e26061c2ec87890102020c17d830f036625123c4c5090a160db2389c789055e457c3f3871310011e2625b826722bd1d9e2b885610a12142c1398fc88ddf0db457d451395f6144455341dd8a263f7428986970cc2077431881b10ae6158437785d104ad1bbe2b885070ac214ec0b8818b02fa0f3c6e6826722be2a547e989d88a4b373413345138d2e198431881b10be6141c2ef851305a21bbc29287890e5a2a9451e82ad0ec61d9a396c5110e591e264f28309115d1cb6555842314651bbe28389bf136a22741848aa315d5144e3188697036218bc00c850906c23ec415285130ba2090c80588d90ae215841e986e50e5a1bbc51e472d9ff21bbc55c8aff15fa0134100813b0f111bbe19a85f306923b1c48446e593fa280c21189ec8a27158434b857304b602843308335008607746dd86e50a2626c2372c5730ad2158431786970ba6096c072863103ba1b92289c9bf0f7a25ac28985831d161cf436b87ee8dcb14941cb83311ab219ba0eec6670d2d06c6318862f160e006459281b103ba0204372914f0e591b960d8801903ba020417d807700de18bc5928b070dca0b0437746e58032) (ReplayFast.packedGroup 6 0x2b6c09c80390556042c00280111bf11b3e029801515b604e408488f5154a0aac812810b14ea03b471d80731db2459c09146a3802a2b6c06180d7019603445658a1d13fa1a8c0468ab904c602ea2c5c0d915fa1aa42c580d701960d045658a1d15721a76108869b84c636da2c5c0d915fa055400a8adb027200e42f385df1a72013c57d858b071e0e4431a458b8072036457e8155002a2b6c09c8d39009e1e2457d415586ea0e141bc872515fd036600a81090be6177c3a0815501b22a320aac01515b603a40aa86a3157226443078145154505560aa8a7501e2005456d81390b16042c349868515961a6c4d589fc8d372b2c00a8adb03060cb4575458b82aa29d400a8adb015604e408480390a0e1424286850b05560aa45528aeb11ea078c7e8824d1596020c58389fd019e40543418f250ddd055600a81090be6177c0aa869b059e162c557469b81b22a340aa8015021215cc2b088f502da096a2c5c0d90b15055606c816b1519036600a832915b502ae283850903f208341048b071596173c1cd8556802b03645658155151a034c09b869b11da00e43178b070416005452c88f71a721bb43188aff01562c0421084cd08bd02ae565817b015500560aa8a8d026e1a6c00a868f01de1aac08582a51f622a941568aeb02f62c042108a9e82ab0364565869b02aa0054340816b13fa033c051808920f2287206cc69b002a1a3c06c89fd007e023c1218177154a2bac156816b151a04dc08580ed01de36b40298a5881b31a7406c8155002a1b3c54681371e251b3e0a888ae8d3b0554075869b018a394450e40d98d360a947d88aa5055a2bac06c80cd0b1705b454640d9802a1a04051800b0c620a947d88aa5055a2bac0aa80d9160e081c34d88ed15fe162c09d867908421b3a34dc9790d3a2a3400a868114ea1a6c4fe89ab1596054407881550d1e23c40854979802a1a0453a869b13fa26ac4bc8aca91e304ec4788afe9357033c80a49798d3a2a341528fb1154a0ab4575815502a229d400a868f030e376458084fb1de22bfa478c4fb1bb11a7653a869b13fa005434090168d3729d434d869c91db01344e186bb15711a6e34d88f101e20054347810b054a0ab47d88aa48d3705440aa80e5007e0054352813b025e2bfc52c83991ad637fc55c82190d362a9234eca8d14ea18ce77f88ec82ab0054352803902aa2ae402683410c662b2c0fe869d151a04dc57e89b9135e1aca476c19f14391abe1dc80a88d3b0054352815515720d0434786810ae2158434e89fd02d629d4176818516020f3c6e68ef111da099a34ec0a1202a02a453a803502de2c02319c0150d4a055455c83410d021a7450e863313fa022405146338d3a2874319817714ea060c0cf8a8c8c67090c55281551572005435286328d3b0054352815515720d0434780510d5e2a9434e8a8d026e25e401f808d1b5a03b41238aeb132b0ab408549798072055455c80150d4a0d043578aa503f626bc026869d151a1a044fe902315d625e475a8803806a1b3e0bd8b008d5f014400a868100863ec412182a513fa3c4c80a812f14ea38ec52c469d802a1a940aa8ab9154a1a6c31989fd002a1a940aa8ab906821a040b6818714ea2c0401a903a8d37060c319d02315d50d0657e80d701a2035456589fd151a060c1218aeb20462a920aac9af15fa084c6db815501ae032c5658263143905560aa86bb05b2296409782131b6e270c01c85690ae634e434e89c913ce2c0c13881a5151a036c81e4155842636dc35d82d914b205545658263138d05562838203154a0b4c15e832315d500562b48573002a1aec10982d9139236dc52c8271034a06ac546905b14e9005655c899514b204bc5408039009a18cc33a89dd021226ac4fe8155002a2bf20aac5f301ae03545658a8d043a090c0c181511ac100564ca863314b22ae435786cf02aa0e641c6839b15fe2bec583842d1e9a148400a836282ab265452c869b0bce17cc2f685090bbe055457f8fdb0682278a0aac99514b21a6c0aa880308562c0c2718468900703bc097811c8c6714242858375100618cc583837d0ddd200e1ba85e70be617b428485df10062bfa4d5cab9132a29640978a81009a00e42f385f30bda14242ef89b1135602040aa815115fe2a34066867510070dec7ed88029363030c33a89af01be03a452649af935e2bf24d5cab9132a29640978a81009a00e44d58acb13b22c0a4d5c99514b226ac4e58a1c93572ae44ca8a59025e2a0402686af0072079c0de81ab154a29d402189b120f226ac33a49af870a402c3198afe932b27742f38569132a2b2c4d78657003126be1958a8d06462bac0a385690ae2158400c84ed025235647be8e8d030e19644d749b98b6626e2551c4ff03752a7e3188afe932b051c4ee8ab9009a00e42b48573043a00643178995160e0bec31882010cba197c57f813b0cea030c54f828d15fa09d483c8eff1bb225e254fc5f30bbe03540688a8d13fa090c6ad49dd95722a044ee4a9d888a0dca540c201137127763578a4720a22a924ecc9dd13b2293650e81a31519279e09780ef023a10ac2f385f30bda14242ef808102aa0d0457f89e39e322bea4eec9d9151a06747288a7493b306ec27384eb15fe2bf41c291029397068c5468b0302a2039c81e49c9843a142428681f71b6e0b641318a59138f06bc50e49c5809a))) (q (q (ReplayFast.packedGroup 6 0x27ea08ec05302390d561998ae0817300141f780b8866b034c06689f881eb013c0268aba8173111400240ab827a2b82053c0050156029c7e68eff22b9029e05384f7000a02e4055c0a70156001407a84f70d3103d607a84ed144d03d619a81bb0a0e142c03e8354814f02ac00285070a16284c82280a681b3141c284881c814f0fbc54d867f1506081c01d85090a1a2a441c3868d210a2a4c0538a87205e1a2406b80d90d4e41ec52780f50426406207aca851dd20a946c840d981ae036453486830dba1a6c07a8a948d37141c2858ffb06b227cc1d9808b20cd03d68428a930a0e142c265871707e1029e54880a701a227cc0468dce814f19fc541869d150a06f434690851526036454d8a91070e081c01d8051008a143428580a713e6023401980f5149e04d488a40a7950a01345348a9b15220e1c54182070076141c285808b014e19d434081559e120d62053ca6901162a148428a93026a293c0aa83b31b220a94053468d95362a441c38a310d1a27cc068869b0dde04e409d8a89223e2a4a377c67f15061a7454281bd1536081c01d869d222a2a1234dc68d0cfe1eea346ca310d1a04ec34d468d80a2142c2868045011a00cc0768a3115222a6c33f8a830a0e1bbc06b8a870d3a2a140de875d02161a3433e8f4d0e591d765188a83055a091c545474195061a7454281bd01da28c42f885f3020e05dc7a48a8b0d1a2652377c50b0a0e0d6454d867f1506081c01d8a91070e1bbc69c86ed079a421454a8a31070e2a4c265842108bd1bbe283804f0e591a6e8428a928d13179c2ef84550c6919fe3778a9b07de2a44283850b04323ec47ee82a5057a28c48428a93027611147fd8039070e15cc2b089f304b6034478989c50d362a12222c57108890d561aa85710ac203a47c440b981b63cd47e640ab800a142405c8d890cfe3f341c980ab09da1a64002467f8a12362454783db0cfd02e6002850701721a24396cf99151d1a2600283ef0d1200120b4c5071f322c2205cc005017219fc1f7872d02fa06040b4472da1a60fbc1ae8569016e15cc284872d0e821d743f2827510851d764c882d9035e29723a0cb1d016e15a42b985070ac214242e982711082210c29b88448e5b2b7c3968327159d1cb656f8a41008a179c2f985090bbe23d455482cf055622443ae872d042218d41ca8e028ddf4214375c5e70bbe18d2351c12f22211a2e0a281ba8b9f141c28485ce8cff0fbc54845cf8b9e383a319c2d90d7502e600286330d462a5406585070a160d641d983cd13e60224052867f0d1602e2351c00507c21a26283850b0d120d640b484b10d3336ac7e646898ae2061422246338ae20f840028493088b3a040aa41698ae2141c2b0850b22b50556283850b06b104262838f9881572c641ed8b0e806b014c07e86ce800b001405584e51605001600280ab09d22c0a002caff02d22a340848b01015613240028a3d0a12142c57e8501070a03542228a7501b205c450e89fd006a415434486df07d60f6c0aa8afb153a2962222c169151a18cc055816902122a3457e80d515fe0e1409f8b010992001451e89fd006a022c05281550d0629643758fcb085611720b4c0ab09da2c0a084c0ab09be2c0a055c005147a2c0c377842b02d22bfc084814301ea111457d804f06f61a640ba8181031629d454689fd027e00dc066901702461a0c375867708ba134457e80ab15b63f7416c862f1c211a660028a3d021203d40a186ef02d2162c0208b01055e1d02084c6ef02d2162c2f385710be215842ef8a59089e1a643518b01021219441338d6f1fb504260b486991602001451e86ef0b161a8c0848a8d02e6067453a458b8bce17c40298057089d05a63778b03087229642c586ef160610e452c86991602001451e85710be205a424781098ae215842ef81088e8301042b08dad023202bc30582668e4b26944ed89b7092a2742377c005147a3f2c52c86990dde37340b4858a8ddf001451e8fcb14b21a6458085710ac2177c3778a8d021305f40bf81088ddf001451e8fcb02aa296234cc0050d3228f2351c005147a010415786998302162e0aa8a8c82130f5c084436f80a23a8a1a0c373073d0b362e88f4082ab001451e819d034629d406c8a1c823b03d46d641098ca2099a06cc0510fdd0056284850b22750016002801515b604241048205159623d4552400581b22bf400a8adb0272001452c80ef02aa27f4166810b0d26047435480d706822b2c55c860f13210b3600a8adb05560aa4552824d15d505560028a5901de012c06c8afd002a2b6c09c81090072034408e810b054a0aac55288f51fa22b2c583900b1fed0476077804b15fa005456d813900721424285868d0d261a6469c837506f22bec1b7842b0239001606c8afd002a2b6c09c803902aa162c34986a3000a287402486750d4a0b3455282ab021600440e846cf8a1a142c01f9130859b036457e86a30072055400a8adb0272001450e80490cea1a042c5869300a604242f9850d0a16177c02186cf054a0b3408580ed01e200cc53a808f13fa200c82a46cf802a042447a8acb00922b6c09c80391fa23fdc583400581b22bf4351858b0d260554029801515b604e401c85070d9e2b2c0028aa5008638ec53a80f102160a9415482d31fa22bac55c8b07049a27144fe8681135500162c5869301b22bf43518155002a) (ReplayFast.packedGroup 6 0x4321e6c08d06df06c453443638a0e090c00083470bbe02342f9816b02ee2a4c5188a8314262a2c168842306b30ab40658899152205542a9405f8022090c046805d00be17c42f982d9020e05ac3a04109811a04245438a931462035c0778a9102d22a3c086c42d0219042600885710be217cc0c2816b05da123c08382d902120d8c511842d06b10d8e21580cb01922b3c5688015085a2b32084c06106c60d6406580c9159e0cd408443599432287c1ac901086c717c403085e706ba113c08480c9141a03bc0868a2285b300fc286850b06dd043603080010846116a084c001068e2b4451b839715a603bc086899f0932266a008c08d0ae6158408480cf05b20f3419a801500222b345438a5515a210b47938001068e15c42b083d707de2b4a008c45907d60424062808d0186004434e8d591425004622c83cd02aa0b6419a801507d6023402e806100be030c00084df1ab22a4c54287dd151e0cdc21683630d3e1b44008901a89bf11641f5808d018635645274459879a055416c86ea866b179c2f88335089d0f3616c83eb0212033c068808d018600042f985df15222b3c58a8d5915be183c0dd814b148223d41678423079a2aa216cc459021203440468a9102a60fac16c445981860fac79c839907d60424067808d01862a1c2e8840687d7042404683eb08b213ec2718a9688b3034404684fd15210fae08480d1011a179c2f883eb089e11340b484ed15210fae08480cf018a023400083eb09be13842738459149e13ac27a8fad07de2982273c0010a122a4c5118ad109d613d40aa869d1f5a2c7c77983bb12d9138600083470ae2158427983d688b3132406780c5011a017403080010a0e142427f8a13150e2a3c0aa869d066e10b43ee836312da270436683490dce116226fc3eb021203440468001068e15c42b083d3152229745848b15085a137c2708b1889bf2c540008b1707df0eec20f895c87d714242858372821327bc0848a07011a27cc06184eb1402032c4f58e51035627c21acc015066b0e347ed4109821227fc284850b06e604244ff89ef011a27cc00083470bce15c42f985610bbe06ac4f8816f02da0f5c502865104ce05740b08ea482130424000833713de02344f9805d068e281c19a8a0101ae27e41f58359099213842738a050dca280c1da842d1f2d0fae4f68001068e17cc2ef815102a623d44fd860f0dca27d416783cd855621a21acc08d05b227ca19aca07011a27cc084805d00c2030c275833507663ce44f789ed01de00041a386e51e650cd64f789ed01de00041a38f0d0dca280c216845a821327bc04689f3021210b45038a0309ce02344f9814b05b3030c0dd410980020cdc0848a01140e02344f9814b00ba030c0008181140a41a470c8a02821302344f980c302964134503408d819a031c046900113d604244f79079033a27c2084c0cd011a042480081551416031c4f5869d13ee05a44ff8521066a014471d82d8866b0004283850900861fac28889f485b303340468273834227c2046c0c7011a09cc01a81a1142109ce0d28a0e836b01544c88deb0c1d02360468dcf021105a6284850b04e505561cd85ce82131dc477f83348173287c7e38a26800b2b7c1978aee80030014842800521a60002053cff504863842000c0010172080437580a70212000405c82070dd618cc35d80a7148e069452841098212069452941098c663fd43198e1104820c9455b40b980021bac05380b91f620af41928af88173029c70886bb05b2069453340018dd6001405c80a7008a00040848fdd02ea29ec0ce8a5f023a063430441098002042458580a7000a02e43b38b1501aa2c94283850b2042290c01c8f250d060d641d983cd07d6280a000c0a7000206d405380010dd6001405c87670d2e042434c8689027e141c2858169007219d43408359000a02e43b38109014e13447f784c9027e01142f385f107660f34500815520aa11e451080511c760bae22784c082d3029c00084d10dd6001405c87670d2e042434c813f05d6141c2858ffb06b205a41f78a010766117682b867480030014283850b0e2e001405c8767014e141c285868d017200143b386970dd61a2408480010d32029c09f82eb09be19fc1f7845d0cea019c34086df20761a6c51f817514ed1a6e3b3869b1fba05a40ba83f107b629ac50885b314de1a7429e8a6c8d37290451783f107b616cc5068e53146d117634c80a7027e0bac1f780670dbe1bc437e845c8cff19fc00244df817200143b386970dd61a2408480010d32029c09f85070a1600e433a80670d021b7c37886fd07d63fec22ec0a7027e00143b384930a1228044ff83f107b616cc50389eb13f2137c34e845d0d0e27dc1af853d0a82145c4ed43eb9d6a029a000c699014e04fc17580050ece0114283850b1f9a0d6403783cd20020fbc33a80670d021b7c1f58b09140240ec53c80a520aa0004510842d1c7629721f7c039007600dc1f789ec8d3303d43198a5a8d1b3fec8004689800a141c7cc80a7000a02e43b38b1d01aa04fc34b85070a162c4c0278689141600dc33a86811f9a0d6403e83b3014a415404380bd14551a2600280b90cff141c2858ffa8cf303c433c4169948205d453c4109821200120aac0a7000a02e43b380cd15ea05a404580370a0e142c792868302a9111628385090a46155a1f7c9f51fba)) (q (ReplayFast.packedGroup 6 0x39d489041c380763b6a04cc607052e0b4203bc3e907ca244203ac3111a9501c612a825b0386078a022c0171aae3a02021c5890a9e3c42020c01700a6381a01fc5fb093a39647ad401d807a0edc1bf8e708037157c2b7825c802f0fbc00b807100ea0a3400d83192185006e00d801d002e1d2200ec01700e201d41f7828d007e010c02280770b3209642bb90ff07a612c4203401b802e1d2c00b83ef0ea60f942ce83eb0eaa161c1d1807100ee0ecc20184e308b2006c021807501320074275873d0db61c2c1ee85b506ba14d41f98e9f03ea1d442908cb8803b11640208043008a33145f182ab19d218bc2718017008a11640218cc500822f8c1558ce9000218f400d801d00ea01dc68a84f31d3e42e41b581f305aa18ac21f44f3802e006c00e804500ea01dc0fa836d0ea2334c2908d0c89d7161c2fe86470c8a0eec27543f3802e010c02285350a220fca04cc01707de1d4c1f2859d07d61d542c384590bfa01c403b83b30806010401f8043008a344c5b08be7198e0eec156864d0e7a1c2c04c85b50a221d3a275c041007e010c59f82ad16a9139e2bb83d289c7005c3ab44e1834e06bc5fd44df8556318222cc0170e8d0fbe00b865d0ead0fae00b807100ea0c7c861866105190f368a086d51ef1017602e8ba486df16848a443638bf637c21acc64f09e219a219cc04b0d45098e2bf864a83d7161c65840738352302202dcc63055a320a00bc05b002e1dac7648776802f07ac03980710cbe06ec308865922861dec3c08eb1094612f400b83070c921cfc2289143122a1de200bc041007e005c0b1819083d7197432f865903d61f143ed87e10bf6127488087350e0a38043cf41eb8cb219740f5879b0f4e1e8c2bf894702ae34fc3b941eb808601140f583e704c61f3419bc49505db19c47bc426387ce128c10ac66b126907ae3e487f90bf642a449f87ed0af63af2084c57f129d025e64c8cad1799016e04b87b900b61d8c400807300e2010c022807500ee04246f6860511bd042670987fd1e421cd4382873d0e16088c01f80430ede04240f58e0904ee1e542cc825883d71ff42bf8045021238242db87950ab63c5c69e87d0821314d4310810880b71ee4132805b1c2619a202dc31d00b506d630d8ef68133181404c410d86da114a084c7fd0a6e1fd2079c6230c0e0a4486340998b26147a04bc31f00b7088c2cb8e1680b3015402885770ada09d2023c0471686025c0268c15185e16642c6859300b230fc02d838d021a30d404c879080b7025c2c9858d0b3201245bd8c2f067230ac02d8c3501be100a02dcc2f009a305404b858d0b26016461f8599008e2d0c04c83b70f21016610a83910a52155a023c04916f63bac0848097008e094c5a14047809a305407981eb217a01245bd8263183e30bc001805900b6011c19583271812308406d81510e8a02146b1838d021a30fc61a80a501321ad2086c38d071630d41db8c2a8213013460a804916f6098c0848c1e81e701245bd804d182a098c60f80f302130c8c61440f380922dec0268c1504c6307c18c832b064e302461081512069025e0248b7b012e036c60480dd0656307a04bc04916f6013460a8c2f14ca042404b409981e616cc60f4097817600ac0148097013214ac761836c821301245bd804d182a29945318269017903ce2d7804d182a01245bd8263042244d205ccf531e0a4092030c29d020d017e0d98e8e80bb344c1ed8d0e8023023400085f10be6141c2ef801100ba293c0c2817d02d6060c5308a2d020e295c21282d9141e032402f8a5514ce090c5288d5b0a22403a02fc05d0196032452e815514a90176008808d00020d1c2b885f10ae617cc2b085df00be05f40b8818b03122a54328848f0606017454883cf01960ed450982d9022a241c5458309110e1274442405d811a004402f817d00ba05c453481b102fa05542f981710ae6062418185090d3a05a43ee877c80bb004402f8171011a05f453480f30be615cc0c4818b0ac2177c3288a9500ba018400085e70a0e142454380c901ae284c54882d902d2045454783370172107c3658fdd05a63f441728dbb0e3a23bc47486e30d3d02e62b9856104ae179c2f985070a123f741698fd105ca1f7446a405f8022023400080b902d605dc0bc8a31152a109402f8a8701923bfc509405f811a2a2c518801100020d1c2f985070bbe090c02f8a8305a20d6450940b9802202342f885f3020e0b641b785f10be6041c0848011007e017406185710bbe06140c182ed091e02e406580c907d613ec1cc810d048605540da8d5b06c606a453e436380020d1c284872504ce0ecc0578dad00ae1c4c02b800101de1094799875f15da0ab4553410d835229ba05cc5f10ae20614247800105da0b6402e8a0d144a03bc212810d0486286480884fb04ce0ecc79980b8821b000416c8185144a10940c18a1b007e17cc286850b0bbe356c1f78a148213004401f80010be217cc286850b0bbe0424121805f06c6041c1e681831ab604345118a0d1436285421183ef855a1d7c0568032821b17cc008810900be0d8c1e68183030a177c28382431ab6000406583eb02aa04345928a4315562bc458f8511055a3f621f5c1a914f1043600885070486000419a801502aa04345228a331fd6292c20f899c821b00041a38507084604345898aed154e144c807410d81de) (ReplayFast.packedGroup 6 0x2d8a0e1c11303861a4a364c0cd018e2cc20dcc1b703720212360c4990f91158e2b1857507a914ce2d4853287db04dc1f6426f845e38f413746918b5e20cc3f5883886f30de468f46799682405c5f7406396a6033c031456b8192033c597406398d6302c5a9820300c60ce229fc1a3187d14b60d18bbc87db04ec0978c0487b704c409f8bba83ab14fc0ea434b81fa049a188c593014b18146a34009826e024c33c869300121b241a540478a5a02941ed863f0c76132458d8a4901aa13442678b23164e0e3c0a7817507da062c53f84b708d228243168631076610ec5968ae70622011c09e88010d0514b6052852d163613443188b228a5b2b9c29680a5026e00e41ed84c91636035426884cf16462c9c1c7856b031e05ec5048a7f0d221a0c234862d02922cb402388008d230b843db906f160914b605283db163613442678b23164e10ec532852d0ad70cbc57b452d82f6067453f40a5814a2a62224c17904b50f6e224856b014a18fc31e85e50c76132454c8b1b1622133c06a8b27108618c4573813d0c5a14b4596820d096e0ecc1f683db0a8716bc33443ed807200dc524818b14110f6e1bc804f0cf60fb436083db0a8628a42908ffd158511260528a991636134459140a588922c6c31e856b0ac618ec26488410a92217c59183b309962c9c0b78181030a061c53f8a4914122bdc07880d1011602943418691204e2b9c31786691b92174a420c8410c7e15d42b1863b208e2c9a420c63f0aea158c31d84b7030a0f4a2a4c153207d112642084c91bb218ec264863d0cd221042f785e5228e15d42b585631086174c22485490aaa3624746885f8c7e18ec2648267096e2c9a422c17d04b5210e31e856b0ac618ec334862d0ba521062f785e5028a054c226483f8d0e12da40ec2bb0bed200e401881d041607f4668481d9006332c1008cdc900707fc1068209199d200610690d68ffb187c22746c3835a06840d58b6a80e7004c039819d16f5004e6248073171d002e70284230016004c36147f9868a1d0a001c37f000516d62c0870b0dae0ef488585b488b71b546d3441d82a203a411042b78c0e0ada151c4b7083a429c0c5833d07a503be21680ef08b5067e0a98468812b3b5411685ab012901ce0cf807283ef00a415141c9839207da08dc11b188e06740d18b808feb1fd459f80d516711fd606880cd17911fbe029805505bd0a8e01382a28fdb16742cd88428fd7217c1f2883e8fcb33ec5f084231a111f863ed8ec512811f6e03b890107ce23e23e8c02f00620a8a3e7cbf303462e0a288c51107063bba3e6c5350bd510361d7840c8f93136439b864a80f301e417d47c58b5208b40f88ed5012b428c04a82748f77020471447b9844a417a3dbc0d120751b0e4b883b70d851ebe02a81c10e911e9e28386050bed1e8e2c98f108f3f053c81f479b874a392424f8e448f2f0e6c204430d861a3aac11382931d5a164c0f090ba8b1316242a785d286a303ac7d38351080d1e56312877a8f23443c280478984320bea3c0c2650cbe1eda3bdc0fb21551de601d804d1f660f7208ec30910e1005e00b811c8eef005c71d4773802e418a1e4c01707910abe00b82ae8aab005c2aa4467802e119a3b8c0172279103600b840c8edf005c82746c5802e1b123b5c017226d1d9e00b8e728a3b005c28e4763802e248a3afc0171b651d7600b90c48eaf005c8484755802e43e2383c0170e0d1d4e00b90948ea3005c82e474f802e4332390c0170e411d2e00b8cec8e93005c8494747802e377a3a2c0171f251d0e00b906c8e83005c69d4731802e3e8a396c0171efd1c7e00b8e368e3b005c71a4717802e1d0a389c0171c711bd600b8e328de3005c6d746ef802e388a373c0170e3d1b8e00b8dda8dbb005c6e346d5802e36c2368c0171b591b3600b87308067005c0194085802e0212363c5f91af5169e31e90e083eb16ac2d381f48d6b005c1cc8dd68d47052c6ec469f8b0a435234dc5ff21511a5e2fd8bd682cb17ec49f409b813605920e1c04f03850a5e1f28296888b0e6c222468d8a1a4512344c1fb1e0d19fe2ff8d488cd7181c6ae40758c0e01d2328c1fb20a106d625e81b48c8f0a7466c42ef8c0e0bba322c607187118e63038e908c1f181c7af45cf8c0e3d92165c6070595011e02580468b4312f437a45918b2243c2281c6390a05157619390c8873b15c480e406d80aa01b210fc5810ab9007600b839d043e380a001c3b70d8e1a0c0528003001e0072170c3b70621040617482e10202426a2bdc6031b45155e0cf8b788a3f147c24c84950f69147e3d784a30f9d144e28c87fe89e7180c328443f887e1e5c3d587e907c613cc25087bc89f7015c028805316d60f6c600443f9d3210fa27ac1a7035e300a279c05100a630cc5d4806b00d2015c0dd8ca089d7180c74b44e39d321e3a22ec06b00d206ea22cc1b300ae01446548b8f07b6328a223c4cb195110fe26287e90fa61eac21f84950f7910fe02b80511a4108c638c8f691b31059600b823102c902e60de80b8859f181c16743f388723a6a1f7c0db1ab1048e0a3844105b6048c094844701fd088600b822083870df40e143eb806e11721eec20320a10e8e30b863486bb0b7c75d82e2859b0e641664311819a40ea168c59d0e161b6c1f28e7c852f0e8c2ce83dc83bb163412d82550ade07340ee41f3828e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b045568b2902622a52043c4e50c623cec6a98037210a179c2b885f10a0e15842ef863d0b5e021c78d814920520f4c18c871703aa0a346ec83f322ce08244e0888314f206b4510420995223ebc441408789ca18c479d8d53006e1a1c84285e70ad215c42f885730a0e15842ef863d0b5e3f5c18c871703aa01b426f8e110a12142c8998a5b002213943188d53210a14342d7895f2016021c0b6817b0e6204cc1338ac1155a14f459440878022000401e85f10be6041c368808709820abc0c381330cee19ec34186ad01461f9c0d589ee83eb0e5485641259dfe1b0a01bc65f006d018e08d8bf0806f00dc0bb806281ab0e5419e9052811316ac31e8599219e3ffa031c0630c4a3ac404485af1aa6018c01b862522a6195c0bd8f368113354c2d7895f1e760a34031863d006e05b431486250c6218b48928f430abe15bc12c808906220adc2fa81f51df2049472880d4824b05241a540d58b5e0a340bd831301aa14fc0d388010b662eaa06ac8bf1951022678a83951cba11a47418ea103b236e40a485f705be0bf41614063806e1954031863d0446354c7288eb7049215e424284c080c718a431280371e7618c43168d530b5e0a3403185991e76354c31e915301120c4409283d281131664814863d1e2a10c473d85f71d3e0bf44d2831902f60b0c4e283d480c700dc0b98d531ca2354c01b816d0c6240a431e862d0caa0cec31286291e7616bc1468311024a08ec4af831902f608240318891034e0ccc457406381aa0b9c031808912da109443841259e2a12144e290a7056d00de3148037047e16ac0928eeb03061b0a11fc629024a00dc11f863d04a615e40c182470a92436413845499dd61b0a12fc267096e049e47b896c806f3cec31486250c6218b46a9863d0b5e00dc2af856f0b560a3412c854906220adc2fa88ef0292097c0938ef903eb07040fa48ef806e354c2d58f3913b115266a985ab0a920e54234814913b100de31280370cad19e64c889ab0b66307c0ce8c4e86bb354c79c403786ba00dc2d78d530b3213041d584dfa2a60f4a19cd15307a100de1ae86590c52189431e898d031a12dc18c818708ea11dc7cd8037046f092411b40379e7618f431683110c5218940ea8d53006e39e474f836b005609ee05e86c2806f18b431886290412354c2d7895f01aa04cc12789d9044609c405e8087006e09ea104c339041232f41038cdc806f00dc26f86c9127e3c9434180a311de19e226fc9b70b6625d213dcf7b04f6220c19384de93b302fc361498d9aa618a431e83190f2a3ce40c948339cf220ca15bc2b703a925b64b68ca686bb18b431886250c5215243cf83950c7a0cec234806b029226343d18f991d3e414c0188f3b0752395419e802f08b60d7418c85b0931b18f411d83c503250cee1ca8e5d06a61e8c19d823a824b05240924975834206945fa48f1937223c2108c21103910b9675f806505a60b924acc959131a25641f2897493a315842b9825a824b18f40928e9b0c3a03fa3f5c5651d390e3e2af90fc82671fac099424f871e0dc211dc23b049d272e2cc83d493930c9c1948c7e938f3a7c21a8f42917f449479b87da84a30f9c1f488be847b094411e49c58aca421a4e1c9b91ef527060d08fe08da71b4c2dc49b986520c9467348f786560e9a02dc05b177e2f0c1538bc490d3064c123819489bf2f0426f8c748d1315fc7bb8688800b37ec441800515211a262fe8d9c807331b46558c67193a14843444037807200f401b8b3c83ab410c03288f681ab03540ea413390d22ed40998bc2936f06840d28bea9363013c0258c2c910716bc44783e7110526be0d38baa8a7f14fc5d948f1990a0c846464339841223c206ac0d301a9075606a80d7019e2d42031c33900c616cc0ea8c84855700e401d80371675018e6358c8b19022f441558062935731740ce8c3e8113022463a43399afa0b9c63d8339169d23565c881af18151b260d28c36841b2354102820d19911b0e36486c2934b18741ae499d820e1b422d8c50b0b61266e85e8eea932b06ac621499198ae067461a497997f616cc605496d98fa16cc65a48df8096237a4a7c4f516e923a602588e8927f30b40ce8c528d871b0c5be81af17d10b9e1738bc89007186c7a188028fd704dc3f548039b12114a400c801183d082610582030412200c6614923968216cc5a2400f807a19dc34183bb203e003c73848718b5e326c2d983ff192902265a78c7917f6320463e8871170a00dc0998383011123c640188f086730f84068833891ef14342fb48039f3e200a478c205041a32fa173cbc10b662f4213dcc750b66322a0eacc7b1afa300c5e48cab18ce0aac83a869304f61aa40ea82e691df06745a648ed82be00ca044c67701121a0c80f48e9809e013460948df809a01245b748d59982081c67a4871809621c202dc05b05520aac63248af834a2dca345c0db0d15224627081a516e121c60248b6a90d304e409b812f17f904c6098853c90bf030c063805101091f9e5a48b4b168e06f43f348339ae23a7a364c6c3034e06945b440d58d92033406a8b5c8d932d3c0688c7a81971b245c280c5169d031e06380cb1065210627a8b88819703440658b2e90672d440628b88818f033406a80c716690ce663d8c8117f60e1c19c480183462e72296cbcf0a5a2d9a3f5c13d02622eda3dbc1a7034a) (q (ReplayFast.packedGroup 6 0x2a62233c0890c9e150a047c54d1e7a023c1ff443191aa069c59b43eb9dfe02f40c9802721550b8e3ae82e287b719e421843cf855e099a001c0d1000504062fa8100873b0c643b143959746324a19fc0d10d5d01ce0ab807283f7187476e4137826e0f6a0e9c1fb03a50b3627c82cc863b168423341df8aa2077a18bc0510eed0b7e2c98740819b03341f5425f8c0e1d3a125c5990ea1083e2bb87468353263c1f2897a82bb069460d4127834229fa086c4e116e206945c2409d9c3632ca044c631011205cc2d7810d0cd2027420984bd091502762d7808902fe0434334809d108618a4316817303120b1c1e882671fce1e5415c852b1af2092a086c089013a210c30a81a90cb205cc6e685f10a12142c231831d1b221314086409d8b5e0ffc0448189011216bc31487090d6a19a431e83190f29022604e8177011218b40ae8d87063e049c04e818305bd057604e818302ee046e77f80d388721b0a04ec5af01a613ac08d8413211e41cc244848b013a15c431f84630c5a18a433486c5138e0cfc7ca411b89d6034c2d784bd0cd1034e316808901a60c7c133811b0872155a08dc0d3023618b4044831f024f099c2ab411b81a602242d7862d063e099c3348655023605b4093411b89ce0f3c75b869104bd034e04480d30b3236d2069c31f0b5e19a43148465062e06ec034807b02da40e404483d11e8e158c231814f02ba0c644e5859904b20ea439983a703b21b5438e8647100605742b18463029e272c1d483a70c5a185421a820f01a60e5408d40d3872a0f3c06985b304bd0c5e044856308c6053c79b815d0b5e0c5c0c982fd8c2a18a43348f1502ce0bf46bc9124862f022430a86030b2a0f5418b839d0325022623185af1e7a02221d3c4650a7d02262d78089210a00e41ff40898b5e0ffc18984651ec216bc30a831f0cd243bc31485af0cd2064c044855d072a0e9a2aec3950aba0cac643453f80a6448421986c48a5718f423291210866173a1cac53f1096213424c8848858f0e547e6862d0c521e5416382b90a5603542d347098c7618540d486b5a10a00e2229d0b11f321054229456b8a3e1ec43f1849d0f8d155e6938ce30b6634b22a6c0df22a5152624a89d4841f09ac73f8e631b26083c15b803120a514fe29f84950946215a29fc855093a2182295c31d0cd11456384851489eb272466d832b191102e66248c89179e31a405c8c7089cf064c0a984fd206d0f3e1e78c5489bf157c2b3826c886332dc63f85b319510fce140827f01090f3e62685b318b50f1609b8bd883bf077c3d1424b849632ca069cbb1035a316a065c0d3019500fe1d2803e86c313bc1ff435d89ea2ea21a5c4a5092e215a19dc86110aa127c41c433990ba14dc42d432789064272173c07b05f50b962ef85f30be21c4a0d8c1b10e45034e069856a85bf02d40c942bb8b32089412c42b78abe441a151c25f17de06bc5bf425f835a06ac5ba42539dfe064a0d4c603063a1dea08dcc1d189a06a45cd406380c6046c2ab8c46849f1534042424b98b2067461e423f980e06bc5c64209841208f660181ab188908264bc82090b6606ac6254209835631020cfc56709cd05768428086829f0f4401583ad11d5049623c84b6811f0eb404f40878ac215c41e7406d864e31da01cc5610ae20f5a002c039016a001201bc5f30be22672002c039000a05c40be8fcb0249001601b80390cbe18c42d78d5312be001479d85af224a16ac6cd835d0d22270a002c5af0cbe354c4af86590c521894318862d007200dc31e8655000a39e474f90b91066067c03689c31dfe3adc348406d8472092c2954005800a05ac0bc808f0c7a08248a685af049e13040b1815d090a120c15783450e6208946ba824b029d001676f863d04120c4479d835d010e3bfc0ca847708ea01b40ea80051f361b0a043c267096e1f6c04342099cba07d4781406d9aee0b242f9823c8073197c01b80390b5e354c79d806d224907266828ca9065e33ba0a7c7e1138501b62d5828d071d00e601b85af09ca19546a98f3b0c6200e42b085f30ae615c484289d1155e3a540368d77029e1ad41e981bb0fb62bbc1928a90807313946a985af22a6139432c86291aa6194c01b863d0b5e08243ca879f01f600e42cc83391d320f4c151881d216900e62728209029e11a4037862d1e76354c3b78e9f0c5218f43ca8e4f054a194c07d879f0cb218c432a8037037608fc3a78f9b1b02094c0cb84750bee0aec0e487db137200e2129c16109061fe42fb423f9c9e16bc25b8197205244ac6c0825f051a088c13a836104220b2a104c4e50cb218a4318862d1e76354c32a8653006e16bc104823f096e16641ae819120520adc18883d30aee1fac85a8833051a0b947298252856f12dc2cc863d078a369c7ff425386c209d211fc20908f23ce40c842099e72066a043c9b9194d00de32f85af006e08fc6a9862d010e094c12386870ae217c40c780b521be082211fc5af006e18b404384e51aa608fc129c0b512bd08fe1238687031e02d40bb8dcd0413099c7f340878cbe00dc2f380870d0e42142b885f10a0e15842ef863d0b5e354c79d831921be07548a983d304ce12dc098cb29162e457c4ac4087806e1a1c84285e70ae217c428385610bbe18f42728f3b0c62021c0a7846900de0e641e9831902fe06346c881d5055e00447eb826714c2) (ReplayFast.packedGroup 6 0x152c12745dd8d0e17721dac2250e390d2e1a583b48b9f173c44745dd844e165c1c787eb0af110b6684842d1851173e2648883112501e603d80788b9304ec5dc40718b3201c22dbc1fd0ef1169e36984d88b2b34142688c928aeb3a7c3be456f8a6a3e7228ac57d0a29158e13289a88abb055c3cd45578b5242622a8c265130d153633291608a93051c7a8454583c245422a1c5fb0bf22482052c347014914fe37d873f1da114ae2fe81ea80b30ec41d7805900650b462c082d08a23184c3028f66862b0c5476f446788ce0ffa171c7ef05c50c9e09b83ed17950416082832685cf1cbc3dd82e70811119e8678f22847b119c11e44f991f6129449344f59c9a088c7db44eb8aca15b42e944cf81d23562229c4cf08a5139e27387b509ce12843c94447888e338a273c4a3094a1e2a21bc437171513862e88ed689ab13cc33444cf834206945f944c3871e41da16ec5670ade174a036c2dd00da320a244c6270c56051c8194467834206945f740f9a19603e47c6426388ce33e211fc263047d119e67b841f08422f6a229cc4903563022223cce1099a31fa221cc6f193d10ee2ee85e50c690c4618881e288730eac1ff435186a20ffa1a5c0b106950df61be8d18886f06940d38b76886b17ec2fc85fd113110461c9838d06890fee15c826684c3006413043e38c063dca198c33107c509866a2826087870f0c68543eb8d7a1e5a1dac0b113bd098633483b50ece09844a2411b85f2046a1f1cd071922134468143c787f60fd40424331878e13342678d0084c3098419884c71a150f6e103851086630984263833087ab08940194261898e09821d1c2db07450b76191832118e909861da82dd0e9209841ed8749005a121c1f18225211e163431f83d50ba2095c3f585cb0ba202cc20090490106146427a862b0c4e07521eac3d5088e32ba1f1c25f0c4e10321edc197032a3bfc7e5801284c3089401680290b1a18fc244848d211235d41438e5f0b761784767826085bb0eac2c6863f0e9202d411282dc87ab13342678d2287773b5c73343b587760ed41dd84bf064a32ca198cd2b196613441988d270ba2338a1ddc66904ce0eec3208dbd044e0f543718ec687ab172474043d188ae2eb21ddc3bb12a90f1e64784cb19190f0e64984cd1a110eee4a283bb076a24ec1dd8669061224c4440841120fa252c2fc85831be6246a1ddc499094624721dac4c31a150d8648c83e3120d098604482611f0d0a1e2de828686bb0d7425184a512cd0d764bf84a113750d2e77089808673082c10181fd19750bf60148e1501750b761ea85bd0af10b1e00083bb076a280215cc001068e02d401c42878b8a15e2142c34b106e126441d4263834a069c5bc4261899e26ba124c00107060ddc589414f8f621f5c1a4878e8087053c343804283f7275c1a48976829f053c32e80190085053e189814e83eb2b541998ae4829f018c4a08063060e053c49241a9850a0a1c04240438626010c32e81a900c625020d4c313063e010c03181a90cba24920d4c0430cba018c183814f88aa2544251890280870c4c021892880e7161c25283e30f91010e039866106262514189814f0c7e01cc1838455036606a402184a3119d010e22a8983133212841f184d50e061b5c34f89e510ce010c28c85a503ea08ea0d4c073029e110c418414f862624a418f8307128a053c22a890312a9053e251854882631254379411b85ee021206ac40f1bc63de2069cd951ef1023e2a3831080e70c7c334406380c61a1c03980630482023c2b8856100020d1c7e485430a0e14242d784631c1e034c82c82670261034e0bd90dd096d018e18f8062817303746f48260813b069c1b040638b5e018c33484bd078615b48924063817201cc45c808f096e099c04e8439086e10d4262863d0c5218c431686551af23a7c03180d301ba394c77f83eb0572064a069c0d50fb60d72031cd6904920c4c7ff8062813b02e413384b70a8607ec03988b91ad2027205cc08f1d3202e403988b9011e16bc06986690c7a16ac0d4814f04c6046c0c942638172034c2d7866903f716ac892414f8b5e118c334863d011e05dc0a782fc8353062416383d081a7023c03985af1dae37641248e81048e0c6418986150aea15b41d483d1216218147ff877b10d102e6039818702f6118c23280b901a601441f940d38b5e19a42d5861b01a6195a06ac5ab03f608b410882748173063c0c6817b00e6061c2498d6901a616bc03982410c5a1e8c23286690c3618f43188629011e09dc18389c70cae1fb41ec845301aa03fc16e80b910c215fc131873d0e160ce42db40b9836602e2058c0b103520f9c4ad43c38826437a1b0c1a11705023e2d7807307323e92044ccb3187a068c5d740738b5e022403985610be215c4842864f0cd2023c10484bd21bd023e044817b011216bc03985f10be606341b08107011d0d8603985af011215a432786690bce10e432b42099f9212da047c3990ae6101c047854481630fa40d440738c5a02c2009c0730f9e004a099c31905a502c6044818708ce02c4044818f02f60634318864f026610e427a413382660f6c21a84bd041212dc4db8975034a0ecc2d9820b185a248c5f789b106c10e9e87b875486c30df406640b18112061c23380890b5e0d842a683c3078e02240bd86290c7a02c4361843308760d141d34127824e))) (q (ReplayFast.packedGroup 6 0x5cc37140158032005c0cb800b002e00041a382bf003215c42b083d71b9a013c00a40178032002c0278561031213cc6e683fb152a29f4056801703390066005818d03161ad200acd910b2a1a1c133400f95561344554400b80021a7c0058019008218bc0258a931462199454a8a9b0702005401a8633062e27cc5428a13142e0804062800e802b00045498381066a293c00a80ef151d012e020801900161a7c027804b033601042b0804f0d3e002c00c804b09e602343178001007a0d1c2f385f10bda141c284850d0bbe00d419a80150d320ddc054821903aa291c12182a51b060ae47fa80ed0cea1a3c05340a9809e002c02080a90ba20ae41ff40a9809e002c00c80410d3e1b2c025c6870c5e05dc049808d0095024e00083470bce17c42f685070bbe086415e81d4809700041a385710ac20f5c317804b0da617441ff404b800200f4284850d054a0be41788d831bc2384419a804b002a0ddc33a8d390d1e1bb404980a7814e139c1e740a780022c7c522810f14c1024e0008507029e1a44157814104ce2c7a020c019001605e4284850d02f60104075821d0ba20a3429d8a471b0615a42b9907904e9010600c817b0081006600c81950d0e00646e6804f014e024c1fd8a94814f091c0c94093814e00643178dcd00161a7c0278001068e142c0c9824d0126147c13384cd076602bc5218a7b16423c3c01b8f0b1615024e0468001068e141c58f8a4514fa2b4c5948381084603c42f2915f0f66218a00cc00b012606441e5800b009e0062049c00b0d3e013c00083470a0e14240c780a902aa09041728e110ba20ffc1d98169012619942a987dd1365024e0468001007a0d1c34c83770cea355434786e513da024c4f840a9831e002c34f804f01c600641d9862f0a12143436982a505e20af46c18e1102d2000401e869906ee19d434080a900020d1c4fa86e513da27fc0e18a0a81c7023454380cf13e5029e005869f009e06c407183ed0326029c2ef8e96814f03946e6808d00020d1c28482670e4a15ac0578037028e18cc11080a702d2000401e869906ee3bcc20f8df682530ff400040e3809e002c071819100320ecc31781b1011a1a7c09480eb04820b942e88d671c221f541bb8d5504e506c630f80008253038c0d881908033006432e83fe81c71a1c027818f0baa15cc2f9830310f2357c12181290e11002e0278001068e0dfc00580871f82038c076866f058e258420f8425148503b60008507029e0abc2b081770d9e13cc07682670d5e2c7a071c00b1b9a00041a38087009e0fb40ca8011863e099a005c00b009e00041a385710ac200447f8817907a61a1c09240418ae6158422440118016013c00083470ae2141c2b0850d0a1605e41e9814f0e6220fa005c00b043a00440c8824301c617cc0c8862f00020d1c284850b0c120b64029814700821b446b0839f0c8e0dca008c2e10c5e002c10e8241031e0b9470883410022051c1a08ff10d3e14242858a9d06fe000401e8347073e1a6442f86508023090431782e51c220dfc34f8001007a004402586518cea1a040009015205a29e21a0cff313e50b86005804f0ae617cc17083030baa06441218d5f0d0e21e2170c62f00160dfc34f8241031e19ec1728650801718bc43e804f00020d1c2b985090a16002c7f882e1032219e436582190d0e02cc6dd8669096e010425e83408cf30b840c882d98be617c416c42e1831e06c618c86d2820f068457a400b820e002c094c5730be60c0c31985690d96291c1368812801718bc08386331fea013c43e87d5028e035c1bf869f031e002c170842b0cf204a2083c5f10be6041c37981b103211c2600085730a0e36ec056814f006d1bce0c7800b065626da06bc08d1522035c54346e382e214ea369c5730ac23ec412c46bd8002141c3c687ad06921efa16cc10703630b640d8437786ee000235dca3915c23fa453846b59fba14ea357ce0514891a460008b250d222ca230fca9314623fa453445d580022bc451d8fe914e50ff656883fd146d07fe54281ff1511080e2b98258827f187c2ea8203154102ae09f80ab1525013e32f801880170dfc0008a931522002c5184049809e012450f46ad86323f421bfc00106fe0e0458a4691883e269a172c5e70bda015434e863305c9194600083472016384432886908d3f4084815467b800202343fa8a931522002e00589f28ca30134000803d0cea19ec34086ad03ce19440068aa912e227d2348c00113ee2afc55e800b14690b86000803d0cea43443408b1514f60b84501467985e60bc438b466f80022c7c58b8a4500162812332c001068e19ba2caca9514fa06760ce8a608a4f0f2c6b24141800200f452d8381002234e437689a70b2a149a09fc141027e2a2230fc5d5158d012e026804b14a517967fa820b04061aec5238ab08b2b108c7f544658c82089c2e38578870b0e144ca8bfe889b16fc11b444b8bc63e741624385834a06845f6437786ee0e045854379870e0e141bc406380c600121e2c0bb0d85071e0e38dbe827304e409e83c48273321c09c8bcc86db165468443278896113430f836c826f04dc19343ed8002291453e8fe9163d0c9e1f68327026a2ed21c1c5e508ca34941c18d108bcb0e142f2461d84ca24a22f2c37f070e345a2f0c24f215d11961c083891a29118e232846301090f661a783d8849f) (q (ReplayFast.packedGroup 6 0x35e00086c481ab000486340cd80024482062c00120e102e600090ce816f000484440af800209a2055c0010c71024600080908153000478a40a780020aca04ec0010569024e00080fe811b000476040878002395203fc0011ee5013e00080fa809700046394049800215e2022c0010bed010e2d29108805700ac01883af0d9901061d38636807b02dc75b4039800202e201bc8c9195d00d600083a2803b09944d04019813a31240d68b8e802f125406a400b8c7e002a00ac65b0a9900462f48100801f12c4022400b895a0b7a004c2850675001e1bd80ee800712bc26240018006000427e800a8003001c001845d000e162c02b8053000600041a384f709fe13b404380088017001c22e800280133eb435e40078012000c2ed80068013000c00380e90012002c3758f2b0889002e0048003099e001a004c00709fe000a003c003002a004400480070d4623d2003c0150006002c008801d0012003c1578001068e021c003856109e60f2413385f3059600041a3850715e62b8c5948aad22be0a9c43d88ac8023005400780070ac213cc00482af00020d1c0438010802b000c27e800b800e000c00486eb002a002c06c401184ce004200ac5610dd6000c2b985f3002a35dc7e88256802b15cc2b0884480232bcc571832d15a5003e0048007000617cc0c081851aee2aba004c0070006054400782af001200041a380870ac213cc027826715e60c8c569400f8006054427b8dd9000e15840018573030a096a003c0070022000c0a984fd1aa606ea003c0030bce177c003800f0c6a054427f8f60801f000c00380e90736107429184ff080d001e001817f000e003c00181870d0e00041a380870482141c0c182af009e099c58f8b29162e2814522915f076e108c4b1400f800e0364001800b810200260278dd8800f15cc2b080090bce177c31a8093000d0026001817f001218bc2f986ad059d00267e885730ac2001e12c81830007000c00385d915120c84545400380020d1c0078015006e0054284850b00060044899800b0012090400781890c6218b41668249009e00643438016803305cc0008a95162e2b8c1068a0514fa04f41db80cc802b002c0078001068e00541238038802b003c284850b00060044899800b00120904000803d0c6218b4027914d0d0e0abc1338a95155a04e4594808d07b616bc03186688017000c008801500160e647ab80190006002c1cc8015001e00448a68469029201043308035079d01060018011002a002c1cc800f08d205248a68d53006a257a01bc189007100d60008347007205dc05780368033003c00186310fb1005e0b985248017002c0018631001e1f642b085690ba600041a38087002a00443438669000a0d7401a89ac802b000c2728a97000618c427281f4801f0634007401188c2010a007c003001e13bc1cc80110ba23e92008c003001e13bc021862d00223cec00083470bce17c42f685070bbe0c640ea400f80020d1c2b885610006001c278800f11ea005c02180050cba3f2400a8019036600d6000850703f500660d989ac802b17cc1678014802f000c27880430c9e00041a385710be215840bd84c70031003e0018007001613c402185690a0e15842e9800f002204cc00b40198922082200bc003000a17cc77c846c802315840c78202801f15842b4800b0ba60d64001400b8c5a000a003c631000700041a385070ac21434285804f00161bac001800700220064222801709e6021c7e0814f0e62003a00cc5f300fe086c16590b6802f001c0ba80028023001c0b98002800f002c37580070022005c7e0815522c9005e00580110dd617cc6bb8fd1000605e429d4011800e000c00586eb009e05ec0088fc0800f002c375804f000215cc2f98507000e35dc7e88dfb1146225c1a4871b1111001e001800b009e05ec375800700231114291839b1e59001e00083470a0e0dfc04380ed029e19bc3b982c71201000e027800b0dd6000c00385090a0e148c15c83ea800f000c6e6800b009e00041a38561010e001c279800f84ce2a54571832f15e5001e003804f00063734343886907f60c646c88594800f002c8b2800b0dd615cc2b086ad04b2013c0018fc100020d1c0438dcd031200441f6400380161bac2b98561000e000c0aa852704b50026024869d01e9000e0058003000e00240c586eb0b9a3eec55781150dea1a7400785d903fd003e00586eb001203641c885cd1f76000c003818b155e045437a869d01ea0dfc0558001001e2a444f980d12005003e00580070bb10026003800b22c9001e0c680038926002c3758003000e149c0c840078016459400586eb0b9a09dc2f98d771fa237ec2b983030a6a02ac02786870012001c3328874800f0dfc000803d011a3fb457a800f01e2042c349868f0d52001c1028e20800f001c33a40098a0e142445188a5112e229c45485ff1325000e00586eb0ae61584001844502aa149c10d82588007002c375804f00020d1c2b885f30ac2063c1e986ad059e000c2e68009020e00565488faf0b9d0026005800103620ca435d4003801602ac00080d7027e00241a0801515221994001401580020d1c00a8fed15ea003c7f190250d261a1480b4009801606c409480d706fe00041a3811f066628e45708fe30846002200ac13f06fe00041a38fed15ea00242118355072d002e0058fdd002a) (ReplayFast.packedGroup 6 0x132405584af012a274a055c31f0b2e135204ac0950cb2254a04ac095092a0c7c32c86031d120c540ab89811c961c1437f8d4d132d025618f859709e60c7c4928227012a0c0c14c88d6812b12d403483a50926055c23887050dfe35344c2406992d60086010865912d10086166861111f6008404a8885015620d40348eb0812b0b1c165895d1e421cf438a88c1106a1f1404a896503ca167c4ab402185961324163857f0c860ae413382cf0c961cd4382802102ae20d476a88c0859f0c1c84588c085970b2c166c65f04050b2e32c8957058e0f9c41a81b312d215fc16582b907be1b042fe830711f6361444242cba1b620d2142c30f05090b1e4b3865d12d50af624b83a507d216d215cc2b7123905a61118168856f0c4c84588d084df09bc00742b580a2021a114c04f1b15000e0018228823b000c08e400f8006003a09fc003027d070e00181c28283000c0a0404180060102015c00300550ace00185e0849f000c12742af8006118a08dc003023509860018260854f000c1e341a9800606a214fc00307e506e600181b881f7000c07d409b8006026a149c0030aa90a36001840c83b7000c0ed40d78006035a143c0030ed50a16001876684e7000c28e426f80060e72134c0030ebd097e001875c849b000c3ab424b80061c1a124c0030ea5090e001824a8377000c12f416980061d2a0b3c0030e910216001874480df000c3a1406b80061cc2034c0030e59017600186f080af000c377405580061b9a029c0030db9014600186d48067000c3664025800600ca011c003010900862378471074a07ca00fc3e70f91005e2d180488007017400f800300aa014400b85d10b7a18343ac401f8cbe197400bc069000601bc2034003802e0174001845d00a2014c21f86c308f21312001c05d002e000c23584bd0cba007c00280210f4209341f284e2804301ac03481bb00a2014c3618479047e0144029824d099610da00fc06b00d206ec30c80570042007c011802500a21f7c3f987a5049206cc1af8169035e2e1a001c00300ba01ac034865d0376059c121806b00d206ec2bf805100a61b0c0ab879d0f42251c3cc424380d601a40dd8167049a15fc12183e70409059e010801f00a2014c3618ecb02cd090e3e383e70f95081634b82028007081432c805d0006005a102c20500ba1fec3f18243049b01ac034805100a606ec0db424387ce1ea2102c6610cba2012001c003087d05a602984fb1805017632f8242802f005c32f8017049a0144029805d0f521e8422e80130eea058c3ce8499011205a43b4405d802e017403580690376116202ec76d217a1d3200bc7ab0486005c3f4842b00d6015c028806f08d20f443de40178486093402e88050f561fa43e18499040a11543de85fb0d36005c26987f1068e144a02ec24d100a1ef43d5805700a209a42518d210fa6009403784ad06a641cc037806b099211a402b805100a601740c08175002509a612187e8849b198c330824d0cb21eaa126c05700aa19643f487ff07ce1d6412687f719aa346c1af85210f8634a43168204849b184c29942498f8216843e5424384ca1ef211bc58722263d52114c6070e86011208ec599009208a41da40718476002c038882f21ca22ea038c249001624bc11b890700e221e4308811d123206cc1218951000a093426d8d230e06195412dc6db05a21c9c3be424d925e115c4934249801624bc11b890700e221e448c83ff0487090c123ce0b124d090e38186db0e4e1df44178e0d117508de00580b9105d04761f08e9906c101c60058265124d002e35f830910e6002c08e807110f209940ce4071894a35343808dc121ce0672005c3090eb60c1c05a8e9900e20fdc1f0823710f206cc005887b10ea128c463407180e2090c1128770848702e405a8e9907f236ec7548f9084771afc4aa42378b820e3a038ce991e2e0e4c05a8f2f1f4a164403842359c82127c29f420f87560a7c7c141b7908206944a7415b832a0664070c0e10375024e049843d1d3500fe2c3803e81fb03f4436414f8842080a007c31305fe003c073c2a102b6236a007cd3f016a0c4c1138efb001e083c6cf871b1b7a085c2cc815f01ce00cc860834f1cc20f4c2f18350801f0c4c1078d9f044e1c6c6de8217016a003c25881b7056e065c1a7814e81cf056c0af80e7006617041ec40e7841e3b5c146811901ce3e3c0c8834f11d90886282888c843b26a444e830903d5086e1b1895a841b161c21a864c80bb01745f284231759024e0498d968413013c7a2851a840b014c71540358bd600d4736420391a63b2448f41ff8c2a03520fdc729095e159c2bd41f5829214020f9c8fd1d92230a0a0c1d70281070e11483d4836339bc1ca41078c2e181c0838f58835b3a0c3d3419d861221d20c6c309110d062605b8e311b1d05ce30285470b2614c20a4c65f029105a684f817b06ad0556187864482a70c2443f414f82b623b20a4c61d04ca2364753884e827f0c3c09f41418c2a1c74055413f8c0e0a4c055871f0816157209ec42d19fd0006000844c82730004232413380021522094c00108cd048e0008488823f0004143410f80023e3207cc00101f1042e00083e2820f00048194101800208da07fc001047503ee000845a81eb000413740f3800207ca077c001024503b6000823481d7000416d40e3800203ca06cc0011a5d)))) (q (q (ReplayFast.packedGroup 6 0x53485b40178c7a005a098cc27035e2e82003cbdf1a0e309c67e8263000d049609281c282570e7c0dc40cf88ea00ca064c0cf01922d62067cb99019e2cca092c4190689034631f80d0814b18fc052400b8c86002a08ec5ef0239044e121800e81db03b427a4111832204940cd410b985206ac628404d80aa05ac12a403b837a00ec0fe804d0192042c29e86b70d661a9c35881d30a7207a2085c207019214f413e41098c822512078c6110151023e04789b481a3104c7ba80ef089d02ae30a9168807f10843554015807e199c00a40958506088c87d4015802a0254007891a812b0344047803f0156005404a8e0081a3198401f40ab893a125433089e0812b1bec39f80950d8e003c4aa4095801e08ea01fc039011e00fc4a9857d12aa08ec1b1891a811f24a401fc00f002b00fc0348929002a023c14c860108d600e44df8ecd0439023e46c803f802a103c04783a5093600e401f8227062602ac70083490df2025436b8e2f043e16344f440ab807226640478015081e126c04a8718807f023c00a803912aa02ac3c18787007d02561a486010a1e1be437b86fb0e1a1b8439f8eaf08520ab4106408b807226fa01fc49b069216141d286010612193401f873d0e761c3436b86e11d5e0f048358095039e022c1c380d1134502ae00a8601015600e44df830901e103ce189908c81e301a44948d3f02ae07aa055c231011d026601c8982811f00e400a89830b060c2410d4015911a00540474095881e126c1a4867f0276109a00ac585113a126c1a483a50ec21d9438c82311cb61dfc37c86f70df6081c1c486d70dc21cfc1de8ed30cfe034409d86750d4a025428180151d0e22c204ac1bf03a1023e446889d11560f3444a407b82ae023a039c23302be0c0201ec073007a42f432c88ba807b01cc01e865d0cb2254201ec65300f601cc2d5803d097a1964497891904b61c0c123403d8cb201ec1f4858100e616ac49c8497123206cc336859d0e06169c36d8277007a389a03dc0730cbe19644a140738cbe01cc32e89411222080c2c390e7094e253439e893d0dae1c2c302821f217e0d1c2b740738cba197c1d987e107fe01cc0d984a51a4e161c3e484d919520c24380816f030206146e085d718ae2f9c5b090e7011603c40ac86a1022101ce1d9865f0fc2129403984bd013219b4055890e80e701ec48684a500f6190c2d5863d0366026403988c7012902c61f4866d0157175c38040a5882643dc001407b80f6129432180a5013206cc6a6912700e61c0c38080710db6370439390e70efa151449040a5814a439c48540a58cba01ec252873f08a2029448a8924814b1cfc228807b094a0fa4336407b8cbe244432f865d128218442d5820321ce1cf436d807a813312942c38d4d0e0237042eb8f55057102560388169125501ee168914b052d01d64188821012a01d403d882680eb19744168099104a2084411865f00ea20a2050c9350946135a04cc821012a197441683e70992208c2ce8413097a3e0c40f83ff0942026418e90dd100e159432c8071105e1a244a682370a6a0294415409989420f9c69384af02ea20bc5f385fb1c86108c11b40958cbe20a203dc65d105a0f9c19b882280eb042432c882e80bb1b0c00c844101d500e618f809500ba40c42cb860b0966196401c818100ea062c111825d058216bc1ff80b111e101d602e85970c1600e40ba8eab059501be1128cea8073017418f8039059207840e68d77012a16bc2cb860b0966196418d903100de01a44be897312f617fc4ad834b0b3a04c428a84550f9901be02e803902aa19644948597063e017418d860b0966196401c8155059207340f0894500de273c757870f0db245044c5406f839a026201cc31f00ba196475f831b007207340f0806f00f601d449488e101331dfc4a5407b844e39a40af814080eb01748188659063e3afc465406f8b2e017430584b30c6200e40f082c50cb20c6c81882a5012a16bc18f86430c760ffc25f80b117ce3414691813b00de044c34a86b9061501be25f84231a261cac08740398cb2165c02e860b09660c6c18f863b1abe0264148863105f201d4111825704ba0a7c056818502f201bc05084bf007201ea050c365098a35fa03ac05d00ea0b2a02ec65900b9023e7598471074a01a203dc12b00250176050904b00ba0284007808f012a16bc33180ab063e18ec03282c5010601ec10b84090bba06141a589c2811f02542d78663014202ac113831f0b2e09740bc831480bb028407380950b5e0c7c2cb858f01e6042c7c582991a7e34dc0af81d9004a017419e804b011e16b2079c0a1001e05cc07988ca82e7163c25988e681e702541f481e50b1e124c079889d081e19c471f40f3814202541f481e50b1e12cc2d7800f03f60c7c1ff84c51a0a03cc67782a917ce06040e440f3814207ec2c784b3098a003c04a85af07fe0fa40ef863b0c4e18c431780f31cee05cc6918e57186a2f9c13c9041057a346c37c8719000d079605081fb11c202840fd8f8b10b1028632c8663014202542d780ab095e24ea050c1e50cb2198c16782d9063e165c27984930596196404a891b07d20e942ce8f7901421be216cc65912510b3e04a85af015612d448442cb8cb220c20f2c659125209944a240a18e161b5c2c083bf0b72028413b8eb8812b198c04a86610cb2277a04ac6610cb2) (q (ReplayFast.packedGroup 6 0x1214087802102a205ac82d8dd91ab2377403e807905aa42e41b880c9005a00ac1bc8053035e0154612402b984606bc5cf402181b2066c77f80211e7a104412f872e8043066c0db8131086e03d40264013807218ac31f801d0cbe00cc038801308f211d4077810f004201e46ac838480430bd416a83851bb20fbc1358074802700e400e803300e218fc313862b004242f400980eb008205bc72f83948027007401082f5000e004c0c2865f1bb20952009c47d08260074010862b0c4e18fc11481911336048c00940218c56189c01980210c62007432f801900f2356401c84ad05ce18fc114807106da1f9410140238c7e10642d84021895a001c019863f0c4e18ac31780210e5e414c3e881588043007485e80390c5e18ac003801d0cbe008431884ad208212a4313863f045200cc0388123072a3bac72f8190804305bc015905300fa356200ec0390c56189c31f8229003205243348007003a06640ca84ed02a2122c24682490bea15942bb81cb04ae084c81a80451b35007601c8019029219a4003803300e218fc3158631029a007403e872f0206048c010819b0046120c2748e51021e0b54418826b04721c6c11f81b7086e242402684210aa20f944de404d8f6e1c42011c07d049238540d8402189da092470a8830803b001c0268039029a00640a4819b0072006433480330c7e18c400e810f090607d40728057117900760198161003a097c45e401d8fa202cc02b4007807200cc00c863f0c4e18ac3178219003a02a400386690292058401081c5058a112c161825f02ce164c17a834d09da08246e18022804300e400e8019000e0524313863f0c5600cc08780d509061ebc39c88bc800f189c31f862b003a02a4019800708fa11e408782c301d642f401c847900e205840b780c10729001e313863f0c5600740548f45003a18fc0198007090a01fa003c0390c5618c400e865f006601c431f8627211e059c3d781c5021e035424381230f72024426781511ab203844e5807d0e660dac1318007027a008410184a5133d02460cd80b31ca20e5200ec0190c4e18ac048801d018a026c25d80d9832a05440ad40c58c7e013c7a2409b807219a42768194803b0244313862f1b0e122c24681050ada07042978d33013600e400c8669006601c431f8631024604f400e409b9ba6024601c80910032052401980710c7e44fc091810a812300e400c8149006618fc23b807f8caa03b403a403382c63b7a016c02d184a04bc5ee402d826a172200cc039003200b4333863f0c5637240198071012218ac318865d0cce16fc2e380331b920bd431f8627018a01fc16b825f01360ebc06c409b9b920e54418847903520984040c36501a101fe31f862b0c62043c0df847d04c100ce14c807f1ed6350420c809a803300e401680190c5e0b748418071006618ac32e8667210618fc04083ef01230e14077814e8103379c41840559772303c60c8c11027616da029cb95173216dc5cb40338072199c01680190c5e0b74841807105ea058401980e1098500ce313863f0c5602a4333865d0c6200cc130833101a2104c34687211b1203e413182028067197431782dd210618fc23e810f05aa3714418402d8032199c32e86310c5e00b4019816305ba0c02025c38707120df2019c72f1cce16fc09c8055028e00cc134847700a500ce1d7847f090a121c1938260805b006431780430cba20c200cc0190b8a16f4016865d009622f200cc0190ba218fc313862b0c6218bc179805701ca00cc0ff80d108260b5470e8d890a32075412a40338072006402b80e901be039417a82f3054e199c32e863f0c5618c4130803300fe03ac03880390cce18fc07c8111072900ce20d847d223900b600c86670cba18fc315863107560ebc1d8840101d201e412f810f037e11ec13040198c56189c333865d0c620e3406884c7007218c43158627010219a41fa863f072614641c6836f010616f42e885af0c5e006416282d306220754874802d044a0464038811f21e611ec871826304060b1c6858cff094a214a00cc63f0b8a16f42e88019006600642e8825480330e4c1c685d10c4e18ac00c863f138a43ec0e781248033020404182fb00fa060c0c7817702ce0bf400c40338122095c1128f1d02ce05e4019414f98a20684649414b829605f46ec90f2820b0d0c20d814e802f391c71886e907fe005c117863f023d005e7238e310dd20ffc262822f0b8a005a07bc1970336041407b40c58b7e171c06241e1894a06cc26c873721cd07660eb866a831712541f382ec807b00f445e406d80da0ca40c541d3837a240206bc3b1075e035a0e8c47b051900f6409803d116501162bb856d07620ebc87a825f00b2106c02241b9897a06e2081cf710972040c0df41c9848a3db40f78720812f072404b8c9708422f1a0e7c02d004e02a401941ab835606bc0d28c4d1736416c63e40fd81c603f2081c5f50536040c12641c9812e107c2128bca81fb0a3c33384ab09723dbc7b880fd201a1e446f041bf8c4603520dec03d00e906e630d908f014906b62d58da0831701b4192832b19ad0606132806882eb127403441738c0e0ac402241698a96020403e85a90aae0acc1b381ef004903de07b809c829f0ec401240f58996053a057c22f01ea02bc1384159835a0d6a047c56322aa023a0aac4fd1e7105260a48668829b) (ReplayFast.packedGroup 6 0x3a12001c3690ff90006009801b0c6218ac313800100060184018865d097a007405a83ff1dfe34c401e87e1036d00c618c8261006207fc0cd8195052a02cc03580810235018600d8475000218fc07c800300260c642568061015a02cc315803d08f209ea00dc00300020bc431f86270c5618c4317807d00fe07440e7808f0266006c23e84528037189c000863f00fa01fc0e88319014e12440bc801a811f18fc0ff81b5082600d203fc2f705f20c640b38f4f03ae357c6e981710037006c892407d8026000c00086270c620c6403e908f014a098203ec0010026189c698804d0c7e0744027c0b7106100f631f80ee806318fc15f804f013a104c130401d8c7e34d407b82bf02e6120c0c9401380020bc432f8d311179000e00986270002000c14683ab03b642cc24384810836104c1d881d1006237946998169050a0072018c4ff05ee18c4317812a8027189c0008003051a12042b682f90c5e376426784eb224a0132001c0010026000c01882f901c2376417b8f4f03ae19ac01e817f04a900f618c819880630004009800305f20bdc7a784ed03b21232001c627000200c431f8029000611f423a907f030e00f2009c00105f218fc313801309ee03846ec83ef030e05bc12a8d1d019e029a01ec00105e239ac01e401380020be4313801309da059a009c63f01c2376418c82550582004c053407189020a3201cc039011d019e01c80aa80c300e4088405d8072455202cc0390475015e01c807080ab00e427c400980720022029c03904cd013601c8668809700e4408404580722462020c039127100fe01c884c807700e447240378072250a019c03910c100b601c8846805700e44aa4023807223ca010c03912a1006601c89d4802f00e425b4011807220ea006c039120d001e01c89268003000418980068003001c31f86270c5608a400c82f505e6003400b81671e9e089408780d5024600443d781ed003a05dc0b684870002397c318823f006e14b4418865f224a03d42af81b70252071a00ecdd31061005e31f86270c56061c0bd804108a6104c091400d8072006417a862b0c4e18fc3188007045218bc077800d030e12ac0bd84ad031e11d402e801700c2043c14d82d5003a02fc06e802102920b7426390fb01a2410422540218c5618fc0778017047a19743f0401d8072441401085ab02910036315863f01de006417a8627000e08a40068183016605dc02e802b1bd2123a006c62b0c7e03bc00c82f50c4e001c114800d05aa043c20d84190902120c00981c30326070427680011bb20fbc26782bb0fc20a8a006c62b0c7e03bc00c80070c4e0ba414d829d003a00842d5800c803b18ac313863f0c62001c114801901de0ba42fa801d0326121409b862f106206d432a90b91cbe040407f823f021a032c21b82ab0672008c016837506f60e241b88ba6805b237c69c86730d2619f401681a5007e2d92016cb6d07ba2dba011c1af034e2fdc605803b17f1007631f816d09da123c06b8286801b00e400c862b0c7e03bc31382e9053a0a6c2fa8631000e08a43178621220a01640108669091e157c147820f09da13a409b800d00ae39446788375047e237c06381b704821e8c00e8c5f004600b421840238402081c5c981a31819007601c86690f02132469c80670cea1bb436f8681067e10c48ba8023003a117c21b40238a6e1df200ec03907e2129c4a8400d80724414334878109d213b4264822300fa030c140837104b20b14287801d001a32941bc804b0d91007600e820b1ada07f40d28c16803b00cc00e8023005b0ee4484402396ae08045af401d82ba31ea006c8e9026e019c33a86730dfa1a0433e801d004615040168d550146003401983b903ce3332019c1ab183900b65ab852116b5008e6728b5f067e337a00ec039026e23a4359801d004630ea00ec03911d204dc03386fd0a8216cc00e8023a2aa37da00ec443034a30c200cc62b0c4e18fc0038229004600742fa84130836048c0e1802d0032004c0358187005500b63158627003a18fc20981230e5e01e41148151005a11f42418e510c6208fc01b852d117a197c32e8407006500b60a8863f003a104c091862b0c4e08a4015c6c308a611d4129401d800e01e4318862b0c4e18fc317810f03ee00ac0a8814704f61cbc00e844b03ee008c31f822901523e840e1802d214616ac45e402d82f605dc0a3815117a601e405d823f005a271424284e1006e14b40fa803381ea06da016c14711be054411f812d1e2e18fc00083bb221e04340658383036e0ce433b80328057001c317862b0c4e1cbc318863f021e007478b822908962f4c0fb802300f2033481a82fb1cce07e401590df005a02a40bb847902da070c09b90fb1ca2100c46f80cb070619dc11f810d036e00ce34186b7067e10c42d9827c805b123c0c3818f078a088c26f8258805727146f4818302ee1b0a010c63f04460164080826c803b008c31f905306a60b0c0548e928003000487d40198f1240d40e540138832106c0e1806b020a059c01280ad0326027c27683ee800f001c00e865f002605446ec80e104a9004e01c80130032423c31586270c7e08a400e865f000e00cc03886310c5e0f0c101826320a61cbc1c590bd095218c4091813d10a1006601c862b003a18fc07784bd0026189c114865f000e00cc03880190c6218bc06c81610906))) (q (q (ReplayFast.packedGroup 6 0x114c006804d001600fc012803301b6006c05f80af21d9002e06d8d5902aa17ac7c0800b1179003606d815509fe38c46ac804d007610ec03080be8017004c18240098626012c024822702be058c00c800d001236f403681790016014c26280bd0111002e320800b0c4a01644b784330c520232005c227001201b40b8817900ee36f400681630096012402980170106077c10c835b098a002c027401782be002403b800d1b7a00b40a080e70c823b1c014805b00c9002e679833300ad0026113801901ce190401f80090016005c76380298bc600a2016c04b009200c200bc2af12dd002e0068163005a044c0058d69009601240298017098a0222006c227003201240068e251ab2055401f802e807b002c039806300de0b4a018c03104c1008e02e8928804306f403a80b900090076043802309820eb41d48051007a097c087801c800716bc001401980320082021c043004100e62d7803880ef03cc010405d8b5e0172039c095004101c60c4802080df1624010406da1e60082035c1dd0041019e149802080c744140104061816e008202fcd8f0041016e2a78020809b16bc026404b8cba0082024c667004100fe2e680208077172c01040338b860082016c5bf004100962dd802080231694010400d8b1a0082005c28300410026144802080070c4c32f861100420bfc76f8157044e393c8458e950542450c016865700be0024019800d0982220c0058e5304fe0a0413a8073055e084401281c9049e000c317814511e1003601980210cbe3b7c0ab8e4f2116450c3208611005a017c32b8009002206cc01d8079001a35640058e5304a206da01dc6110cae3a542fa85e32116393c11382ff0cbe13040058e5304fe0a0413a82af042218d42888529049e078c17581450286016a019c65f1c9e422c8a1802d00be0ffa008d08b2286197c46e865f1dbe055c727908b228600b402f803b0cbe000429588c48013002401f80110066215441c80010a55004640c81b3009200441f484051b9501260248814807f203c025880d00922022016c0210b5600fc0d9802d00962034405857f0002126400f403f8b56197c40d402d8b5620642d5802100c200b40c5803e80c344bc40b405f85fe3a5415080fa80b318a40494057888e080c1318097065e2f52011c22b004500d632f84dc803b188c00e4003882a000a014c5f50069008e01490f48043008446b8ec9124a0086010805708da008c02c895300be058c4e940599d9224dc86d807480473b2449640218042008c00080d300b211b202fc9531daa219202ccec9122d015e01180550041008e13289411d92238a010c0231d92008202ac00100bd013e2628cb280173e140d6905b1ca201e403640018002393c005402f8bd63b1a005c0011d8e00040058309053221ba00cc28b1bf9002e32e830900020064764802f10d600bc000800f0032002a024c4990161002e005830900a60124027818d113e0fa40f0404f8016014c0248309009e1414445404f8016014c02483090b9e0852024c00b00020c2415b80690162226a00cc65f005e002c0008309001e0064110889c805f393c000400ba2860006000802f0016181c183832506460c8441888bd05223afc1788f591e3e10bc7e581f10a861df4027866712a6019c2cd85351b520124494404f85e23afc111804f02960132027cc7505060132024c49d12750006017800b060e18fc00080fd117a0bbc0834001809a18fc000860f0376013a017c65d0cbe00bc00589410366012402a8057000a02144a488c70946249202bc1e1124901564a0892d07c2015400284a5124a135c8734055925a3a6449b8dd512490126017865f1282002c0248055126e015c04289490b06245c34b892480af0014282892480ab0f8474c87e08093012449b81b9095a24940f08004809306cc24c84d90e021564492403d882e014408e402f807a00bc32f820307ce242a017c65f00aa00140058049007a0f84183805707ce24d439a870509463a6405a8599010a244c487802f1a7a09dc1d0855b07a636a47cc85350a6e15d202bce990afe24cc34b891080ab00f432f80768093002c2a18085037a001201ec00b037a00140428543037a00140058307007a01d42cc80b500de18f430380b9044642942d582b5009204541d080552202124c078819880ab09dc2bf873d0e6a1c2c38285b90b3a34f4487403d837a00142bf8307007a1cf43858075214a09dc485859d0b7100f600581bd000a0214490807501720ae489482cc801700f4184815310e615fc0058697033900f632e80588063058c00b402f816a36ec886819f039a0d1c28b400d8c5603ba005c00b10ed0016484865f120200140f9800d036619740188904800b001447f802f0cba2412002c00d0cba24142bf80051b4a240482c80691eaa1cfc22884930fc219b2018c0a100d100be32f8901001a15fc47c816500d100161d5865f03a60eac0d98005005e06f400640058b5e197c308843907561f841d78ca90062001403180a500ae3412018c00108720eac3f08d230062341402b860f037500c60c3817f1a4e2f9c2108054805f15fc2d7865f0c220eac3f0807100ae074c0d987c909460152013c93b0033006472788a080330a9449d800f057225cc00c82650f0a439c4e6873f08a235344c5401d805e009c09082e28037011c0844013845a) (ReplayFast.packedGroup 4 0x14008400b8016001403a400d800a003200dc0d300110056002801a801f000c01f803b0a6a01240048013000e126400a800f222e073418c801d00d602cc033400f8006016c00740158006001c02d8015001f0014007401d85f2045c18c82c8802700140094007800e009a00dc0071179005600380148033001c4984017800e2622009c007005500460038880801f001c4a5400d800e24a2005c003054a017c00380091dfe003c31f84c5008e41e4006868b0015003e001801100e200f2006c0070c7e13140934009800e2514002c003001234fa001c007009a0034000800300ba008c139826f061a009c00289b5046a17e44d08615027d000e003800300450036850804c8007000c026800d000215fc0018641001e0c4c113824b000a009c24f83a50c961cd438280350532185c181815708e6102c3d38038801b000c045800300b90016002800701310016006914300090036009897302ea06040098973002625ec00687350e0a001441e88cb00f63b52009c04b00060012006c0010c9201a2003c04b0006001c32f8013001a004c32f804b000618f403a81bd0b5642f400e8004801b00042bf800d116e06cc25188b50afe007a003c0070027012c0018020800f197c0258003006e000c02280030082000c0c58006801b233410288dc8017)) (q (ReplayFast.packedGroup 1 0x60098001001a001c00d80050012015400b40058006004c0008009001a192439f84510946002c00780050366136403a83e10085002e00a80e30016) (ReplayFast.packedGroup 0 0x18049002600240068055002a001400090eb0031))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24236 : (runProg 6 (evenMask 217) (s24236,get4 s24236 0) p24236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h32 h47 h64 h78 h86 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24236 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4730 u63 63),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z6006,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2078 u103 103),Z7195,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z172 68),(R (R Z5339 u29 29) u63 63),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1211 86),Z6286,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2332,Z7432,Z2332,Z2332⟩,Z3373⟩,⟨⟨(R u65 Z428 65),(R Z5525 u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1497 u95 95),Z6614,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2502,Z7754,Z2502,Z2502⟩,Z3759⟩,⟨⟨(R u78 Z691 78),(R Z5704 u63 63),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1833 4),Z6928,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2756 53),(R Z4414 u29 29)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z5224 u23 23) u29 29) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z6078,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2149,(R Z7245 u47 47),Z2149,Z2149⟩,(R u121 Z3040 121)⟩,⟨⟨Z228,(R Z5396 u63 63),Z228,Z228⟩,⟨(R u121 Z1280 121),Z6358,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2359,Z7470,Z2359,Z2359⟩,Z3441⟩,⟨⟨Z535,(R (R Z5545 u29 29) u106 106),Z535,Z535⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z6678 u47 47),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2623,(R Z7827 u47 47),Z2623,Z2623⟩,Z3826⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R (R Z5760 u63 63) u106 106),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨Z1871,Z6997,Z1871,Z1871⟩,(R u117 Z2833 117),(R Z4528 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5262 u23 23) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1113 86),Z6146,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2228,Z7295,Z2228,Z2228⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z5444 u27 27) u106 106),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1328,Z6434,Z1328,Z1328⟩,⟨(R (R Z2449 u79 79) u103 103),Z7518,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3603⟩,⟨⟨(R u4 Z566 4),(R Z5568 u29 29),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),Z6758,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2690 u60 60),Z3879⟩,⟨⟨(R u65 Z840 65),Z5802,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,Z7070,Z1949,Z1949⟩,Z2895,Z4608⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5296 u23 23),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1158,Z6218,Z1158,Z1158⟩,⟨(R u124 Z2274 124),Z7399,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u68 Z371 68),(R (R Z5487 u27 27) u63 63),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1389 u95 95),Z6514,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2484,(R Z7679 u47 47),Z2484,Z2484⟩,Z3710⟩,⟨⟨(R u78 Z634 78),(R Z5665 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1787,(R Z6871 u47 47),Z1787,Z1787⟩,(R u117 Z2738 117),(R Z4309 u63 63)⟩,⟨⟨(R u86 Z908 86),(R Z5852 u63 63),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2030,(R Z7134 u47 47),Z2030,Z2030⟩,(R u121 Z2933 121),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5196 u23 23),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R Z6020 u47 47),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2082,(R Z7199 u47 47),Z2082,Z2082⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z176 1),Z5356,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1221 86),Z6306,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2342,(R Z7441 u47 47),Z2342,Z2342⟩,Z3380⟩,⟨⟨Z440,(R (R Z5531 u29 29) u63 63),Z440,Z440⟩,⟨(R u32 Z1513 32),Z6630,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7760 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3776⟩,⟨⟨(R u78 Z695 78),(R (R Z5724 u63 63) u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1838 4),Z6940,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2780 117),(R (R Z4420 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5228 u23 23) u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z6092 u47 47),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2161,(R Z7254 u47 47),Z2161,Z2161⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z5401,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1300,Z6378,Z1300,Z1300⟩,⟨Z2376,(R Z7476 u47 47),Z2376,Z2376⟩,Z3493⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5550 u29 29) u63 63) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 (R u31 Z1612 31) 32),Z6694,(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2649,(R Z7840 u47 47),Z2649,Z2649⟩,Z3830⟩,⟨⟨(R u15 Z716 15),(R (R Z5767 u63 63) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1903 117),Z7023,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2845 117),(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5269 u23 23) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1117 86),(R Z6160 u47 47),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2236,(R Z7304 u47 47),Z2236,Z2236⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z5450 u27 27),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1335,Z6454,Z1335,Z1335⟩,⟨Z2454,Z7562,Z2454,Z2454⟩,Z3637⟩,⟨⟨(R u68 Z581 68),(R Z5573 u29 29),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1729,Z6766,Z1729,Z1729⟩,(R u124 Z2697 124),(R Z4206 u23 23)⟩,⟨⟨(R u65 Z851 65),Z5818,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z7076,Z1963,Z1963⟩,Z2901,Z4634⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5317 u27 27) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1174,Z6234,Z1174,Z1174⟩,⟨(R Z2290 u106 106),(R Z7408 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨(R u68 Z378 68),(R Z5494 u27 27),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1393 u95 95),Z6526,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u128 Z2488 128),Z7706,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3726⟩,⟨⟨(R u78 Z679 78),(R Z5670 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1805,Z6901,Z1805,Z1805⟩,(R u117 Z2742 117),(R (R Z4328 u27 27) u103 103)⟩,⟨⟨(R Z941 u27 27),(R Z5871 u63 63),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2044,Z7173,Z2044,Z2044⟩,(R u121 Z2937 121),(R Z4672 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5206 u23 23),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z6038,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2095 57),Z7217,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u65 Z207 65),(R Z5368 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1265 121),Z6326,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2347,Z7449,Z2347,Z2347⟩,Z3415⟩,⟨⟨(R Z465 u14 14),(R (R Z5535 u29 29) u103 103),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1533,(R Z6644 u47 47),Z1533,Z1533⟩,⟨Z2576,Z7803,Z2576,Z2576⟩,Z3784⟩,⟨⟨(R u78 Z699 78),(R Z5738 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u68 Z1854 68),Z6944,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2785 117),Z4499⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5234 u23 23) u29 29) u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z6110,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2216,Z7278,Z2216,Z2216⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u86 Z264 86),(R Z5417 u63 63),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1315,Z6394,Z1315,Z1315⟩,⟨(R u78 Z2389 78),Z7481,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3501⟩,⟨⟨(R u4 Z551 4),(R (R Z5558 u29 29) u63 63),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1620 32),Z6719,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2663,Z3866⟩,⟨⟨Z758,(R (R Z5773 u63 63) u106 106),Z758,Z758⟩,⟨(R u117 Z1917 117),Z7032,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2865,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5278 u23 23),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1121 86),Z6178,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2240,(R Z7359 u47 47),Z2240,Z2240⟩,Z3209⟩,⟨⟨(R u4 Z347 4),(R (R Z5465 u27 27) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1339,Z6474,Z1339,Z1339⟩,⟨Z2472,Z7586,Z2472,Z2472⟩,Z3649⟩,⟨⟨(R u68 Z589 68),(R Z5582 u29 29),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1750,Z6787,Z1750,Z1750⟩,(R u124 Z2707 124),(R Z4234 u23 23)⟩,⟨⟨(R Z885 u22 22),Z5830,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1972,Z7080,Z1972,Z1972⟩,(R u128 Z2905 128),(R Z4646 u63 63)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5328 u29 29),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1179 u95 95),Z6250,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2319 u47 47),(R Z7420 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3341⟩,⟨⟨(R u1 Z392 1),(R (R Z5502 u27 27) u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 Z1424 124),Z6550,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u128 Z2492 128),Z7723,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3732⟩,⟨⟨(R u78 Z683 78),Z5685,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1816 u103 103),Z6905,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u117 Z2747 117),(R (R Z4368 u27 27) u63 63)⟩,⟨⟨Z961,Z5966,Z961,Z961⟩,⟨Z2056,Z7184,Z2056,Z2056⟩,(R u121 Z2942 121),(R Z4692 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5214 u23 23) u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z6054,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2126 121),Z7228,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z214 65),(R Z5376 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1274 121),(R Z6340 u47 47),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2351,Z7464,Z2351,Z2351⟩,Z3422⟩,⟨⟨(R Z490 u106 106),(R (R Z5540 u29 29) u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6662 u47 47),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2607,Z7818,Z2607,Z2607⟩,Z3799⟩,⟨⟨(R u78 Z703 78),(R (R Z5752 u63 63) u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u68 Z1862 68),Z6972,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 (R u86 Z2789 86) 117),(R (R Z4516 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5251 u23 23),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1105 86),Z6126,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2222,(R Z7284 u47 47),Z2222,Z2222⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z304 u23 23),(R (R Z5427 u27 27) u29 29),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1320,Z6418,Z1320,Z1320⟩,⟨Z2428,Z7495,Z2428,Z2428⟩,Z3550⟩,⟨⟨(R u4 Z560 4),(R Z5564 u29 29),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),Z6733,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2669,Z3875⟩,⟨⟨(R u78 Z799 78),(R (R Z5782 u63 63) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1939,Z7043,Z1939,Z1939⟩,(R Z2883 u64 64),(R (R Z4586 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5291 u23 23) u63 63),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1125 86),Z6202,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2264,(R Z7392 u47 47),Z2264,Z2264⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5472 u27 27) u63 63) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1375,Z6494,Z1375,Z1375⟩,⟨(R (R Z2478 u47 47) u64 64),Z7639,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3677⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z5657 u103 103),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R Z1763 u106 106),Z6819,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2724 53),(R (R Z4252 u23 23) u63 63)⟩,⟨⟨(R u86 Z897 86),(R Z5842 u63 63),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1976,Z7124,Z1976,Z1976⟩,(R u57 Z2922 57),Z4655⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5333 u29 29),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1200 32),Z6270,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2325,Z7426,Z2325,Z2325⟩,Z3355⟩,⟨⟨(R u65 Z421 65),(R (R Z5521 u29 29) u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1436 124),Z6562,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u128 Z2497 128),Z7744,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3738⟩,⟨⟨(R u78 Z687 78),Z5691,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1825 4),Z6913,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2752 117),(R Z4386 u29 29)⟩,⟨⟨Z970,Z5982,Z970,Z970⟩,⟨Z2071,Z7189,Z2071,Z2071⟩,(R u57 Z2951 57),Z4714⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4731 u63 63),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),Z6010,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2079 u103 103),Z7196,(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u68 Z173 68),(R Z5352 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1212 86),Z6294,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2334,Z7434,Z2334,Z2334⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R Z5527 u29 29),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1498,(R Z6618 u47 47),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7755,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3761⟩,⟨⟨(R u78 Z692 78),(R Z5707 u63 63),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1834 4),(R Z6929 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2758 53),(R (R Z4417 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5225 u23 23) u29 29) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z6082,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2151,Z7251,Z2151,Z2151⟩,(R u121 Z3041 121)⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z5397,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1282,Z6362,Z1282,Z1282⟩,⟨Z2360,(R Z7471 u47 47),Z2360,Z2360⟩,Z3488⟩,⟨⟨(R Z540 u79 79),(R (R Z5546 u29 29) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 (R u31 Z1608 31) 32),(R Z6680 u47 47),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨Z2634,(R Z7834 u47 47),Z2634,Z2634⟩,Z3827⟩,⟨⟨(R u15 Z710 15),(R Z5761 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u53 Z1874 53),(R Z6998 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2834 117),(R Z4538 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5263 u23 23) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1114 86),Z6150,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2232,Z7297,Z2232,Z2232⟩,Z3158⟩,⟨⟨Z334,(R Z5445 u27 27),Z334,Z334⟩,⟨Z1329,(R Z6440 u47 47),Z1329,Z1329⟩,⟨(R Z2450 u79 79),Z7520,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3613⟩,⟨⟨(R u68 Z574 68),(R Z5570 u29 29),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1703 65),(R Z6761 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2691 u60 60),Z3881⟩,⟨⟨(R u65 Z843 65),(R Z5806 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1952,Z7071,Z1952,Z1952⟩,(R u128 Z2896 128),(R Z4620 u63 63)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5305 u23 23),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1161,(R Z6222 u47 47),Z1161,Z1161⟩,⟨(R u124 Z2276 124),Z7400,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u68 Z372 68),(R Z5490 u27 27),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1390 u95 95),Z6518,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2485,(R Z7682 u47 47),Z2485,Z2485⟩,Z3713⟩,⟨⟨(R u78 Z635 78),(R Z5666 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1789,Z6884,Z1789,Z1789⟩,(R u117 Z2739 117),(R Z4310 u63 63)⟩,⟨⟨Z914,(R Z5856 u63 63),Z914,Z914⟩,⟨Z2032,Z7146,Z2032,Z2032⟩,(R u121 Z2934 121),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5197 u23 23) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z6022,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2083,Z7200,Z2083,Z2083⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z180 1),Z5359,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1224 86),Z6310,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2344,Z7442,Z2344,Z2344⟩,Z3382⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5532 u29 29) u103 103) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u29 29),Z6634,(R (R (R Z1525 u14 14) u22 22) u29 29),(R (R (R Z1525 u14 14) u22 22) u29 29)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7763 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3778⟩,⟨⟨(R u78 Z696 78),(R (R Z5731 u63 63) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1848 68),Z6941,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2782 117),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5229 u23 23) u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z6094,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2189,(R Z7269 u47 47),Z2189,Z2189⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u86 Z257 86),(R Z5402 u63 63),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1302,Z6382,Z1302,Z1302⟩,⟨(R u78 Z2378 78),Z7477,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3495⟩,⟨⟨(R Z545 u79 79),(R Z5553 u29 29),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z6702 u47 47),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2658,(R Z7843 u47 47),Z2658,Z2658⟩,Z3837⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z5769 u106 106),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨(R u117 Z1905 117),(R Z7024 u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2847 117),(R (R Z4552 u63 63) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5270 u23 23) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1118 86),Z6162,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2237,Z7305,Z2237,Z2237⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z5453 u27 27) u63 63),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1336,Z6462,Z1336,Z1336⟩,⟨Z2465,Z7567,Z2465,Z2465⟩,Z3641⟩,⟨⟨(R u68 Z583 68),(R (R Z5576 u29 29) u63 63),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1734,Z6768,Z1734,Z1734⟩,(R u124 Z2700 124),(R (R Z4210 u23 23) u103 103)⟩,⟨⟨Z859,Z5821,Z859,Z859⟩,⟨Z1965,Z7077,Z1965,Z1965⟩,(R u128 Z2902 128),Z4636⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5320 u27 27),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1176 u95 95),Z6238,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2295,Z7409,Z2295,Z2295⟩,Z3331⟩,⟨⟨(R u68 Z379 68),(R Z5495 u27 27),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z6538,Z1394,Z1394⟩,⟨Z2489,Z7707,Z2489,Z2489⟩,Z3727⟩,⟨⟨(R u78 Z680 78),(R (R Z5671 u63 63) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1813 u103 103),Z6902,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u117 Z2743 117),(R (R Z4330 u27 27) u106 106)⟩,⟨⟨Z948,Z5954,Z948,Z948⟩,⟨Z2052,Z7176,Z2052,Z2052⟩,(R u121 Z2938 121),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5208 u23 23) u27 27) u29 29),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),Z6042,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2121 121),Z7220,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u65 Z208 65),(R Z5369 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),Z6330,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2348,(R Z7450 u47 47),Z2348,Z2348⟩,Z3417⟩,⟨⟨(R Z466 u14 14),(R (R Z5536 u29 29) u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6646,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2581,(R Z7805 u47 47),Z2581,Z2581⟩,Z3787⟩,⟨⟨(R u78 Z700 78),(R (R Z5742 u63 63) u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u68 Z1857 68),Z6946,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 (R u86 Z2786 86) 117),Z4508⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5247 u23 23) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z6114,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2219,Z7279,Z2219,Z2219⟩,(R u124 Z3098 124)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z5419 u27 27) u29 29),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1316,Z6402,Z1316,Z1316⟩,⟨(R u78 Z2390 78),(R Z7483 u47 47),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3505⟩,⟨⟨(R u4 Z554 4),(R Z5559 u29 29),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1623 32),Z6721,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2665,Z3868⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5774 u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1924,(R Z7034 u47 47),Z1924,Z1924⟩,Z2878,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5283 u23 23),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1122 86),Z6182,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2241,Z7377,Z2241,Z2241⟩,(R u128 Z3243 128)⟩,⟨⟨(R u4 Z351 4),(R (R Z5466 u27 27) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1340,Z6478,Z1340,Z1340⟩,⟨(R (R Z2475 u47 47) u64 64),Z7606,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3651⟩,⟨⟨(R u68 Z590 68),(R (R Z5583 u29 29) u63 63),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1760 u106 106),Z6791,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u124 Z2709 124),(R Z4238 u23 23)⟩,⟨⟨(R Z887 u22 22),(R Z5834 u63 63),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1973,Z7087,Z1973,Z1973⟩,Z2908,(R Z4648 u63 63)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5329 u29 29) u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1180 u95 95),Z6254,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2320,Z7421,Z2320,Z2320⟩,Z3351⟩,⟨⟨(R u1 Z398 1),(R Z5504 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u124 Z1429 124),Z6554,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u128 Z2494 128),(R Z7727 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3733⟩,⟨⟨(R u78 Z684 78),(R Z5686 u63 63),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1817 u103 103),Z6906,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u117 Z2748 117),(R (R Z4378 u29 29) u103 103)⟩,⟨⟨Z964,Z5970,Z964,Z964⟩,⟨Z2067,(R Z7185 u47 47),Z2067,Z2067⟩,(R u121 Z2943 121),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5215 u23 23) u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),Z6062,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2128 121),Z7232,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z218 65),(R Z5378 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1276 121),Z6342,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2353,Z7466,Z2353,Z2353⟩,Z3424⟩,⟨⟨Z493,(R (R (R Z5541 u29 29) u63 63) u103 103),Z493,Z493⟩,⟨(R u86 Z1544 86),(R Z6664 u47 47),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2608,(R Z7820 u47 47),Z2608,Z2608⟩,Z3800⟩,⟨⟨(R u78 Z704 78),(R Z5753 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u68 Z1863 68),Z6978,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2807 53),(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5256 u23 23),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1107 86),Z6130,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2224,Z7285,Z2224,Z2224⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z328 u79 79),(R (R Z5429 u27 27) u29 29),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1322,Z6422,Z1322,Z1322⟩,⟨Z2430,Z7499,Z2430,Z2430⟩,Z3566⟩,⟨⟨(R u4 Z561 4),(R (R Z5565 u29 29) u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),Z6734,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2670,Z3876⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5784 u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1942,Z7048,Z1942,Z1942⟩,(R u128 Z2890 128),(R (R Z4587 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5292 u23 23),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1126 86),Z6206,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2266 u60 60),Z7393,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u68 Z365 68),(R Z5477 u27 27),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1377,Z6502,Z1377,Z1377⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7640 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3684⟩,⟨⟨(R u78 Z631 78),(R (R Z5662 u63 63) u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1764 u106 106),Z6822,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2728 53),(R Z4260 u29 29)⟩,⟨⟨Z899,Z5845,Z899,Z899⟩,⟨Z1984,Z7129,Z1984,Z1984⟩,(R u57 Z2929 57),Z4658⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5334 u29 29),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1202 32),Z6274,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2326,Z7428,Z2326,Z2326⟩,Z3357⟩,⟨⟨(R u65 Z422 65),(R (R Z5522 u29 29) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1441 u96 96),Z6602,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2498,(R Z7745 u47 47),Z2498,Z2498⟩,Z3739⟩,⟨⟨(R u78 Z688 78),(R Z5692 u63 63),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u4 Z1827 4),(R Z6914 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2753,(R Z4394 u29 29)⟩,⟨⟨(R u4 Z973 4),Z5986,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2072,Z7190,Z2072,Z2072⟩,(R u57 Z2952 57),Z4716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4732 u63 63),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z6014,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2080 u103 103),Z7197,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u68 Z174 68),(R Z5353 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1215,Z6298,Z1215,Z1215⟩,⟨Z2336,Z7438,Z2336,Z2336⟩,Z3376⟩,⟨⟨(R u65 Z431 65),(R Z5528 u29 29),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u95 95),(R Z6620 u47 47),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7756 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3762⟩,⟨⟨(R u78 Z693 78),(R (R Z5713 u103 103) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1836 4),Z6934,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2759 53),(R (R Z4418 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5226 u23 23) u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z6086,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2154,Z7252,Z2154,Z2154⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R Z250 u14 14),Z5398,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1288,Z6370,Z1288,Z1288⟩,⟨Z2362,Z7474,Z2362,Z2362⟩,Z3489⟩,⟨⟨(R Z541 u79 79),(R (R Z5547 u29 29) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 (R u31 Z1609 31) 32),Z6682,(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨Z2635,Z7835,Z2635,Z2635⟩,Z3828⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R Z5763 u106 106),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u53 Z1879 53),(R Z7013 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2836 117),(R Z4540 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5264 u23 23) u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1115 86),Z6154,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2233,Z7301,Z2233,Z2233⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z335 4),(R Z5447 u27 27),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1330,Z6442,Z1330,Z1330⟩,⟨(R (R Z2451 u79 79) u103 103),Z7540,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3619⟩,⟨⟨(R u68 Z577 68),(R (R Z5571 u29 29) u63 63),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1706,Z6762,Z1706,Z1706⟩,(R Z2692 u60 60),(R Z3971 u63 63)⟩,⟨⟨(R u65 Z845 65),(R Z5810 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1955,Z7072,Z1955,Z1955⟩,(R u128 Z2899 128),Z4622⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5309 u23 23) u63 63),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1162,(R Z6224 u47 47),Z1162,Z1162⟩,⟨(R u124 Z2278 124),Z7401,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u68 Z373 68),(R Z5492 u27 27),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1391,(R Z6522 u47 47),Z1391,Z1391⟩,⟨(R u128 Z2486 128),Z7683,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3719⟩,⟨⟨Z644,(R Z5667 u106 106),Z644,Z644⟩,⟨Z1793,Z6886,Z1793,Z1793⟩,(R u117 Z2740 117),(R Z4311 u63 63)⟩,⟨⟨Z917,(R Z5862 u63 63),Z917,Z917⟩,⟨Z2033,(R Z7155 u47 47),Z2033,Z2033⟩,(R u121 Z2935 121),(R Z4669 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5200 u23 23),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z6030,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2086 57),Z7202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z202 65),(R Z5362 u63 63),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1233 u96 96),Z6318,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2345,Z7447,Z2345,Z2345⟩,Z3412⟩,⟨⟨(R Z462 u14 14),(R (R Z5533 u29 29) u103 103),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u86 Z1531 86),Z6638,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7797,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3780⟩,⟨⟨(R u78 Z697 78),(R Z5732 u103 103),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u68 Z1851 68),Z6942,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 (R u86 Z2783 86) 117),Z4480⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5231 u23 23) u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z6102,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2198,Z7272,Z2198,Z2198⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z5406,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1305,Z6386,Z1305,Z1305⟩,⟨(R u78 Z2383 78),Z7479,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3498⟩,⟨⟨Z546,(R Z5555 u29 29),Z546,Z546⟩,⟨(R u32 Z1617 32),(R Z6704 u47 47),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2660,(R Z7849 u47 47),Z2660,Z2660⟩,Z3854⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R Z5770 u106 106),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R u117 Z1907 117),(R Z7028 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2857 u103 103),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5275 u23 23) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1119 86),Z6170,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2238,Z7339,Z2238,Z2238⟩,Z3183⟩,⟨⟨(R u4 Z345 4),(R (R Z5457 u27 27) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1337,Z6466,Z1337,Z1337⟩,⟨Z2467,Z7572,Z2467,Z2467⟩,Z3642⟩,⟨⟨(R u68 Z586 68),(R Z5579 u29 29),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1741,Z6773,Z1741,Z1741⟩,(R u124 Z2701 124),(R Z4228 u23 23)⟩,⟨⟨Z864,(R Z5822 u63 63),Z864,Z864⟩,⟨Z1968,Z7078,Z1968,Z1968⟩,(R u128 Z2903 128),Z4642⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5323 u27 27),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1177 u95 95),Z6242,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2316 u47 47),Z7417,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3337⟩,⟨⟨Z387,(R (R Z5498 u27 27) u63 63),Z387,Z387⟩,⟨(R (R Z1418 u27 27) u60 60),Z6542,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u128 Z2490 128),Z7708,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3729⟩,⟨⟨(R u78 Z681 78),Z5675,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1814 u103 103),Z6903,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2744 117),(R Z4344 u27 27)⟩,⟨⟨Z954,Z5958,Z954,Z954⟩,⟨Z2053,Z7178,Z2053,Z2053⟩,(R u121 Z2939 121),Z4678⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5210 u23 23) u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),Z6046,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2123 121),(R Z7224 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u65 Z212 65),(R (R Z5372 u63 63) u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),Z6334,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2349,Z7462,Z2349,Z2349⟩,Z3418⟩,⟨⟨(R u78 Z472 78),(R (R Z5537 u29 29) u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u86 Z1535 86),Z6654,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2582,Z7806,Z2582,Z2582⟩,Z3789⟩,⟨⟨(R u78 Z701 78),(R (R Z5746 u63 63) u103 103),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u68 Z1859 68),Z6949,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2787 117),(R Z4510 u63 63)⟩⟩,⟨⟨⟨Z35,(R (R Z5248 u23 23) u106 106),Z35,Z35⟩,⟨(R u86 Z1103 86),Z6118,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2220,(R Z7280 u47 47),Z2220,Z2220⟩,(R u124 Z3102 124)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R (R Z5420 u27 27) u29 29) u103 103),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1317,Z6406,Z1317,Z1317⟩,⟨(R u78 Z2394 78),Z7484,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3546⟩,⟨⟨(R u4 Z555 4),(R Z5561 u29 29),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6725,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,Z2666,Z3873⟩,⟨⟨(R u32 Z778 32),(R (R Z5778 u63 63) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1935,Z7038,Z1935,Z1935⟩,(R Z2880 u64 64),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5285 u23 23),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1123 86),Z6186,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2242,Z7384,Z2242,Z2242⟩,(R u128 Z3245 128)⟩,⟨⟨(R u4 Z352 4),(R (R Z5468 u27 27) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1369,(R Z6482 u47 47),Z1369,Z1369⟩,⟨(R Z2476 u47 47),(R Z7620 u47 47),(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3671⟩,⟨⟨(R u68 Z592 68),(R (R Z5586 u29 29) u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1761,Z6800,Z1761,Z1761⟩,(R u124 Z2710 124),(R Z4246 u23 23)⟩,⟨⟨(R Z890 u22 22),(R Z5837 u63 63),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1974,Z7120,Z1974,Z1974⟩,(R u57 Z2914 57),Z4651⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5330 u29 29) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1181 u95 95),Z6262,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2322,Z7423,Z2322,Z2322⟩,Z3352⟩,⟨⟨(R u65 Z415 65),(R (R Z5505 u27 27) u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 Z1430 124),(R Z6558 u47 47),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2495,Z7728,Z2495,Z2495⟩,Z3735⟩,⟨⟨(R u78 Z685 78),Z5687,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1818,Z6911,Z1818,Z1818⟩,(R u117 Z2749 117),(R (R Z4380 u29 29) u103 103)⟩,⟨⟨Z966,Z5974,Z966,Z966⟩,⟨Z2068,Z7186,Z2068,Z2068⟩,(R u121 Z2944 121),(R Z4706 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5221 u23 23) u27 27) u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),Z6070,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2131 u106 106),Z7234,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z219 65),(R (R Z5381 u63 63) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1277 121),Z6350,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2354,Z7468,Z2354,Z2354⟩,Z3427⟩,⟨⟨(R Z517 u27 27),(R (R Z5543 u29 29) u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u78 Z1545 78),Z6666,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2609,(R Z7824 u47 47),Z2609,Z2609⟩,Z3806⟩,⟨⟨(R u15 Z706 15),(R Z5755 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1864 68),(R Z6979 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2809 53),(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5257 u23 23) u63 63),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1108 86),Z6138,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2225,(R Z7287 u47 47),Z2225,Z2225⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z5430 u27 27) u29 29) u63 63),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1325,Z6426,Z1325,Z1325⟩,⟨Z2439,Z7501,Z2439,Z2439⟩,Z3586⟩,⟨⟨(R u4 Z563 4),(R Z5566 u29 29),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1694 65),Z6740,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2672,Z3877⟩,⟨⟨(R u1 Z814 1),(R (R Z5785 u63 63) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1945,(R Z7050 u47 47),Z1945,Z1945⟩,(R u128 Z2893 128),(R (R Z4588 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5293 u23 23),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1127 86),Z6210,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2267 u60 60),(R Z7395 u47 47),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u68 Z366 68),(R Z5481 u27 27),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1381,Z6506,Z1381,Z1381⟩,⟨(R Z2480 u64 64),Z7641,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3691⟩,⟨⟨(R u78 Z632 78),(R Z5663 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,(R u53 Z2736 53),(R Z4272 u103 103)⟩,⟨⟨(R u86 Z901 86),(R Z5846 u63 63),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1998 u47 47),Z7132,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2931 121),Z4659⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5335 u29 29),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1205 u22 22) u23 23),Z6278,(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2328,Z7430,Z2328,Z2328⟩,Z3359⟩,⟨⟨(R u65 Z424 65),(R Z5523 u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1479,Z6606,Z1479,Z1479⟩,⟨(R u128 Z2499 128),Z7750,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3756⟩,⟨⟨(R u78 Z689 78),(R Z5697 u63 63),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1828 4),Z6917,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2754 53),(R Z4402 u29 29)⟩,⟨⟨(R u4 Z976 4),Z5998,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2073,Z7191,Z2073,Z2073⟩,(R u57 Z2953 57),(R Z4718 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5194 u23 23) u29 29),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z986 4),(R Z6018 u47 47),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2081 u103 103),Z7198,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z175,Z5355,Z175,Z175⟩,⟨Z1218,Z6302,Z1218,Z1218⟩,⟨Z2339,Z7440,Z2339,Z2339⟩,Z3378⟩,⟨⟨Z436,(R Z5530 u29 29),Z436,Z436⟩,⟨Z1500,Z6622,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7759,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3763⟩,⟨⟨(R u78 Z694 78),(R (R (R Z5716 u63 63) u103 103) u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u4 Z1837 4),Z6939,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2761 53),(R (R Z4419 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5227 u23 23) u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z6090 u47 47),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2157,Z7253,Z2157,Z2157⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z5399,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1299,Z6374,Z1299,Z1299⟩,⟨Z2365,Z7475,Z2365,Z2365⟩,Z3491⟩,⟨⟨Z543,(R (R Z5549 u29 29) u106 106),Z543,Z543⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z6692 u47 47),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2639,(R Z7837 u47 47),Z2639,Z2639⟩,Z3829⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R Z5766 u106 106),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u53 Z1885 53),Z7020,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2843 117),(R Z4546 u103 103)⟩⟩,⟨⟨⟨Z88,(R (R Z5266 u23 23) u103 103),Z88,Z88⟩,⟨(R u86 Z1116 86),(R Z6158 u47 47),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2234,Z7303,Z2234,Z2234⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z339 4),(R Z5449 u27 27),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,Z6450,Z1331,Z1331⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7554 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3635⟩,⟨⟨(R u68 Z580 68),(R Z5572 u29 29),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1712,Z6765,Z1712,Z1712⟩,(R u124 Z2694 124),(R Z4190 u23 23)⟩,⟨⟨(R u65 Z849 65),(R Z5816 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1961,Z7074,Z1961,Z1961⟩,(R u128 Z2900 128),Z4624⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5312 u23 23) u63 63),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,Z6226,Z1165,Z1165⟩,⟨(R u124 Z2287 124),Z7405,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u68 Z377 68),(R (R Z5493 u27 27) u63 63),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1392 u95 95),(R Z6524 u47 47),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2487,Z7691,Z2487,Z2487⟩,Z3725⟩,⟨⟨(R Z651 u79 79),(R Z5668 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1794,(R Z6898 u47 47),Z1794,Z1794⟩,(R u117 Z2741 117),(R Z4312 u63 63)⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R Z5868 u63 63),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z2038,(R Z7160 u47 47),Z2038,Z2038⟩,(R u121 Z2936 121),(R Z4670 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5201 u23 23),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z6034,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2089 57),Z7205,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z206 65),(R Z5366 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,Z6322,Z1235,Z1235⟩,⟨Z2346,Z7448,Z2346,Z2346⟩,Z3413⟩,⟨⟨Z464,(R (R Z5534 u29 29) u103 103),Z464,Z464⟩,⟨(R u78 Z1532 78),(R Z6642 u47 47),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2560,(R Z7800 u47 47),Z2560,Z2560⟩,Z3782⟩,⟨⟨(R u78 Z698 78),(R (R Z5737 u63 63) u103 103),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u68 Z1853 68),(R Z6943 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2784 117),Z4488⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5233 u23 23) u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),Z6106,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2215 u47 47),(R Z7275 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u78 Z263 78),(R Z5407 u63 63),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1311,(R Z6390 u47 47),Z1311,Z1311⟩,⟨(R u78 Z2384 78),(R Z7480 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3500⟩,⟨⟨(R u4 Z548 4),(R Z5557 u29 29),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1618 32),Z6716,(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2661,Z3861⟩,⟨⟨(R u31 (R u15 Z722 15) 31),(R Z5772 u106 106),(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨(R u117 Z1914 117),(R Z7031 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2859,(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5276 u23 23) u63 63) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1120 86),Z6174,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2239,(R Z7340 u47 47),Z2239,Z2239⟩,(R u128 Z3200 128)⟩,⟨⟨(R u4 Z346 4),(R (R Z5460 u27 27) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1338,Z6470,Z1338,Z1338⟩,⟨Z2469,Z7576,Z2469,Z2469⟩,Z3644⟩,⟨⟨(R u68 Z587 68),(R (R Z5580 u29 29) u63 63),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1744,Z6781,Z1744,Z1744⟩,(R u124 Z2703 124),(R Z4230 u23 23)⟩,⟨⟨Z879,(R Z5827 u63 63),Z879,Z879⟩,⟨Z1971,(R Z7079 u47 47),Z1971,Z1971⟩,Z2904,Z4644⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5326 u27 27) u63 63),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,Z6246,Z1178,Z1178⟩,⟨(R Z2318 u47 47),Z7418,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3339⟩,⟨⟨(R u1 Z389 1),(R Z5501 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1423,Z6546,Z1423,Z1423⟩,⟨Z2491,(R Z7720 u47 47),Z2491,Z2491⟩,Z3730⟩,⟨⟨(R u78 Z682 78),Z5680,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1815,Z6904,Z1815,Z1815⟩,(R u117 Z2745 117),(R (R Z4366 u27 27) u63 63)⟩,⟨⟨Z956,Z5962,Z956,Z956⟩,⟨Z2055,Z7182,Z2055,Z2055⟩,(R u121 Z2940 121),(R Z4690 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5211 u23 23) u27 27) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z6050,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2125 121),Z7225,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u65 Z213 65),(R Z5375 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),(R Z6338 u47 47),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2350,Z7463,Z2350,Z2350⟩,Z3420⟩,⟨⟨(R u78 Z478 78),(R (R Z5538 u29 29) u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u78 Z1536 78),Z6658,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2585,Z7810,Z2585,Z2585⟩,Z3794⟩,⟨⟨(R u78 Z702 78),(R (R Z5749 u63 63) u103 103),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u68 Z1860 68),Z6961,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u86 Z2788 86) 117),(R Z4512 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5250 u23 23),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1104 86),Z6122,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2221,Z7281,Z2221,Z2221⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z281,(R (R (R Z5421 u27 27) u29 29) u106 106),Z281,Z281⟩,⟨Z1319,Z6410,Z1319,Z1319⟩,⟨(R Z2395 u106 106),(R Z7486 u47 47),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3547⟩,⟨⟨(R u4 Z557 4),(R Z5562 u29 29),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),Z6729,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2667,Z3874⟩,⟨⟨(R u78 Z797 78),(R Z5781 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1937,Z7042,Z1937,Z1937⟩,(R Z2881 u64 64),(R (R Z4585 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5290 u23 23),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1124 86),Z6194,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2243,(R Z7385 u47 47),Z2243,Z2243⟩,(R Z3263 u95 95)⟩,⟨⟨(R u4 Z353 4),(R (R Z5469 u27 27) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1370,Z6486,Z1370,Z1370⟩,⟨(R (R Z2477 u47 47) u64 64),Z7633,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3675⟩,⟨⟨Z599,(R (R Z5653 u103 103) u106 106),Z599,Z599⟩,⟨(R Z1762 u106 106),Z6806,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2715,(R (R Z4250 u23 23) u63 63)⟩,⟨⟨(R u86 Z895 86),Z5839,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1975,Z7123,Z1975,Z1975⟩,(R u57 Z2917 57),Z4652⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5332 u29 29),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z6266,Z1182,Z1182⟩,⟨Z2323,Z7424,Z2323,Z2323⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R (R Z5508 u27 27) u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1435 124),(R Z6560 u47 47),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u128 Z2496 128),Z7743,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3737⟩,⟨⟨(R u78 Z686 78),Z5689,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u4 Z1822 4),Z6912,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2751 117),(R (R Z4382 u29 29) u106 106)⟩,⟨⟨Z967,Z5978,Z967,Z967⟩,⟨Z2070,Z7188,Z2070,Z2070⟩,(R u121 Z2945 121),(R Z4708 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5223 u23 23) u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z6074,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2147,(R Z7235 u47 47),Z2147,Z2147⟩,(R u121 Z3039 121)⟩,⟨⟨Z225,Z5393,Z225,Z225⟩,⟨(R u121 Z1279 121),Z6354,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2356,Z7469,Z2356,Z2356⟩,Z3430⟩,⟨⟨Z522,(R (R Z5544 u29 29) u106 106),Z522,Z522⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6674,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2611,Z7825,Z2611,Z2611⟩,Z3823⟩,⟨⟨(R u15 Z707 15),(R Z5759 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1865,Z6995,Z1865,Z1865⟩,(R u53 Z2818 53),(R Z4526 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5261 u23 23) u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1110 86),Z6142,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2226,(R Z7290 u47 47),Z2226,Z2226⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z5443 u27 27) u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1326,Z6430,Z1326,Z1326⟩,⟨(R Z2448 u103 103),Z7510,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3587⟩,⟨⟨(R u4 Z564 4),(R Z5567 u29 29),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),Z6742,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2678,Z3878⟩,⟨⟨(R u1 Z817 1),(R (R Z5788 u63 63) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1948,Z7068,Z1948,Z1948⟩,(R u128 Z2894 128),Z4600⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5294 u23 23),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1128 86),Z6214,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2268 u60 60),Z7398,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u68 Z367 68),(R Z5484 u27 27),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1388 u95 95),Z6510,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u128 Z2483 128),Z7676,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3696⟩,⟨⟨(R u78 Z633 78),(R Z5664 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1782,Z6827,Z1782,Z1782⟩,(R u117 Z2737 117),(R Z4276 u106 106)⟩,⟨⟨(R u86 Z903 86),(R Z5849 u63 63),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z2001 u47 47),Z7133,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2932 121),Z4660⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5336 u29 29),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1209 86),(R Z6284 u47 47),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2330,(R Z7431 u47 47),Z2330,Z2330⟩,Z3372⟩,⟨⟨(R u65 Z427 65),(R Z5524 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u95 95),Z6610,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u128 Z2500 128),(R Z7751 u47 47),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3758⟩,⟨⟨(R u78 Z690 78),Z5703,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1831 4),Z6926,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2755 53),(R Z4404 u29 29)⟩,⟨⟨(R u4 Z978 4),Z6002,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2077 u103 103),Z7192,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u57 Z2954 57),(R Z4720 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24236 ok24236)
