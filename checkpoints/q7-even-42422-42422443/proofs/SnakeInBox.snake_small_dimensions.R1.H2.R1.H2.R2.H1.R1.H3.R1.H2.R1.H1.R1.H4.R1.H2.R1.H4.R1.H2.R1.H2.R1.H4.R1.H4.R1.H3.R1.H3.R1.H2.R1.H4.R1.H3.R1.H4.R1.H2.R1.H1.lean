import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s36570 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 882808885621522464) (lf 90117)) (node (lf 34637904994319) (lf 1135019264605519916) (lf 34637904994319) (lf 34637904994319)) (node (lf 13624729743) (lf 8855419057754612645974) (lf 13624729743) (lf 13624729743)) (node (lf 8523751535) (lf 8559964867118130970636) (lf 8523751535) (lf 8523751535))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 8117504231320823922724) (lf 7453250302387237781643)) (node (lf 101717107859607) (lf 918829989548884014) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 1022421578413490188) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 8117261024846317568014) (lf 2056403) (lf 2056403))) (node (node (lf 1532059) (lf 981884783385329718) (lf 7969840217733447778360) (lf 1532059)) (node (lf 17114325167) (lf 1026940568519524404) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 124809065988128) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902529118) (lf 891795194289324054) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811084653856798556166) (lf 126451891093509) (lf 1153043563148984382) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 7896125300132025040954) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 1022435875286089788) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309861) (lf 7674674281662374150170) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3514795) (lf 936856480001851424) (lf 1335435)) (node (lf 105015105872015) (lf 125352379449388) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 1135024762164019286) (lf 16174948557) (lf 16174948557)) (node (lf 62129454063665) (lf 140746883858444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745239183) (lf 112155286667271) (lf 7010609516003201613862) (lf 11745239183)) (node (lf 66524279136281) (lf 8486529190285791756334) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 846754801915494414) (lf 8120901657) (lf 8120901657)) (node (lf 2023543) (lf 8117306060842591354894) (lf 2023543) (lf 2023543))) (node (node (lf 14832607373) (lf 1035930177937129530) (lf 8191327247407931654200) (lf 14832607373)) (node (lf 17248526521) (lf 1135039055815114804) (lf 17248526521) (lf 17248526521)) (node (lf 843875) (lf 1022424878559035428) (lf 843875) (lf 843875)) (node (lf 141304291885296) (lf 1153012774138593302) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1384489) (lf 1144052852273938439) (lf 8191327260602071187536) (lf 1384489)) (node (lf 6107537483) (lf 8855419042361449857082) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110232232) (lf 1022425980218163268) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3309873) (lf 8191345245313766752282) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139271) (lf 3359083) (lf 990910671452045344) (lf 139271)) (node (lf 11879702673) (lf 963865983540690990) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 1144034160576233562) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 7010609501709550452748) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219409) (lf 837765197262700590) (lf 1153042462026727462) (lf 5436219409)) (node (lf 9224227824150620029098) (lf 918834384642424884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 1022424877619511318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577650871) (lf 7674692289463813898254) (lf 16577650871) (lf 16577650871))) (node (node (lf 122058542596238) (lf 112159246712908) (lf 1153029269363392572) (lf 122058542596238)) (node (lf 55530236715075) (lf 8412634131997808754742) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074085041039229124) (lf 1044959919260631078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293449) (lf 8117450180428713984022) (lf 3293449) (lf 3293449))) (node (node (lf 12416524453) (lf 112155286732844) (lf 1153049062854688862) (lf 12416524453)) (node (lf 44535388872717) (lf 1135009369001230394) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 1022438075651555408) (lf 2056429) (lf 2056429)) (node (lf 3359035) (lf 140748494503968) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646737) (lf 3506547) (lf 1153018272636338212) (lf 1646737)) (node (lf 11363716799950966136882) (lf 9297978763947629002798) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48934106587207) (lf 1144040757646000230) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 1153035863212032012) (lf 974931) (lf 974931))) (node (node (lf 14429905047) (lf 100064618266676) (lf 7674737344151785357360) (lf 14429905047)) (node (lf 2072765) (lf 1144016568389681204) (lf 2072765) (lf 2072765)) (node (lf 1810637) (lf 1044959918455324698) (lf 1810637) (lf 1810637)) (node (lf 68727329366109) (lf 8191327224318187470862) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88253503491431971867082756) (lf 1135026961925505114) (lf 1153029269497610302) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 9371927874227233570870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 1022424879901212728) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 1153049058022850582) (lf 3277079) (lf 3277079))) (node (node (lf 26941055131661) (lf 1135007169977434156) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629901) (lf 8855464088253328293964) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194637) (lf 140752723869788) (lf 7584194637) (lf 7584194637)) (node (lf 3293509) (lf 972874282441244704) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3293529) (lf 990895278289027104) (lf 155655)) (node (lf 61027123585063) (lf 1035945568885194796) (lf 61027123585063) (lf 61027123585063)) (node (lf 16040845455) (lf 8486529212276024311894) (lf 16040845455) (lf 16040845455)) (node (lf 8523735087) (lf 738667307118886924) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 8191345250811324891172) (lf 81000834017446539126980612)) (node (lf 135802505322647) (lf 8412679163596036030510) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 1022435872064864268) (lf 135804116066455) (lf 135804116066455)) (node (lf 1728691) (lf 792711602964267022) (lf 1728691) (lf 1728691))) (node (node (lf 14698373275) (lf 1144014369366392837) (lf 7674701319752812838968) (lf 14698373275)) (node (lf 12819325103) (lf 1135026961187029044) (lf 12819325103) (lf 12819325103)) (node (lf 6376071249) (lf 124809468690464) (lf 6376071249) (lf 6376071249)) (node (lf 115457101795695841518534718) (lf 999881586956828694) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100617059377319) (lf 1144040757645852677) (lf 8191327254005001420868) (lf 100617059377319)) (node (lf 13490512069) (lf 8855355991966666555450) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 999902478013808700) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260711) (lf 7674692296060883664922) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106501) (lf 3457381) (lf 1044942872669356064) (lf 106501)) (node (lf 8781442908838841073806) (lf 126451891093548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579145) (lf 8855464095949909688410) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488242360368) (lf 7674584201973245181964) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171595) (lf 125351036813319) (lf 7969849215037097885734) (lf 1171595)) (node (lf 94300641405253634983526424) (lf 9371972905825460846638) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1794139) (lf 1022425976594284558) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 8117315068041846112270) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966546583) (lf 1135009369000722437) (lf 8560280143281303289912) (lf 14966546583)) (node (lf 140750240579768) (lf 1144052852273938484) (lf 140750240579768) (lf 140750240579768)) (node (lf 1892579) (lf 1022439172210409508) (lf 1892579) (lf 1892579)) (node (lf 3260675) (lf 7674674279463350894614) (lf 3260675) (lf 3260675))) (node (node (lf 7046766631) (lf 837765192095219756) (lf 8560280156475442823248) (lf 7046766631)) (node (lf 13758980291) (lf 8486529196882861523002) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 1022439174357893188) (lf 893003) (lf 893003)) (node (lf 3473717) (lf 1153049058291286042) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598021) (lf 3539307) (lf 999920069864292384) (lf 598021)) (node (lf 1080961229026295952) (lf 1080959575597154350) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1810643) (lf 9298194966416557129828) (lf 1810643) (lf 1810643)) (node (lf 141303419117745) (lf 1153024868095590412) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456909) (lf 963865986829303854) (lf 1153022671488221232) (lf 11879456909)) (node (lf 9224227823600260169882) (lf 1080963973643681844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1022439171270885398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466033208) (lf 7969849201842958352398) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2617548835) (lf 1026938371845161046) (lf 8191291220809935880252) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 9298077847537477845046) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074083391570215076) (lf 846773493613166640) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244301) (lf 1153030366324899862) (lf 3244301) (lf 3244301))) (node (node (lf 15637881001) (lf 131948911951916) (lf 15637881001) (lf 15637881001)) (node (lf 100344237589254090412032012) (lf 8412679180088710447180) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056431) (lf 1044959922079203408) (lf 2056431) (lf 2056431)) (node (lf 3506491) (lf 936839987327189024) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006739467) (lf 3408249) (lf 8560118002699601379364) (lf 1006739467)) (node (lf 34638441930791) (lf 8043618181331607306286) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 9372081028500401651824) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 8191345237617185357836) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 126450682724357) (lf 8117504237917893689392) (lf 5972893719)) (node (lf 69823216705583) (lf 1035940071326974004) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376087639) (lf 124806381305888) (lf 6376087639) (lf 6376087639)) (node (lf 14020088513050138345532) (lf 8560280120191559106574) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11275640994) (lf 1035953265466703879) (lf 1153030369009254462) (lf 11275640994)) (node (lf 14430036163) (lf 9298185933928534933558) (lf 14430036163) (lf 14430036163)) (node (lf 1908841) (lf 999900278990553144) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 855768595756744730) (lf 3195163) (lf 3195163))) (node (node (lf 33538393350157) (lf 981886979388424236) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 8855473095452583051340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 140753059471464) (lf 7315693613) (lf 7315693613)) (node (lf 3227975) (lf 140749299908640) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 882809985133166624) (lf 548875)) (node (lf 91277957943850287122169870) (lf 1144031961552699436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978771065159822) (lf 9371972927815693402198) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194287) (lf 855760899175350284) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758472331) (lf 3539327) (lf 7969786164642314584102) (lf 13758472331)) (node (lf 9076653869361651925142) (lf 9298122879135705120814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 140752723214348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 891790796242812942) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269901) (lf 963872580610506757) (lf 7969876246530466807864) (lf 1269901)) (node (lf 17114325175) (lf 125352379449396) (lf 17114325175) (lf 17114325175)) (node (lf 6241853473) (lf 17181728800) (lf 6241853473) (lf 6241853473)) (node (lf 9445881521099734106302) (lf 8117306065240637866006) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005338427555) (lf 1144046255204073477) (lf 1153043563551637572) (lf 127005338427555)) (node (lf 14027399365) (lf 8043744288718243676218) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 140750105632828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440941) (lf 8191237158922709663770) (lf 3440941) (lf 3440941)))) (node (node (node (lf 122887) (lf 3424615) (lf 999907975236206624) (lf 122887)) (node (lf 1450033) (lf 1135039055815114796) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8855473103149164445786) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363537) (lf 1153012773467504652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214731791) (lf 131948911886343) (lf 1153029267886997542) (lf 2214731791)) (node (lf 12416630952) (lf 9371981913024715604014) (lf 12416630952) (lf 12416630952)) (node (lf 52232909905947) (lf 1044959917650018318) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986798679) (lf 7969786151448175050766) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819030159) (lf 1144016568994218042) (lf 7231979464182001549372) (lf 12819030159)) (node (lf 4765294659) (lf 8412553067204515938358) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1022418281623388198) (lf 57731139018789) (lf 57731139018789)) (node (lf 3482023) (lf 1153022669743390742) (lf 3482023) (lf 3482023))) (node (node (lf 3825606697) (lf 1026916379263352876) (lf 8560280160873489334360) (lf 3825606697)) (node (lf 1794251) (lf 9371972912422530613306) (lf 1794251) (lf 1794251)) (node (lf 909387) (lf 1022435875957178438) (lf 909387) (lf 909387)) (node (lf 3424567) (lf 846766893925957664) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335897) (lf 3441009) (lf 140752387293216) (lf 335897)) (node (lf 3959873587) (lf 6863008546213539004462) (lf 3959873587) (lf 3959873587)) (node (lf 16443449541) (lf 9372026978707803340900) (lf 16443449541) (lf 16443449541)) (node (lf 9445818464107209818288) (lf 8117450174931155845132) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812127763) (lf 1035923578652311559) (lf 7969849220534656024624) (lf 1812127763)) (node (lf 68723570860077) (lf 918836583665713204) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605901) (lf 140754333909014) (lf 68725718605901) (lf 68725718605901)) (node (lf 1040507) (lf 7969885230639977381902) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 117656804851798) (lf 1153040264479834172) (lf 12013838499)) (node (lf 13758963909) (lf 8855401025763917086774) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798886) (lf 1022431476434206768) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 1153035863883120662) (lf 3211535) (lf 3211535))) (node (node (lf 3959791659) (lf 837769590141796396) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 9298122895628379537484) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 1022439175700070488) (lf 1859755) (lf 1859755)) (node (lf 3162431) (lf 1044926379994693664) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10403029131) (lf 3506553) (lf 1153024869706203172) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 837765196256067630) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 1022399588180606988) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 1153049057351761932) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 138546787024903) (lf 8191327243009885143088) (lf 1269787)) (node (lf 12819325111) (lf 1144026463994478644) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 138001326243872) (lf 14967070935) (lf 14967070935)) (node (lf 9445872513900345131196) (lf 8117261029244364079126) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15302197413) (lf 125352379449351) (lf 8560226103384309628990) (lf 15302197413)) (node (lf 8486466154191170060422) (lf 9298194941127789690934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 1022421581634715708) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244321) (lf 140747823382554) (lf 3244321) (lf 3244321))) (node (node (lf 90673421184014633310388236) (lf 102262634922028) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966989003) (lf 1080976068808933452) (lf 14966989003) (lf 14966989003)) (node (lf 16175177957) (lf 7674485122781442850828) (lf 16175177957) (lf 16175177957)) (node (lf 3375437) (lf 891813885987192864) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 990896377800671264) (lf 77978150488493595035746308)) (node (lf 105015240155303) (lf 1135026961187029036) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436448841) (lf 9371981935014948159574) (lf 5436448841) (lf 5436448841)) (node (lf 2089199) (lf 972854491231813644) (lf 2089199) (lf 2089199))) (node (node (lf 1215980696489771014) (lf 3490021383) (lf 1153018272770555942) (lf 1215980696489771014)) (node (lf 1515577) (lf 8855419035764380090414) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 1022407284896333838) (lf 5973401673) (lf 5973401673)) (node (lf 7852564533) (lf 999877188910317582) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607387) (lf 981886982408585274) (lf 8117504242315940200504) (lf 14832607387)) (node (lf 12819308721) (lf 126451891093556) (lf 12819308721) (lf 12819308721)) (node (lf 1585318752055656480) (lf 1022418281489170468) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 141304359002353) (lf 7305658333195195957270) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8486285992611741450374) (lf 139646433427461) (lf 1153042464174211142) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 9298122885732774887482) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461640) (lf 1022431477373730878) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522863) (lf 1153035864151556122) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1171591) (lf 3228009) (lf 990906273405468704) (lf 1171591)) (node (lf 91882494582086001678942224) (lf 1144052852273938476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761491) (lf 1080983765390327898) (lf 1761491) (lf 1761491)) (node (lf 132507057856721) (lf 8191147079233580695564) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473613) (lf 95666571739182) (lf 8560226090190170095654) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 1135002771931463726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 137998775877654) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114783959) (lf 7969822180245194080270) (lf 17114783959) (lf 17114783959))) (node (node (lf 104463940632718) (lf 1035940071326973957) (lf 8191210156016643063868) (lf 104463940632718)) (node (lf 13624713411) (lf 9297996782744185028662) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 1022424878693253158) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178761) (lf 1153024868766679062) (lf 3178761) (lf 3178761))) (node (node (lf 11879653543) (lf 1135002771930857516) (lf 1153049062452035672) (lf 11879653543)) (node (lf 1679437) (lf 9371981919621785370682) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 140752723689542) (lf 614443) (lf 614443)) (node (lf 3227961) (lf 972867685371379744) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1187975) (lf 3359091) (lf 1153012775078117412) (lf 1187975)) (node (lf 12550824099) (lf 8412535048407959912494) (lf 12550824099) (lf 12550824099)) (node (lf 2007261) (lf 1080990362460094566) (lf 2007261) (lf 2007261)) (node (lf 958563) (lf 7969930265536739541004) (lf 958563) (lf 958563))) (node (node (lf 10256632912558071889926) (lf 1135002771930857477) (lf 7305793455477668479024) (lf 10256632912558071889926)) (node (lf 1423205656064065580) (lf 1035930175722176564) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1810651) (lf 1022424877887946778) (lf 1810651) (lf 1810651)) (node (lf 2089211) (lf 8117504219226196017166) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 1026940570868416602) (lf 1153043563014766652) (lf 1351717)) (node (lf 1026932878649893058) (lf 8412697182392592056374) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805324288167) (lf 140752723509296) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326223) (lf 8191345243114743496726) (lf 3326223) (lf 3326223))) (node (node (lf 11745452171) (lf 1026920777309929516) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 981896877006602316) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 140754334449752) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3547567) (lf 855780690384781344) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476787339) (lf 3391869) (lf 7674728330355460833316) (lf 11476787339)) (node (lf 101717107957927) (lf 8043699246124900122670) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 1022408384273760268) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 8117243010447808053262) (lf 2023651) (lf 2023651))) (node (node (lf 1270064574753816586) (lf 837769590141796359) (lf 1153042462697816112) (lf 1270064574753816586)) (node (lf 12819292335) (lf 1080981565829988404) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 124807723647008) (lf 17114587355) (lf 17114587355)) (node (lf 2089087) (lf 792716001010778134) (lf 2089087) (lf 2089087))) (node (node (lf 56628540153895) (lf 1144039658738401380) (lf 8560262132181328658494) (lf 56628540153895)) (node (lf 5973286983) (lf 9372026953419035902006) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755017) (lf 1022425979681292348) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522851) (lf 8191102050933888303130) (lf 3522851) (lf 3522851))) (node (node (lf 34637904994347) (lf 981896874993221676) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027382927) (lf 1144026463994839116) (lf 14027382927) (lf 14027382927)) (node (lf 15906676941) (lf 675616912067182604) (lf 15906676941) (lf 15906676941)) (node (lf 3490125) (lf 999900278654697504) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 891816085010481184) (lf 155653)) (node (lf 61027123601455) (lf 1144026463994478636) (lf 61027123601455) (lf 61027123601455)) (node (lf 14966939791) (lf 981902374564741206) (lf 14966939791) (lf 14966939791)) (node (lf 7584210991) (lf 1153003977374351372) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3539325) (lf 8560226089090658467876) (lf 1155085)) (node (lf 135802102669463) (lf 9298077843139431333934) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1022424876948422668) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 1153006176531857422) (lf 2056371) (lf 2056371))) (node (node (lf 1794203) (lf 1080963973643681799) (lf 8117414170323392626744) (lf 1794203)) (node (lf 2089151) (lf 1035947767908483124) (lf 2089151) (lf 2089151)) (node (lf 6376104025) (lf 138003205521440) (lf 6376104025) (lf 6376104025)) (node (lf 14093884496544902529086) (lf 936831191234117654) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811120682653817520134) (lf 126452897874022) (lf 1153049060707205182) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 8043699252721969889338) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738601) (lf 1130522266342981692) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162407) (lf 7969822186842263846938) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3375461) (lf 972885277557686304) (lf 1597579)) (node (lf 131403384938639) (lf 1135032458745249836) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 1144031961552978006) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510992464) (lf 6936714439023520940044) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187983) (lf 112159246352428) (lf 7969840207837843128358) (lf 1187983)) (node (lf 66524279119913) (lf 8855464071760653877294) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495359512) (lf 1022420479036063758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523817079) (lf 1153011674090078222) (lf 8523817079) (lf 8523817079))) (node (node (lf 120958896783500) (lf 1080966172666970119) (lf 8560262128882793775160) (lf 120958896783500)) (node (lf 17248526513) (lf 1144046255204073524) (lf 17248526513) (lf 17248526513)) (node (lf 811075) (lf 1022431475628900388) (lf 811075) (lf 811075)) (node (lf 3162371) (lf 6789194535126662774806) (lf 3162371) (lf 3162371))) (node (node (lf 2751782949) (lf 1144052852877934716) (lf 8560262142076933308496) (lf 2751782949)) (node (lf 6107521091) (lf 981886981401952314) (lf 6107521091) (lf 6107521091)) (node (lf 1080992018976014504) (lf 1022431477776384068) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375413) (lf 8560280126788628873242) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3391851) (lf 999917870841004064) (lf 204807)) (node (lf 16174686383) (lf 981880382318608430) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 9372081016405773746266) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314385) (lf 7674692288364302270476) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731956877) (lf 918829990555516974) (lf 1153043561538371622) (lf 9731956877)) (node (lf 9224227824150620029082) (lf 963870381587218484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1022425977131155478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66527500640313) (lf 7969840194643703595022) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 999903581216882830) (lf 1135019265344110668) (lf 1153030368875036732) (lf 999903581216882830)) (node (lf 55530505183301) (lf 8486421108292781178934) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 140752723427366) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326217) (lf 8191237156723686408214) (lf 3326217) (lf 3326217))) (node (node (lf 15637749925) (lf 117653515960364) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1144016568390189114) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 1130524466708447312) (lf 1941707) (lf 1941707)) (node (lf 3391803) (lf 792724797103849504) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646761) (lf 3539315) (lf 6936804524210208047140) (lf 1646761)) (node (lf 11363716797751741530148) (lf 9371765740242601426990) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232775721031) (lf 9372081023002843512934) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 8117540246923703418892) (lf 974899) (lf 974899))) (node (node (lf 117659959222406) (lf 102258474123271) (lf 8560181059691454447664) (lf 117659959222406)) (node (lf 1564735) (lf 963882476215304244) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 140754333941786) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347548) (lf 8560262105793049591822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274378863047984037892) (lf 1144034160575987719) (lf 7969885257028256448574) (lf 88255274378863047984037892)) (node (lf 12027736550504451858438) (lf 8486529194683838267446) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8781695141208057757862) (lf 1022431476971077688) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293463) (lf 792718200034033690) (lf 3293463) (lf 3293463))) (node (node (lf 33538124898341) (lf 1144014369366392876) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132676) (lf 1026932873280389196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 140754334482524) (lf 7584194605) (lf 7584194605)) (node (lf 3342661) (lf 990888681219162144) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 999902477677985824) (lf 548871)) (node (lf 61027123585039) (lf 1080981565829988396) (lf 61027123585039) (lf 61027123585039)) (node (lf 1071978771065159878) (lf 8855464093750886432854) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194343) (lf 792710503452639244) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797121270128132100) (lf 3441023) (lf 8560280132286187012132) (lf 9887797121270128132100)) (node (lf 135801968320663) (lf 8486466139891008454702) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 1022438071088152588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 828740400520101902) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627467) (lf 1144014369366392839) (lf 7969849224932702535736) (lf 12550627467)) (node (lf 17114325179) (lf 1144034160575987764) (lf 17114325179) (lf 17114325179)) (node (lf 6376071201) (lf 138003608223776) (lf 6376071201) (lf 6376071201)) (node (lf 141304358887647) (lf 1044917583901622294) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127005338443943) (lf 1144040757645852679) (lf 1153040265016705092) (lf 127005338443943)) (node (lf 14027399367) (lf 918836586618650682) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404901) (lf 1022439173821022268) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309863) (lf 7969840201240773361690) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3506533) (lf 140750642249760) (lf 303109)) (node (lf 8781505959783715651726) (lf 1135033558256893996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579089) (lf 1026940569861783642) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312604388730732592) (lf 7969732107153134878732) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1433743) (lf 125353386082348) (lf 8117423167627042734118) (lf 1433743)) (node (lf 11511308765289750265880) (lf 8855473078959908634670) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52233044189259) (lf 1022431474152505358) (lf 52233044189259) (lf 52233044189259)) (node (lf 8523800679) (lf 1153012773601722382) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819062927) (lf 1135009369000722439) (lf 1153042463234687032) (lf 12819062927)) (node (lf 140750240579760) (lf 7527109351664846848054) (lf 140750240579760) (lf 140750240579760)) (node (lf 1859779) (lf 1044959919126413348) (lf 1859779) (lf 1859779)) (node (lf 3293443) (lf 7969822184643240591382) (lf 3293443) (lf 3293443))) (node (node (lf 3288670245) (lf 918829986595848236) (lf 1153042464845299792) (lf 3288670245)) (node (lf 14698520779) (lf 8855464078357723643962) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 1044959921273897028) (lf 892971) (lf 892971)) (node (lf 3522869) (lf 747687700647411744) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204817) (lf 3285391) (lf 1044956066809085984) (lf 204817)) (node (lf 1466419) (lf 95665565106222) (lf 1466419) (lf 1466419)) (node (lf 1728709) (lf 9371981942711529554020) (lf 1728709) (lf 1728709)) (node (lf 9445818464107210014928) (lf 7674701295563557027852) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14026940557) (lf 981880382318559239) (lf 7969840213335401267248) (lf 14026940557)) (node (lf 1548349) (lf 100063611633716) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1130525562327777302) (lf 1810525) (lf 1810525)) (node (lf 13872496543862660726840) (lf 8117423154432903200782) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 87650737709102135901454371) (lf 1035945571099918422) (lf 1153035866433257532) (lf 87650737709102135901454371)) (node (lf 11953940561512800755716) (lf 9371864823832450269238) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 1022420481317765168) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8117504223624242528278) (lf 3293453) (lf 3293453))) (node (node (lf 8560118009301034123428) (lf 8053489708) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 8486466156383682871372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958091) (lf 140752723771472) (lf 1958091) (lf 1958091)) (node (lf 3522875) (lf 972868784883023904) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1812045835) (lf 3424633) (lf 7674692301558441803812) (lf 1812045835)) (node (lf 34638441930775) (lf 8412553062806469427246) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151174) (lf 1144052852273938552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 8560280119092047478796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 126450682724359) (lf 8560226095687728234544) (lf 3825475609)) (node (lf 69823216672815) (lf 1080976068271767604) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523604059) (lf 124806918242336) (lf 8523604059) (lf 8523604059)) (node (lf 114852565098911132447113276) (lf 1153042460416114702) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125355601207458) (lf 1035953267681312868) (lf 7969930293024530235454) (lf 125355601207458)) (node (lf 15503777987) (lf 9371972910223507357750) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243941) (lf 1044959920468590648) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244315) (lf 972862187813208090) (lf 3244315) (lf 3244315))) (node (node (lf 33538124849165) (lf 1026922976333217836) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 1035940072535146572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 140754334580840) (lf 8389501005) (lf 8389501005)) (node (lf 3260743) (lf 846777889042399264) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 891817184522125344) (lf 286739)) (node (lf 91277957943850287122137102) (lf 1026940568519524396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065127054) (lf 8855473100950141190230) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718439) (lf 882782497342226444) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758505101) (lf 112159246352389) (lf 8117360117232259432486) (lf 13758505101)) (node (lf 9076626847213796245654) (lf 9371909855430677545006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131061) (lf 936826793187606542) (lf 8121131061) (lf 8121131061))) (node (node (lf 1548443) (lf 963872580610506759) (lf 8191237175415384080440) (lf 1548443)) (node (lf 12819341497) (lf 1135032458745249844) (lf 12819341497) (lf 12819341497)) (node (lf 6241787937) (lf 17181925408) (lf 6241787937) (lf 6241787937)) (node (lf 9445881521099733975230) (lf 8191093041535610290198) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005875298467) (lf 1144046255204073479) (lf 1153049061109858372) (lf 127005875298467)) (node (lf 14564270277) (lf 8486466146488078221370) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 140752723607612) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457325) (lf 8117459189826991996954) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3457383) (lf 1044943972181000224) (lf 188423)) (node (lf 62125695688749) (lf 1144046255204073516) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151123) (lf 1035947769116541018) (lf 5839151123) (lf 5839151123)) (node (lf 141303419363505) (lf 7674638245168773726220) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288473615) (lf 8053424135) (lf 8191246172719034187814) (lf 3288473615)) (node (lf 1531963) (lf 1080959576134516782) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 140752723230734) (lf 52232909840411) (lf 52232909840411)) (node (lf 7986798647) (lf 8117360104038119899150) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966513807) (lf 963882479503720524) (lf 7674701321951836094524) (lf 14966513807)) (node (lf 5570601027) (lf 8486340043499488362550) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280644) (lf 846767996055027750) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 7969840199041750106134) (lf 3514795) (lf 3514795))) (node (node (lf 7046832169) (lf 1035923578652311596) (lf 1153042465382170712) (lf 7046832169)) (node (lf 1663115) (lf 8855473085556978401338) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 1022438074980466758) (lf 909355) (lf 909355)) (node (lf 3522871) (lf 855774093314916384) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598041) (lf 3457393) (lf 140753058463776) (lf 598041)) (node (lf 3959840787) (lf 7527091332868290822190) (lf 3959840787) (lf 3959840787)) (node (lf 1777861) (lf 1135032458745413732) (lf 1777861) (lf 1777861)) (node (lf 9445818464106941382832) (lf 8191237151226128269324) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3422740499) (lf 1080959575597105159) (lf 8117423173124600873008) (lf 3422740499)) (node (lf 68723570810925) (lf 963872580610506804) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369933) (lf 124804904779802) (lf 8389369933) (lf 8389369933)) (node (lf 1007707) (lf 8117459183229922230286) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 1135024762902249558) (lf 8191345264005464424508) (lf 11476983971)) (node (lf 125907840344261) (lf 963870383869182006) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214755541699262988326) (lf 1022435874480783408) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244303) (lf 8117540252421261557782) (lf 3244303) (lf 3244303))) (node (node (lf 3959808043) (lf 918834384642424876) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 9371909871923351961676) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 1130525566756962392) (lf 2056395) (lf 2056395)) (node (lf 3244351) (lf 140748628738080) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11476770955) (lf 3187075) (lf 7674701308757696561188) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 9297996778346138517550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110882003) (lf 1022401787203895308) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 675618011578810382) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707987) (lf 138547525812276) (lf 8560262124484747264048) (lf 50031738707987)) (node (lf 12819325103) (lf 981902372551442484) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 104460248924192) (lf 14967070935) (lf 14967070935)) (node (lf 9445872513900345000124) (lf 8559982887014198624278) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 1135032459483644004) (lf 1153035866567475262) (lf 1368103)) (node (lf 1646665) (lf 9371981917422762115126) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 882808887701962812) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277089) (lf 7969732114849716273178) (lf 3277089) (lf 3277089))) (node (node (lf 90673421238059478307651596) (lf 1135009369000722476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027415695) (lf 9298239989218691383372) (lf 14027415695) (lf 14027415695)) (node (lf 16980517101) (lf 7969633027961332547596) (lf 16980517101) (lf 16980517101)) (node (lf 3391821) (lf 936849882931986464) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 999903577189629984) (lf 1138823)) (node (lf 97318524477583) (lf 1144034160575987756) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965261) (lf 1080981566367072342) (lf 7583965261) (lf 7583965261)) (node (lf 17114718383) (lf 990868890009731084) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448974183116652550) (lf 9060122668) (lf 7674674288259443916838) (lf 9961448974183116652550)) (node (lf 31339772813337) (lf 981880384332185646) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901719) (lf 1022408384407977998) (lf 8120901719) (lf 8120901719)) (node (lf 16980549861) (lf 1044913185855111182) (lf 16980549861) (lf 16980549861))) (node (node (lf 1548429) (lf 1026922978682372154) (lf 8191291218610912624696) (lf 1548429)) (node (lf 17248542905) (lf 1135033558256894004) (lf 17248542905) (lf 17248542905)) (node (lf 1585318752055590944) (lf 846766896543399972) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 17249067261) (lf 7674593214670058078230) (lf 17249067261) (lf 17249067261))) (node (node (lf 8486322021408760414342) (lf 139646433427463) (lf 1153043563685855302) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 9371909862027747311674) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461608) (lf 1044959920871243838) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178801) (lf 8117540254620284813338) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3260777) (lf 999913472794427424) (lf 1237127)) (node (lf 11216124826914795094032) (lf 819750793317351470) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794259) (lf 9298239996915272777818) (lf 1794259) (lf 1794259)) (node (lf 132507057856689) (lf 1153018271025725452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435957261) (lf 819750793317302279) (lf 1153035864956862502) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 1144009971320422446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 1022418280549646358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114783927) (lf 8117396132835138928654) (lf 17114783927) (lf 17114783927))) (node (node (lf 122056126677134) (lf 1035940073541779532) (lf 1153025970828460092) (lf 122056126677134)) (node (lf 14161600707) (lf 9371783759039157452854) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 1022425978204897318) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211529) (lf 7674701301061115166742) (lf 3211529) (lf 3211529))) (node (node (lf 12416524455) (lf 1144009971319816236) (lf 8560289170271767347292) (lf 12416524455)) (node (lf 44535388921869) (lf 1080966173204283450) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133264657432618) (lf 140754334302278) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277113) (lf 990882084149297184) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3391859) (lf 6789194542823244169252) (lf 1384583)) (node (lf 102266796662946) (lf 8486322024702932336686) (lf 102266796662946) (lf 102266796662946)) (node (lf 2007237) (lf 9298240003512342544486) (lf 2007237) (lf 2007237)) (node (lf 958547) (lf 8117504218126684389388) (lf 958547) (lf 958547))) (node (node (lf 10256777027746147745798) (lf 1135002772669693998) (lf 8191237171017337569328) (lf 10256777027746147745798)) (node (lf 1548475) (lf 1080966172666970164) (lf 1548475) (lf 1548475)) (node (lf 14832853197) (lf 1022431474957811738) (lf 14832853197) (lf 14832853197)) (node (lf 2056411) (lf 8560226076996030562318) (lf 2056411) (lf 2056411))) (node (node (lf 29140078370853) (lf 1035947767908483077) (lf 1153049060572987452) (lf 29140078370853)) (node (lf 1630279) (lf 8855419040162426601526) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 140754334122032) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162391) (lf 8560280124589605617686) (lf 3162391) (lf 3162391))) (node (node (lf 12550758563) (lf 1035927976698888236) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 9298140910026889052236) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 1022439175968505948) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 882802288551657504) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624270987) (lf 3416479) (lf 7969876235535350530084) (lf 13624270987)) (node (lf 101717107957911) (lf 8412634127599762243630) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 1022413881831981068) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 8191029986742780477454) (lf 2023635) (lf 2023635))) (node (node (lf 1270064576834265106) (lf 837769595309211702) (lf 1153043562209460272) (lf 1270064576834265106)) (node (lf 1564855) (lf 117655797940276) (lf 1564855) (lf 1564855)) (node (lf 17114587351) (lf 124807857881120) (lf 17114587351) (lf 17114587351)) (node (lf 69826975227967) (lf 828744798566613014) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 30239724199971) (lf 1080990361923141637) (lf 1153040264614051902) (lf 30239724199971)) (node (lf 7047028807) (lf 1135007169977974838) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 936852083230507068) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 1153012774407028762) (lf 3195173) (lf 3195173))) (node (node (lf 26941189349391) (lf 1026932871938015276) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040845521) (lf 9372081008709192351820) (lf 16040845521) (lf 16040845521)) (node (lf 16980484301) (lf 6051207673089068548108) (lf 16980484301) (lf 16980484301)) (node (lf 3178833) (lf 1044936275599491104) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 936852081955274784) (lf 548869)) (node (lf 61026184060943) (lf 981902372551442476) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966907023) (lf 9298140915524447191126) (lf 14966907023) (lf 14966907023)) (node (lf 8523735143) (lf 8559982881516640485388) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 1153035864822644772) (lf 9887652990688889487364)) (node (lf 105015642841255) (lf 9371864819434403758126) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 1022425976460066828) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 738668406630514702) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 1080963975187660854) (lf 8191201146618365050936) (lf 12550627467)) (node (lf 105015911309487) (lf 1080983764853276724) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376104017) (lf 124809334456352) (lf 6376104017) (lf 6376104017)) (node (lf 14093884496544902398014) (lf 972859988789952534) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120685952352403462) (lf 1135033558256893957) (lf 8191291225207982391364) (lf 88859811120685952352403462)) (node (lf 7047094345) (lf 8412634134196832010298) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 990895278759051324) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 8117396139432208695322) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3391845) (lf 990899676335603744) (lf 1597603)) (node (lf 7010555477762724118670) (lf 1144039658134208556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948553) (lf 9372081014206750490710) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992432) (lf 7231862344203410636812) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745239183) (lf 117653515894789) (lf 1153024869840420902) (lf 11745239183)) (node (lf 66524279119897) (lf 1026916380605972526) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564384969) (lf 1130506870092955662) (lf 14564384969) (lf 14564384969)) (node (lf 8121147495) (lf 7305658328797149446158) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111055) (lf 1080966174210916410) (lf 1153040264211398712) (lf 10403111055)) (node (lf 17248493745) (lf 138546787582004) (lf 17248493745) (lf 17248493745)) (node (lf 811043) (lf 1022435873675477028) (lf 811043) (lf 811043)) (node (lf 3195139) (lf 8191147084731138834454) (lf 3195139) (lf 3195139))) (node (node (lf 3288670247) (lf 95661001654316) (lf 1153040265822011472) (lf 3288670247)) (node (lf 6107521035) (lf 9298140900131284402234) (lf 6107521035) (lf 6107521035)) (node (lf 909421) (lf 1022435875822960708) (lf 909421) (lf 909421)) (node (lf 3391797) (lf 1153042461221421082) (lf 3391797) (lf 3391797)))) (node (node (node (lf 335879) (lf 3457387) (lf 1044953867785797664) (lf 335879)) (node (lf 16174686377) (lf 1026916379263402030) (lf 16174686377) (lf 16174686377)) (node (lf 14564352197) (lf 8855473108646722584676) (lf 14564352197) (lf 14564352197)) (node (lf 141303419314353) (lf 7969840193544191967244) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456911) (lf 963865983540641797) (lf 1153049059096592422) (lf 11879456911)) (node (lf 9224227824150619963546) (lf 981884780365135924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 1022435872735952918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496543863466164312) (lf 8117414147233648443406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 158331889188880) (lf 1144026464598868044) (lf 7969930291925018607676) (lf 158331889188880)) (node (lf 11953832472922519257092) (lf 8855355989767643299894) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8707908163813707907236) (lf 140754334040102) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178765) (lf 8117459187627968741398) (lf 3178765) (lf 3178765))) (node (node (lf 12416589993) (lf 119852807651372) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 9372080998813587701818) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 1022439175163199568) (lf 1941675) (lf 1941675)) (node (lf 3440955) (lf 828753594659684384) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109962438246534) (lf 3252619) (lf 7969822192339821985828) (lf 109962438246534)) (node (lf 11363716799950764785700) (lf 7527109347266800336942) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 52232775720983) (lf 1135039055815180400) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 8191327223218675843084) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 117653515960325) (lf 1153030368069730352) (lf 2214797335)) (node (lf 34638576148527) (lf 981896874993221684) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 124805575901216) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 1153040261392826382) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414891845003001860) (lf 1144034161180262490) (lf 8117459209618201296958) (lf 88255274414891845003001860)) (node (lf 14430052551) (lf 8855464076158700388406) (lf 14430052551) (lf 14430052551)) (node (lf 9076843046387410583718) (lf 1022435875017654328) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326231) (lf 828746997589868570) (lf 3326231) (lf 3326231))) (node (node (lf 33538393350181) (lf 918836583665713196) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 9298185946023162839116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 1044959923018727518) (lf 8389501029) (lf 8389501029)) (node (lf 3162439) (lf 999895880608120864) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 1044938474622779424) (lf 155659)) (node (lf 91277957943850287122169894) (lf 117655797940268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 999913480043151502) (lf 1026938370838528086) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114734831) (lf 828739301008474124) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797121270329483268) (lf 3473791) (lf 1153042461892509732) (lf 9887797121270329483268)) (node (lf 7010591510958326464662) (lf 8855401021365870575662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1022439170599796748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 846754799298019342) (lf 2007157) (lf 2007157))) (node (node (lf 14698111115) (lf 1144014369970962486) (lf 8117423177522647384120) (lf 14698111115)) (node (lf 12819292335) (lf 1035953265466703924) (lf 12819292335) (lf 12819292335)) (node (lf 6376005665) (lf 127558583386144) (lf 6376005665) (lf 6376005665)) (node (lf 141304358756543) (lf 140747554947094) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 127005875314855) (lf 1144040758250029158) (lf 8191345268403510935620) (lf 127005875314855)) (node (lf 14564270279) (lf 9298077849736501100602) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659657) (lf 1044938474623098940) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375405) (lf 1153024869035114522) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3359079) (lf 972886377069330464) (lf 565253)) (node (lf 8781505959783715618958) (lf 1144040757645852716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823225868432) (lf 9298185953719744233562) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419363561) (lf 1153011673955860492) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1187857) (lf 126450682658821) (lf 8191210143922015158310) (lf 1187857)) (node (lf 11511308765289616048152) (lf 1035923579860729902) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52233044189211) (lf 1022435872199081998) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800663) (lf 6936768483318561112078) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966546575) (lf 1135009369739460666) (lf 1153043562746331192) (lf 14966546575)) (node (lf 140750240546992) (lf 7896044233139708969014) (lf 140750240546992) (lf 140750240546992)) (node (lf 1859747) (lf 140752723410980) (lf 1859747) (lf 1859747)) (node (lf 3416479) (lf 8117396137233185439766) (lf 3416479) (lf 3416479))) (node (node (lf 3825541157) (lf 963865983540641836) (lf 1153043564356943952) (lf 3825541157)) (node (lf 13758980235) (lf 1026922977675739194) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 140752723673156) (lf 909411) (lf 909411)) (node (lf 3359031) (lf 792723697592205344) (lf 3359031) (lf 3359031)))) (node (node (node (lf 335889) (lf 3375473) (lf 140752253059104) (lf 335889)) (node (lf 3691421747) (lf 1135002771930906670) (lf 3691421747) (lf 3691421747)) (node (lf 14832836805) (lf 1080989262948466788) (lf 14832836805) (lf 14832836805)) (node (lf 9445818464107210014896) (lf 7969849200743446724620) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14027202705) (lf 981880385338818606) (lf 8117414165925346115632) (lf 14027202705)) (node (lf 33539064504365) (lf 1135007169977434164) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869901) (lf 1044959918186889238) (lf 6241869901) (lf 6241869901)) (node (lf 13872496542763149099064) (lf 1153025967741452302) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11208532131) (lf 1080981565829988359) (lf 8117540273311982485564) (lf 11208532131)) (node (lf 13758931139) (lf 8412679167994082541622) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 1130506872374657072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 8191291199919214952470) (lf 3326221) (lf 3326221))) (node (node (lf 1400875) (lf 138546787024940) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 8855401037858544992332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958059) (lf 1022438076188426328) (lf 1958059) (lf 1958059)) (node (lf 3244349) (lf 990883183660941344) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1812062219) (lf 3449251) (lf 7969840206738331500580) (lf 1812062219)) (node (lf 31339772698647) (lf 8486340039101441851438) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 138001326563388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 1153042460281896972) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 8053489671) (lf 1153035865627951152) (lf 5972959257)) (node (lf 1432179320012849198) (lf 112158239719476) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 8523604055) (lf 103360737280032) (lf 8523604055) (lf 8523604055)) (node (lf 141304224719085) (lf 1153043559927758862) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125355601207458) (lf 1080989262411497479) (lf 8117504245614475083838) (lf 125355601207458)) (node (lf 127008023044291) (lf 8855473083357955145782) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 140752723574840) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178785) (lf 990876586591125530) (lf 3178785) (lf 3178785))) (node (node (lf 59927477723173) (lf 1035930175722176556) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898083468) (lf 9298194953222417596492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 639588115048153100) (lf 8389500973) (lf 8389500973)) (node (lf 3293511) (lf 855785088431357984) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 936853181466918944) (lf 548883)) (node (lf 91277957943849737030778894) (lf 1080983764853276716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978770662473870) (lf 1035945570093285462) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958119) (lf 891789696731185164) (lf 1958119) (lf 1958119))) (node (node (lf 112159850864778) (lf 126452897726469) (lf 8191147093527231856678) (lf 112159850864778)) (node (lf 9076653869361651826838) (lf 8412697177994545545262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 124804099473422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 972855590743441422) (lf 8389566565) (lf 8389566565))) (node (node (lf 1810587) (lf 963872583899070522) (lf 1153030368606601272) (lf 1810587)) (node (lf 12819341489) (lf 1144039658134208564) (lf 12819341489) (lf 12819341489)) (node (lf 5973352481) (lf 1022408385884373028) (lf 5973352481) (lf 5973352481)) (node (lf 9445881521099197104318) (lf 8560027923010472411158) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875364007) (lf 1144046255808168048) (lf 1153040265150922822) (lf 127005875364007)) (node (lf 15638012101) (lf 8855401027962940342330) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 140754334220348) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522861) (lf 7969930273233320935450) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3539303) (lf 140750776483872) (lf 319495)) (node (lf 62125695688721) (lf 138546787581996) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107586627) (lf 9298194960918998990938) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 7969786150348663422988) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957263) (lf 139646432804871) (lf 7969930279830390702118) (lf 5435957263)) (node (lf 34638710399003) (lf 9298239972726016966702) (lf 34638710399003) (lf 34638710399003)) (node (lf 50033349713947) (lf 140754333843470) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986667575) (lf 1153018271159943182) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966841495) (lf 981896878013235276) (lf 7969849227131725791292) (lf 14966841495)) (node (lf 5570650179) (lf 8855274924974350483510) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304280612) (lf 1022420480646676518) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 8117414151631694954518) (lf 3547567) (lf 3547567))) (node (node (lf 7046897705) (lf 1080959575597105196) (lf 8560289168072744091736) (lf 7046897705)) (node (lf 14698504387) (lf 1035930176930496570) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 1022439174492110918) (lf 811083) (lf 811083)) (node (lf 3178809) (lf 882795691481792544) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598057) (lf 3482023) (lf 7969741127546529169444) (lf 598057)) (node (lf 12550856883) (lf 7896026214343152943150) (lf 12550856883) (lf 12550856883)) (node (lf 2007257) (lf 1144039658134372452) (lf 2007257) (lf 2007257)) (node (lf 9445818463007429755056) (lf 1153029266142167052) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5570256915) (lf 1080959577141149742) (lf 8191210149419573297200) (lf 5570256915)) (node (lf 1423171021246464044) (lf 981886979388424244) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 14832853197) (lf 846761398985261082) (lf 14832853197) (lf 14832853197)) (node (lf 1007675) (lf 1153030365788028942) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 1144031961552699399) (lf 8560280145480326545468) (lf 12013854883)) (node (lf 15369576645) (lf 9298122883533751631926) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563297027211302) (lf 1022438073504071728) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260687) (lf 8191327228716233981974) (lf 3260687) (lf 3260687))) (node (node (lf 11745452195) (lf 963870381587218476) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 8486484170782192386124) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 1044959922616074328) (lf 2056363) (lf 2056363)) (node (lf 3309887) (lf 828759092217905184) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13624254603) (lf 3219847) (lf 8117423166527531106340) (lf 13624254603)) (node (lf 93696104703966975552176150) (lf 9371783754641110941742) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 124803965255692) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 7305586271203111387150) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707979) (lf 139646432870407) (lf 1153040263674527792) (lf 50031738707979)) (node (lf 1564859) (lf 1026938369496236084) (lf 1564859) (lf 1564859)) (node (lf 17114587355) (lf 124807320944672) (lf 17114587355) (lf 17114587355)) (node (lf 9445872513899808129212) (lf 738672804677025814) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 30239724216359) (lf 1144039658134208517) (lf 8117540274411494113342) (lf 30239724216359)) (node (lf 4899528773) (lf 1080963974181027894) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 1022424880169648188) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293473) (lf 1153011674895384602) (lf 3293473) (lf 3293473))) (node (node (lf 90673421238057828838834188) (lf 1144016568389681196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966988999) (lf 9372026965513663807564) (lf 14966988999) (lf 14966988999)) (node (lf 16175177933) (lf 8117206980551277395980) (lf 16175177933) (lf 16175177933)) (node (lf 3440973) (lf 972878680487821344) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1044939574134423584) (lf 1335431)) (node (lf 105015240155279) (lf 1035953265466703916) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226405969936) (lf 9298239994716249522262) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958063) (lf 999876089398689804) (lf 1958063) (lf 1958063))) (node (node (lf 1215997189231337478) (lf 100064618266668) (lf 8117396146029278461990) (lf 1215997189231337478)) (node (lf 66524279136309) (lf 9298140893534214635566) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401625) (lf 1022413881966198798) (lf 5973401625) (lf 5973401625)) (node (lf 2072821) (lf 140747018076174) (lf 2072821) (lf 2072821))) (node (node (lf 1810573) (lf 1035930175722176517) (lf 1153035866164822072) (lf 1810573)) (node (lf 17248542897) (lf 1144040757645852724) (lf 17248542897) (lf 17248542897)) (node (lf 1859683) (lf 1022420480512458788) (lf 1859683) (lf 1859683)) (node (lf 17249067249) (lf 8117315072439892623382) (lf 17249067249) (lf 17249067249))) (node (node (lf 8486322024707362447494) (lf 139647037456504) (lf 1153049061244076102) (lf 8486322024707362447494)) (node (lf 8560262142083443769540) (lf 8412697184591615311930) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 140750239850558) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211569) (lf 8191327230915257237530) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3309929) (lf 1044949469739221024) (lf 1368199)) (node (lf 11216124826914660876304) (lf 837765192095268910) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728707) (lf 9372026973210245202010) (lf 1728707) (lf 1728707)) (node (lf 141303419347153) (lf 7969822179145682452492) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3288604689) (lf 819750798753185838) (lf 8191327237512327004198) (lf 3288604689)) (node (lf 94905178115550791936065562) (lf 9372080992216517935150) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 846759199962005526) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577781975) (lf 1153022669206519822) (lf 16577781975) (lf 16577781975))) (node (node (lf 122058542629014) (lf 1080976068271767559) (lf 8117450201319434911804) (lf 122058542629014)) (node (lf 8338874188302428700867) (lf 7896125297933001785398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 1022431475763118118) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227913) (lf 8117423158830949711894) (lf 3227913) (lf 3227913))) (node (node (lf 15637749927) (lf 100059182432300) (lf 1153043565162250332) (lf 15637749927)) (node (lf 51132458688525) (lf 9298239979323086733370) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 1022435876628267088) (lf 1958125) (lf 1958125)) (node (lf 3309881) (lf 999889283538255904) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3424627) (lf 7969786163542802956324) (lf 1646727)) (node (lf 33538930286629) (lf 8855256906177794457646) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269854691524) (lf 9372026979807314968678) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 958515) (lf 8191291194421656813580) (lf 958515) (lf 958515))) (node (node (lf 84023517546404981246148614) (lf 1144009971319816199) (lf 8560172052492199690288) (lf 84023517546404981246148614)) (node (lf 16980091067) (lf 102262634922036) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 1022435873004388378) (lf 16980353243) (lf 16980353243)) (node (lf 2056379) (lf 1153035863346249742) (lf 2056379) (lf 2056379))) (node (node (lf 55528357437477) (lf 1080983766396960858) (lf 7674728344649111994430) (lf 55528357437477)) (node (lf 12027664485213765386246) (lf 981884782378696758) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805189808295) (lf 846777891659677752) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 1153042460952985622) (lf 3211543) (lf 3211543))) (node (node (lf 12550758539) (lf 1080963973643681836) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 9371927886321861476428) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 1130525567025397852) (lf 7584194661) (lf 7584194661)) (node (lf 3195205) (lf 891809487940616224) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476885643) (lf 3441021) (lf 8117450188125295378468) (lf 11476885643)) (node (lf 105015777091751) (lf 8486421103894734667822) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 846753702403866636) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 1153003977508569102) (lf 2023603) (lf 2023603))) (node (node (lf 1270064576834265098) (lf 918834388602028086) (lf 1153049059767681072) (lf 1270064576834265098)) (node (lf 17114325175) (lf 1135024762163740724) (lf 17114325175) (lf 17114325175)) (node (lf 1827031) (lf 124808529051680) (lf 1827031) (lf 1827031)) (node (lf 69826975096895) (lf 846759197344530454) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 56628540203047) (lf 1080990361923141639) (lf 8191345265104976052286) (lf 56628540203047)) (node (lf 5436416069) (lf 1144014369366933558) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 1022431477239513148) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227941) (lf 7969786158045244817434) (lf 3227941) (lf 3227941))) (node (node (lf 34637904994343) (lf 1080976068271767596) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966988943) (lf 8412697199984778100822) (lf 14966988943) (lf 14966988943)) (node (lf 1957999) (lf 7969669056758351577100) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 140749836845088) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 972880879511109664) (lf 90119)) (node (lf 34637770711055) (lf 1026938369496236076) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040648847) (lf 9371927891819419615318) (lf 16040648847) (lf 16040648847)) (node (lf 7449927727) (lf 1153006176397639692) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 8191327236412815376420) (lf 9887797105876965343236)) (node (lf 100617327796375) (lf 8043744282121173909550) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 1022431474018287628) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 747675606019473422) (lf 1859763) (lf 1859763))) (node (node (lf 14698111115) (lf 1135007170716205110) (lf 1153024871048380472) (lf 14698111115)) (node (lf 12819325111) (lf 119854821228596) (lf 12819325111) (lf 12819325111)) (node (lf 6376103969) (lf 138003473989664) (lf 6376103969) (lf 6376103969)) (node (lf 14093884496544365527102) (lf 990874387567869974) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100616656707747) (lf 1135033558995271782) (lf 1153035866970128452) (lf 100616656707747)) (node (lf 7047159881) (lf 8486421110491804434490) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642281) (lf 1022438074309378108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 1153022670011826202) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106663500660870) (lf 3424613) (lf 999906875724562464) (lf 106663500660870)) (node (lf 8781505959783715651750) (lf 1080990361923141676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948497) (lf 8486529214475047567450) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510795824) (lf 7305649320498383061004) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11745222795) (lf 125351036813317) (lf 7674701309857208188966) (lf 11745222795)) (node (lf 11511025036863824265240) (lf 9298185929530488422446) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564376776) (lf 1022424877082640398) (lf 14564376776) (lf 14564376776)) (node (lf 8121147479) (lf 7969741115451901263886) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819062935) (lf 102263642062906) (lf 8191345261806441168952) (lf 12819062935)) (node (lf 104466222612656) (lf 139646433427508) (lf 104466222612656) (lf 104466222612656)) (node (lf 1876195) (lf 1022438072698765348) (lf 1876195) (lf 1876195)) (node (lf 3227907) (lf 1153018271696814102) (lf 3227907) (lf 3227907))) (node (node (lf 3825541159) (lf 819750793317302316) (lf 8191345275000580702288) (lf 3825541159)) (node (lf 1679563) (lf 9371927876426256826426) (lf 1679563) (lf 1679563)) (node (lf 893027) (lf 1022438074846249028) (lf 893027) (lf 893027)) (node (lf 3424565) (lf 1153043560733065242) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598023) (lf 3506539) (lf 140751984590880) (lf 598023)) (node (lf 16174686353) (lf 1035923578652360750) (lf 16174686353) (lf 16174686353)) (node (lf 1777875) (lf 1035953266674679908) (lf 1777875) (lf 1777875)) (node (lf 132506789224625) (lf 8117414146134136815628) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940559) (lf 963865983540641799) (lf 8560118009296671146032) (lf 14026940559)) (node (lf 9224218816401005428890) (lf 1026920777309929524) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 1022438071759241238) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496543863466164280) (lf 1153024868229808142) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1335331) (lf 981902375571374166) (lf 8117504244514963456060) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 918834387595395126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 1022418282294476848) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195149) (lf 8191246163922941165590) (lf 3195149) (lf 3195149))) (node (node (lf 15637815465) (lf 125351036878892) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 8043744298613848326220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 1130525566220091472) (lf 1958115) (lf 1958115)) (node (lf 3473723) (lf 855775192826560544) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3375481) (lf 8117396144929766834212) (lf 1138699)) (node (lf 1499191) (lf 7896044228741662457902) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1144046255204139120) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 1153040261258608652) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 125351036878855) (lf 7969930285327948841008) (lf 3825410071)) (node (lf 69823216705591) (lf 1026932871938015284) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 124805710135328) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 8191345238716696985614) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125905424130211) (lf 1035953265466703877) (lf 8191246185913173721150) (lf 125905424130211)) (node (lf 15503794375) (lf 1026920778652483638) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 1022438074040942648) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 846761396367786010) (lf 3162395) (lf 3162395))) (node (node (lf 26941055082509) (lf 963872580610506796) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 9371972922318135263308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 140752723886174) (lf 7315693645) (lf 7315693645)) (node (lf 3211591) (lf 1044931877552914464) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 140750105313312) (lf 286731)) (node (lf 91277957880799342247591950) (lf 1135024762163740716) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071971074081079438) (lf 9298185951520720978006) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974511) (lf 846753699786391564) (lf 1974511) (lf 1974511))) (node (node (lf 9731940491) (lf 3506559) (lf 6789194543922755797030) (lf 9731940491)) (node (lf 9076653869361651925158) (lf 963865985822670894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1044959917515800588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389599349) (lf 855761998686978062) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698373275) (lf 918836587625283642) (lf 8191210153817619808312) (lf 14698373275)) (node (lf 140200551833775) (lf 1080989262411497524) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241853521) (lf 17180680224) (lf 6241853521) (lf 6241853521)) (node (lf 9445881521099734106334) (lf 7969732112650693017622) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100617059360931) (lf 1135039056553410672) (lf 1153042464039993412) (lf 100617059360931)) (node (lf 15638012103) (lf 9371864826031473524794) (lf 15638012103) (lf 15638012103)) (node (lf 128108608659625) (lf 1044959920737026108) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391789) (lf 1153025968546758682) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3408231) (lf 990900775847247904) (lf 1105927)) (node (lf 8781505959233624260750) (lf 131949449314348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 9371972930014716657754) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 8117315066942334484492) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1140973581) (lf 126450682658823) (lf 1153025969352065062) (lf 1140973581)) (node (lf 12416639145) (lf 9298194936729743179822) (lf 12416639145) (lf 12416639145)) (node (lf 51133398212635) (lf 1022438071222370318) (lf 51133398212635) (lf 51133398212635)) (node (lf 8523800631) (lf 7674638246268285353998) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966841499) (lf 1144016568389681159) (lf 1153049060304551992) (lf 14966841499)) (node (lf 140750106329264) (lf 8043618185729653817398) (lf 140750106329264) (lf 140750106329264)) (node (lf 1876069) (lf 1022413883576811558) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 8191183113528157863958) (lf 3449251) (lf 3449251))) (node (node (lf 7046766629) (lf 981880382318559276) (lf 8191345279398627213400) (lf 7046766629)) (node (lf 1663171) (lf 9298185936127558189114) (lf 1663171) (lf 1663171)) (node (lf 1007727) (lf 1022431477910601798) (lf 1007727) (lf 1007727)) (node (lf 3408183) (lf 828752495148040224) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598033) (lf 3408241) (lf 1044957166320730144) (lf 598033)) (node (lf 3959857203) (lf 1144009971319865390) (lf 3959857203) (lf 3959857203)) (node (lf 1810649) (lf 9298240002412830916708) (lf 1810649) (lf 1810649)) (node (lf 8892402629997261095088) (lf 1153025967607234572) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 936845489248256140) (lf 1035923578652311557) (lf 1153024870511509552) (lf 936845489248256140)) (node (lf 68723570860085) (lf 1144014369366392884) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369947) (lf 140752723296278) (lf 8389369947) (lf 8389369947)) (node (lf 1024123) (lf 1153029266276384782) (lf 1024123) (lf 1024123))) (node (node (lf 11476967587) (lf 1080981567373705302) (lf 8191327249606954909756) (lf 11476967587)) (node (lf 15369543875) (lf 8486466144289054965814) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 1022424879364341808) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 8560226081394077073430) (lf 3162383) (lf 3162383))) (node (node (lf 3154485291) (lf 139646432870444) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 963882478497087564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859787) (lf 1130524467245318232) (lf 1859787) (lf 1859787)) (node (lf 3309885) (lf 999890383049900064) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9597722763) (lf 3473785) (lf 8117414159328276348964) (lf 9597722763)) (node (lf 34638307581975) (lf 8855274920576303972398) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215052822) (lf 1022395190134030348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056437) (lf 1153043559793541132) (lf 2056437) (lf 2056437))) (node (node (lf 5973155865) (lf 9060679732) (lf 8117540266714912718896) (lf 5973155865)) (node (lf 1432213954964701230) (lf 1135019264605519924) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 69825364451415) (lf 124807186710560) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345131228) (lf 1153049057485979662) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15302172834) (lf 1080989263955099748) (lf 8191291221909447508030) (lf 15302172834)) (node (lf 15503909063) (lf 1035927977907241014) (lf 15503909063) (lf 15503909063)) (node (lf 57731273498697) (lf 855787289937690684) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211553) (lf 1044919782924877850) (lf 3211553) (lf 3211553))) (node (node (lf 90673421238059478307651620) (lf 1080966172666970156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027415751) (lf 9371981929517390020684) (lf 14027415751) (lf 14027415751)) (node (lf 7315497005) (lf 6493893502061884063756) (lf 7315497005) (lf 7315497005)) (node (lf 3342663) (lf 882806686598234144) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 972881979022753824) (lf 548899)) (node (lf 97318524510375) (lf 119854821228588) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 9298194958719975735382) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 936825693675978764) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 139647037456389) (lf 8560081975002093977638) (lf 1171471)) (node (lf 9076653868811560468630) (lf 8486484154289517969454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 137998239006734) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 990869989521358862) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684845197) (lf 981886979388424199) (lf 7969930289725995352120) (lf 12684845197)) (node (lf 17248542909) (lf 1080990361923141684) (lf 17248542909) (lf 17248542909)) (node (lf 1585318752055656528) (lf 1022413883442593828) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 9408965512754617893054) (lf 1153011674626949142) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6715398561535624495238) (lf 138547525812344) (lf 8191345269503022563398) (lf 6715398561535624495238)) (node (lf 14564335817) (lf 963872582892437562) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388457) (lf 1022424880303865918) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457327) (lf 8117504225823265783834) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3211625) (lf 972891874627551264) (lf 581639)) (node (lf 11215841098488869093392) (lf 139646433427500) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586579) (lf 9371981937213971415130) (lf 6107586579) (lf 6107586579)) (node (lf 141303419347177) (lf 8117360102938608271372) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214731789) (lf 139647037456428) (lf 8117504232420335550502) (lf 2214731789)) (node (lf 94905178124558541550665770) (lf 9372026949020989390894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 124804636344342) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114783975) (lf 7674674275065304383502) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966841487) (lf 1026932871938015239) (lf 8117423179721670639676) (lf 14966841487)) (node (lf 13356277955) (lf 837769594302578742) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1022421580158320678) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 8191201127926667378710) (lf 3383707) (lf 3383707))) (node (node (lf 11342766245) (lf 95665565057068) (lf 1153043564893814872) (lf 11342766245)) (node (lf 14698504331) (lf 9298194943326812946490) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 1044959921408114758) (lf 811051) (lf 811051)) (node (lf 3211577) (lf 936838887815544864) (lf 3211577) (lf 3211577)))) (node (node (node (lf 79791760605869320014184452) (lf 3539313) (lf 8560036937906308562980) (lf 79791760605869320014184452)) (node (lf 12282388643) (lf 8043600166933097791534) (lf 12282388643) (lf 12282388643)) (node (lf 1810629) (lf 9372081021903331885156) (lf 1810629) (lf 1810629)) (node (lf 974965) (lf 8117459182130410602508) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 95666572296238) (lf 1153025970023153712) (lf 1237015)) (node (lf 1423205656064114732) (lf 1026922976333217844) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16980353243) (lf 1022420479841370138) (lf 16980353243) (lf 16980353243)) (node (lf 2072827) (lf 7969930266636251168782) (lf 2072827) (lf 2072827))) (node (node (lf 8338730055520019054755) (lf 1144031962157006934) (lf 1153042463503122492) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 9371909859828724056118) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288199) (lf 1044959919931719728) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293455) (lf 1153040261929697302) (lf 3293455) (lf 3293455))) (node (node (lf 12550791339) (lf 981884780365135916) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323589) (lf 8855419052257054507084) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 140752723837016) (lf 1663147) (lf 1663147)) (node (lf 3350935) (lf 846773490995822624) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10403045515) (lf 3375485) (lf 8191210142822503530532) (lf 10403045515)) (node (lf 93696104730988573316399126) (lf 7896125293534955274286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 1022407284762116108) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 7969669057857863204878) (lf 2056439) (lf 2056439))) (node (node (lf 1270046982567772170) (lf 139647037456436) (lf 8191345257408394657840) (lf 1270046982567772170)) (node (lf 17114325179) (lf 1035945568885194804) (lf 17114325179) (lf 17114325179)) (node (lf 1827035) (lf 138001460477984) (lf 1827035) (lf 1827035)) (node (lf 9335178535360133824700) (lf 747680004065984534) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 56628003282983) (lf 1144039658134208519) (lf 8191327250706466537534) (lf 56628003282983)) (node (lf 5436416071) (lf 9298239977124063477814) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243881) (lf 891816086956720188) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457315) (lf 6936723453919357091866) (lf 3457315) (lf 3457315))) (node (node (lf 1433647) (lf 963882476215304236) (lf 1433647) (lf 1433647)) (node (lf 16040730823) (lf 1135019264605880396) (lf 16040730823) (lf 16040730823)) (node (lf 16980484325) (lf 1152999579327774732) (lf 16980484325) (lf 16980484325)) (node (lf 3457357) (lf 990893079265738784) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 140750239547424) (lf 1597575)) (node (lf 96218744414351) (lf 1080989262411497516) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 9372026971011221946454) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 1044912086343483404) (lf 1974385) (lf 1974385))) (node (node (lf 1215997189164187654) (lf 102263641554988) (lf 8560118003799113007142) (lf 1215997189164187654)) (node (lf 66524279136297) (lf 9371927869829187059758) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901705) (lf 1022418280012775438) (lf 8120901705) (lf 8120901705)) (node (lf 2007269) (lf 7969732108252646506510) (lf 2007269) (lf 2007269))) (node (node (lf 1810621) (lf 1035930175722176519) (lf 8117540271112959230008) (lf 1810621)) (node (lf 12685090993) (lf 131949449314356) (lf 12685090993) (lf 12685090993)) (node (lf 827491) (lf 1022421580024102948) (lf 827491) (lf 827491)) (node (lf 17249050865) (lf 8191102048734865047574) (lf 17249050865) (lf 17249050865))) (node (node (lf 8486322024707295297670) (lf 1144052852273938437) (lf 8117540284307098763344) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8486484160886587736122) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 140752723623998) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260721) (lf 1153040262198132762) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3342697) (lf 140751447654432) (lf 1630343)) (node (lf 11879702697) (lf 918829986595897390) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 1135026961187274842) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347121) (lf 1153022669072302092) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5436088337) (lf 837765192095219719) (lf 1153040263003439142) (lf 5436088337)) (node (lf 94905178124557991190806554) (lf 837769590141796404) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 1022420479572934678) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781943) (lf 7010609502809062080526) (lf 16577781943) (lf 16577781943))) (node (node (lf 122058542629006) (lf 1080976069815566412) (lf 8191237177614407335996) (lf 122058542629006)) (node (lf 1613893) (lf 8043699250522946633782) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022438072832983078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260681) (lf 8191210135125922136086) (lf 3260681) (lf 3260681))) (node (node (lf 11879653541) (lf 102258474123308) (lf 1153049062720471132) (lf 11879653541)) (node (lf 51132727140421) (lf 9372026955618059157562) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 1130522267685158992) (lf 1941731) (lf 1941731)) (node (lf 3326265) (lf 1044925280483049504) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1384593) (lf 3473779) (lf 8560081973902582349860) (lf 1384593)) (node (lf 93091568025198314593337380) (lf 819750797746552878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1135033558257041510) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 8560226075896518934540) (lf 974947) (lf 974947))) (node (node (lf 10256777044238889312262) (lf 1144009971924451374) (lf 1153029268558086192) (lf 10256777044238889312262)) (node (lf 16980091067) (lf 1135009369000722484) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 1022438072027676698) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 8117540248023215046670) (lf 2072701) (lf 2072701))) (node (node (lf 55528894341157) (lf 119855828107354) (lf 7969876249829001691198) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 9298140897932261146678) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394310) (lf 1022420481854636088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227927) (lf 8560289131788860375062) (lf 3227927) (lf 3227927))) (node (node (lf 837765199679471754) (lf 100063611633708) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793800333) (lf 8486529206778466173004) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 1044959922884509788) (lf 8389533805) (lf 8389533805)) (node (lf 3227973) (lf 936845484885409824) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624369291) (lf 3473789) (lf 7969930278730879074340) (lf 13624369291)) (node (lf 105015777091735) (lf 8855355985369596788782) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 1022420478901846028) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056419) (lf 693632410088325134) (lf 2056419) (lf 2056419))) (node (node (lf 1269899) (lf 963870381587218437) (lf 7674692312553558081592) (lf 1269899)) (node (lf 1564847) (lf 1144031961552699444) (lf 1564847) (lf 1564847)) (node (lf 17114587351) (lf 138002668584992) (lf 17114587351) (lf 17114587351)) (node (lf 69826438225983) (lf 855766396733489174) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88858040197222780681601030) (lf 1080990363466727526) (lf 1153042463637340222) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 9372080996614564446262) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227497) (lf 972880880249536572) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260709) (lf 1153018271965249562) (lf 3260709) (lf 3260709))) (node (node (lf 26941189316623) (lf 112158239719468) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730767) (lf 8486484176279750525014) (lf 16040730767) (lf 16040730767)) (node (lf 7584211047) (lf 8191029985643268849676) (lf 7584211047) (lf 7584211047)) (node (lf 3408215) (lf 855787287454646304) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p36570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e45929277162149f617a927b85b60b1293cc87f0fef21543fb52778d2a1b9293ac10b004d49ce312927190f221ec427526fa3ae2132936c887109949ae1d086d124d32224396880d110a1cdc43b84d10dc6196c25b52478a52491a933c60124cb1b4438152478b86491a931c15504aa067a930c0ab03ae0c24115525f8d820384148525da48222123ccc68909291cd639a8798906321b4418525b839e08cc1064843908616ea92cc4170c4d495e16d8adca4ab1c24929d23d041949462dd8811249f2154422524d860e0b02925c251056d49260e98251057d491e34f8542a48b186459347018da21c02921c80b2483221c43b42138da21c2491e8212a47f21543cb523d8f2e2154446523b8556015c3dd873f90961cfa919c1b7246548e601e81b90432065a91bc8750edd03f621f84c281f703f400680faa46b02dc0a24009800e002407b51c78d7e471a239c47308f21a2a913c55b071e489a919c14d02d548c60a981de9fa318541d385d89f573eac7e881a31f7d3eae0d481af1f5548be1ee8094a44f00f4913522d801e00040d68160a4570eac2ec522990ea1e72913c19b004a0dc2912c03f071e0192911d0530c4240fa910c3990c8616823bdc8750ef5487e0db803d029a066a90ec03d0376019290dc03d037206723f2c8730fc9486636787c10f921cdc3998877102612e425d865b0b521baa90bc39900c9485630e8414821b04340135213910e1f02906c6d104a21abc15f91ff0e05482e9048516a3eb1cb444451f183b607748e4d1c9099147a61b48026a26344c472083c12265479e055822aa3cb1b44174860903a61c1c8ff82baa3c3147c34c85e923e94746070848e988b1b6c26c8c44a39f1b6c26d8c4484a7289c8f08c5b04a630c4609c4dd02061b5c6094c458206304e27b83b10989094e51391e118b6138c12946fb8a4e1502129ca2704a61bec5d947c385860b1433a85c50ded1bee08091e118b60b8436b82f523a20b0a129cc5d144e1bec39b878d0f46478462d91e5239e222439687c309d60b84368897d03a2304c8f382e322a60adc15d8137026a094412980f520123b1479a80b101ca036404c875f10ca1d4a609cc5d144e1bec39b878d0f46478462d91e5239e2224396885b05c21b5c8f482e723ce304c5b6867504ae1bdc58b85f7188a05bc0af906ea3d3478462d91e505c2479c89b4c1385c21b5c36882e716da479c6c28d8718b21a8c58b824f0d2619ac217843118261a748e9c6c10d15473e51384eb05c21b5c36891d318b21a8c38282e3239e2ecc8f3c2cd162d473e36891cf2429474e27582e10dae1b448a991d31556479c40987330f9247a45d991cf02020c2416151e9962e0744368824f056e0af417180f10246316404186a30d26098438082990b4a0c9c11881f2a3cf1b4490651e5a3c2316c8f28c31099a479c5f451e589961b5c08191f309961b5c2e1869d23c9478637d873710ee31743689201162d1bee62e86d10f82202c44291f118b6484c8f086fb242e2ecc0e882d124160ba41718aab242203c48f486690579485e36886dd239e0bd490ac1010585478627584ed1862304c36d810323c11bee62e86fb18b51bfe070813c8df70b2c90986d10dfe198435686af18262db407086fb0e0e0b8c09e91e981e2040c61884cf09711bee3578b6d0d5a304c07086630da216cc30486fb15560adc18680ab176604040a146ffa4261b44382870105c6182455580ab0dfe30c4081813e8dff1b4438085b10e0a0b8c26784b723d210c45d986ff1825484e36884e709ee30c4267920d89fa304c356843124194846055813ea4171b4415b82bb0cc603c438284e709d613b46188c130db647828f8c2e109c61b5c9058c31020648448f886f6a4231b5c2e191f2a4171b5c62e920b17d2483e2fd91d4a41b1c042d884b6a41713ac442880b0da213341d084b7097619842188c130e0a0b8c8f48bb309fa0ad48a946f389c61bca904d1d71031481e36d843f09e20ec426052058db610fc27883b10991480e29383570a91480634b85ed05a61b928fdc6d1240147be36891fb0e6e21dc8f787c30e5a2224900c7050e0e195c2d286e4a3df0ae432e91eea3ff22248fec87b0f8547ee36887c1110a0ae43318704a3f3093c15b51f789c61bba8fac15f0a6d47ce21d84c6a3e31b5c33983b1098d47be15d85ab0dc947b616d82c0a3d71b44405880d0e6e1cb443b88890dc6169438051e98dba1b4438091cf0b62182425d8aab01e2075c16451e78996133c62d86d70d3a17ec8f2c2e10ded478e368870511121cb440683a10bde477c33284b6a3a31b7433a91d117d217ec26f86f6a3c30ec421f84c8a3bf1b4430481cf0e0647762dd8889108721ec42151db8d1e17ac37251d984a20af237fc66909fa182455580ab0b6616bc37f82bf01e20bfc09f46ff89fa182455580ab0b6216bc17186ff05ce2db4070814301e2133c25d51d7910e22128eac69d0ded474e30487010d4631628e8c6d718ba13ac1d084cd0da6473c444872d101a210c25d84b701e2199417a82c5039a075c5558a270c1217bc2dd51cf84aa2db4357825912fe1c1438082e305d617f455581d7015608bc11581b9033547362638689058d472e26391c98886009a8e3c5290c2e06542b351c58d761c5a8e1c4d70981166e0e981d1136d16662cc80630b35) (ReplayFast.packedGroup 6 0x1c1c2e285c10b7a0bdc9638710900321b440051c38876470a420c5bb0c4649b442046fd8dfa2c9438385c105c21bca442c0cd00c921163ec87ca8dfb1bf44e5483390aa20ca37ec6fd110e21dc16886d50bb64b9493b84d315d91cbe2dd924f0f8d1bf637e8b0709ee1bf4975472d8daa0b9c92546fd8f82074416886d50e0e17042de86fd164e140438a872f05c6492c56546fd83a21b542e2872d05c60b9c1748acb14961bf405592b08dfb21041718885105a17142de884515da17e42fa8b11163e147c05592ef045e1bf40b98195250a2c62422c5db0b8a16f41d085bb0a4202ac907472d83a20b443e086d5056e09445658663110a4a64976870516321824277929514951c1e2ed85c50b8616f43968b270da2124c56e92e9160e1c1c58f863d0bea18fc2f985f115da272c5928b1107420744268851f25ca21fc43b8855110e211444285bb0c1218145258b1925b202ac208822b09ce0b8c38247078e5a2c9c38392e9253d49ae05581408e0f1cb4593860109262b7436885c50b7a49ac380870725c21a8435786ad05c60ba458c8acb15f6292c0ca80e1044e0c9414a526b8e5a2c9c2498add0da2176c442888710ee49ac57685fb24ee272c1688b24a4d7223442a88450e5a2c9c30092e9160e124c56e86d10bb60e849358b250bee2c444e5851f03a216ea977c49315ba1b44380870725c20ba458c92d914954bb644287c10e071b443818663056d4ba621d85c30b8213dc974472d8e5a2c1c27a872d25d72c1c2e185c108764ba626c84c0a5cf484c43b524d8c4a08c4113472f8b8216f418891c48e5b1cb456e872f0e362c94972887d10da21749268aed0bf22c4428f86950606140436a85c10b7a1c5c8e286a10d722b2c57d8251086219aa926c72d15ba1cbc38d8b2525ca21dc443880b07424932972c6d50bb61ba4971c2d11395493636a85c10b7a0c0c4068afb09fe1ae438b480d886213a425b472f899e133459285fb15d91cb6280872e8a8321ec40d4493a49a203439688890a82292c249861d25c22c6496c92c5163e090c93052d98d5a1abc57d927d15954936926854114964a7616d92b6a49b4b64592849301e2493494e52e18d561814380524da5b2493459252df8b9e1a14263529da53a4a0640f9280a5bb11741a68026a5b718742ec52d985be04042a092b714954b5e2f9871f0de14ac62fe8605241f08bc0ca8b18a39b108420751cb874e0f8a3cbc39500c91506397854109ee2c1a39bc3ab0876135426343ad8dba472c16391cd04b20eb22a0c72f0a8210c427e8afa8a83124c95886090da24b4c56586af0e122224396880d0f2e221439b8877109a12e425b839f0b520e845768541164a0b7c90745418dc61a3434a8b1109c2149c2fc83570a820f8c2b484170842188c58f520f85ea03c427287c28ecf21cc3b351f38ee61cfe39f80568f2f132c36e920f160e043c8f984cb0dba170c3cb8b2505be47528e5c6dd0bae076c0ee91caa41f132c36e84cf099a2c949078aeca5ab1dc43dcc8650f714b4e16d92aea5a3070c2d052cf85b64b3608092b6a5630b6c958480990121ef640b87bca59710c423652c98bea192a963c67d05814b163008700a587184432852c1908a16ea95fc611044d4af635c870ea5771cb443c52698da60e842f59268a5731cdc43b86e4a56f1b740eb82f305890ea61d485d8a56b02ac20852b386ae0f8a956c6d3103e4ab494052b185d62b2c957c10125494ab640587010e6e195c43b86e2a557221c40552818da612ec25c85b125014aa63688706a52b2bec93ec36f238d1bce34e86f2a41f0b7c90747c38dba1f0a93dc60d0e2947263578704903f1b3c44288890e6e1cb443b880d23911cce399881ea49b133c94e51c9897612e42d4865b0dc51e5e26784d3160e0eac576472f85ea1cbc2eb86dd020249ea397c72f02021b7493e47318dba0954926472f8202075c52591c9160e1b4c2499295164e182416d92a515961abc17587091116223439787310f621e5c17a81d714964a5459392a515960bac3578609039a1b74161824b027a04fc06b809704e60844953c29904620c9a952c6dd04aa0c1c161529583ae292c4e581db0b9a124c36e88ef061647b48e287150cfa1adc56582c31632067c0be871d06462c7c1199094a48b17b494a8700a3e310f401351ed8dba0c2c38b51c98dba23bc08784c9098a1a2426591f109261b7416482c705c60c2c18482cb164e292c36886090e0e221439b887705be2c944e585ed0dd1124e47784e70926175c0ed81dd23da2c9c2758b070dba47228f6c4930b9a1b748f68b0705ee139c38b86b909d22bea8f6c49303ba076c2eb84e70dba23bc8e4c10f2391124e9228493164e139c36e830b0e2e19f48f6524589264912950c6c101c20a5a249c6dd05ea4a848f6448d892619ec24652a38c121b4435782eb0e054a864778259250e040434484e70dba132494fc4eb160d4a760878b06a5371b44371925d25331b4435586050e0515562908554a52f14a430a836f0d7a159a94ad25d0dd14a4e294852d03314a468ee8700a51f1cdc42085baa51b16ec43b88871081204e3998812a51721ec4065289829a06dc0b4528787660ebc01343ad876e0ed401343a9875a0ea401351f5a3ea2032942c56b0aa14a0e418888aa5031984380527f8a5614b401352778bf6)) (q (ReplayFast.packedGroup 6 0x17ac269929aa4b70b84378525589361b12925c1d3057d49262a29245837e05a2906c1c70b4110362e5840ca3f342fc2a69194a3b30cdc1b851c98c321c3a443c813096d21ee2b686c490eb00a498448738da24952436c6cf2489084e304821290d70b9c90648658a424d1a431c6d523f12186290931090bf00f497b48598da24bb2406c6d310192156015924a90a7180c92d484b85ca492241dc6d12391154e290855285771b5415d45338a3e14ca2a7c5210a9d058e015816282cb00ac0b24161805605821a3c02d068d0d160168344869300b41a4408980520222045c029011502160148084810f00a4043408d8052023206ec03301b9036e01980da81bf00cc06f40d98066036204dc031013502660188098813f00c404f409d806202720c0c0350301060e01a818282ff00d40bf4185806a06121a5c02d069520e636a91d886bf00dc1af4361806e0d821aec03706b90d8e01b83628e0b1b4438245518a4215423c7c87b0f1d1fce43d87f2904b21ec4124777910e1dda416c88710591eb644387ac8033212c00c478990961e223bfc84b0efd2086425883a8f3f212c3cf475590961d523f5c84b0fd51c9e43287268fd3219441c47df90ca1f7a3c3c8650f0d1d7e432875e8fb321943f447418fb21d023d9c7d90f651eae3ec87aa8f2b1f643ca4805904220123fcc8210ff1212642a92c0829721540a5483f90aa214a413c86d10d51e9e43687a68fc721b441347d78fae1f8a41ec7d7107d1fbe3eb87ee902f205c41e47d5902e1f523e7c8170f9d1e8640b87a08f17205c3c54781902e1e02392c8750e491f7643a87dc8ed321d43b4472390e61c8a3e8c8730fa11e0e43987828cd7218c335484790c219aa3bcc85f0cd51dde42c866a8b7721242dd4743908e16ea0a5c77702951d063bc814a80af1d0c02b473b8e82015a39cc73b00ad1ca639c805680331ca400c472b8e560062393c72700311c9639280188f971f2c3ec88910e110ade36a82b6857f1b5415f42b98daa0ae215ec6d505791b8e36786e28dd71b3c37546e98d9e1ba28edc6cf23b51c26368870889771b4c25d44bf8da612fa25bc6d3096d12e636984b8897b1b4c25e45358a3e14d229bc51f0a6d1b6636c9318a62f14a498b53318bea4cc293dc6d924f54b5e36b92d6a41f13d490752bd8db24af2931c03d24c5475636b91d48de71b5c37952618c3a498207ec6db01f9489e0de9226a45f032c9175221839248820cbc03d032d066601e8198833700f40cd419f807a067a1b8c03f06e11c4e36c87128e231b6438847158db21c52387c6d90e1d1c5e36c8716a38b1b648e2419d807a0672262c6db0989130e36d84c285931b7416444c98db61322260c6db0981131e36d84c6a3871b6c8e141578a5a055a19ec52b0679159e294856681c700ec07145438a4e150a2a3c5270a8d159629485648ac714a42b145618a5215822afc5290abd0b0636e82c085871b7416142c58dba0b12163c6dd058d480636792008a8b149c2a245498a4e152237bc6d70ded1bd636b86f48de31b5c37846ef8dae1bba9a1c6cf26854cfe367933e8e6f1b6c39b52df8db64b7a949c03d25254d4e0f481e51c591c8e391801880f701ec2ec535186e214ac19d868aa69f1104013534da01e452c28a9150a69717442e7808124fd4d26147813505254d1e3028550a68b00e401e8228a6871b4c36a8ba4a68317a40af81eea67f1b4c3688c42a67b00fc246533b8a3e148462453398d561ab460b50af9d9a07fc857518da3764224298918ca66f18243028aaea66b40942988fbaa6670ecc0548080852f00ec01e8296a663183c2108650a5b3183c96c47c18d9e1f02997d1d710454cb629086070d664cba43cc1d305d24cb22a0c54110f14cbe0be8550a65b1824920c6cf24814cae34a85e50dcb1b3c37253298f521e4e42a87928dcf1b3c37351f983a647e2976c43109de12e2920c6e524824bb295cc4ef0e011f0695c87c0a64f1b540e982e5056d4c9612f8829905221543d4532383de4c86413886d0f214c7e91f87c690bb21b4217885ca63b057c68e531b83463502984c0572612023298cc60d0e214c5e30585609017202c44388190a2d4c5630882430c994c4e42a8828a48b133c27592448e9f00c4439874f01314c46302854e8e7b219439e8056a61f209c436887ca5ef08640cc475b90e61d6a42dc87b10b619aa6a2ccd104da3512914c2cf05a2226a6ddd2f70ebd1a066ec8d5b0d0219dc2ea85c9007600e401e803f19a232d46a282291b7612440ff846711911d1e3a3922904794c364e7930b859e27d2984d2f10e754c1e3d088170ead4c160a29237a46e1d1a981c2eb14e54ba659c92e916fd4c06127825115991ec643687b0a5ff1a6497ec86d10bb217433547a590f61e9297dc76d25f321cc3a752f790ca1dc297ac8330f8d4bce1728b7ea5e321d43a352ef818a0192975c2e725d30ba45304deb9bd635142a68dbaa5cb13ac5fe52d9884e19424acc95900c9325e05980bd192d1ebe8fe87aea58f00e4117477d90ca1df2958c97900c94a7e0638064a52b109c032528584860cb293bc247048a0192936c6110455493e36b84e323a9492e0d58160a41f1b6c30c83b10e2e19ec26051f78db21adc30987108e0f1b5417391c88dfb1b5c34e91f68927124c37e925689271bf456e8493164e) (q (ReplayFast.packedGroup 6 0x1e6636080e10f324a822abc6bf0c2e06542b0429587a20f742ec428d852a19f414644518292012c026878b0f7a1e040c182a90ada0592222c44508a21a2a024c04f293e405c0248fd90aae033406280c9202a3a3c708837d00d2404422690190786524242ac3a707d1155e0248fd9293a40441c08375202640740e3922480930124809837529450126a4f9017009240541be94aa8113030ca3c4049809238441fa83f9022204fa024c0491f66527c80b837319ea33dc229844708aa40441c0837506fa40748099015038600fc03280890aae4efc34543418a7a05b2044c4270b410126a4e901106fa40541ba90132952079ca5094ad037a3f1c0a481c91fda527c80b804f0092011c02a844f20320f1404687490efa21540b1825d06823ffc0898f6900d61c9c0688eff08fa038c1338088a95b527c80b922520260dd4a55c45320215286a5094a9a03a0e04a51d49d20215286a4e901106fa40540638e8f00d2079c02794a300be5274808837d202a031c74794a900260dd480981e700aa0dcc0b1852f068652ac2a5855b29423f1aa55c05f084e1672a54c06906ea404c0f3804f00aa02143a4874b0e8a1df43d092f92952058c0a381491f8e156c0cc81f7292952a61ba9013009e0124023805506e614bc1a08723028e05247e3855b033216740fb861f0471529e141827b0d1552963c0874aa9471df43a48084a93b527c229901681135274027805503fe01a4044817ea93f527c80c837f08ae4042a50c04f00aa07fc0348181011302249788784a93f0de48098383202a0fd4281901aa93b0fe4747549b895a524aa4cc26d0292060aa4bc06929211d469788750a92b01a404d5491813252443a8549381a203e406d875f0ed5524697880868e07475c909870285271a1c33c8292a91f1b54a4688490f8e2234381548d8cbe199ca45d265291347fc15b5487876213dc2645485a69e47a42455483837e05b2a40d2730dc551fe0e0816aa803133c2759400a8fb0394a3080d10ea61d7c06d4cb981da03a465c547b8e7e015c3b087ef01ba00541ae547980de0252a3bc8270d8d4f7e27793dea8eb13ac54354738d4e126c274846aa8e3453c8a2850d200d51be2d29264a8db1b4c3688c40a8d71ddc4335469a61e14caa33c663056d519606880d8a8c702cc0588fdea8c301b404c545f817e02d4744545d8ebe0362a2dcfe321de145487451d987124762a2cc8271115515e0a48160a5cb4b9460854558df60d4c8ec54538d2a4a6a904d2a92412146aa28c5ed0dd1513e36e825523a5513692e86e6a89718540c98566a89350b461854478c121c22a22c7a704c1510e0d7873ea883157c0cc543f8d1e1b9aa1dc73f287550f63518704a877201c25154398d5a1c12a1bc5eb0dd150d633094338b6212daa18c88f11024aa438285a50cae1b8aa17c6a3282921ce3048872a85b185435e836f0abd50ae1cd85a2a853057c34c8534a84f0b3c43154258c124aa2a11c6a525f9508612b8198a7ff4ffc15e541f82be097aa03c5eb280d50762f285ed143d506e20b840ea83347d425d47158c321c52a0bd2870bb15056371925d0e094f5e30a93d6a82716d425b54058d2e17b4a0254118bda1b8aa07c6091555503635786a918cd500e126869728054fc612893f0a8171a5ca04d1eb2501501e2f689fca80b0b4c37554038a421acc97e5401903e1c129ffc5b909754e5e218849b272e4dda9fec1dd05894e5e9cb846ca7f71a5c37353f98eee21da9fbc0bf23e747cc0a253f589364b2a9f9c68f26d14fc61268adaa7df06ec0ce50a182fa42829f6c5ad0e014fae30c8716a7d30dac013539ba7361c5a9f3c3b109814f9618e8716875b0c0438b410982120eb29f1c1d1049e0af29f0c813111e1c129efc6a30d1e4f4a9eec88925761b8a9edc5e50d2a1b8a9ecc4e50ded4f5e1b7840a8e1f1adc309870ea7ab0bcc9c953d3a3d612dc2d485b10dc6497438053d18482029411553cf9036206495d91d7279b1b8c9e5c5a50e014f268eb84b70b621c029e3c35b0abd4f1624b86c4a78710ec22e53c1a4ba1b929dfc15102d14ef608482db07594bde26a92f727770e6c2535359a6b222029dcc1bd0b454ede21c845c868f1f9c3ee8346a76b06f40cb53b391021b8a9d8c4e308b94ebe94584b6a75b0d143eb8056a75717dc34d86eea7531b144168866a74f13841f153a5a08e40d42338f0c86a717e41a986faa747216c44453a19026211a9bdc5f726f54e7e95d8868a73b1a442b686c6a73717341625399845608b40ea819aa72f200440753958f421cea9c9c1d705814e2e9c584baa5ef17e497b5391a0a6411c3618ffca71f1cec9c6c7a104754e2e92186eaa7130ec421d84d909814e1e0da81a710c94e1617086f289ab10ec26a938386ae11729c0c0dd26ff1d6c394537d8d3e1bea9bdc69b0df54ace2fc92b28483090411f8064a6f30ec48e15377899a0e84406537589a613648de537389aa4dc621d84c0a6df13349a3536d8602186c38a536b849e0afa9b4c4d326cf17ac37153098bf24c229abc5fb0d3a4d5a9b2c68f26c717ac268935526c3490c371535f893646da9aec4e50bf61bd29adc477094d4d663998516a6af13943775355886213449a3c3a1096d472635c84fb23914c660df8170a623071c2ce53098d3e4bde1ab86faa5db1cec3d0823ca583) (ReplayFast.packedGroup 6 0xd72ae7c1c900c9573626c95cb8876131aae4c0d905561ef63de8762ab8f02bca4b55c580d2570e0578098ab8317c432655bf828a4b5415555bd8ede0512addc6bb0e25130e21d84c2ab73529c0714cf7806e33daadbc15104b556d600d8064802b005400683c52922021aad9c3c5010d56c601991f286730ce41ac55af90b620bc2aa55ad806e0cc49d655ab8392167a03ac6150ac101ce03980750bb156a629f8358ab4f081c04d55a58ee205121afc3310a9a0d7aad1c439092951e61ee9478ab430dd4198835d068a1f9e3ee87e6ab3f13dc260559d8802101c2ec559b856a0bb2accc46701b50f4606583d1294b01d404a408b81165294a2b453d8a7a48ca39dc73b2b2f1ef41535595806a0dec2a6873b2b271e2c0c15591805603a40198387288505960d1814902c900163f5873f000a0d72069c0d101a64e8425e558f819a485aac6c02d06fe1cfaac5c06d013556262338cccab0f321c28a8c88ab0b37542858de480ef01dc93f547d816251f266eccdd0a2a336aac1c03b007a0a4aac0c03b2aff03fc93f557d816232aaabdc62119f955b61e080bb01192fae2b58beaa63755b498d8d2aaaf319142cc55778e7e1b0c3dd82acaaeb02dcab9c06b010955c6293852d290555be6be85151b0155b60d781a91a2955ae05b80bf190d55a6ab48d57034a3502ab4c1b3035234baaa4c38d2a9137466e88d011a12142467e4dd19ba236f42858dc49ba314542868dd0aacf551c3b7556590921f1c15e54bd8bba52f2ab1cb0f0ada2c5aab0d2f9013552aea55876caabf149c296947eaabb359c3618dccaab7484c3d155598a6233e2aabc0e501b5555601b80331985554e33c868509220fd42474d6d9bd2375c3618d6caaa3028c208554faa9e14542898dccaa9f37042888dbcaa9b149c296954b838605b225cc4e9086212e2aa4c5290a5611dc1b85547a5e20212aa2cdd71b961454688554387aa54f61c88358aa7709b465b553780ae1f5c1a5479d8722032c1ec842c8e4b1c943ce43db81960f6a9cad395046d32ce1c5841492e336d46e88467199123b60dc8198907b01c493f48218d361bda404c6190a024712403c6010d4649923dfc4ed1721111601984451cf9128e15588090945120e2de85c5045511166598cb5006a3aac01b8ed509061574a9b855b11da1efc772953f050e063422295350a8d1efe476852f006a3aaca568ebd006e3b54241855b1dde152c0218047008a1b0c2c4883d10421efc403953d01c6099c15548ed806a3aaca568ebd006e3b54241855b1dde48cc751953b1dca1b0c476897102be22caaa0c15504b554ee01a8eab196632d401b8ed509061574a9b953f050e111c3455537806e3b5401a8eab0906156c777869f295a48cc75e95451d45120e01a8eab006e3b5401d8cb5196654dc145828705023af4a9d847d09063b9434f92332a863a8caa08eeeaa773af401a8eab006e3b54a9d869f24663a8caa18eef2a8b550422a8ee4aa8706f4aa1553b806e3b548ec8ebd006a3aac65a935100c60e341c78ee52a6a3bbc7678ea30a8e54eaaa1c38f0b3d550634f953b08b63b3aa9fc47d01c554dea9b8e9caa7b00dc76a8043008e117c23e84a31dc954ee361853112e1120e24184890d1554e60dd819aaa6f00dc76a80e3090a11f4776850b1dc954d60a68168aa6706e40e38564a8e710c4a39553184aa1afc148552f84b2076c16053b58ace4ed42af552d8a92070c37d54cf8d22533aa95c3290c920c9aa94c6410c6a176217bc71d05ed549e21884be85ef0bdc93d55258d5e4992a63d4c710cd548e0e08170aa431ab42188654aa3f4f043804655899e4f4a329c6550b7a194aa8ed2430979546e30c850123d9546635384cf0936545e371939f0d89545612686b50eed544e2a786c506b6125c2455511905a21daa87c87f107e188aa86c36f0d7a122a95cc6ad2571542e2bd86c4aa13137c8ea550785ba1cc27e8c5291fa1541619f8532aa07209c3625501a3ae4b82a7fc84511224992901c69f240553f627e80e1091908e6042823925e21e72a7dd4cd0d8953e693285b3056d53de4138850a9eb095416054f38b16182c32554f18c1a4af23bcc8490ef153bea2c9264a9db14cc1e3882b8ff220aaa75c1c302e153a61268776a9cf035c13954e59026220437454e3a48612e2a70c6010bc2106c31154df83a20adaa6ec4eb25c1536e1188624a9b315a498454d7829a065aa5ec6010d4615eca5e9264a9ab53244464825904a213aa69d477111553462bd8535299a1b1aa67c57b0a6553364128868a997475c93248578f2a215aa64c83f0c49531e8eb8700a98b1a5c16786e4a987114c37d54c1a4de1c02a5fc54d237d52f69378622a9774cb40be88350f6609daa5cc42d296f031c20a54b5840e05faa59c0b102891d6614080e287db1fbc3ac419183aa06441f2c617044d0f861f685c307c90f4e1f083d30bb152c612c81db058d52be0038086a95b06ec14082b0a9571d6c06c54a98a720f5c1ac54a38b8a175c1f454a18736167c2a4949f8b421d962f8859e88271fbc3b2440d881a104a7a3c03700663d1a45fc6130e2d22ee46e88bf05ce22eaa4ec515236d52461a287d70e9947e6066842ca37347e48dc43db87b610b2a40c29508594dce06c801302fd3da61d593728e9f01b43a74e118bbe520267bc37b0e79)))) (q (q (ReplayFast.packedGroup 6 0x5b6ab83c2db25495c160e982bcac7f0b3cb1f5703849e4fe4a6257018bba2122b7fc0a1044959deb3b8064adfb06e412456fba83a1b8ab7cc2fd2ba557e635d82fd2bf15bde360843f01c213cc24756f584ae009ab79c3b12b955bc60ac825e81fb13cc07e56ef8982046426456ed89ea4faab75c36f0d7a18549da56e98c124f02b73c88126cd5b962c5942cadc702ac11256e1a5fa4a2ca0956df8c1e108432756dda5f20272b6dc60924c95b668eb8806adaf1afc98b56d58c02177c9e054cba99621dab69c7c5111653e2a46c5b729195b4604b8214ad9f10ac90e563fac7e218aa26d44d24c91c4e27f87128e230c4435d8710ad9b162c32751ed8d7213fc8f656cb89f23da242ac5f508422152873c51321cd5b2628093eaad8f0db49da56c581ae11b2b61ca1f0ada289aa74c6a929d15b06309855e8c37105c20640198032036a1d6c6b90c360eb2b5fc501117d0eb627f83aca003383c80283c120015af6361900cad771fdc1e356b98d7e0a3ab5bc58b0aad508e2909422ad6b1eac44156b38c2a157ab58c3850e795abe01e803f0acd1e260bf87890ec15a362ff968cad5b05640ab56ab87420f2ab54c14d03315a9e2ff85730d4a1542b52c5730d4a1b1ab51ca67285a29b2b4bc5212d2d599e12b9666ad4307640ea8026ad3f0ec495a569d8142033a00cc0190ec15a6e12b92a0857712f42dc82baad33178c0af857b29a214d43319324904b209431156978d624bf2395c7810e550c3e30d830f23895a560b9856087770eec313569381260f82915c5f524555a4635e9316ad1f032404a568d8ae61892b45c1d705895a266328c4f0ada316ab43c57b18bd5a1641f8626a9a31774a6856838f5a219ab40c5bd0b960f8a9c9c6030c490c161829392acff15a40ac854286db00fc1b68026905b20b4426567d8ae6312ab3dc03b00720502b3cd52d0b421beab3bd66f00c60e540b48542aceb0404162567382020b0ab38c5e303e559be2a4952d02d159b64198554860f095418382c8a56b187495a566b83ae0c2416453afa57210c427793af111159a6051840caccf07540c78156898b16cc93244438bca1a5429a43b78886043426283b7004d110e22183b5098159961b793d728964a1aab2c6d52ac9598e0e485a2a9ab18042ee88070af65352b30c1cf2681597e2b6932ca49b185c2ab81950ad24932b2ec6990af659429c5c3a109a24e2ab2dc5e90d3215ecb2894cd2851596616981cf046648049a096578f2a220a9e0d3c124c95956a6292e7284d594e17f832aa9bf093c16694deaca30a7435486c6ab5f1484ad744a381de128a069c43701a552060659480800b00cc002548589fa5212b20c6d12c814f762ef93dc81bb0de406e55ad86ea56b23dec0e70f79022e0d1808aab2b06a4aca5351807e4d42a7fc6af29fd0aae07782aaac470e1cb115497815e525aafec6a32bf91efe27587beac9f03aca5954a183925282a5dc6b3297551562fc9454a91b16b4a4652f78d3e4bdab21c2512c8554963009524ac9b02d4a30564b816a02621afc38106bd56660749598a93f0e6ca4f539d8d4a4e720a5c52502951d062928740ac4b070cb1254a9873252a2b0bc3992c2d0d060e18340a8f3030ca3c564983920ac2ad4c3952b51577e0de95dea8af068ca2b54cf8bba533aa79c5f129e5512e35f944aac8f02bca4a5463816a518aa2fc0c128bd4e1e3559386a80f177ca03541d8bbe507226ac69f09a92196355886490c31aac430485f8372217a425c6d510955586059823b2ac21e6aa6bc1b729ad1116018844490130c4440448bf8d6e22faa84c5fb2a11591630e80ab045d53fe17394ff0e59590e0e882e7056d590629091dd25314f769ee9524ac7f211444186e686a716541a9563d89ba2082b1dc4bb23ea1c22b1cc2e125ad58de2d285ab291558d635f8566ac672ddc5de82e5156958c60e28064ac5f0d640118094a8f70e6432381c70b45151e23f80e288eb0a0423a80e288b71a7c2a3444b8896116c34542ab8d860aaa2b2c6bd0ac9037601b8467000b51ec00280030ec20372b16c03301d21cf2b15c1a90a6205240b1562989fa1232111c1d9044601eab13c61d081d589629f816cac4706d4077873c801700b43ef873d00160d12b10c5cd0bae1052b0fd2372469525e1e29496ac3b132c09155f38f3e1dcaac7c0cb2be501fe0e3958e80fb01fc03e85d8ac371a7cafa5619819a071c3238248ac2f191c9065615804a05aab09c60f074e17d42ec56118bd60e8426883c68f5f094413b87af056d1b6635c86d8ac1f041493f560da4e2189ab05d2f90eb6026400680d8845b01842534225845a173411256098c060842410c5f71041581e44892a8ac0b21fc9898536a72709549c956038cea0a42b00c5f5038e191c3cb83e2abff177ca6255fd8d1e547a435c1d310d557ee305855eabf31c7436c55f7a5e25752afac5f10a8557ce1ec80948f7b0aa43de80d8abe301a4af852038bf2480aaf8c0af010d57be0a4817eabdb00b41be873e8e9f1d3c3b655eb871a0192af4c029017e56c607295b0abcf1fbc02b549187825244aeb55e58fca0d72af1c52f0691578606e841306c11f9e1b087e70691577e2ad819aabbb0cc41ae55db871e0dc2a55d4ab028957663b380f8abaf02ec1e08086abab01ac04355d38d7213ec9f555d186ee) (ReplayFast.packedGroup 6 0x48ae2f08a0082c7074c45340198d5209dc14e965104e609c436480e901b606a43b18263005600640b146f3853a098a264c3a707d51316383973d09d62a721d5c3ab09b2094417386a90d1e5dfc16786f30992131244dc60b2d99132627083aa853f1aa4362829f0d910eae12886a905ce1a3c379977f059e0eac44d89c10bd6134c1d884c89137094435482e70d1e1bccbbf82cf075613164e084c51389130626784d313f10eae159826729960eac29386db1ed21a7c90184d525ee56dc23943ab87561b6cbbf82cf0de61a3c17386a904a2226c4e385e5099252f44e4843b0e6e130408381cd03a649fc91586111349532ea65977f059e1bcc34782e70d52271427584cf0caa51bc21793c4a9975dfc16786f30d1e0b9c35489c72f3a2712264d4cb085e505437184e710ee13248eb92132e75541632783e30ad2541214fc6c30a32145c05f8385053d5e762f2979ca8df21a443392bb23ae51babd2c0bd047a57ceaf98144a78b1a7c98483570ad24f1422e573ba4ca03c4b9d54178c1e505abd1c3b10991130e26c84c2af3b13ac2679414a97b201c4458827297a143ca85579b85fe0c9a395c02b0e56059213bc035006609dabcac233154d5dee4138a232cba2732acfc2510daa5cf4435888d2b3e222abb6c14d2c4959062b4976cab3f4bf425a979c914f1364bbd44c58bd61344a0a9367299612c443b91d724261312379c2d12efd131eb6982e70d52094436a959f0de61804403888d1116223c989883f0e66542434e84e3249e20842ed979509d6131c45389fb1152106c26686230c4e145cb20851a898f13ac403888923fa4a2c446860103a2131c15f979926de2b9abcac8272f4559062c38585017a5e6a379d6d305ce1bcca8484e30e3e2084b208be113fa5d7c5755641ab3e13ac383888923fa4a2c44588270f622234b69924f0bb6138c41086f30e3e0b9c12883a126ee4dbc332979d2f2a0e84a6f964115f22924ba28b16af3f172c1f5579d8daa18240e98848aebf1a44128829d02be537c166975f0f89567eacf96d305ce1aa412886d52f3e201c446888b2626209c34e84e310425e74bd1c51f0d22217642e9790af4317dc927579fab3e5b4c17386a90de61c7c50a979f111247f4a6f8b04af3f0b9c37c870725325cf4276825315325d14600579d9426131c580579b894247ca150c6932ca10066354827104e61b240bd80e900310a7e150829f23e55e6633284b52f2f1b540e885e31091567e26e96d3249e10ec2e1959eaf2b26d44e48a1f0d221aa414e96510d9209c42b496c3093605ccbb68a0aac8318140e894df2c825e4e2f48b0eaf23533ca85978f867e125c22e550b8d22542ab1dc2bf0b6616e4b1d578d9432537c584578b84a20afc42581d11371527e0e4949eaf130224b4783b308215e1e34885e70a695e0e34e92d6ada75e0c16582e704a21aa4b6987a72efe0b844e6829d0d2609820b1c14902c55e1624d8516af070b2cbbf86a904a2522c17081d12c8653fc422860511221c1c27684eb2f06301454e974518695e0e1659643108a224438384e7076210ecb775781870e1cf2bbfc6a90d1e1cb2bbec4eb26dd5dee21d83b109815de624b950c82c71e2c3c08181273a058aba2c2ff2e895dde20d94bcaeeb1e9c14e8260aee70dbc24a576f8c1e17d4210864b0646193abb2c1d12edd1cb612882e72c6e1b943969764aee3100c2ec576f8c0253fabb6c6bd0c2e1582bb5c05f0561131626282beaed30cbc91c8328aecf182c2b154498ad25122b29c2432ca521ae304886a90c315cc4305765ac6e4f02396c8770b66484c396576383a65d820f8c1cf046607c2b4ac6bd2d295d8615b92e70dd55cd638e91c8a9975cd42d385ad29961b8abafc7a704bd5d761b68566aeb71a6c9ec575989ba4ef28f6c2c50b9a47b2babc5df0dc54946290860724a14f662fd93d8a7f3147c9fc93daaeab0da419e5753807600e409c5445a88a21f2b9ec2eb2db5428617590a0ac7b0b84b1e57198b1a0192263d719100d130617382510982131c27380f12e7a1c12ba8c4dd2e955d3e0e894feae9b05f43e287b104e15d2e170971cae931c7c2f982430c2219340559740ae8b13f40559744ae8f0b84410539980be02849cc541390fa21dc97e92ab28255d0e0819486acdb21fc43e8833104e5d0a401d66d10055d1630e942d06de4854b10840d074e08ac1cc824323f15d0eb5282692d4d4bd62b9884b25ea4cb2ba0c225037a4e629eec60127b948160819204a9cf0a64a73573f8af653eca67567585be59d2b9ed1ff057d5cee2d982beae7305f4b535737853a44aab9ac6cf10b64bf4444887d28dd47d635192c490b321648fa92b8adc31b4c380888b2dc22222b99c5290b3237a2990d32126815cc61198d56ad671afcb59572f849e0992b96c23105320cb2b95c15f28525ca64148264aab7093c0e8815f057a556c13252c384864b0ab93c24f0d46522e174860903a6522ab92c2fb24bd5c8e97e880f096d5c86055861d256a175c11547798da214843028778ae3f13f409e571d8be61c7c37a571ba426208ab8cc88923fa537ab8bc4f724215c5612182249b7736ec06f55fb8d7e57eab89c6092bf91bee2f886faa8df51bc37156f382065bcab88c56d10c95c3e279970d82061bfab85c56d285159ce16d96728aab18142aa570985d2)) (q (ReplayFast.packedGroup 6 0x2e4c43393570e361c7c5da8ad917722ecc351849b2a161a4c5d494d90d890a7e5db829f09a6133c5c391cf173d0a7e0c38b93053e247624d8bb4853f2edc14f8bb9030e2e4c35684ed123e24744f685170a32105c05f8b3310ce2ed434786c50d920e140da937381d647ca599c29f1772061c5c986ad09da4aac8eb87010b6218244068a6d2d3e2e7a4f6d7bd279d0a7e5db829f0bda27b214fc303176a1a3c0c38b9326e61b8c14f84e709d22e7c9f5867b2e850a7e5da818717261a3c24d887d104e2204399880916664dcc48f891d053d4dce26984cf170e5b2c5cf4311862256ea490c56928511e661709508875b13849e24187875a13f40c38799176e24845d9965117722ed459986af0bbe1a3c9ee8b871ed24dcc5cf887709d6475c96253dd8d1e177c599841b27e6134c43f93dd107e0b8c17586270c4629b411885690af602ac11284831752487c8f4c69f0a85248627e892129e22ee2490c1871666183c49094d511124a8c8f48a6ca9ab1e645db9205173e133c95d93db17524ec45c397bd26cd4ec62f883a706ae10849d35399899e4f6a3ccd1c30f314a862f986fca38717cc38f86fc8f332ecc3cc83a7170e0ec45cf839f030e2cccb288bb90d5e10e41d685e10d3a13ac20d84cd0e02223444787f70e660f1c28b833f092e4ec23cccbb3030e2ccc27e965117721abc1d691c3173e2ed44f685e3254229b495a841709d61c04446883f0c4615a42bd8ba926121e62950c5e325460bac119888d29aa20fc5d486250c4e15a4984841b170d1e6630e82ff256a5de4ba4838b23f24e64216418785f6038427e8921030e1e6495097c386d2095cbe3418781c21b0427e89212f8606ec0c3925f0d1212541b497c7804e5f1605480ff02855f0e07086c109fa568c070892109fa0d940a097c181460192bdfc0e109fa02ac1868140af7b1a5c56c57bb86ca1032bdcc30327d54dce37184cf1ed22e7a1d6d373176618043018bb9075a29b29b9c5fd26e629b43048bb909fe1c7495e53738bfa24848f4c4fd0156090c17f822b044a054c0ec91e92c413f46055840e8cdf1854336866f0ac23f4410bc1b902a6085c0cb475f8ebe1e1c9b957b785be5422bdac3a708420f8a26acf690a4e4bdc23984d4af671b4c9bb843127414b26210860f25914b6e0eb92daadcf204cb73530f88864c3c9ed57b187422122b85c5e92e155cce2939732855706d4155552189d6548227cc71d09f1226e2f8889a8aab1aac2aa47138d721c4ab39c2f52ce55a7e27b969ea85317a4a14547f82a251fabd7c05f0b455eb61d084cd07954c962f4942902be4c92bd5c58b261153362f4856d285253349ce57a98ada3142ba6c2512e9a4c9a27cc30309f249eab60c6b72d8116de407881525fa21142db82bcac0317d432596010ca1169e2d394c4af4f0b3451c579d89ea4f9abc6c36b27695e2e38e927aaeff15cc2b68b0eaef74a2c40654f18e3a53c2bbcc0ab24295dce40d8516ae7b4b9c99357198bfe188ab69c2e5149d5a0e0369492acbf4f6ca88965ea6f70cfc2b4937aaca30c0cae9532784a24c9aa35c51f28d6542ab20c1d3056d567e35e977291b35a0c13844c7a38613162e191d4875713ac61d4163866e0d6200cc2e70d52131c1d5816300321c1c94c84c509d613b461a97451809229e05180ce80332364453825105ce22248fe801903a20afc07894df111a20cc0b183ab098e5b4c35496412ca22c4c28f86910bd2567c526565189c21a7c1ab93090bf22934479952d0ad24cb40918b1b01265c62b20c88923fa5e3246cc8a705ce22248fe801929be1aa494583ab098e590446c965115dd5cee307840eaca313ac266937723c62a4246cc2e7003222248fe964129be0eac263843915de0b9c128801903a2222427588a70d52222c3d88277111e1ccc9458827111a0eac26386d50bde13341d0936f23c6196c33288d910920a7c27e9779266d229e36a82511116229c28f86a90d224bf400c82e7111247f40e882bf01e2537c1d584c72c8210c406a8afcac830b9c44491fd02c60eac263978c914f229c173888923fa0064a6f888b104e20040b183ab098e5b4c35482672f1a13ac5899203261259049448569085e10e417f8afd093611b422386cb04da42a2b20c4e10d3e0d5c98488f308ba59241cd82ff04820c9a453c2e7111247f400c94df0756131c57782e7111247f494581630756131c45393772f1958ee0558138914f0064173888923fa537c1d584c715fa0944173888923fa00640e882bf086b03c406a40f58cca4dba06ac2ff09fa484200cc88923fa222c41387b102c60eac26382e704a2286427580d52f1603d407980191402229cbbd8a232ca228c200cc88b0f62222494588270f4e4ddc9b7865b086a006206ac3ab098e058c50c888b05ce1aa412886d501aa288c28f869125fa10c4507963b053a2732b1dc691104e1ec4354939d04e21b1c51581732c8103561d584c71116209c06a88a7a61215a415089cc81ab0eac2638163143213ac12886a905ce222c3d8888923fa4a2c41387a7140213349bb936f2c76196c06a843501ea006600c89cc82c71aa40b181d1114d5b3620d85e10c4d058e1d584c72d9a1aa40b189b8ad9b040c17f9716aca3273434886a9053a594413886c9273a15a40b9849b14565a4450754cb8c02188aa5ec0b723e5) (q (ReplayFast.packedGroup 6 0x125c377892d09e2246440e890f09ce00f400d801d24d2319c43b92ab26aa245427d84792eba24c49d3d2e1030d319e9f9892692374a2c95d936f0cb6607240ec4cf09ce00fc01c83a7239a24942ef891b081e105c28b881d103620fc94592bb0dc6196ca198c6692370e9c26784e70b7a186430a83fb1262061c970888925764f6c48d8357274d319e8e68925007e00f401c840f082e188c2b493090ac6319c48d5501aa02061a5d9c5fd0c1e1c045d9892489e313c4adc46ef8dde56e602e84a6a6eb105cb1346efa3862494377891b09ce125c27d89312fa6249a8e6c60f007e00e41d391cc8ddf17dc34d85270dae139c01e801d0076017424b8927094e13ec239893126ea2494adc86ef23aa0c8418b828d04b556e626584df176a243a9bac01d0bee1a6c38f93ab089a59ba43dc6a510f5319e2b581868c27184c35b96ae98cb183c2e183f10c9531661c683970815313695a98132ef130e6b5a8264983717b4bc74bf189da13ac6004bbb807600fc24a4b758d82095c3454b1f8a124052517c47b088e1154adc4879807e57aa297d76b064d10d61d3834d2ea9075e0eb8c39240a10d40eb84f7187110d621a8c67183613b40eb8c391ed22fc42978c650e424dd2297c1d726f230e221ac1d7187210d427a81d7098630e221ac1d7020630e20ebc43509c610d4ba38c4d145e10d417084350d3a10d443c8c6709d6075c5dd9815163e057c166852f27b21bdc5f885bd099a1c1c970906f16ea316435f97f0b02b075c5dd8b1f23bb222c3d3824f059a1a64559c15f04c9075e43c8c67086a605c16f8821189a17a40eb8ab30c12073c34e84351042313428f887918ce13ac36993d917e20e848ee981483af10d40eb82df1042313458f815f05e610d416f882110f2319cc0b952f058205bc33a907527b213345f84879b00e10d621a84eb09d2319cb288c1a886b28bc58f8c65099e501443b92ab0d2e21e4559981918ce5484940843518356066267940510fa1a5cc154879899e501443e82d30bda1a5cc158c67303221e4c0b8bbab0571b4c1818501117e3164ae9880918362dd4c14c24d08625a5ac0ccc67302a4974c0c58278c0e0832c12c2d103a20ba4c11c60924816086195981f838a5dac124581d89a24d9ac0cd8190dcd606e30c8414b0331a5c58f5817a59e2acc17592d316e96056954883b0e0a4a643048b750d5a3164559927d1835219694c928310c9604e1c58370a50b0c049425811849e1a5cbb0580f8cba1b92c06c4d908765e72c05c6ab0e115d360c996348d671accba655418a521af41b786152b3e1a2c2b380e12a815f8e1d980a908295c0628f9700812302441f5528d8a3e1794946932a8f8321dc37443cf8f820af21e4c3cf0b520f22b55c5290a4e167aa44c5eb09a25aaa932d7e310ed490692092650cba5222932d2650cae4902935d77924d65912c04c2e72a49601e38d9384b00b177c37254f98d5e53e2c01c65d0579600626596f2a90f10eca43531f869e1a7c0b4966f08b6170c2f885a1071e0cf2106c2e5264e05f498f820cafff09640ed82c8affb057c68f53d3886213bc35693d2aff70d3cb3753e1a7c212eaa29c5e528a55fe61b79634afef471c0ca840504495fd6280936c8dff13cc37f57f388465542bf8d2330ace53c42b057ef8a1a45aabf6d2e72c814956353925483bf053c0ef57eb87c604841f357e98bae0f8abf3d0df0a624182becd7d9030d4e7643f887d1066209cb88826927395f965d2801916bd5f76bee82a6afc7475c95157e18c1e102abefc1f5017207babeec583035a110abedd7db0a3602f405b81f2afb7030405d81f2ab2f565c3b157d980322dc29e4d2ab27915f5e5bb801917795f561b4840aa5ab4b5415357d38d4647d4a2c950aafa350b40c357cf9522155c5aa57cd8c121c02be5c2d12f93074441c472d85a21cb2be3c2e925515ef652f82e714e15e3e0e78842a8cf4aa438285b328cd10062eb8401045d200eba18c3e8eff1dfc3dd4471900611c2ba4c51f05a25e5c43f932aad97180495456a78ad65c629f4c6150326104420580a927d15446357872ca9e30e3c0e185a2a9ab150437354d386d21252a18c64f0b86102a9eec6110486193a9d9c6a50bbe15cca8b53618bbe5a9ca8886e2a4d70d6c0b9855497731a8ca6991f4976f15cc2b58c52976b47d45d9c41b24152ea630c840a973f5e3c1e34b93a71e06c40d986c6970f17ac26686610cae4d849b74b33899a49a4a18870510261984bbe4a6d9036206494591d72efa1984382491f893646ca48ec81f2502500495488130cae16949d9429f8732573a0c3c1871726247c599860f053e139c28084f717722e7c356843126ee0e8426693af101e204c95586091002223c40c8a6d0e0a02ac171891d08d6145c1ad84171fa2175c121822a923b061c48e8b928e33145c1ad861a853f0a7c5c3818717261c645dc84ed176a1a9c24d891f26ee0e84266880f10264ebc400888f0c124b2c3828a6d01ae0b8c935471996660a7c2f987190df92cce48f829f030e2e4c599881b25164ddc5c34b3397660a7c5998b8798262e7a599c91f0836061c5c984e9099a247428b4ad989da27b635692c4923f0a7c5c3891f17721c6c9ab491f923e475c14f8b870bf6061c5c984ed0d5a1c04962860917661084536871f2585247e5c3829f030e) (ReplayFast.packedGroup 6 0x90c1229293051e0c7417185d10e6260fc9588b2915c20b446c953df85f60c9a958c52725622f14c169832a563149c90082d310ee3474909815f29be2ec291dcd6b1a56363c12e81e5139d37360d880bd047935b61ec835886e314a4295847d06e115c62f584d30dd10bc62b485bf11da171c6b6864f084a0bc42b485bf11da171c6b6864f0a4e15c421392b085e335b42b893df3062149c0318c551b9a149c47685690b7e171c031864f2b0614ac178835907aa60acaae42f191da15a42df85c70c9a1a14338845d09c2149c3478be726d221fc2f5852918961b3c33c86870a3a2894178828f03122aa430381cf10920e8426c8c2e85e3149c178831717620b446c086c31abd35b6293857118aa4f7c2b48d6d11d915c69ef856911da14a42b8981718c235b633c8687048a090c91d9293303635b2c0bd3df0ae260c42b688ed0cf21a1c29385290a5a0914121816b252660ec14782f1062a2f0c168931d060d48eeac186790b8e1a1c2df8245048649dc9498397051e0c743254571a7be60c42b488ed0b8e16fc3278571072e37363439725094d15c647685690b7e171c327958304ce149c295983907220d641ea83d90ae215b4aae852925be605a2b8c52918c226644cd85710ade373426792df188137366b38c8b1b9a355407780b9247560e6c1c983f8a4e14b40b758398ce21a1422e85270a5260ec08f983d060d4f7ec1893df307215a42df88ed0b8e193429385290a5a0abc190816d060e60ecc1ec2d3263960ee51b856d145960e69ef98310a52149c62a868f0ad216fc47685c70c9a0a642e88321060e1cc45d88a25059e093ca229200a7bf0a64c1888ed0a4e14a41188325063e0c1c9ef9839144a0b4c6c95839b07615b40c39839145960ee51b8bc330730b4c9945837ac1e0b1ac18c52718ae14a4631856d18d50a4e33c86870a5214b4148885f05255566aac8ce4aadf55bc677582f8d625ecabc7c4cd188523b6476967d305e149c2969831302a35acbc7816f1a5609741708d8eaf1f60bcc0a98312f1e19e43438527306e0a3c919982d1a5560debc7981505e22f14c1b83171bd160debc7981530625e9c6c75835978a60b451c9833859a3472c18d83105c25e3c5945831af1e2ca42df924eb05f5e3c47685270b7e14a4338955f0b3259f4695982f1652273cc188d8f0de207941928d56b05f23b4b3e85290a4e1664c179831864237a2c17c5290a4e1664476967d2abe34acbc785d10b7e19c43988d8f305a1bc437b831b064a04546cd8d5719c2079415a89f4b05b315c0af8a38b057133c96f8c2eb0370c7414758158a4e14a42cc578f8dbe6054bc75819899e134c5ee40918b9e16fc0485817899e30dac0ad67d11d94b7e296852b25bd5e3e3909732a7a30cfc9e8567d8a5259f296fc10d25bd5dce2748c2eaebb044c08d934aad6b0b7c0c3567dacfa15ec2b58c60acfb149c294967d18a955ee686957b19d14ca6127869903a2057c9a0932904bd57ae69385311b4d4f4608f845c91db149c628852918ba099c2e893d10e622efcb5a88ed2bd65dcc51955eb8a4e31444c889930a523174af58d5f19de352c6c781b501d602f42b6856f247523b6b5a852718a214a462e978f11da0c74bae57f98ada5ccabc7c5d127a21cc45df852718a214b411f816b14662c8c166931c91db17449e88731177e149c628852918ba19e4343852d14665dcc476828eaee70a640eb8b230d2215b4166824f26495ad62e893d10e625ad45df53d18a52149c2cc852718a214a462e93d103ae557c591856d1a565d1e0af8a32a7a35d1c9e88063071a0e5c4ca86790b8e173c34382fb051e4a4c93f80a7081d5d1e2938c510a52317434381d70ada3754b92849b183d4f464ca85c70ba25d1cbb9929305f24f4403257738a4e31442948c5d0cf21a1c14783172ebb075c2b68de8ae8f0bec24b852718a214a462e86790d0e0a3c0b98189156e181c0eb93a98d4a1a442b693a90aa15ad62b4852718a228cc2f48b230d32093c166972aabd728cc1668b22aa1f1854bfc5477849a09c29bcc52726f150ce5938a37285231529efc2af0b7e17442e38731063e193432893b387325aaa183cb27162a15b458e410b83ba042c183537988721a7ca275355872e4a7a941d47710f9155697092830aa94b067dd8fe303ce386a8e9d04d235614348de5085a09a46cc28a91aa98cf43b484281e71cc12ece28985112349249eb7a91d292370b8492748fb88624f7a40ec5eb0d1e15cca8793668ce719b43398bba8c371a3c9d944f189e2186c40e89308c37017425388fb125a1e6447d892d09e2243c30d84cd26f2246230dc90f11f624b4278803b092e246c48c84eb0c36206c40c928b23ae4dbc970842f2b3e061a30dc03f0072186c28b491b89e24de247dc4f1007e00f401c803b092e246c48c8bb3126256e421f84950d7a1b040c3892711f61a3c7b4890f09a64b049d982e305d62494b8a88c0976713c401f80390762606a48dc4f1007e00e448d890f176613ac4988619074e10525d9c91b121e133c278803f0072125c20683a7082e105428b86190c2a2064a808930903b017440e84a6923713c401f8039081a13c424b84170dde13a427589151262207635c843917751bbe267891b2ee513c624b84e70dde24b42788919099e20744878b8718ce18645d9893098cf))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c5674c5d85e214a45b9852716d65fe45be420d98ba083418a83231b3d066e294852d0372066a184cd71007a0c222b7c56f19d50c262e385d106124b1c6b8c6872cd5083610685c70ba20bfc8f34d438b7e15a498a97a89a3f0744bb0420db07e08344dd8527155231742e385bf05b629d45278d372e36347c2b4984d062e193269bd6391551328e294852d037a066a62ec20d18ba328c6b84d31816232fe697809a9947328c17f8a4e99470bc4294852d194634d417f819e994723b46af829b04da32fc093813119ae33bc65180b12b1634be97c8ce18eda051262ec20d12ee266e2e8868713324f54bee82c693334c345e297a7165125d6476897492ef23b429385bf0a5214b433886f10e3e05bc2cc97a912eb366c18e87b48adf54ec67342bf82be3462106c5290a5a0bc40fb819f057e350c10682db0a520bc40fb9841306d083615f820d0a5214b417881f7033e33346a142bf841a14a429682f103ee067c29382bf0ade181c0be8d37063a0c5c673897517622f145e1965f0a224ea24bacd351a5e174434382c7022231e40f494328adf0834294898d030e15bc2948527189614b458e8a2d02de5ff22bcc5d10d0e0c7419182c08adf0c5cc1b42bf8a5214b417881f7033e149c38f97a90b3235046cd817d063a28b4b988c5c841b15bc2bc820d0ade074c12885290a5a0bc40fb819f11da181c0be932d1a6234dc4178835063a47f439a8d2f19ce0afc10a80bd0e9f1d3cb27420d8ade094410682cb2c821f1c419932d0af10836476832f0ce216fc378856f03a60acc294852d05e207dc0cf8527046255c42bc860702fa0834c0b8d148af3149c2948c4b145a5c6c58e456f8a5214b417881f7033e15bc6a1981b03ee0bc4293852902fa613c625975f060d15be294852d05e207dc0cf88ed0a4e5ea4b3e871f19c234c469b81b5063a0c5c6978ce71a6a02f407598550af2266462a899b18d615bcc2545798ada15e44ba89773096315ac2ad67d0a4e14a44c4898b18963184631858130970b449764ce18a4e14a40be8c4b18c61794b2a8b1c91db0bc4a9c984b06366154c2b88ed05ca338469b48ed91da171cc2583250ba20bc4a9c831b044e149c2948ab1155215b455d585791da1a1cc2583210ba20c6c16085270a522ec40c3856d17853386c2a868730960c842e8831b0582171c19282f12a72089c2948ce130a235c447697a930960c6c29485c7064a17441789539044e1a1c19082c119c261540be8ccd0ce24b5c63182cf16396156476985385e2149c2948b6b16e615b45be585185ca3332670c8ed0b8e612c19285d105e254e418d82270a4e14a45588aa90ada613a666c18702fa29d2476c68730960c842e8831b0582171c19282f12a72089c4768d411b1e355c6cd81fd14ea298c15a826f19c256046664d599a8635646cf584d8a4e14a45588ab70ad62aa2c25c8ed309a612ac27cc6116fa05f455d584d91da16fc2e3864d048a0bc4158584baf5237a2c23d84719f55ea6b3e85270a52075cbd48c5cb0930dec1bc8dd4aa87149c2959542b08f339c2a68d0cb087610c6f456058bca1a54b0293daaa7314a42969538b08b07a40f58d16b087350c2a68db8acd7583cb355841921a26340be88deb07714c46924dad9bd236b42988d2cb0735564686574798a25d1c59158378ba21a1cc1b56d3ada62b82c1acb7f159e0b3c59d5833825e0b1a6acc1fd1ab160c65548a4f2c73057c4dd48edac920bc647682f10ce258e2b8dd4292e36537ac15c39b305560b60e493b2b057071cb55581b8a4e14a4c1d8a248a3b33a40f28cee85e3147417881c911da174429385290b3e4ecc1cd982b0e62606c986956eb057171c2df831f06421942c0dc51d1652557c2e885270e6260d2985d2bb26550bc628e88ed05e2171c2df831f06421932178c51d05e2174434385271b1e557c695930b02220b1cc0bd30d305a2ca2986d30d05a60b44570530b85e21474aaf8d2b1b1e174464781eb1472273c398930ab02331fc6ba83c11af95f7646f960eabcb31d467481e719c950ce45b960ea56321f4900523b87365aaa3dad23b1aad14ce030805f2d55147617887b50a3a14cc34b86870a4e480443f887d2626209ca14943324aa5c9460845338a3a23b495885330f6a60fc17886790d0e149c2948c57133e2684c1694291a56346468b8ce510464f4407580bd24260b6c5e294df05c60a3c8f981bd06e6167a28ec51d165114ce33c8687062a14cc147451d8f6a4ac4178851cab07355469381e719154f460d681b11a2d14ce294852d3021147634386790a3a0a3c0b98527162a1a542948b1d0bda0b2c133932b0a662c9a28ec2db15c207442948b1d0bda0b2cac188ed0b8e16fc18a831705f2194452786070a3a1084578451d8a4e2c5434a86cf0a3a134c375887f10920e8458584d925bd1ed69e889ce8a6721fc43e86a5262620cc41386c50d8e14cc2a99255093e03bcbee83312bca1ed29e8ca390d2e4ac417893d0b02309141218198a7a3149c51285e50a5228b416586850ce24cac51b887f10fa1a9498988270d8a14cc24b93d0aabb171c2df864d062e366a958d58305e223b433c86850ba21a1c29386710e624f7c1228243048e4a4c14782e32562289451c89cf137627d42f281d3059e60446c7927709961e5c1cd845ca5631a1c33c88ed27be) (ReplayFast.packedGroup 6 0x1a4ab043df8216149c2958cc319f60e241ac83b907be2e4cae38c7487bf149c295838906b2025c2e385cf19fa1044aa48d011a560f7c6a0c50f1a0934ae2e785bf08ae0fa2661c10b198634aa69cc78b0ead34de2568469292534d62e385cf081d33e6293852919f134ae293852b19fa0e445c9835918ea0ee4ae34cf98c8e4c4266cc2812a71330e1ad80970b8e173ca0d4cc185a21baa5c9c5270a560e446b6497585d208324b8c97112ea118c2328cc292eb36c42348cc48ea31d440424297871a0dc2085cb9302160a5c65389751982045408e81332695330614b88bc92eb0a5c4ba4ca78cf21a142a8c03b007e124214bc10b08be2e4c294954908f63684aaa8cc10aa200e401e8ca71a7233e407280b11a5636ac1bd854d0352225439482970eb6336406880da9a571544690c05b00ba5aaa2a8c55119f1320e2608a008aa349fc033810b172611ec66085511b4e117c07280ff19b20344a4980db0eba4bc46908c83016e13340434d2182162e4c23d8cc108be49fc07f8cd900de51f465349759982154445ec6850ce211722a8c11519b225d467c410b9726173c34285d10a4e14a429686710aa200ec09480e3026a04cc93f8cf919b2099c0858d97194e020408e811b1aea0ad40c3845d02de55246908da1117a0a046b080eb2c9e06b412e92d4917b19e434385290ce234e4147854d294236aa2a8ccc1052e34ac66c4297972619e4343899b01fe04bc93f8ca71b2e00f414b87b51a72154413788bc9a5733e44ba8da71a56144c6d14d2b92ea369c2888c9d1b4933d607280d1295533363ad8ce092eb039408f811d1aea320c05b8975260a55d265dc64923f1328e1009560993b0e5c2534c5d8c8616625c9cb931b4e36a42838cf89727113c6d48da50a1633e24cdc03900ed25de294852b302525d60f581e91a4255c46a749098372086c94948ed80d602e404247d190d21b123bfc5e729d915e6034808485530aa43bf81608aa701a42a9876d25f2570a2a9c0eb24691546294852d03ee081c0cf8d3888871a6434b8a22861302f4178d5f3046d0bbe05880bd19390afe2b6856b03ad0a6e14e89f0841b149c29682f1041a110c0b7890903ee154c17787d10eda15e42a8897503360c245708bb113ea0afc14d815f1a2e339405e81448aa324240fb85510596266a2bcc5531212110c10682e311da171c2e8868702e609bc134822f057e32ec09282c88aa724242a88443041a0b8c47682f10b8e1744159899912ee05cc13482271abe0c8c2bc8d430aa525de2a882b313320834171890905e2171c2e889750336479a4bac909041a0b8c17885c70ba2089c69a83230af2350c6a049098a5a149c0b78443041a0bc4294819f12ea345448482b305ca34dcb6949758a5a149c0b78443041a23b41348d19306214a417898410886083417185d10d0e6144b0782c8921325d4294852d05e2067c293816f0886083468a82db2da624240af89f492eb14a429682f1033e1544221820d05c6174434382c11332333469a490997620b9455447b58b8e174401c803d045d1bc631292713009154633885bf0aa2496a2bcc5c70ba2149c2948ca3044e090c2cc42bf93ea149c5d888ed0a5a05bc15f8ae08aa735ac1348d408aa314b4293816f0886083447682f10a521c7c2cc97a91ad609a46a0819b05c21ed2221c2f10886278cab88553064615e42a88b3b059a2b3a2a9c2f10a4e2dac2a989e30bd2614c22182310b7e19c437882cb05ba4b1c5678b3b28520744991455385e22b3c178855314c6110c48489e3039e35c416582310a522dcc2938b6b26821e443f1970b16f924261788b7f08860c8c2bc8b3b13c655c416885508aa70bc4221824313c655c462e83230af260d42a8c2f10a4e25d45b5444388860bc42948b731212242c2938b6b11da14b44bb8b7f0d2a15445be856d0d4a35ac6ab8cf502e6067c90f81f71b360b2c9958d0d10fe21f407580bd1066209c5c9855306f21b122a8c2f112ee2dfc2948b730a4e2dac2b58cf50aa21a945be4cf58886355c10682e305e2171c2e882271a8207f4531455185e214a45b985ff0a4e2dac2b58173243e15446cd882f05964c2a4bbc44312ee083417182f10b8e1744294871f13c62de4bd48d570466298c113921f258e34aa221c97705e2149c294844316fe1c7c2cc444388860bc42938b6b0d2a171c10682e30ba2328c1138a630a522dcc303856912ee0b2c995887f10fa20cc41398150c862df435286c50aa207f46a8851519d125de178820d05c614a42968977033e35645314977841a0b8c17885c70ba216fc1138ca30c9a3172221d54d1b3508361788527041a2dac4bb8b7f0d2a367c2948b7316fa15b435284430b32190caa68d9b05960c5c9958cf51b3221f428a95029b370bc429393d516d525d698e8ace88870bc4294820d16e61a942938b6b0ada25dc5bf86951b3e366c18b89751a1a0564221930f262621bc28886c492ef367c29385290e3e5ea42cc8d9b062e25da6cfcd9f05e2149c1068b6b0b8e16fc338930d0de22dfc62e864d0ca24ecc0e193d593c660f4567530d85e214a41068b730a4e2dac5be856d2e660bc4293820d16d62df42948b730ada367c2e385bf2aba19449d981c31a5a4b1e178852716d6278c0af8ace9b3f08346b883151b3d35c617886710b7e1bc45bf8d9313c6)) (q (ReplayFast.packedGroup 6 0x3c9402280a5006239ec01a8f1f03ca07a47898dff246617e40444045806239ec01a8f1f04363c940fb80410086011417842398eea051210ac0351e3e085490f8f13006239ec10d8f250472079c0f28dff02363cda11cc239042a00c473d80351e3e088405285bd1e8e22bc45888bd116a1c5c35c88b3244e15cc7af48bd806a00dc2aa4239806a3c7c10a921f1e2600c473d821b1e4a07dc05280070082011430f85f5011237fc0f38238842b00d478f80311cf6086c79280a51e8e156c7af82150bea17c491980891e2637fc0f388a90a62217e7a1856f8712058a10acf47006a3c7c2ad8f5f006239ec11088bf1e7e086c79282150c4215761fc8f4c842b240c4c982e724c2248a052c0311cf60854052855d006239ec7a38ccb199256722aec0311cf608540628f25018e3d340618dff00be00d478f8f470b9a054c0cc855b1ebe193c20388b109474a240f38f12842b3d1c0188e7b199600d478f856f199256740a982150f0200bc03244078946188479242159e8e00d478f885f0ab63d7c66580311cf615bc1b7855d199256740e6840707f23d340dc818d1e4a193c31088d3129a240c35a82152f72264a10ac031006a0bac3048215247a1c2242fcf47006a3c7c2b78ccb006239ec664959d02a6101c1fc8f4d006e06640cf81b9037a2024792864f1ebe18844be855513251e060318367033115be0188e7b006a3c7c7a38ccb1992087cace44a38c3e00c473d80351e3e11a606281b9043609221b8d6f505210b263108385271d0b1e05a95ec8527111c22a868a809701dc0258cb683371b0c251404b859201dc0258cfd016a0dc2025c077059214b42938469290633940888cd301a21a1c2e8811b058e33bc2df8671023a1bdc6828041011a0cfc2948cf9307234ec64a806d009633ec19882931a22066c67398470292061c167872a8527149c294852d189204e442f9846809701dc025897707ea117ca4d8d088337066c192829288d30b2403b8ce901660dc669d8c94859301dc16480b919d211a41b8955312ee01dc046833f0a4e14a467c856f0f02099c0cd8cb71a023434c238cfb08ce3024aaf95588f030b2405780770f02242464a478188d233e41b8955312ee01dc025804f009a02343c08d0119ce611c67d833108ce0d84af087ed0026564a3c0c077196d15be2348cf906e2554c4bb80770526066c2b78ceb0a52340468698470d862dba2b7c293033615ba234c46905910dc6164837108d302ec03b8cfc86e30b2405c80af00ee325467483fd07f201dc67c8909308e343467d8039196e023419f86790d0a149c2948d09092a11a46049559037e4d52177c08d067e22f2164cc7500ef013c04680b701620bbc1b8956b18de33e44848c8f18f20fe464283310a9a01dc638899b18e6034416483610826555a164c3f9190a11a41fe8c8c80ef02dc1b880b118de00e403b8371016e0bbc0588c6f121231e4ab58cf9191e0fe4642854d0ba21a1c2948c73059231fc1638187056a04c464042c9872a0dc405b82ef016231bc4848c792ad633e464783f9190a1534046957118ee14c418a86790b8e174434385270a52320416481870266029c38b897515410dc61b88d3b1a8505960a4804f009a1e2c3c088170306059414e858886e302340588d3b06e232a419882ef19f232c4296852729063264298804f015a324c01d8c9f072e01941a481b90fb6326c3f2835e995b06e40324c9f816234ec6568511023a32ba649c0b1195202341778cf9196214c433c86850a4e14a42968c93193e01741cb8cad0922119c604854d1936217cabf8138993f02c41778cf9196202c4649808d0a620bbc02680ad0a4e14a46a78c9b06be15343f6896b0f1658c4a4c8c9e9a9f00f40cd963105250dc669d838b07ea047401f808d067e1a143388d4f06e211726a7c83d027533e61cc8cf88f131e2406c42ef85de35d469dc03900de49fa62ec5270a523172085d3052be102360858453011934561bd873e99b357dc39c4c899a763364aaa408d8216115c0464b9383921e5a1efc1b5035e358caaf8d22872b00ec93f43598d325caa046c3df021602345c9954e811b353c295810b0a4e0e541ac83df0b9e16fc1f48cf9011a354c2888d54811b35640858d4f072a149c29583592a9a16fc2e783e91a2a32241ef8cf91aea0ee42949553198a47646b28d2503ce587c0464d1599f2149c29481a127a206ac0d2859d1a325b3c68a4d659aca079c2888d269acb555443a83790a2236ca644cc8907bd353e0858d651726353c6acc52b0a5a00ec013958101524d2a6a7cd650a4e14b46b5816f07be14a4085955323b235b46629555172632240858b931ab20f7c05885270a560e441ac83b900d257c43a487450e7a4be46a781f7013535ae6b283df02162e4c294955323b235b46448d6b07be02dc014852902160e44aa991d92aaa149c295835907722e4c2968039018e009c0328067034235c26bac0bd016e31ea6b8ccc50e724bc40438c89991214446454d6db09236c41c38db6998b03b40728cc49ad732b42888cae9acb553c1ef4d3b806e00d469d4d618a4e14b40b64d5f81d635926acc02b005231da6a7c1a125264c6a6a1c0bf2af935066ea95891b6d34ae031816a87bf0f7c0858c951a82114c6954d4188a6340467e84571a8134aeaa18d051a02140c1fe8d089987) (q (ReplayFast.packedGroup 6 0xba414c82312f36233a0f8c1f1021226141e69509099a24e21e6c10905c226120f8c109130a00ac01681f1030e23a412783cd127213944b386992a1222b4165972923c113960848985079a24e4272882106ae00a4016811b1ca10f360f8818711d2093c0848985005200b41d085b9079a1fd43f187a70a6e259c2fb882b0d262602415c109130a00ac63c82648a6f00ac01686990a6d16e62f788ac83e304244c282df115a23a40848985005200b4271924f2a1220842ed893912ce0e841e6882b23c1042608489390bd64ca401680290056134c0f8887f0fee1e4c1e685b903ea22b20f8c1091272134c2f593290dd104260f881093002256a084c10912f610841d39329115a17b40f884cb2566259c6d587e310fa4d820f8c10903e225ea6d5c02b005a1a5429b41f1805600b49d8960512cd042644a81f112724e744ad93811b560b2c45682d1030e1364084538183e2134c49c4dab83e224e42ef8029005a1ba443f87f708360f220f8c61f03e2061c9c0895b0bbe0e9c456802900560b440e881f50f1a1e4c909887f1b561ba407884cb2b954ca699488ac83e322b40f8887f27164ca4c0241f1a7161e4c98983a70bbe00b4046802b0a6e259c2fc92db119e22b4014802b03e14e762ef8029005a13441d083cd0fee21fcc0e938b8d2e23a29c0d381059e23a29c0c97b0bbe00a401588ad03a207d43c9887f26c3133c374532985a623a2714c1e903ca38a2992c0e7199141c672481e720e14c8ebde82eb05d22cda990c2a11e8f3d1c433529b8bca1a449ed939d253547b6080830b23d94c76351944ca623147c34c824d10b522161cb8884a61b039c06c4dab8bda36aa6d4c26f1b5132c61278cb098371b3c60d528d8d9e4a32536c4eb14d92cce2758b3289ab1a7c26a472b806a1caa930c69524c10d662f483589b4b00dc6d24d59899a356296dc6dd25b50b1e01882c6842b074410a530b859a4ca2660c5ed19812dd62968b74a60b0e9cbf944018c3a100297fc68f26c11ace17286b29ebf0b347af52d586ea5772963c1a32bdd4b0e058958aa5271104baa4435888210d2022c033008949c617c823f03120892932c5f52a091cae0a4872aa4c31b3c9fc525b8da6504a3bcc6ab0ef14906349969881a71b4c069523d8d324c928f3c6912e7d3d7e34c955a9e9b1a5cb1f4f478d2653a27a1c69129a1037607480dc999300b4ad6465589d61952003c3c100161d2404380070022332279fc3c11ae13cde95d91fd049e53142d582b69e4b49949b34f1f82b20992789c6bd2d5d3aa601c803f123639ee2de85c3081d397e70d90391c7f0f048124dff81da03ac3644dd5807a00e401d82f9051a0c941124db18a1e40ea6d5c1d105a2600c372440988125dc26d4c1fd034a1d7a6d3c1e911d936961bd8d0899b300a466c47559c7e39c43618e6686bb1d543f5809900220d726d1c1ab03fa57ba6d0c1bb02aa096c94e81969b3f0df401680bf01d61ce26cdc029015e1ca26ccc06100be16826cbc28d28420a426bac6a30d5630ca65dc397197535c605b95d49adb1a9c24d950a9ad708040ff90aa9acb3acc75481fd1d95356620d937709d24aac40c97849a9f178c0e7823303dd30e6166824f02be1a6461c4d43849a0a746474d1f81d2039c88f4d098056510a67cc0e901b5334e01d8064999702d404e4cc9805a0f041be93ac99631a5c167976299531a5cbab4c9f8cfa59ca64dc5df19330b94b2a4c95a19e38ec0f590609927074cc134c8f8d32507a642c6a72f653206127948a98f30b2c9274c73859e25f6174897c98e30fd42af49758d5a25d2637c6a30d91266e35684ed2a3d25f60e9982292ef0b44920497589da1c024b6c2e9284d2536126859c927b4b14491d25d2ead2426070828c9207223441f94ca8e5b1abc39648d3882e532a45fc6010c4922f630085df2a3d22d638f82e12ca522c61d084d1275d097e14e824d04bd22a601993809143057c987485f89fa04fa3bac66125891d4627591f48c770f1472f46398be215222cec51f25fd157624d86a70d9114ee2ef86e88a7317ac9c544a381565884b2244078d1e54621ebc5ed1a3d0f4e03480af0ea25252187c0ab0c3a0c3411582250bae065462642f189064b0a10ad429059a4c820b1c03d0072175c2e5822e814b1b04ad14045806a00c47a38f1f1cf6029402282151bfe058c2fa85f92466086c7898f5f05e23c940f388b11152101c2988f4d07ae3d0a178c0c52df9058e0528f4705e217c442f81631e9a00d478f80a505e217c49198f13042a37fc1e088a1126e079c2988f250c763d7a0b1c0351e3e029417885f124663c4c10a8dff1e8e0e2c320863902c63c947af8f4303ce14c445442f1806239ec7a3855d05e23d7c203830e85e30bc410a8dff008a02940188e7b006a3c7c0de85390a763d0c78983c11142079c79280c504910c3e10a8dff127a0f041e18f431eb211347aa85151e110bc610a8dff006a3c7c7a3923304363c4c7af840712da24f429882f102c63d0a10dc1bd071e156c2ce42159e8e00c473d83f91e9a02942e285bd1996332404483d31eb2144c7844045842a01146ff4215842a00c473d80351e3e086c2518f24808b046c02242f187160e247a683c11e85011679b80451e11085601a8f1f042a06541878037116a15544574045806a3c7c0188e7b0436) (ReplayFast.packedGroup 6 0x110e34b82cf2a2110ee4ec801914410c4621d8a230622134c26789fb239e284a188c6b713d6136c21d82f7144a0c4445596f3142613ac2218889061a4b841748a1d045e26c2221ca232576271c22182cf0dcd1ade969831089b710ec51183111442136c96989ea89b71a3c17b8a250d46132c35b8a0709364f4c2768a13279e136c28b89fb082e17aca0a969f05d226c235bc2f7144a1a8c4e3824f059e522cbdf89b08a970ba47a6443b85c210eca8489fa88770c4492785c30b8a176c2f994f513d6288417b8a25143e1a7427189c7049e1a4c21d8a130206572a21dc41b0d46180427586bb099a0e84b70888d176a10bc3fb8b9e86230bdc51288ab13b20c442a58a230e3e287c5108601003227ac16e9759142613ac35d843b111a22243fb928b2a1227ec1d085e108364dbc5da83c7085e125c19f84e30d3a11722a5c54b188a284a2a5c54b1441043e08794868a97276417b8a25003227ac21d84eb0d5e1a3c32a91eb250203c434782f7144a00644f5929d1362182417592a31bf64c72188ca2113b20bdc512801913d60b6c1958329038a0ac217bc3030a960bdc38e871b1446288434783112df621f44138801143e126c92a861b0ad22874b6086b706b651ccb768a1286230bdc38d8a230996133c188979d1425152eae98a068877133c2668a232f6e27ea17bc50105ed0c46267843b14250bde17b831113b10bde510870f143a38bc17b89eb0a96388a717d36d13621c3c50e8a1f0ae65ce4419886f0542271a711d80d1425150628d85410dd1152e2a5871b0e3a288c5108a1f099e507434786a50bfe15ccbab840710fe21f45038833104e1ae421c95128a974db44d883030a9656ec93d89d9143e166451082e50ae6460a6fdc9c70862281c33482cb11124aec44588270f621a8c34784cf09d65beca0580f1254a4adc4ec89b1053a0a84175856904e205cc0be9691143936ae345845d067e0232418c56b285111863538831104e508c2a784610d8931e614e86a90d912ac62f0841b0c5526162e289849313180c947498585ea59d2297c52f0129260e271810105ba0bd43e14981ad0a2232415d2331056487a4bdc5ff1639259e2f0841b2e31256e2f594e526ed24e61bf834892470b9465849118d521a945ab828f170d23a64e282d115a923964918ad8919f5abc4c1489589da13ac602482b8b161bea3f9c0e5028908be0ca822e8f131814300940e81ef01ac07b475fada60b9c1758a3c8e7702dc67a46f59b5256921ddc5e1107e0eec42446bb8d4613ac380469b859e3cda2b0c5b10b5a5c8a186c4eb05be1c14954881328690b260d982c8801f06943af875301360034007878881b7034423280da845f1854b1a836b01560c34b50822e897b0ba4a2342df89d6223cb6582df287a075a24ac4fd08010b7e16f84eb111e50f42b0849518be1cec35d92a90c1212f22b0c4eb111e50f444084cf0d350b7e38f85f30fe613ac44784950f921bd416594672d6a13ac44787c9287a1fcc95487050d5a17cc37a82cb28ce20ec16f8560857319a415c47f389c61fca34dc7050d5a1a6a3f9c4eb111e50e4275888f287a132c440869b892a1c14954883b0cae169430486e30d351cee275888f28711aee275888f10751a6e25e8c5e8b1f0bec19445618ac218245384561972e49f459b44bd98422ae493e8b7a892b1814c0542fd8d76139c17e93ea891703bc39d436587426074268951c851f139c14782fd0c310a3e27584e909ce0a3c60c898d01c20bec187848b055e01941b284a529f9122e17d80e10d822634b9286892f861252187c0a3028106de0db96a8851f0c3c27584e909ce10044158c1f051e2f4c50884e70d7e1854b57840109160bec3018367039e08cc2f0841b0742133427484eb09ce1b4c2548627109e4a2c3f992bb10860f1c28f86650cb20cfc97284bd26ce03c4612869b0bee04fca9697c0851f0c3c27384eb080213a44158c1f09160d9c30a93050d7e5abc17d8065055e06342b0828f0ad2163c57f825518222e6c5088233042920ae24583670d7e1854b57889510564c14032482b912a122c1b386bf0c2a5abc4158065115b109caa848a580e6025244ac18d0b265b5a415c6bf0c2a5abc415931703264a1a415c6bf0c2a5abc245836b07665bd41f785d70b8610045e984cd06ce15a42ad858b182249dc328871f184a4a1cb56930e89171afc30a96af2d665d34b1a81bd0916164494397c10829122eb5986152c6a06f435f96af09160e9c98292170815122eb5986152e9a1afcb57928708160e64a5c4411873210b2200c6bf0c2a5abca87836f285a064c0de8401269e0ecc9eb841507324a7a200d42d2a1e06f40c9836f0d7e1854b57966509164a1c9aa8414861f13ac27484e710561afc30a96af061e2a4ca87836f01c2064cbf1934f09290c3e35f86152d5e155c8e3819524fa0dac186830f0156100403f841090572ac4bdf8c188c3318648e245598ab2487a0bfd2c31a7205fa3fac2332725189636997b0879b00ac01483cd1c46229448882cd11c916e61368cf489cb395c717854d1cd513761d093ae879b00a40158e271c56119c6fd41f181920922084c109130a07c4c03898883e304244c281f112b61374170971d12f600b4b1e89671302533c3f188511046475c2ee857b112a5d640c3802b0d4618044038f430c4a)))) (q (q (ReplayFast.packedGroup 6 0xe6c9684e338e1a5b22702ce331eb5096e280825a91db1db43b7875b25e223b4aab800d01a2021c7024619806e39d212dc25b0c320c6c12d45778c3e166497d8577218e426e97d949ca117187c29485992af538ce05e8e329eb738cc06080b91c2d15d62bb85750e79096e181813d04b6044c193425b8c3e0c0c12d8140850b15ac2bd8b6e84b7594405594aa82ab0554142825a9aaf0e5c06684c89a970e5c2644d17b072579417b4c7b811a31ec6a58d571442345a7a0d0e31fa93cee1c6935a8afb0e9c20745758afa16142ba8c469e5344a40d681b521153c6e78d91091e7609b48534f1b9e823ca41348f1a9e8309ac137909a9e233d047ad85311e214276135826f21393f16135826f1f8950d61358cf48c3318641588063286937166e085071b8953962e297e8a9a303940758f28a95f01b469754ab943a129a78cc0331e313abe05e8eaea94309a477b50dda1ba3abaa43cccd2aad36ee0728dbb028946c60d581b11f5d437606091b08017002c86e8010a5f706cc0d581b1293241a291ad23525f657129d6c069246a32fc3b782332a8d0046016873d0e920f14ad980112759438e7058fdb1df23f9c7f194471d1200a40738381290d43763a494aea1b3436486e837521c543661c0837b21b15276a4c905ea93705440b7852d0d1552660d09535211d417e0d681b520bd52560f282f68fa71ee43e95215805614c41c095369b3748546cd54878e7a01a43a495b29e3300dc01a8f18a8ff3efc7fd81af1f5d44a683381af22513efe0d681b51f7d511e0199446934f269c7d954699d0a09747464cad807a32b2a31c46508ce43eca2fc40521c928960348d2e93b3276451253d78a9a4f5aa26c1d502d1511e0188e72a88706bc0d49054a87306d46ee5435aba6129a76ec1632c4d161e034964a8aff02fc76e45778b0e15fc2bb8c46a5df00e49774f3f9efe38ec79f90dea4f356d404a5215a5f2591a719d215016e02fc71952159c1602ec7ef50eba50e4852870ce892b8e382a6f7cdef1d1202bc7054df19be2438405d80b51bd9438670b80af1d2537c605b80bf016237c268ad0eb1a2a438276ec0b11db93abea31945f1d5d439e93c90e721dd49e628a851121d137be05b80b11bdd18ae93c96108c5318ac2d28628a867144c87646f18bbe1a3c3784541899e1502264c4c908590fa62e085d307d1509e995869528d1185e30b96aea84326dc4d589af0d1e0d9203dc1d900f608a28d8c0b31d253c562d0861300c938061ec95a891db23b470081e71e290e2601f838900c946a6100809ca347468c28985152361468e8d48511234550762bd856b14511bd607286f49ceb00c473a4a1f83ce287a98ac0b3017237b2779d6dd0ed937ee10083d29a5f34bc04c4d15806e34526eec3872aed371e065842c91db38044768ef29b7f17d4bda4d03a62a090c2414cff99fe340c285850d283a113c6df4d0399fe371c28a85131ba6113c6ee4cff99fe342c6818505089e341a5cfcdfb173d507e1c6847d094d507628685071b85506e233894aa8330ad40c3454785ce0ba452b43e78b7e173c1f342898512151a681cd0b0a12340aa09d64d07da4b52a07c0bb213f1ca497c95c4a12f07fc1e9508fa12e423c0d981a5213d423e84b908f0352431a84bc1a7036a06c484b5239829a48e2a05c27f01c54ff67e681a71fed4fe60da96b0a7d71b0c24953d788ce56642098362a7ab06e40cb53b395a62bfc1748a40a73b4ff40135353aeb22f62248c6bd09214c8616e97a0a5b713aca0c86ba93630a740be89b085e70bcc96d952f250d41c629085732641085612782cd042a5cb491e400f83fe003a72ad07126a639b41df8e54a6a70f041e1918ea0e3461c73083c52355001e1be8006992b32549a990709313074c4c45393872210b29c5cdff23e54e0616881d10bda603c15b537b8bc220fc3fb83c726f6188a4bbc1d112ed4db690991d704a20b9ca7c53618bda60929aac1d105a253fa07ac6d308360e84313884f251603d4421532980724d5298ec14f02d14c3e33a868908b94c1629f96152b514ace019960b01320004394529f807e0e3cae7521f8a7e51fc21c868a8fdf031c01c829e8e9b1fbc3a64fd18d9e5c0a370c6e113dd289e30e8fd08dc326d44ee86b3144d1ade35b86e0a42f40841e28e16a3d73a4c7e481ff1fbd47161278251159d4696031842ca307460c27584ed1409460e50d84e914212d3e35786ab0d5a2d3a808c5151f313ea61758b2a9e872b041288ad094f70ba453d4f3785ca0ba45a546e18dc227d2735cb9b09d22e9a72bc3a70c2a103a728c03b007a0a32721c8190a3138be01e81bd00c938a60708d9682a305440b74e25825e0ca2503ce29140d388e2e185bd007200fc20a4dfb89d613b45794b9f961613a457f4a25a93a46b2511cadb05ce2b22414cc8f10524782510c1eb143f14c417b4a1d80c2018c1244a139efe3e643108fa8940f41ac0f38e4293f7079c72249eb8156120a4ecc50d0a164692370c9a905d6274235bc6b70dc1271e016802b0052389211fd28902e208fc11349b18d5e09c24d3d01d0a624042455cad5049a2cba387cb3b049a2b82370c9e305ca26ea35bc2e905ce269a25dc3a1099a12ea21dc43110b50c462d4865b0dc212da17bc2f713d60bd418842f786220bdc51282fb0875136e16f88132ef9) (ReplayFast.packedGroup 6 0x4b627a2d3c910313d06128824f158912f68ff84bc9e47179417b4f1d899e13ac7368f1d1032196c32b93c89e3b133ca6a8e6d89d6133c28b496b977a0ba455a447fb08625aa07ec47f01fa0c8c27e811f08ed10fe21f96ee9cab02c467a4e0584d6582a6abc5df24e614ea586c5df2c1a14ea23fc11308fe03f418a971e88ff03f423e83970c3e0c8c8fc83b908be11fc22984c888ff0b6c17080fd007622140df847f08fa54cc0d0807f072e0904702861f0646472418f91f90772046c22993091aae271cabb8b0d1ce244bc8ce9193016e03acad64e058c3e03f41cb84e123f135c685781fd04023aaa1b6c36d2b4503f622780fc9a9706bc0da908f2466416a66cc0e501a2521a664d2f11ae12ea6068955694270e9c5d448ed846627d2456d04d1eba3e94a3e8eea903b1a3c70840078176001a3fac5e5284d1c3e8e2870e8fdf183c45640db81da036a26ac5e30fe9087e36d84d480f301e410f47178362417a389c1c326091ae61d79292887b10f498f457789fa55022bac69128d5159e05b8cd88593030416442a9835a0aa21f9c5ff10390d2e35e96c682ab3c0c0078fc881fb0b2c0aa8299022603f408d831306420b8416d96152ea6129422983f30696028cae7434b9caa0f847029223142646aca9a8f1d2aa254dc0358c8329ea014c3a48745002a1f7c3b3834b01f249042678bf687e7129438996150c3e117c3f783f3018e0ffc27e942d01aa0fe4a5c8d4b07724c242ed8b0d099246fc28391c0899340d4ad0902a82ab046c0aa4479806e00c4769425b817a02fc874415582aa096c27e8477a3a646b428395d488e700dc7a241558226187c0aa9093015a031c27e845304b611cc8958e6d1f4a3bac82680eb00d634ba239c4771cde3bb4a4b9190839717242e9841482ab0e5c30f83b92c3e114c86e86b9257a055405183f9265213240d085f90bb602ac27e84390c3e0cb4664813105ea567c2cc8b0d20a6141c8df415588a6589c86e861f0226587c35c951908aa10e41cb832d05f60bd4239803b08fe11f434581552b6e159c90185990396108c03244778a0e55aa239cdef088a114cb13951921ba11541dc861f08be04ec23c847708e64c940aa95b72a9a159c90189c7028a16642bb87711e4615d447646b98e421ae427f83170e2d3c8e30c8def21b23d0479191f2ac4f17042e983eaac3f096c9ab52bd89fe4af2b0ac13908f604fab07d69d1c5e089ab02c2012bdd57de3479804abdf02cc04e9307046d57b66f78e371d6628947f15499824e0cb28c3d0d71e4e09ac864425b8c3e096c8c3509ba932426aaf0c4fd0819461e17087209e3b464c8c390de84d309ac1348f1cabbb3834ae38e8aaad755acae155d5a0a2141481f51ada0a2144c8d653259ffa3fa47869035205606c499255c39d3a571c710440b874e5a0420554ab9d2e571c70d4cc9a0a244b487d9191233602f46645323912a310a918c61d295546c61c28588904b02c405e8eb28a6b209429a4fd5a3623eb40d68fd4843f087c91852e5a6464b945e182e516f94b969918aba961b2edc586857b0ad6124c6308aad18e6061a586d2e50ae62c34550818718e6312a972c49318aa2eb46398aa497d74b9427697728d971b2c5f555bf80322d62937d26724de22faaddc79905c256a604481229e5f03ac0728f2e9cbf384c72f5185a30a394c1df8e5ca30b0f0c1e29184a42f16f42e282269c27384c90b5593adea5ae2ac5c0eb01ca3cb29d6cdef1dce43dc7349127209203ac9d65589aa120222704c1e503d23822ac0c0e5295d55f616982cd171940868109038aaf71a4c92a4e3f9c7e386a810ce172042525c74950299c3e3a6c81495c6a983530431355778bba178c17b556b9c420f148154beb97d62f8a814d04b20520f1470f541da83a0bda98ac25b0a020c0c38a4defa62a37baab2c39707c1384e1e183bf1c25558698e85d8aabb3ca48f9555b9c4241341e1903eaab302c405b8df6aaab134c2668a9caaa73ff4786826d1fa5461e3109186aaa338149118a132a6a051491b8d70aa9f0e9cb135547aa8e43f298ac0bd2629553607280eb1e61551e84c854d21c9550e0498122a1bb16f4bcf4eaf9d5e437283cc02d005641e2a9dc943099a2582a9cc4cd143154dea9a8e551ae154d671d8e710c423982791c0e501d63c8a9dfc1b123e546ae8d590f90c4246fa869d7e721f9424e1cb842c9acb070c9df4bdf97be359484990d2a447488c7f4495b899e256aa8ec0e7001d01c6038809487cf0f8c08e83e69e8b00cc7a243e38b7e173c1f155198b7e173c1f5539daa5e4e72849c2072125544e0ff8ed8801f09b400746198066186278cd08f1e321cf284dd09b25f6416c0d790c6aa1f018c2534cc981d633226b5c1c725dd2f7e6b58d648fa30c0c09e46cd8d26216c3e846cb8af615cc5ef43a98d96195c366425784ae0ea2a85c1d12ac954160a7816eaa074a1c20754ff97c6057c4ff54f988362bbaa7acaef099e2b92a76c4cd161153a62498b0d8c3e5dfc2bd8b0ca95708ac2eb840ea93b28d416789f0a6b7009c8f8833ca5a3133c2698bd884b70c0cae9825b1012038a915c5df0bc648aa894d79505ed2ede5db968718912916522823305ee15ec4e54a45948a15ec52551098d2e6012871c0eb2b7d3a9601b803500623a92853c0e519913d6e03181709ceb)) (q (ReplayFast.packedGroup 6 0x4534b7984c10202042211cce1d0a223992084d6070471033e07896f3020204bc094812d02122ecc8a7916b022237c406783251c4a347c7028ff72072386ca5590411d2e511c1c18e3f005257143a9940f27f2396e0d693fd0f125db47dd4e258982433411cc239059a53b45774239a57a13345c640cf9be2453c5d98327019e439c72d872113323f7c8b5861f0c1e3ea494f8e250f12193c0d985f1047a548c17b87a1266a08e47884fa9a462103c1cf91191f52196c4d789b92a4226b2873cfdf098240f40f490e6a2333ea4a1089b89f530ba41018f4b93d24b6c4f84f3783aa18741154e258ade226c8ec4109825a04a4097810101e2594c1fa83fb0212389406683f5025a04a40978cc3064a07140328e2786e60d72712c0f1020204bc094812d2ca60fd41fd8109019a330c19281c500ca0e44b1f85112ad5330ea9587211c49042619586191e6e04243904b4f81da03947a94109864e0cac6f7861f084a109c3219145243a01942b1822502122f7c0d081c1198626645a78f4b258238ac07695ed23e607940f483791c4d3d2e4d786b7280226e279bc32b1e6e1c82260c4c12a72320a79bc327084a109c8a2921d235a089464194f5252655f4aae946b1e6e3ea2702cd1f1be205143b692f92a2614547a58ed91c0a4462a89ce592b8a3b7aa2dce3d1c9a09ac6fe52a99c32571c74a4df5816e02c46fa435da09a46cc7758f5d233203b4058814508ce0d743b9517da8fa57ba44ac89522fa2e7c1678e6aa52b109494a524b85d2492a712ce25236d46ee89391bb0d8646ba8bec7bf112a0b3c5cf44c5898a572a272c4e522f946868d0917ea1cf143c2888e169fbf439ca2d92a91fbd47ae4c096caa16f47aca2d86212a2642da8f5d60d216b47ac8738511216a07fc76b560d8c42144c954c50f1fc1240e48196ca80c30184bd751b983ae094cb6182bf2efe0b345d5516ba2d6583428785112029396ea2d903d03d2396c70d51a38b8a59ba81ece5903d240f272cce591c32144c731503da1ce3f823c4d1a3207a412c287904484830ca417180cd0462105c03f8cad0482158c84291b913321e24954888d107e18a431385df176d46e612981d721b246e428893909c6b1e643904e2b9c5638d40f5905c9c5707a40f28e2aacbf597c05e80b11d61597e7f080b31d2945d60588d2e89cb13942858503203113968ba8507202d042601484e5021150e60779438aca7032c038564d81ce3c12954c7892551592e195848323aa1c828d2d76b234a0ac2acaca1d23f155767ff91350a2244da780c51101da557277bce9f04ba3ae23ddc5110f7640cc06e8f0a8f771eec77b8f011df63bd40a480ef2b291eee1c380e901ba1cfc7f887bb055558fe7728e67292e462ab1cc39107160cf2791c5ed1e4501ce2ec807303bd45aeb06916b0a26405aaeac2472ba9589e5e08c53164a3d7c51a561f8c86191c1975145855e0192866d6072289330e86691551c8e3b140d98cc2ac2b2e345fb8019169158368ba916d0a2a4062a17c68f285d08e60728238ac0f134caf9d4c72a832b4416989e4a98f0b3c16889c0a76b2aa452c8a6b00322a92931c6a3298e1b1a8cfd3b524c536c66d8919e996745344108cb3233e17cc73481e903d643dc98c9088996745344108db10be632cc2888e1d03d207ac7f293191f7932ceaa08e648be747542f995090b8616f4ac48cb31b8d55060f481eb21e24c6484351a79e0e40bc233904090b3180442c514fa28a469a8a6d14f229945f680d91770a2245f2842d53722ad2ece5d99084a36f46dcaa05555a3fa4aec9c04d1fab16347c783514da29a40242859152a34f45348048515228d467eaaa91a70a1614348cf5555a08241242849038aaa33f8c0f28fba9b6357cc6d8514faaaa453a215c42b0852019231ec6310c7949160a79244a28b554428885132289396e28a8e5aa34f469c28a91aeaa8341348d9850b237946868bd8511203d2ece5d990470a1e40fa6d8d1a11b62410a8dbd541236d57ce28185070a0a40da8d0c5110a26468212dc08904b646cc7d28eeb01da52be05894ae84b7022431e9581015a096caeac63f114956067cb8f9b1dbe56047a955b781ca34ba7cbc0ed0a2a3e5ca578ed88c7b18f4ad6c0cb1149567e34a951eaacb3fa4aabc51121e946de8288511236d4c8e9bb881305bd225644a9323184955562818507200d5546803850f2009453e8058511229d4c8e2749322aa83140c2839046aa6f4544288900eaa6b1434a99c51322f953562e185cb0ca14bce55e92f3178952fe3518872a90f2e0c00c8b3ea8fb06cc0d581a520ad51ae5428f37171d50c655d860718c1509e3189680a64b0bd409e531f811a0f141df8c86a60b1e9c55951c1a9be47fca1e4f619e923d842a68f20a337466c8e0854d21854af65c184d317494a4eaaa8a79099e2a0a6e6d5f31b9949062f69240a4e70e6c1cb864ea48307441e752239642133c58251d39cfa07fc79051c98c1e105271cc0bd016e38e271bce371fc602e470d4e37817a02dc71b51ad899a134c8d5cc3f2fca310a8cec39b072e194a8c9c3932ac9463e8c795a1233136de046838106ea36da8c8c29d0d6544be4229606a1d300e401f840ca1bb064c01350d9a33252fc86043118dd20c4437350af8c1e50c2847c6d10d564e8c970505f8bea5b7a82dc7ef0b86) (q (ReplayFast.packedGroup 6 0x597c31e802b23e6012607580e51e5500161fe83fb07e20fd4061971d020204bc09480ff064e001408880490f324692024ce37064e0cacb8e882104ce0abca9195092c960f7480c90411fc6012480443dd9c6e163c07681452bda1db497c83dd0e9e46a473c474f81da05143b68dbb2c16119c76943dda0ea45941ee8f3c8b1f398c7a98edf00d256da002d6f301861e64088812f064e03fc09481012e3a00148d240cf9c5641b44fd90ca800b0ff46f7832706560fd4273971d1042099c15795232c96033c0028fd7200e3bf48018fb107bb06ac06e4005aa46099c1fe8def07f60fc41fa83dd000a01248708e0b1df23f747d684cd08ce07ac5024049aa463824024935b2e9a488418490288093099c1c8953d2cc60094b5981991f560124100917c809339cc06e8e90800b3f6477f8fb30092404c0748467035600121eecfe11d2a386480b8e2b1bf5033e41095230a22033caae8e4520da432c76181ab03ce5812067c5112a4638ac17b80cf07ba163c26689e514060ba44d5458f942a285cbe98a1a87bb3934764949722bd033ea918e2b072254f4b3180252d66066406790f3061350748dc40cfa8fa033c08483092bde039473b4109840207f475340cf9c9a3b2484b90a88187030c08491b71b62033c18e832507ba038a067c109236e36c406180cf0246038c06582fb064e45142128720871302c444a8f9700da3e6a1aec247198504261ae80c30266033c09181090b1e2ecc1c4874f0e4122560588d2f1f2e03ac88f474f819218cc66195d48b1f038c952813507ea01fc1ee96b3064a0a0486c91a1210a50647d24109819e5bcc06180e3254a0d7409180c9026604245d9858f19861c8233bc5130a223b5c7ca91170b7302c43a7458f9c4a453a209cff301de40da084c0c901c604d41ee83252c6254dc20f810887bb54ac390858e86bb5bcc06180cf026a0c9c19581330246038c1408721044a187c1ee8fdf1d5e0d742098bdf094602743ab92f90f421db411d8051034a05147e644a39cd63b7a209c25b25250d76aa1835c87bb032c21291448713341c1c48dc2801b2d3c00642959eda410478391a7205e409406892d5082633e2061c0c3236e36c425180cf018604f406191b70636033c1ee8db107f24c9414a8fa9018646dc18d8d1f019e4c948a696f30b72225482445b9817a05143b6875b112a3e848d78f59192e465a14ac3dd018636c41ff83f9019e048c8a696f30cee0ee41ec88951a1637cc14a80790d06144405e91211f3a3d542dc90bc8d07410c7849031204e119cad0467787ba033cad443dd819e030c09d4241808a09047848ff9209e409c7de80e7242909060228f2f0a2246248da9215210d030e0678123048204e41fe80a91766030c1ee968e899302fc67a43dd8e4236fc1a89276871314546e742918cee1a0c14840c38482033c09c83fd176602a409180c3064e0254390835d9b7e2e4c82f4241819e0bd409b82fb05fe09045d9831b063a3f7c757800f06ba550c1ee83890e41126612e9438871336fc82f91d90b260e221eec3a71766103c3078720801f347cac08f6d207241047838ff71d2e0e0c0d8800f28c23f343a994d72c5a00ac7dd435da29e5bcc712425b9fbe42d4289850f1d2a07fc7e5424185fe04dc17a84e7019e048c1fa83fb0196096c1ec83dd0842107c652835d06320924b0c81bf0a8a09021aec41f02460f641dc80cb00ca06842648cb9115a46cc24c835c9973559428880bd1eae4654853918a994b37f412d400d904a05143b692f90eb632946979461001a3e6c7c995991de118f6787906520aa16e47b9425bade60fec1fa813705ea033c091863d1972096c6f186411c4e47e2320c6412b59096eb7980cf05ea18f465c812307ea04dc12d8e271b8d096e067863d065e048c065829f2de60bd41fd8cb90c9a170412d904c997354dc084c109098118f606796f307ea0bec09b82f505c6139c18d831d0c7a1c8468f84170c8632e47b690410a363c1c7fb8e97234e412c39996830d860b7c6114cb98c3220940a2876d0ee24be43ad8ca51a5e51840008f851f36588c7d14ca59d023b7c73c8ed3192f0344acc463d82461c8406591ad29ea397c04a863d00ce35346788ca51b06325c65c8d2e9cbf55f46414e5bacbe3dac7f0823d260e5182702cd1f1c0a40e470d94ab20823a5ca238ff7070600a472f940f036a396a735ced90a2a3a5a71fc7bf1cd5128e3248720819f128c0678db1236e37f621087209be743c42888fe49ba73a642888ee09a17374c2888d0a894704bc067811110aa128c3908bb289472154211841f09461c84b1883289b9b4a2498e964499c337cc6fe945b0162582c6704cc3874e183c6df82450712103a264d3a50991128e21087210655033e08080ce88d341248d780ed016e36c48db8ee71e2201a40f48cbf1f5207dc3249594819f033c6d896531c7e39948a691b72de6330c095812507f213946e681e91f52192423484a32b293ea687b90ef0a163f8a6e6d183209246bc7ac9197016e119c50889e705ce36ea661c0cf1b62594c71f8e65229a46dcb798dcd024e3c440f48fa9064a330a7d4c89521ed3c468c19049235e3b9c05b80ed00d239a6ab381449b9b39948db814106360c7468f8dcd03d257b2732ce691cc6142c70d4dcd9c6e460c824912721ee4eb46e64e3f819e) (ReplayFast.packedGroup 6 0x5fc43a580610f421f3c97d823705ae0b6412081fb040a1b549b583bd0e5d003e6d8971d07222084a8491d5085a15bc19c85bd296d00360028db10be6030a002c005001e2ecc192831d01865c744108013001a128c018807302460e2492780c9207241047b68ff70bf639ec05a838301de0a542b794610e9e3eec3a981ad0e7901ce5d98013063a45ac192812902223812009c12d2b750036002800f17660c9418e80c32e3a208400681390f86048c33b80e30192099c92785fb0dda39ec14a856f2d1e0084033845d261e19ec9a48cad04361e0408481f70a1e027c7f9400d800a003c5d98325063a030c4108129001a1e642b7808f1be2004c289851129a201cc76b408f819201c2009d0211c26143c954400f80260014061882128f603341fe83f52e3a023c14a800f0272048c0718267270a0c94a8491d523f20254aca837300ce07dc04e9041013e3fda04ecf2908f2027407680dd01623b147658ebb1d023ba4acd87d30555037665f91f300563a8204ecedf01620272007c0c310425c7400280cd011e0a541fe83f5002611e4a3d812902024e141928d1f1e520444007904120123a5c80c8ff71c3602bc0cb400fa70a0c940478479104251ecb8e800f1bea54248fc83cd06e63c02009c005019a0ff41fa80c32e3a20840478295002604e43e1882128f60334b8e812301c61e7413396b3270a0c94a8491d5012a565403381f701ba042404f8faf1eca3fec7f58fed1fde0ad48dc8531030e15cc5d6409f82aa066c04f87530eae1ee43ea82ab05da3dbc15a900c83373a6ca3493ea82ab55747d9901d04ba4faa084d007202e3dac8228fb920463fd415a853104ba2b5a06ec511013a02c47618ee31dee53a48dc409d813a03740758f831d72440415a946105da1f543ab40dd9a5e05147718ed11d3e36943b9409d9d92442c0758cbe802704a4009408fae3a0c7417f935d2b29004e06188212e3a0014066812f052a51ec1fe83f5082e08c42739385064a023c04e8109053e037408881550336004c70780af1d19066e74580af1c19004e027804d04d6004c0578e151c3e119c0cd40139d3637b474294690d8607ac3de80130551055673980af1bf1037600280c32de64e1419288212e3a0fd41fe947b025e023c04e829f09ce08c420b81090202033414a811102aa3fac77e90031f7e09ac06e429f81d2225214ac1bf290648cc124814f2c890556a3f81550c32065c77d8ff11c1a57741bc846701ba366c26682e51721065e0cb826b01ba000c1c39032832f37e47858ef5005212620aace9b1d1639cc748826b036a0372084ceff203a3fb480986c308ce075c6068c230c0217748f5409d8c323a5480b8f05205a41147fa837b01ce09ac0da8003015e044470c4003ac164acc394875300065172047c511011d026600091f2811f0444007c04919c202dc0248ce10052051403987711dc63b440078eb880e72894670400f836a33da002d6f301865c7441086d7000a453c7ef800f025204cc09a81230f860c9c07182af04f60a04b71950923aa1a74a9185c51cf6529c0ab91f1011e56d494f83670f1246e436590b7283a188452281e5059a42042668a68801f453c410807302123f7c75784a3001e45ac100809d0ea64be43b6809920823c1c0748da91f9a48cc7dd9551035657ba04ccb4f0289003e5d9812f05f60bfc18d800e80e701cc04c8109825a5624091409997660c6c8b58fdf229e5c744108eaf0272003404c810929e21e240aa850f1d263c0c100809d01d21d4c6d492331f9105560d98e95206e080404e8621271a1d5a084c1550a1e3a4c0848fb682ab3a547dc8109840206ac0f295ee81333f7c28985111dae0444100903d07a63962039cfdf229e5c7441083272f3604bc09b82fb0cee511c006809904361e24a6b8eaf1faa01cc2878ff31f6e104c015825d1bb901ce7dc81e500e50266757858f0a1e3fcc749841302a901ce74a90370c42396a006ce7b249d0016061971d10420fd41fd83fd000a048c065879d001a04d407187c3064e099c1409145053e5b8c752963506e6107c04a952300ce0264084882500e603b40a28d2f0ee63ba46848ea080e701cc87740999d4a1d3c0cb80991fb23a247d68fd71fb63f9c7e18f630a62081c15a8a6a81333eac184829501321d4c39e84a1093a075c5068233151d0a567478e7f1d0a3a1c74682b503ca07f44d44197acbe01cc7f041098a22597c03990d120ba43cc75890911efa510c0a4820702fd01ce03980990ea61d5c3ec87870faa0424100917d05da065c8368da32145065e0f282b51ee504268af916322f20d7c85440739d923b447538e9f1dc63b0c08481e50a9a26ca006d71d02461e741fe83f502720bec0cb8073001a0a520cbd71d06364d748d2407387fa04e417f82f502460fec1f883f52e3a208436b80732e3a048c1ee813905fe0bec17a88210f321e743a780cb1b8e0254208806306e6008403381970b1e158c31e83091df23f747f38fc31ec603449eb430981663a1474d8e8d03ca0c2231ecfd50c321eec31e80990ea63c64b16889581de3bea3a7c02d00563ed231ece731d0e09b4745407380e617149179481004234aa1eec13905fe5c7430c81230f3a032ca84869d08ba371c04a8411213619ec0318373004251041ee458facbe3f8474a8ff51e0a54747e543dd8a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c49a43d785a20f5a68ecd1d1b151efe5cf9183059a1efa68ec08d0a4e37946468a211a51335e293958305ed32466aa8d3f03fe32ba63fc08d1a3a14c46c74091812249fa2b3c08d1b1e31fc66b83810acd11fe046833f0a4e14a46d6847e91d702342938d931bd232445108d2c91cf149c29488f111ce514c4754d27aafe048a63bc08d067e149c6c38d551bbe349caf5949483d307940f48c769b5f02341ba837d1b5d372e2898dca9beb13842164cdd80ee3374692806b03d639a26f9cce53072147417b4d81811a149c6f94d259a4a14546914a1f811a149c63f8d1d143e363a6afc07719d202e463a4cdb811a55ccab68cda9a8f561c63a4d1980ee33f40608ce8998b33bc0768d80996f32dc9e881ab1a3103a666280e89a03351c6af8d009b7b02341be837f1b79376e6ed8dc10a1a34126f9cce519de31d45108d0c8d074ba434193029a8f03bc0768cea996f4f446a340e99a0203a465b4db180ba01642164403880602a46d84def8b8e16fc326982d0ca11f4e3e98c1e9bdb507c64e840e9bbb5354b9d4dd3a2e614548bd474f805a00ac83c874f0a2a41ea6e7c2450855371e07380eb1e1901862cc80610b4648941cc8e56890f121c0714dc3836a069c0d690569b6310149ad4dab94be126c52a4da98be259ba0ccc28d2a6206626d3c653039257e430691f71b461d926d2cda51fd90aae1558f9e9b4b09b47e34da380c60ac23b2c6530eca19420cdc19b22f5366eb0a8bfa853f0a7c024964d1fe9360ea8782b09a9b49d49ce4d4b8d4653bc3644d2f97122fd41748a7e858360cc16042edaab20bb47104d1f9a3e43b2695ca1704662a6a476c8ed14e90846304821085530aa47334d1fa1ca3ad486f94131efd06be0da81af20c5342e016802b20f909a684e82691e59186655e861914e53426120930896df1a8c3578b6e99670a743af4b93a8e232cc5c94d07804e4d3ca694b6f8d562dba67cc0e105f6050214fc0ed053d0db635e836c99e306a40d990909987330c8654ce1a9423bea661d1011e663b0c05990a2997f3d9c28a8f8a997315cc2bd8aa09967142c2849004994b2c142748af8994753ac0e185f92ac107d60af85e903e9325e970825298f34f247214bdf893631e25c9d1490a2a402a5a7d255080e21a42d4977a95ef145c36284170ad24f7252ed6f123d1085610a971a948b0ba48979640944b08cc5864a058ad24952343c5690d0d27ee21884e924b527665d19829166d22b624d861a9157464462d48958ae6259a431c69318f120b63688609039e4a42412c22f15ed19be351868f1279150e33785428fab0d6cb5947d394162a3460e9361172914d62ee85348f9f00e401f91c88f974b845e547c38a42181c31247bd943a483231ec6ad0c791eee347869715f51e8635a894c8f131afcb59807506d64372343d3090d0d1e0634797568eaf5144a1f943713fd18f6357863c8e971a3c3a3cb270d2e31aa397c22f030d085617182148e2f178c11981cf03e51bb6290908e8d9b074c174948e8d0f2edcb444683a5d64bca33bc0e3028110462c884108c831a3c362459585d2165231ec6a316a5185e35186ad172d08be35f8617045d18d6adf8c2a8c432b3400c8b248c33298400c8ab88bf700644f045f3a4ba50fa2dbc6a32db5165e12786cc8b2b0b9c52e456f979e006459e454d905a5a3226bc3032f150aee34f86fa85730ae415d44bd8bf212f225fc82d0c45127624e84be898f1a5c29c42dd85ea0b74161867525ad131634e84d7278512f61ab869f2cdd128e2bd942889330bec24c449d8daa16da24cc4f708f10b5e33c82d688f3090c055972124e24a52234c8692576117699586e50bda0bda20fc5730de110561a791a288271a5c7e8441186ce5aca1f2c13907fa04f21eec43129c50f4ea568224879b0ba425e88628317062c1f243bda3fe492a1c5c6af0c121f2c99340b3816654721c4c5c30b96192a1c1c4d7098d0dc6943935a8673135c262430998ca5cea0aac15524d90b6638b82d920d206ac86342ef9ca20dc2176d559015e3a7216cc1b31a950b5e33886870d0a36aa157c1c102d10a5632493928213042414a42aba0223dc2154ce210a2a3982084c9d902110a564ec904684d702e40d8821a8483165c2ca8064847301ac0368df6846f01b4651421b83d21d1c6d342058b86172c32741fb8842183cae0953c833745cc287917e832f45c483991331c9628848ae41558b8a17343274109a0a2142481f40dd8c6a1902063c0c9114900161778004818747c496e409f859a093c2bd8358813b3d04455408f8d2215ec30091f51772223414c883f29b60c9a039c2fb228a0c9a009c3270c7e0ca2007cebf2b8e3902006c697049e0f3a002c00d000a030c09185f31b61003600280c32de600340098e65001e36c48a6971d104254248ea85c300e63ea40f4918305ee11a40638411085a3d6c8c64013801e36c48a6971d2a1247542e180730026141c28191831c3207a47f04013ae3a36c4a8491d50b8601cc2ed85bd0d3a208436f86d7047232cc0094073a3f256541c59778802737cc0098127024a13946fd8dd280270bdc6d8845d0cf64c3c8a691b700260c6ca918141018e0fe420880730a22409c1e2868280e746248da8531210d004e078832705c604ac6f980b905ee147c6e9841500d20e2c9a88085085a) (ReplayFast.packedGroup 6 0x17b42f589f88deb180c51246cd8ad215ccbe8468b8a42181c3a1468596a62e5c5478c9b15f519feb6c884c8c6b18d45ce400b8016328a063c00b018d037600580dc84af002c12b42f380160bca03dc00b00f519e6005921e8ce3002c4524409801610222ecc00b294d0a4e00582928ba3002c51745cf8016249a2e3c00b282d01f6005807c8447002c111444b8016112a2dfc00b2c2516be005959c8acf002ca9445618016513a299c00b0bb114b6005868a8a5717b42f58a028a53074c9b54527887a075a28ec5c50b9a192a23fd52f1a9911c65a28019171110f661e8b5b00322e821f3d7d918c50f8e29085730b2d0f7e2ab818686131a8c36342d78d464a0a006c2cf00190a5e276935e852b182436642798c12291211fc309081907ee0fd865282d709340b5421b819a0a52106c0bd0de90126076804883d309e46d041e589a249a4962865707421984b7384b681eb178407a41af8d4624420b7c03d27d1023604696e082d70bac4d84091aa0a08fa046c5af0ac1022e35884708103009421e40779ca2564a033c5ed12ed012e05c821a8017002c2b3804b0cfe0b5c008c4fd2b71002e025808d067e0244293852d002215a40338077001605bc6c0400b811a07a4033807718ea0f14040800b193a117cbae83f92b4233ea03bc0670016012c96f81e9002202342df86710a0e022c1e28077191a1bdc1fe975c811707a428380670016012c0408d27193a117c046975d07fa0fe4ad08db480cf020402581e90022002c64e845f25be16fc338811b0dee60dc260807729ea019cabe850719dd01de293852909a6133461f81af1869019e338804b0b7e1bdc04695a129ea55f46bc95491b15002e0f480110ad2171c2df8067263e05ac325864f064a55c400583231b01002e98f808d070201dc28983df190e358c075800a80cf012c0f4801125be02342df8671023634ec37b98370982019c67e8cef077e55f4a7a40678a5a149c0b7808d070200b403b8dcb0a260f7c6be8cab1a4600c40f28d5123e60c940758d62802307a40408011193a019c686850709fa3792033c0110a4e14a4296852b0b320834bae80a9004d0046040804b03d2023429385290a5a14ac14b8d0d19fa60ac299839b247638bc1be83bf1a3256ac0d081c319ce33ac672803525be009c03383e318ea5794008808b054a27fa1f1c04b0b7e19c408d86f70a3a320a14bc2970a26372214bc077009602342938529305614cc1cd923b1c5e56ac0d081c307c6144c6e28d3d1ac6321caa4803501d60a5a1f1c04b25be16fc338811b0dee144c2608d511a4607946be42979b5e00420f4c08100960234016833f1a0a01dc0f48ddf07020f9c1dc83e32a320e5c64e80cb107a117c0328cdf03420a5c663803301ca4dfc5d4429788be012c04682972b4236ca1f3c04b010207a4293852d07ce173c23f811b02de31da2e7c04b1976378223fc04b010207a46ef85270a5a05bc025808d067e57ac66b43e7811a012c04081e91bbe0e04296852b1b82009c0338ddb2a9236cc1989491191634ec69a41e98096341403b808d067e149c294982b0b3214cc1cd923b1aaa187cad58e2f0342070c6b38d3f01d60f9c6df81e887cf012c046837506fa36cc6e083f9052e32bc0598cc683d3012c69f80351aaa023401692ed271e560c0448c90835f15b4616416b8a52149c3658be1057e2fa2040c67f05ae012e271844f010206bc1f3804b0c9203a62708db0809707a4040803b01d2348401f8db7009600f4017805b011a00b4293852d2ad204740b591f31b010f9e0408ca71a4200fc01e803b0a52375c6679843283636e20f4c08100b604846b081e9064600f4690931b007603a401f8db7009600bc046802d067e149c8f98d1683d3020401e8d2100b6358401f847e835f0204690805b011a0cfc2e385270b7e14b4aa2811f03d2193c08e811507ce0c940b581ae83d30204aa2856700b2016c39081e90e1a1ed4124803b01d2348401f8db7009600f4017808d005a149cab491f32115159e690803f007a00ec33c86850a4e14a45dd95b912e225444a4894b0ada5614c2341e9994e348401f803b0a4e14a44a7896f12fe0afc6a0408189c6020433c81e90b8e22bc22785cf0c92159a0f4c11d0102149c296811f089e21940b7852718fe31ec68e8a1f03d2174417b4865915e317443248af8102113c6e84865823e24da2e8c08d2b0a142cc1d45cf9bce34442858dd68acf4f9439040818b9e0204ab8808d067e020408f886507ce045408e85d1089e06be6c088af1b1e06bc2b348af9a0233746a34865823e02042e8811d11d517462938529305655e4aa24395819a0e5cb18408189c6113c08f983701020e542e7c115023a0ff49a543958b7e171c32786792a8a38cc39040818a4e14a42cc8081041b60b4b0f40818b7e047429685272a9614a42cc8569022a132c2e386510102340465b8cc5006a0c9c38e82e3041a21944738187115e5c6c4b440818a52149c2e8811d0a5a552c08a85cf2b560e3c6448cdb198a03a41ca81330101336e29685272a96336c67481ab19c9336e69281ab1aa614546a84cc59b7a357c046802d0e724bc4ab78d47308a336a63fc08d067e149c6f949378a52149c2cc8def0b8e16fcb0f865091d7557c19288ea8acf3604046833f0a4e60446628c7f126e159a694d53b099e)) (q (ReplayFast.packedGroup 6 0xd7c87d836307f20e1628690ec86c73fa403591751d690d7e1af83471c763fa407c81a107f204cc8768f27167a57a21afcfe9002a03ac75a81fba95e3fa207ccfe90342005487283471c7603e401b835f016e00a49b940f9868e38ec05b802901f200540758f7f21ca068487c81fb1d6a571ca30875319ee29ec87e41fb868e38ec05b80f91efe01ac00a80eb21ca07ec7938d37286a43ec09b90d683f704cc0fd4347802a0a6453b40f9822a0d1c07c435f86f20dd487a844d21bd0d1e00a8299293103e67f48f27002a0a640318bbb01f243ec096812f1d6a461c0588dbb08be129a07ccfe901b3141c87c40159fd203648768015023a144c87c40d9a19207040e4801501be434c86f80d91fd243f402f8063243a426407c842d07720d8c8728331068e0d7a1b1d0c9002a037c0318fe901f20f6c87c83f503f7141c87d414982223dfa07cc1c10392437c06c90610056017c031921d213200d487e81a1266201c45e380891efe3ad4a3087530fb21cf41af80e501da4394793941f21e9037e3ce860f07b1036687e838507020dec87690df21ca1e7419b81fa802b43247f481c120c200ac02f8063243a426401a81c921fa38ec00a80d901be43ec09b8eb501f20e141bd8ae321d903e605b81a1213d037e8648fe9039243f428590f501be0e045e940df834243240e4805f00c6487484c8035038241840158fe91c7602dc00a91f301b33fa402980e501da3c9c87a812704fe114c7bf80e32a7e437c22f90e52a8e2f443a68362802b3fa471d80b703824184015805f00c6487484c8149039243f40d090d7179e3ad406c8f270266049487d8f7f00d6142c87a80df08a6437c5e887490e8a1df43b3962b192a047c87c801501f1037e1c2837b170103660d0805f00c648740e481c120c242640a4802b1fd238ec86b8bcf1d6a02dc87e80e504de1cfc87a95910ec2037c06c84651efe04b487d473f81ca435c71d80b7039243f402f8063243a42640e081a120c200ac01a845321be0e0439f87390ec21dec06c962b1efe044c64a4bd388a6437a5e8ce3b00d602dcaba95b3192a047c87c4bcf816e426401a90fd00d2081cad387530f0e52d40c0826704de551c793953f21ea03b4bc04bcda5aa439207ccf7f21f612b407c4b81970243b25e5c27b05060a4a5e4c3991c5d2f1e05b80b11c76022475a4bbbaaae43e25c0c3f921c92d160129624967b0ddca2f4ae387ea43921eccd5b01960f641c886710be258ba53dc1c714f638ec1e290df08a6555a53dc1c7039229de08d832e948b1a8ca044a2f8a2a4482512c50d0a16445a50fc35107c127de7378e210a16399a25fc6030ae612fcb9c40d981a209bc06c4201840234c24d8ceab04da39f24d2c49b03ad261616782d1134915362a697388ad715cc2b58bac91d3261447482d3059e27a24c2cba514320b34584497f85a6323a4bbc5ed124e595c0f7493380764cf248dcc9f2a3522d61ab84e1276d1f2e2c59317251257d23d0c82105ed1bde2ff841e8d970b8416e87890dee1be427686cb0d3a138c92797a125ae27f457585bd0b8a2f8449f815f2a0e2e248e082cd05c634bc048800520de3ec464e851320d51b2e37b849b09da1ab4962888b104e5f4c170924f2f420bdc57385c50d26541c3628b850ad21b2c8e0855714f51bde356869d09c60b8437b92d713fe208424985c503ae2f8c2769507258a47745c5478985ba1ab436882e10f121f2c4a0869d249e5e8496b89ff17c613b40eb92c50926222c8ee87a1171610c49a947cb8f96470c00c82e11712261492747cb89360b8435687cb09da4b14445882710c65e8457347cb89da5f4a3c4c2e1168e1a74bd092d7168213b424d97d3168915beb59803f0f1113e66e69289037e5b8a180c68f0d465b5216ec301300e2f4c1808bcf09f22cf42b78b8102020b74571932113ee2f34b2d8bc889f32f4c1808bcf05f64b4c5c084f9111a0b843e58a7705d222d45e6871f22762b8c16689f6916b223441f8301179e22d42bd8bc90bef17dc48d48b589aa27da3e5c83f10664b4c5c08bcf015608bc4fb8bcb0a42181445a8bcd0bc65e5c2b98861073e532c1ad937489f31f2c304860514ee08bc5e5430197a22b8c4bb8b8106022f4c27c8bcd0bbe57fc639887714ee475c2b78c45045e2f1ca6e8bca8f971aec6228bc689f325dc5c0830117a615bc5e88ae3059e093c5e786a3291629dc27c8889257648044fb44f985f624cc23c822f09ce1f2a180cbd112fe2b8c4bb8b81298a21f4413880906062b8c34b8b3d09f229dc5e7829d054215a41808bcd2d4a5afc5e5430186061c7426b8d0307fa0c024bfc5ed13ed13e664c82e51e9a177c2678bcd09f22f1a4bbcbd115c61a5c08082f505b659cc96992b70cfa2cf44fb8a770bda0b4c4b896c917a525c617586af2dd121062758c788f8358dc9b687c087c71a941f148058a3e15ec42044c990261ccc40284b90a32145c26492ca92df15eca7044878516121a4a4c24f129125a634b920105a651124a4c697059e5114aff49379a72591a493c5ed0dc901d635f80749223244415f8aab0af62ab2488caa519722a8a03bd14505f6063403b48eb84a228ea473c68f2a2d22be1cd838918b12296174942e90cb17c4120864a86034a1418082431b4d20f694397d5004d1a2e0e7868a8f6b3c9432c91de8e87) (q (ReplayFast.packedGroup 6 0x256c54d40c18bfe177c2b9868f069e128424d849f118a231c1c292ff1c221b8c0bc887f272a20fc0608622870b132c267979d150d0d3e2b9861b0c82132c26788692f3a4aec53495ff148505de5308a5b14be36ac1a7861a812f0c0cb5f8809012e276c404817713bd07eeaff81fa82ef202448d965106065afcb64867b04e605dc4f04235882e284a0bbc5730c06177c347834f25fe5d5c40e861b006a07f40bb887d046a126c24f8cb1104e23fc24596a4869f19ec26584cf2f3a275a139c187165a2ce459b85730936177c30d840709965e74597409786065b2435096bf12360d3c04b81870ae65ce40be883310de0a8456f85df25fe190428784be812f0d3cb2893150a020c0cb6486a10cf65afc0e982e504a2050cba184e509960d7c2ef868f2eae5d8443f887d10ee0b2c91f87b12426212c07887d1027e035c04b8273254e58221afcc17186a126c27491768287094417281d30c064bd42b9973902fa03c4a5d883501ae1cd4b688142869f594418196c90cf65afc48d88092e864d0c51a85df03b61a1434b8c99030e2e8c4ec84cf10fa32a2185cfc7215a142c85442f389d24d9215cc80916ed0a264de82d11599076e1068b2503b6124c37e420d841a3114583420d85722c9c1068a4b03b65fd2106c28905720834593428985122b7415c8b2703b60c0c1798acb05ca14048c042f38572202459342b985122b7415c82f314950ae61448add099e13ac4e582d128a221dc8eb936d25c20ae2179d36113950a2616d810103b623bc95282f506520cac6d1976b2c61076e4e5830b03ae0d3c18581d703b61c7c59241db83b62bb46228b0709a20a242f783a103f62b7495792cd1596292c35782eb0f69076e144830b03ae07ec56e86dd188a2c1c24988ef0e3e1c745928b270bda133c27585bf05e6076c5258609255a03c49528acb0d5e0baca0a869506bd0c2e30f830b0e420a24249924e86170a240fd8add06160404161867d2d910d7e25e8b108513495c0fdcc45160e07ec14484cd15d907ee6228b0705122bb41d081fb164a1c6c38f8b2703ae106c300836326f60d7c588436389d620444468775096d0d7e28f81fb164a1c6c593871f03ae18046228b0707425e5c4e5428983f61e6459241fba5c607ea106c4e92ca22bea0fdc289041a1c7418181d703f6292c280921083f7311458384cf0a7621dc9098289264e07ea144cc45160e133c36f8b270e4213ac1448aed08420e9c1af8a4b12fa0ba413c85a905be19a4443435f988a2c1c59384eb0926090c17f93dd2dc6289c0b9855b06b6155458c4289988a2c1c593820d074217ac4ad829515f60354525420d81e208340eb8289069f1c745934289988a2c1c14484e701e2133c40f91e50e0e4b8452582b9959608bc58c428981e2311458388ef099e08340eb871d164e13ac8f7881f0e0e47941718acb08f2292a106cc45160e133c36f861f0a761c8443b92ab242612e415c8afb05c6574a0fdc809159507a636085510b9d068e6e9901e82ff4a5c9dc942c82935fb4372411b8d3e009c1a78da8800700cc05a800281bf037c08d8ec681bf3a7406f81491d45037e06f8ecf08ae114c77585111dc9037e01e8eab034600ac01d8e7d01ca00fc76a844506ea037c6fb955903d621d439c83c525e23bacaba81151d05037e088803f1daa0dd401d803d1d56068c01580df1d7a39f4ad880bd002a0c64ba940fb8ed603ea08dce9d01be3af401e8eab007639f4189831f1d9a083400a40df807600f414c89b101be238417d828c81bf007402d80df02d23a8a06fc0df007639f4073825d1d8e046c089811f1d3a37dc7418eeb04722ea4a49875d099a33220a4c01d00b605a206fc03b1cfa00fc76a84671dca117cadc40d9834e09b4454401787125f8200ac01521ea005c75a80d91efe04b487d850b1fd1036600b8eb5029243b47f480df1c7602dc00a90f501b23c9c07280d107f2439466695988293005487a85151fd1037e0f4801521ea3fa40bf80171d6a05243b087eb01be0fe45e690de829303647938fe9175205220f4c0d91e4e005487a801728c63ad20bfc51521d900567f4801521da036479380e502fe1dbc05f814482ff3fa400a943321f2047497880171d6a3fa400a90ed0a1a43ec09684531e7d005600b8eb5002a4ca206cc0171d6a3fa400a813321f60364994838481b3005c75a813321f60d7c7f44017802e3dfc08a8fe9002e3dfc0bf812f01b243ea0bfc0171efe044c19540f98ed256f200bcfe9002e3c9c028c0e5295d005e00b80f1012e3fa400a803b03f603b407590f5219209fca05845f01f25dac0324017802e03c404b90d70272081c84c94ad0659005e7f492c3002e3c9c07292f90eda52ca00bc0171fd24b0c0788d5b00a204d487d817f219207a4144835f8a1643d2144c45508ea0a24296417fa5f21db4b278fe880a3005c7f492c325f21db407880b1012e04fc028848701e23fa46ad81e90eb211ec24090f50a5a144422c90f882db09b41a340179fd24b0c97c876d02da005c1338015056105b6b2790c880a343240758144802f42647f492c325f21db405881451fd24b0c3a98787258e41843ef801500a2014c076817f21ea051c00b845302da578c86f434781ca519207cc39707260e3468f4015802a0a6407c8f7f02260cba07cc0f9002a3fa407583471c76) (ReplayFast.packedGroup 6 0xe401d813901e2040c69481fb009224c4522891883f71a3c4a28a451269012636f803b007204e40818d2901e21a3c27385eb26ce21dc955804903a6229400688f68093237c94088cc80231c7413790e909ce0b8c18e82f505f60bfc008868f007a00e402486a30e0a22248fe92bb03f62304278889f04b650420fdc01927022272024c93111be243445b82510bda07ea008d0e905fe0bec17a831b063a0c5c171871d00224734265826f0d1e43a42738049047a1a8ca0a85eb121e006447e423d9262237c4a2849b03a64fcc2f584d9082621fc3e18964809300e4757861f04de43a4273803d0076330c2c78049028a1dc43b9823d12620b4445b423d8f3e1a3c01f803d005e1a8ca0a946f070a17b42f586c90ad233c411e889327f234521c2c68f0c82239ca3785eb128909be87484451d5209bc1c283b385ea107a137c059007a00e401d805b00ba263c39086130e1a1c2c78a8987084615cc76d90b91e9e45c4137820707b50e16496871d09ce268c00c8907076637544c388db25c222248fe81d305d2006448388f326d603c41c2445592ca246417488cc888b3aa44cb443b849e09e2211c03f0072106c2be8942883f0404ba94413807e00ec4c68957087212421edc9071baa236a047c5dd011d0ece01f803d075f182cb1a438585f65d4a1afd3590dd1072ea16839b252e06f435e86152d5e0194b348439285a1af430a96af07364a5c0de8065084e108c994942b2972072c34f83af076614b401382590aed0bce5338a6905e629921a7cbf718424ddc61f430b893613a421888631ad23d1a15cd3770da60e840e79250850b126c2749377099a203c955880110321c64a394273b00e025a11ad73d0dcd07ee168814882ef093c475400b874e002a0a1c6930d222c4a005d3090016480a07ac6b501e7133c4fd40978a020c0cb6486a10cf65afcb2884d71236202404b81d701ea03cc0a193f102ee07ec11a8ab52c662c8460e8c5b134a05f414e88d910c508d6ba1823515562c5c61882e5099e3d3211ac1d7046a292457c8ca505ca05f424d90ad22ee543c0ce423583ae0a7416786b317262a3454c8d8309d244120fdd3f1177a061c5ca8adb0d9e1a3c290849b046905de28084d71236025c0a193f110120c0cb2896bf01e6075cb6486a10cf60b2c13986cf0d1e07ec0c38b9515b6148424d829d02ee4ac437041fb85965d0c0fd4143812e140426b891b1012050c59a42738a020c0c16588092ca25afc07980972d921a8426b891b156a2ef4b1982b918b6074c303817d264e1ebc3e380d7247e5b440a04235ae86218c5d0843b10d105de41392fd10c610c4ba18b0482871b54181850109ae025c0eb96c90d4219ecb5f965110120ae45a88b6d15921a3c24d8521049e5d0c5ad84cf09d210c4264884681eb03d4181850109ae025c0eb96c90d4219ecb5f965112362024ba18143059605dc34781fb172a2cd45d089ef09d210c49f884cf046907ee0eb868f03f609cc56489c9244609441eb82e5149109ce347824f053a2d6c5a889dd099e13a42188235a4b6249a0fdc6e103f6093c4b441778606140426b81d72d7e246c55a8bbd057222ac59041439012246c28084d72ca20c0c04b80f503ae5b2433d96bf02ee0a646c191a527de050c55a8bbd0572316c0bc86b28287050c0fdcadb1592292458b89c905a21aca0a1c143030e2e5459a89ef14de126c0be82d32145050e167814282ef5d0c1938a1d2b2a5864253814311d205dc0bccbbd16420b34518417783ae133c27091bb194a13a41678b94828713848a640f586061404b28880901e5025e18185012ca2202404b80f3815619da060c5f92cf1025eb28850106065b2433d866d2d7e246c40480970bc6030411980f3030e09cc2a68bc101ea050c1698adc8287061c11986031aae1bd42b4856b082e106c0bb8b8a81eb132c267979d174503ce06080970a020c0cb64866d2d7e594440480f30286308407a8b54828708cc1688179182a324c5a940f3812e03041199651262a140418196c90d4219b4b5f84d7101203cc0a182d102f207ec6499327186621149078883099651420fdc8090a02594418196bf2d9219b40bc867b2e862d720bcc2d10466180c2f1868f083e1bc449385690af621fc43b883f24265b3431393271686105c5b18177a8aa284a0a1c8090a02135c18196bf2d921a8498a8097018203cc33d880301ea5d0c5af40f58182594498a83032d7e14041728143301a0d7a079c23309d203cc07a82e522ee435424d921b18be05f418540f596e22dec24d857321e21ef48da40f38466073c30184e901ea10c42f182d1099e14ec6ab887f10ee1e4c91f92ab2426353c38b84b9096e4c9c03595c701e616d41d18285041e104c39540c1812e178cb28850106061c54b6486a10cf65afc26b891b101203040bb8a71151e297c556859b03f60b4443f8877106620fc9098235107215a448880f126125e8c0bc8a8082ef178c0bb818715160f6c52d41778d1e0d3c24d8dab14ce0e141288cc12cda0f5a060ca73088a298204bd65106065b2433d96bf1236202404b8177018229cc222ca91155e2ae436a8a4d20e25d0c2188a9c8183594418196bf0bbe0304556818715160f6e24d8a4707b353149cf886281830c0cb6486a10cf6594406089b6846b17fc2a789670c460d6c11a8a8082f3)))) (q (q (ReplayFast.packedGroup 6 0x6c01f801112a21a8c02489530d1e00e401d894709d6133c32a866f2812253c0788139239a0b8c1374011988a0044024899700361ab401f801d12be195434b820c8023311424d801b09da1ab4008841700b2145c017881b103216c430486012516475c4068705119a257417181fa80b30044265805905c25424ba58db080b302bc24d801b09da00fc0088c9d0df2016402d805d1a524734390895d1bb20a5cbe983fb00162562057c01b007e004426784cd013234a4210849b003613b401f8011193a1be4390898f1bb20a5cbe983fb001625ca04cc2e12a121b2a030c4eb00a33d1428b403f80c2012401f803b09fa006cad186c107660142030c4fd271213f400d803900760ecc67c813b2cf603c417182ff047a13ac267891c8093004402c805d00910146483892d0032265a024c69d05c24b5c9ec842c807b2604403402fa4161c0200dc01100361084024401b807e014401c96211c4600bc4ce801b002200f401d8db1128a1924318864300c21f3c114898d0762237c4b28607050a255c4998673092e568c36098412752530c4bc4061807e00f4321976680a300bc4ce84e70036004420b803f0076012438f89a30d1e47344a2936909a622043998517092e126cb148956809300bc00d801100b2017471a842c805f006c38d8096803f17b41ec401d92be10c44a8401b84e631144b2802f1346133c01e80492182378c00884170036007c030869f0132255c21c8051133a0074057849703d2243447b96492e6d007601f801b003a00e401d805b00ba139cad1836d0d821684b0b860f2c424d14c2040af899e00fc377894506ae463a04cc011188a259401789a300920184267803f233200ec7ae8de3082e13a423391bd0dde25141fd800a80c3133c02e899d00c2255c253891e80c3016c02e80510b46167c3178f1280a300fc01e856521b22632024c8f70022016402e8df5005e268c34b8049188a25940288011082e138415d8945067e18ac9b44051988a259401789a30d2e0124028898d099e004400d801f0ad2191c4ce86a509c2112434f89450bd64da420388e710fa255c24b88270d0207a4150890c80a300fc01e80510b165d9a028c0e9002101266228965005e268c2678011082e00fc01e803900b625e42f293db10fe20fc0248945239a2654b53898d0c2a01842b1404993462594267897927b621dc955887d104e21fc3fb851f112e00e406f8417007e00f401d805b00ba0e84b08948926ee0d0c0578957252e26744c6859f0d4a15b43638f6101a6431407380d8805f31144b2802f09c6007402d93ab116e05a447b897902be4232017c4cd26ae2512008c3bf02c600bc0088051270a43a4273898f132a00fc1d9975300922494078895d099e207c970830d0e0e094c1748905238e2352028c163077e00bc4ca83b305f62494482801903ad00be00880390076037c01780511e1a3d442bf8ccb25f21db40a280ed0a263d5c2278f5c80a3066c01780110072037c01f803b00ba0144af082ff1192129c9d240518afe3bcc3f9402f83360044874803901be00f404c802f025e3f4c0288f7a805f0264008803901be00fc01e803b03fe005418c802f206a40fcaa98ffd06ee069c0738002805f004401c80df007e00bc2bf80e5028a45d43b680012c1605d413691f3222a0ddc88e4099802200e406f803f007a00bc01d8f511e423d248e980b506ee005418c8f0d1e6255340d3809922e9066e1e0819b00220efc01c816300b200f402d83c311bd0f060b1805b033601640088039007a0f041e1cd71049200521e0c19b002243a401c803f00ba13dcaf09753119a232407888590996129c5d943bf8a0243a21c2c2330029066e01f80391db9058e00883850786066c1e083bf076600e401f973b02c60ec422a83f31262230430495e1116224521f9c039007e5cec0b190e909ce0fcc4ce95e126ca255a1f9c2e92ea622e491480f1098d0f060cd8385078200fc01c91cd2e7625140b188c305d20ecc48743c1870a00441dfc50124f5066e1c2801122e600fc8b483770072037c30f83c1077e4584229845703350f0605a841d0ff61ff497c92f128c257c47c781111c9d0efe1df83c122fe047472743c3870a00449508039007e43a4b9d816311b60f0c1f9850113450f0e8e6894300b2016c02e917324f2393c1e183c122fe115c8b043f385d20ecc49643db839e1f0a1c2c03f00720e14273840c870b0e14008803f007243a4b9d83b107b60c0c8e6899d128a25949b284fd12ad0f6e950830313450e16008803905c600fc87491cd2e760e7c1d892a1070a265ca1e888925162584694880d09fa254a1c2c2e3239a00e401f973b07624a843078385287a1a3c44492bb07b634a4a0888a287b7222495d93f2870b257c4a0926925c21c1435088ce84df1984218870524d20b72008d0e90a0209bc36f80110e41012608197528023004413790e909ce1c74024899c84b70b3c0ed4049807e00e48e6973b12820ec44af9269170e2ccc38082e30c1207ec46b401184de43a400886df0e421c2c34784e7007e00e427a84fb081e0e9c69480492eae2204399861304b624ec45682dc84b7106c1f997851295012649f895d26ca253a008c26f21d200448e68048847b2464480886b119901260fd871d007200ec09c8101009107ee01e80392e29012634786df09ce) (ReplayFast.packedGroup 6 0x2b667687dd0ede00043f98cbc813702dc0888c7c80bf00b43ed8ced00be335467681150a22361202fc75b000232f401985250a462ea406880db08ce1c8c6c48d7700da10146504001800235cc05685230a42147c071845f00be362423d84851afe35dc1bf87e680bf33b428585071afe113c6c2400188a635fc0008d7b0a2a33b2000c00108a635fa000c39100be00040148c7d01960162000c0011b1a0e1c0578d49036633b40d2809a800333b40578d49015a31b40c180011a66054c6bb8185034a06c40d58d5d1a3605341a085590cf2038a0c2c02b030a2d1468d41a5806e02f4056848b0a46148439487e506c2117c0714185805600a468d8e0118f9054e19b83f72952054a000c1a50001060e0c28cec82a7577c0a983ef0a65017e0578d4919da017c0d081831b1a2f246998001030b0de404dcd7707ea026a0c1c1a1017a122c1c380011a6606ec6ae84b90fd25692000c0bd0916000465081330137142c6c44001806a149429081ff03021e0c3c387290ea6000404d40af99da02b405780e282cb0fe465040af815e060c6ae839102ca35fc2888d851b220f5410d4165819a07a403f8cad034206fc6c68d3302ca346a0c1c1c5030502be0578ced1af614546bf40af99da124c6ae8d7b015a0e4c0c28d8d038e35ac0578ca1019231f4071852308be11f46bb858707da57420c2c0bf015a06d40d48d1b037e01640648c7d005206120d4c1b5015a00ac0c2c49f01c5059601585210a3e124424f81650fd9060e1c880cd19a502b60568d73097e0a0c13d8c6d089502b625f827f1ade02b469982931afe099c29285230a42147c1bf8183035206946c68d4906921f843ed878b0fca06141038ca11ad60e3c6bb836108c604cc6c444bf852635fc6ae80ad1a66069c0c181bd9ae6115c0de418384ce149429080ad1a66060c3c287dd05260a1e6bf85230a3e24e2056c2931afe31b4291851f05020a1c1458d5d089635cc1bf83490fc2205c25c8d8d015a14f42968449037b36142888cec815b0a4c6bf82811aba147c2918287051631b42258d7306fe0d243f08817097236343ee876f0916346c0d68ced037a02b40a241bd837a48945e48d771af600dc6cf44b98a42147c36181b5070e162224fc47d1aee00dc245849106f6579a24cc0bf017a35ec6a481b903d1124e1928d908923148c290845f08fa35dc1bd836085270a4c2498cec852712446ae8c6d034e0a4c699449384ce122c63685250a46148428f84531ae60a4c69981830f0a1e0c3ee876d0692013c0a2449198da2f2a245cc6d19da03b407580e51afe357465e8bcb19da039465e80ed1afe014c29185210a3e038ca9f845f08a635dc3f38d7285270a1c1458292890f353c42b84d4807b0ba4119803c874b21f43d3824f15650e8e1d183a50e450eb6275841b003904160ee81050589083634b868f04190bce24383ad14ea28f404b8a6714e2126c35384a9300e29cc1f982f30ad2122c9848a6a8917133c274843127324984440824d09910eb65388a3d0d26025c533849b09da0eb4534952114e60b848e18a6f1ab25f4c532975b14d50eb65388a3d0d26025c533849b092229bcba88a730916061c1d68a5110c621a495d93f3239e2992245c49114de5d44539809714ce13b453892e1083a22242b692bb091629aa248c09714ce13b4538849b15b25f4c4448a6b257658f4539848ba7e64bdc53243adaea229cc04b8a6714e228f434983b12b9a041c2b7856924aa21a495d848a8623133c1884097875a29d404b980714e50eb604b8a73075a5d2c04b84e314e50eb653783ad012e29cc5388491111a1d446098a688923025c539869d087229c42b9845f262620cc41f886129c2568453294cf09be542453580fd27050eb604b8a730dae061c21c869d0aed025e1d68a6f0bbe29c434786df240a29a426786e310ee475c3a8809714e90eb61d6973514e90eb6538868f0d46481453484eb0caa10bc2498a6b0922222c9348827075a2992249ca3d240a29a4275845f273221fc43b931323ae4b84b518569285226a2248d6e5274d122e51e92011351121e6228a68890310c427786ec877b0ef4203447f8cda580a23cd77d16b111d630a978c88cb180c0e9880488ab45bca9a901a888b0724669403f807e3fd47f985091ff110ae5f88c3d09d2307a211c0e105f65c7a20fc2d103a225da20ec4ed24aa516497041cb86de072a209ce391fca02e470e44078c125f1a201c2cd07990fee35380f287e7133c3478b4e8237074c00640118022046a03bc01100ed0f66008883c8787004443243c1802211fa1cac01107290efe0088402876f00446e743b38022540a1bbc0111a110dc60088d0686db004424c434380220dc214bc01108f10906008824081870044061400580220012142c011085509be008914480e70044039425780224e7211ec01104ad08a6008935a83f7004487541e9802222120cdc0112b9d05d6008960082c700442e3410d802259da074c011076d037e008963081b300449de40d38022043203fc01100fd02be008879680cb0044a42405d802249da02dc011250d009e008802680b30044032404980923f146d2404999c23bfa01fca25145e446a01dc03b22ee14548b7403b8a165fba01cd16d2a6a4062017cf571e1a14547a8401d8c02530200dc4ed0df22b6464b4011988a)) (q (ReplayFast.packedGroup 6 0x1c6c4c1871f03ae00b462082e10f3203b45fc41b3a6ee13a440540ed87422f0c51b81db01b6537c00087c70f925e5c40986030bfe4ddc55d8c612e8a308a016c983005a03b43cc8bd881db4e1438f81d709d65b2c07682e12f4254245f18b8b23ba076a076c79913fd00b69c2871f03ae18042f0841b06ea13ac16f8293074229b4266890310261fe40168381275e0d8c1e584b70a2e482441f8665016e03b4b66862503660784459943a86eb4e1438f81d706de285c1ba83792d950dd627384ed18060df4933980906ea35d21beca1706f322248fe94df03b50dd62008b5c86df260c5d14361a90e2f621aec0a906e10d5600c89d685e308946818bc905e107ee30e81fb045611f424481d900c90d261a48b68866f0d245b48273066e2daa1a4c34923862d921a4c34904e62daa1a4c35506922cc4563860105ee55dc0e882cd05c2304c0008b6716b21aec44687990c4a2d021aac33716d10d2619b898316d10d06276849b17690cde19b8b310682043c5ac4341866e2cc417a83371662040426784eb2ffe0bdc563920105a621dc10391d7169a4b845b197452dd50cde1a08b41066e1a5c5634341a39e2d6427584cf05ee4d84168945114b2081c43b8b4d23ae5d149708b62866f4da443b91d7255631145ac84792a4213ac2178b4d25c213f40d28b62860b02f402c4297a76e001205cc0b904750a0e14184ed28e90a4e1d084cd08365aec1b142898f8a12cc15e422390fa222c9e6407b83b201ec111822a850f1c446d1423f8202048a0c2c115000901f603e8b0a81cb2c245af829d187d01f65b0829d188101c6b5e90068007113c02e839b07260dcc12281e9048e21e4121974b047e0c8c192831d0c661c7431f806d017a01c495782470486091443c81e900ba0dcc1c9839b2e9608fc1918325063a18cc38e863f00da02f40388003030a10340948123294a5cea001d31904ce0e6c1b981e904620504148828d0272139c03e817301e20444081856f23265cec6cb839f0d4203944cc800303776064bc78bfa80073ca4001419795762a7c5428a9326ca2af2072c19705e64a4c794800311d22614b13933725b5000e79a91471d8a40240728002832f18240cb82e9030e14840dd84c11e9506ee3048701111220b460d85ef1719065e1448873039e1302038c0e30cee04e408180f109ce038c8e5973b076601c41cf952f26320a1c94982930c7a18240cb814d23ca06ea0cbc2eb032e144c2608fff1f6633cc0f6882c852760644cc81b122622fea143cf29050e0a4c4cc9137220632cc97242938c7a0a2417582e705e50a2689b93e111d10a1e0a69103228e3cd4762900901d6000a0bad68102e900e601c84550a0a141c80a423f848a07a402e839b048e21e411f406d894a0172024c0491e36144c036403b8076405c58f901a85072a7c2748a9284ff1c8402b42698bd2567a12fc87d104e220427486a70936218c264423989fa080210dc2e704a21abc3e042078d5a10c49e488770dd216942d493ae84030dbc0e5962883ff03f48db41bdab9604bc9b841bb96722cb45988f230d2a266a0d8c68325e5037e36a8988817b1a7c06f406380c602f20d7c69304bd06a6348887a804b009423a41a5839654320cdc6f90f7d066636a8596830b0edc1ae41838d4e06ba0c0c2ff052d05a64d88ebc82a72bbc5c683cd150505360a986df029a0b4c16789d082cb2b1416989d682a7278459c82cd159905361448abe821754bc182819881bf0d5412086fa81b7076c5e182cd146d032e1f38c5e80db09a403640bd86aa05a422d40b3945627cc2ab85fa80ff1a8c17485f32db501b685582691e7a09b4886405780fe403c06d915108a6113c8a091570a26452c02b83750299015e06d915101be403c22791570a26452c065839700b206842299141005a01fc05e806d1e720394019873d00ae1d4c3eb810b077202cc0a6410ba01e01fc05e80df0112044476394611f19036e06f80db201d037e085844f269a454403f806d1e72054c72481651f1a037c8074165822a042e8079157021614448a8410b80fe114c8a0900f22ae144c8a58e49078a403c05b806d1e7203941fe810b1d8d054e233814d87ea450a06fc0b700da336479c407fa01e456428391570a16113c8a8406da01e01fc8a8806d0a16456203fd00f00da4564227850722ad01b6807807f01be45449a68153025204d47c6913b07fa03b4763806d1a62081c0a64153826a0ca20a6c7592149037e0948f8d1b2a04cc76385d1201e16e4883407f82a6403c05e847b22a2053403f80ed025204d409980e11f1a44ec763934d0472080486780cd1b46037a0a9d00f08f6454406dc11d01b50536016914108ae036e288915680ff441c23d9151090a450c1bc8037201e03b49df934d219e01fc8f981b522b502f605f80b122960ff476340b386620dd41a240af8bf21a7c1ab952d26120e9c27083eb2396032c1cc8058815b0ee4389409ba5e220da02fc11f236d00060008d7308a635fc0de800180be0a1c02f85230a3e00046c683810691000602f85230a3e0d2402a837d06ea35ec6bb816500fe35241cd8001197a026c0cd8e2f1aba02cc699409b8a4a14840658c7d013634cc0ff89370301026e2ad84271b31017e67687db0eb6000465e805f1afe02b405e80bf0932026c6a48d7b1a6633541ca816d1ab9) (q (ReplayFast.packedGroup 6 0xcd413b843707020d143ed83a302f61d0214bc6ab10624cbc962429585ce590c8ff883a85271b448eb93ed0eed07e634994fb2851062e1aa89e8830b180433f862280e301c47f5417f904e1e9c150967f035d054644685e3299103fe16981da81db0b4c16d805681775f5c634409f849e1a4c97e4099837e0f440f892450acd025e12485bf0111023e047903b01763872047c0bf016e3972028c113030900b64c182e12f06027c076802d0132014456d8751111a20fca8497a115a225bc56b40518f32138c41080992f0603b404f84eb00a200b417d80971712023c5c2409790420264076809f09d6014404b80ed005a1a8c04f84eb0d26133408383a100a20bec41080992f061be45d589ef0bce057c41682f3249e16f42e1809121125efc0028c9d02a10266bc180ed013e13ac01680510d461b5c34e9509249e138cbd085c30bb602640bf8693049e0b343d0851f05f6023c4fe84cd2f660234505842f0d8203845ba842309fa03fc1b8417f89d61a8c0c58aeb161e27241d0851f105a2924bdf86f9000a327495a81519e76289a04cd24f0bb65e84a849783013e00b4076805102fe02645758b0f07421a4414a8a492f7e08bc57c8b172ac6107204cc17f01da027c01697a109c65424bc184eb00a21a8c349824f190205448e082e3005a1a4c92785bd2f42138ca84869d2f06027c07680510d461b5c0fc80992f7e29fa0fcc00109d61334bd9808d085e07e45468aa30d82057ca4d906e83f30244837815f03c35efc6054151800226d44fe8151099a5ecc8aa8a0b24fa16620bfc001249e176cbd084e32a121a7404f802d01da014435186d10c021d44446888b11124c4c41391fd03161a4c12792fd085e05fcbc887a0831713ac17d808f05262b9a0bfc1d12f320af204fd78300a203b40168c132a12493c27197a10b7a176c04f8b0515aa2c044e28ae50c021a442bd841b29c200f40bf8a4306825efc579409f8d26027c5d089e9170607845ce409f83161be417d809f13f20bdcbbb808f05d2460cbdf89ae813f1a4c351809f059a320454a822f2f7e309c5fe85730839062e3518a1518520b340af8c8105f62a64048906f1f62144c288906b20da5efc64e41518ad2155cb6140db8ade061a04bc02d01da1a8c30092c5111a4c4c41f809705ee54245c296cd29c208cc06d82f2812f03b4016857b09465384a8489e480a3304c3cc82e1130600b407686a30dae1a7492784e3270a5e8496b85bd0b8a176c0fc80510f1210e42388751111a222c98988272f2205445c2405189d61a8c37c83a1099a0a4c0288439052e199419c801913de2b6c5d5815f105a0a7404b94cd05fe02441299067064a5dac6d1818b00b10ce659a8337159227748e082cd0b2a057c171809120dd0a5e27586f926de204c44792e10aee094a028c4eb0d461be4002950f092e360c116942b02e23ca4071845300b221e4685837308e60a5c21880511082562c9fb429796a200645ca4293899a13ac37c8293176a0cfc24b829683f31a8c37c86d1087a0d8404e86350a3e1a442bd94e110a21f8c413885c83c315ec0af8601083614d20bfc6a310a2213441391d70d8a140c8fa415180320cda083c6650cce0232076c02d13060784c0381510bee0b841ac84e30d3a1b5c0768b1505ee1a4c12782cd03a205fc0fc8c110672041c24d80f1057a1f14413925510c615a42b983370ade312a0bfc439240e30bc26685770c3e1664625857322a903b60f08151005a601c2fb84e30d3a03b41b7857b0d22106c30f920714360e84266877f067e4edc24b84a502fe28b44b394f703510dbec0380ed02a200b42bd81e1083617dc170861f14221a9c24d8d591ada479c50d8871067e0e0c19c84c50e66139c64e950f2f0a0444a15863a81db0544016857b03c2106c4c198070bee0b841ac86d509c61a740e8809f06de533cbc3833f02b20dd41bc8aff1ab235b4585886f098a20fc64e80ed15610de62f0861f240e4edc58584a5074205fc4bd880486eb601c01681e102a2106c4c185f705c20d6436a809f249e170c2f095cd16160e846ac846515fe0354527436f8af61a7436b87e32626214443789671ada2c7457f84390aed0d664fa8ae117621a4c2bd815f0946106c29a93130c0617fc43782f3030e35b4b2e8b9b24fa2cea0a8d1c3300e07844c1802d177e2c8c17085f7249e138c5198c510b7a054461e833901e23d7a0a8cc510a3e2c8c51982cd2e8e093c34984cd190a41bc60f81512a460d64b928b7886b32c8c51982cd2e8e3144baf829d05c60b948318091156d07e66178d5918210786c03879903c217dc5f341e193060784c038799171d07861709509300e07848e18bf483c3601c016857b14062bc412782cd06b103b60888a0681b715a42b583de805b304c9c2871f03ae00b406d80ed06de0b8417382e9142e2d7454d97bf18062b640ed91dd2f4230aa076c0db270a1c7c0eb802d0e3651b44c182e109c6493cbd087990bb6076c0fc860108360e8426683630fee20fc1e596cd01da0dd40f0970117590dd616680012f2d03b641f86010f4203b4b8041f997161b2c17382e9168e5efc54040ed8c0216ac31381f92996073417189f1283a26dc173924d13bd036e9c2871b18821e645fc84cd130628dc170802d05c6138cbd08c5503b6036c0af906f2a464c64193402da70a) (ReplayFast.packedGroup 6 0x480c5fc409b8da2073c30182330bc6480434b965910fe4f044bb8793247e20fc32f86ab02b61c5c10884d50c4e0cd404d433b86764b4c179433b84e62aec262860100ce0b8c16881d10bc6076c34b800d01e2266c12d80e1027a09cc55d8601098a4b4c17982d109fa13dc12d8a9b0d5a21b204dd5f1013646c215fc2bf059a076a15fc0ff0a2509a643b91d7107e13f4200942d034a09ccba285690882135452f8abb2a4a0b8c97282db0781096e2918673172e09cc6118a0d26c22a3c33d81d70c024d545a9825b10fe08bc134425b8cf6075c12d86790a4509a65068673172e09cc611867b03ae180460a85212f2e0e7c4198269181a1aac291806705c64d545a99361151e096c0559271057e13dc4368c02857f313495a926b2ef20cecb1c85c523b21684a26854484d309cc61186ab0ce62e5c50685230cf6075c3009361151e17b412d932b2e920afc134887f073e139c41f88d3256919ee2918a0d04e6308c3398b9726c22a3c12d867b181a1a54995951110fe21dc5a9931323ae19fc60a92e109ce060233fc5571242076a33dc273184619cc5cb85230cf62d4c22181da8cf7148c5068273184619cc5cb9361151e096cb5b8c150c0a1aac436836d1805096e3398b9704b6148a33cc20d300919ce3398273184519ce16d92af16a6283429187bb03b617b41698971259e2a3a338c1d305d21824381466f8d3e1f2a336d28b25760c4232ac4d3099e2cfa15cc5ef057118f614e85dd849a25a2279c6970d2a2b5a1f6c273171e0fb45c586a30d1e18f433686790cdd0d8632a836105ba13cc33943618cda09cc5c783ed06c22cac2ee8b8917161a8c33c870111124aec445882705f61a3c32a86db09361b2414c832902060c9c00982470c662794338961d282119e61398b8f09ce19cc27682dc8ce70d8459582fb2e1a19565c18273171e0fb45c586a30d1e18f432a866d0cdf547c2f689e48cdb0d845958273171e1824333c6050e5e0bca32ac27309d62e3a31ed54107d917761f68273171e2e2c351868f0c790d861b08c4517050d861b082dd04e62e3c1f685dd170a1a54a904361971617745c28273171e0fb427e920517061a5435784cf0caa4a6c21783608bbb17745c5463d8c8e18f45c1464789d6133c49e463d8c7a190690282dc8c7b09cc5c783ed15a21a5cc0088e48bbb2b441f689e52402177443e87a7104e06bc150886302b215a424d961b05ba1b345c444098d3e05fa1c1cbc307062cea1a5c291051a01e42044255affe5a2c16282c30b9a077412a834a8c77095416140079e523cd489e91471c8e440c07380068c6b2f5c267844a8c63285426783b880f718442f8807a87072b8414e824d07050e6e1cd80588c5f13f48db462ba7b65d5c60540bb8d9e500a016c02d0175039601680e484ff00b413f4197805a065a065c02d019502ce01680b282a700b40a9414d805a05320a1c02d02850d3e016834e82f300b40bc4625805a23a2311c02d0e950f9e01683e68c4300b46cd461d805a46aa30dc02d0fa5186601686188c2700b434345fb805a1d1a2fbc02d0c4106c601681b08be700b491145e7805a25aa2eec02d2af917460169292837700b40dd45cf805a2eda2e3c02d245516fe016949c8b5700b4a7c45a7805a44a22d1c02d1331167e01697ce875700b41d5459b805a4cea2ccc02d2671165e01693368b2b00b49a1458f805a4cfa2c4c02d2601161e01688f08afb00b43904577805a26822b5c02d18ad1596016899e8ab700b459c4559805a2d7a2aac02d16a915460168a9c8a9b00b4557453d805a293229bc02d152114d60168c528a5b00b451a4525805a2fda291c02d1841144e0168bc08a2300b45cc450f805a2b7a281c02d12551406016892889f700b461f44f5805a2e92278c02d180913960168c3489c700b459044df805a2dfa26bc02d18bd131e0168b7a898b00b455c44c1805a31aa25fc02d157912e60168c16896700b4612449f805a2f1224cc02d18c5124e0168c1c892300b45bb448b805a313a244c02d156912160168bfa88f700b46344479805a28e223ac02d177911ce0168c4288e300b461d4467805a316a232c02d1651118e0168afc88bf00b4584445b805a273222ac02d1635112e0168bf2886f00b454143f7805a2f6a1fac02d16910fbe0168aee87db00b45c643eb805a2fb21efc02d14010f6e01689b887ab00b450c43cb805a283a1e2c02d13e50eee0168a2a877300b451843b7805a30b21d9c02d154d0e8e0168be4872f00b45894391805a303a1c7c02d175d0e1e0168c48870700b45e289f512d22b8207dc73d01f50e0612786cf1116222497e92bb0b4d0dfe139837d86fe275c26c837f13ae0df490389d486ff00b44f184eb13c2133c1be89d5005a10e44f084fd034a276c970888924d24aec4e993db015e0bda1bec9e3188a275c01689e1099e4f4c34b89bc86f31a9c24d84c886eb32fc7c44371815657821b7c6a30862126c4204361834a061a183c5692bf60c1a1acd5772f2627221aac7ff10024a2c445880d0b6225d21a2c4ef05290d062f783da867313f41ec421fa4064c246b2821e866b073c3c983bb0e2d0b86290982e8513040cae642778daa148435587790dda4bf4144417b8c12073c0af85e90a3e1b4412686af05d61c24446888b11224c4c31288490f62253429b942923c2))))) (q (q (q (ReplayFast.packedGroup 6 0x90c0628323062a0544061851f0a4236742b5849903621afc337415189fa12ca08cc6c11c51030e27b827309821a9c16d849f08ca093c349847308625ecc0cc84850ad25dba005c273018a139c1918231018607bc08c84c105b6127c23286d5049e13f427b84b308e61a9c24d8d5908620f8c2ba8485093215ac1d3861502a2344c005415185b6127c36a8465049e10c4353849b0aea15ac6ac84850bf211e4165815102b6105c1ab97ea82b7536431441518d4e093c0e88851109e200441391fd0f1e4b2c43182bd0e7659c208cc0c303de031413982cb09fa13dc08c8a371436284434784cf300a097c4e74119818a13dc27e8273018607bc22084e706460c7c11882cb0232096c620809b05b6133c336831112b602ac5e1862303b614ec40d879503a2107c12796712fb6056c07980832b8e1ad4ae190e31d79046606284f709fa030c0f7827309ce08c416586f70d1e601443e8801104e04640c186a702a203cc16d8ba683070b6c5cd41518cc619a424d925508d60b6c2b4835b030e5acc3874119859609cc06181ef0d1e601444080c509ee13f422084e706460c7c18a82310232198c127825115fe2c2c24d84cf09910466347868101e213f420f81d10596601427b8183039604646088151185d060e3478aff07f62c2a08cc2cb0d1e601443f87932ce2020c015815911021ccc43e8827107e1bdc27b84fd09ce056c08c8955180e133cbed920305ba060c20d8ab10a8216149c5411990fa209c34784f709fa1a9c24d925501e61b242b4858500fa30dc4b182a52d66491c08c8615080a148a0f7c0c504e60b2c0eb847b0d1e28cc591892709fa13dc60f8c3d02a3133c12f40c3818a030c27e80c504e6075c0a884f70d1e1a8c273823105960b6c0f7943f040e21dc8eb92e10e02094c304821b045e186ca908a988437075c29388fb16a107be2f984d3099e18c431a8ba1039602bc6144151818a139c342849307720b6c23a84e3049e470434985e709ee08bc238848108cd030e0628273062a0b2c16d859909fa180427380c30bbe57f419a40c389ce08c410d8151018614b41e2845b0ae6320405983da81871804273821b0e02223441f82312d9a178c313841703de144c0ed85250136030c8ee84f90156553c11785352cce47642fc924883df1804273821b0e02223441f823102a2178c313857b03de0e5c98485aa83df08c4273860104361c04446883f02a215ecb6681ef07da4c241c741ef8462180410d8701111a20fc0a885730af6178cb6687930032074464081ef02b2167c0658621069217e42a1459f8436167c0a993090765167e2ab861307d516662738231059615a427e859902a305448fa888d111620fc41388bf0bc60f2cabd845a82a314b40a8825a8b3318042ef86f1066b0cd40ed421b8cc61abc35685990a2209e42cf420789ce086c5ca820709ee2e82342c49105960b6c1dc829508e919ae28f93410f2a19aa0e5c695039511062ef85e308f1072e0af841e82331d543429390818b0c8c18a871503960c8c0628441023246da343cffd208e50e48294441993a046423b43b1a18600d434340c5862a04fc22080c503960c8c1d884a7236e37d40844687a25a41448618e6f01d6069c34243b1862a0ec409f4685805252f2220c32300ba10f63078425115e04221d8c0ab1439072e08f8323236e03f424b83b1063e0c5416582db00da075c23b8417019a424c0e5825303d206e448480af087a00b478e844118a11a0e96884fb099a14922afc3cb13ce0b3c4e141cd8a220f2c16684628177061c22a82cd0775009635f855e800313040878c41099e040436782db253a5c1cb3982f529622aec5be81db0cfa0b1412b8a3705a650140e685ed000221fc43e802518c250c40cf817d0176212425a8f768d030b44920467f84de0cb233cc2b106510546300815115b110fe4f8835d03b50c4640a888306210ec61d8843e8ce71094bdd4603823e2eca2fdc5a30032053226ac4d50b7d118630384608a4737b409c44d184be50fa1aac35528e51076348856d08391106995939f03510d7634d8889059e519c97391fa85fb13ac27684f081ff1994330929081bf026c07f89ff01be311469540df813614b410689cb0bbe26dc26883a1303a21dc95591d724260d741bf92d313e225b406f8a370cca0bf49a340ff813614b44e589b7239e34ac07f887723ae484c1ae837f25a627c44b6820e86bb4a8c107c273146d03fe29684cf1951026e04d820f0466131419d80ff00ad0cee13982698c3e15f2107c2730c3e15f4107809b04d2187cc0f80148137083c13982cb05b64b9419d860103b6030c033809b05e5030e263974f0a25008e17a83c1004654bc0809673047e0b1433a968f29ca114c061433b84e6083c97285e309822aec5e1965503b509a6139861f0afa0ca402b82f5057d083e220833b039e180c11985e325a6076c26a85232682353c0ac82690a26083c19ac6971336096a134c6d10c0608cc2f1897d05d214d4a6f948d24061f1c19a8524841f08cc30192d30a26480443f887723ae48fc26a85230e2e1b4417d81cf04d2038436081870a424b8419a84e72b8e33e4107835d02e65a6a291c4d50f1a1e4c338887f2402144a26ac2d3059a144a220c27309820cec9698bc305a2180c11981db0bf65964884841f18aa21fc0ac883f2d9a) (ReplayFast.packedGroup 6 0x87409580b7017e022c07381ad062a0c7402b825d018e586400e8e711c0638c4703826d01dd031e0758f511f32031c85d401d82ba022410e91cf00de04dc17a80bf05f6022c18a831d00ae039c12e8303046251e41fc96192b1e0ffc21085450ac6168c0a6862506b21abc275919b003a2c5a0aec0b105f6022c18a831d00ae039c12e831905da15fc65a82ff2c323bbc0b08eab02ba39f40b484510ec604441a38e8282c30f440dc82170ace07c20aec31d026a3bb40938e8305ea0f4418a8057023a572c77584ad0c4903be0b684510ec502163bd92f104ba07ac916808481cf0bec18e80e720b2022c18a805705ea03bc78b826d029903be04580eb063a03ba073c2f5062a08640b980e7063a015c18182e30462168c0a686af057e17ec17986092db6073c92940e7863a0c5402b830301ce0acc17d815b8bf603e62df81da81cf022c18a831d0632039c82c82fb06fe09b478b80eb024e04c47ba94af01f1039e17d8319062a086418e808b01d60dfc9ea815b296204ac07380f882b70a6c4df41518b0a49ba07cc0571d46097416a87cd0efa03e4a2b81472ed23aaa08cc0571f82097416a87cd0efa03e4a2b81472ed23f4a073c0b10222051491b80e681f309740d6816081df049c0988f75295e3a8a073cea30af238b2063c26d2b2e05b2045c31d06323ff4045912d0a0e142c895844f2249022e09b812f026a3af47c3954d295d01de0df81f080eb0ca4005832c8083387470b85091c3100de07580ef20850026055803502b63f3c01a815b023242b401b90b301ce3de40209389008a002405180a904e6031c070807501f2022c174815080eb01d41b5836700ee48920adc045026202ac05180a902ba09cc0ad415da9ae010c0db415b808a52b405480a3015601049c4803702b6459c887907720360fe48b7815d227209742c3889905a2238a0aec11f2a65056e02280c701c2010c07c808b02a20ba44898431122d05464658431118d03e62ca8035006e15dc4b188f512aa24bc46e898b0d2e093c21886070d6256ba021c18d032615bc02c805b073205ba020c2db02a10026020804301f200220a8c0e7006a00dca58815107f20ffc859815b02320b0c31d867d233d056e110968a82a3039c95294b1008a046416285cd03ba0f64071411982620112073c1250089031e45d80c711f20ba448540c791760bac172892e811700cc01a8037018e234446386050115031e0198035006e0ba430481870116244a062c0c70a5d019608082f52ce60b6c12b82c50bae1a2403293250272101422b833c80cb040417a96730cfa096416d8257058a07740718065089a1ae2061cf230dc5020e30780a9067102062b5847902be119203fc2730965002e03f80c305b602040058243018a139c1658083098a10ec0ed40838486139c04189b705d210fa041c24309ce0c8c11882cb26c20a5452f81db03964804552887723ae4b840ad8aac80ff020435180c305b6002c1218273018a139c191831f062a08c4165807f01ce074408c853d0c32093c27e86930d461b4412184e7046214dc04192e10a9a056c27b83b30aa210c43354083848614dc3498231111a222c3c98827268249541d9856902b6020c2a641198d463204203827905d217dc4458669049652fc400925f02e6118c146849b2d89039e22d83cd07b501fe00c86a309ce039c1bf8119190209e44be807f049617ac79184cf24be270497b89c482331a3c27e89ad2a4213dc4d740e78d1e139c2f689272bfa21dc30291d72426519c27e93610d1e006427b811901ce072c52195212765046608c95210a8e056c54b411994aa056c54540e79512548454a40c385b6020400580c506460b2c27e824305e6182427386170e02222c413888d0f26039c289850f0a22030c24d88630ab5039e12182f30c12139c30b870111124aec07384f308b9039e9d8857107d9030e413824305e608c428983c50a1e144434981cf24aa4d042b4838f02b6061c041c5f1048a586c15d9289263a183c63291d91bd614ca040c2db0186002c1218273018a08c416586230102117443f879302a2060c0418a371422273c353824f01e613dc50d4083859608c4139800b0486030c040862308ba21fc3c9818310ee484c08c932703a6054443e882710023c8c06284e706460c5420f81f30056020c0cb81db11ea2c545678aff02ba1a9c24d92550d921604183835b28e611bc58580d701ce040c39b84d9027252f457883f92ab5065e165823104e6002c12180c30102188c22e887f0f26060c0a880c5049e072c62a8c110d4e03cc27b8c2e830727d45708bb12cc20bca0a8c4fd0189046652789bb03962aa2040c0c30016090c13980c504620b2c3118081178627d41798927039e21f44bb882702b213f40c192550ad2586a040c00b018609cc3118245048e090c18f831504620b2c04096e50232107c0ac82412c3504664dd8a2d192604644f14081818a09cc00580c30be20914123832309ee183c9d881bb03de0544099820729e6192cb9d80812bb5054616593b10eae21f431184e7048613dc0cb82350d9e0914191831f062a0544103c42500b9054630785f129e6192c04085692bb605441a5840e83df183c1f883c282a32dcc8e28b7d08c22d5a061c273018a13040a880c282b7162c30586bf18e253ca0a8c49b02a1030e139800b05b6)) (q (ReplayFast.packedGroup 6 0x15443128c8108bd00269698064800f1a8c356867a8007002c02e800900060074b8f80170006007407081331b4654ac003952f0105001e00e8da32a56000c003806d0486003a00bc009003a217c0014009800601b421c800909fa19cc02e4009803a001c1218125025a58a424783f906d21b041e0800e800f1c7436c4003801200dc003941f000604a4092840c800700242538393089e005c0014007801200dc122801d000e00d408580650045001e004844f000d008605b8464800f00741228009000e099c01b802f0486008401c875f03621adc31e92e480630a744b44021848a00240038267056200dc121801d00924f5401080312d1e000c0968122806300242298dbe800f0024227800308a6001c0968017824636fc0444007848e090c0048031006e113c001824510f2114c00b8633064a0aec98c805d088e007401797c5027a102c9f38c592f120d0c0788039073e00ec00380332e9a053201dc1bb0ba20ba41b08e3f2309005e1c481750112048c0968016806f00741ca952a80630914123839a805f1c74afc867880130914123801d0012011c02c400980120172007cb93007600ac2d185fb029a0bac179400980a6038c026802f0c921384029811d0c8a0c9412380bd26320dcc26c84cb048600749698009006e139c0948457073a0d6c01881db0082015400793b3093600fa02ac5a30c4a1a8c1aa93b31482157c8f182dc808301c42d1862506de4ecc4d38af4806300c402080711f624004a7f40418056168c312836f00d100c63a78df1006201041ba90ff0b723b02020c02b0082015475b8f81094252ba020c25d20fe1b0c84140318a2a00fc015805505460a9412e91f300623a7a01fd1011c8a154c7614037803a045409f4009809a014c969802f0c9218fc08e8645064a091c05e931906e613640998457073a271c67f8b93007e16bc2d18079033600246e1808f006e47cc39c8041010a3ef2007d131001d01a62af82cd05a6144202ad065224644445108e3c80a70134029801d022a04f2029c02f0c8a1924026801d022a04e42028457073900ce01585a30c4a4b6c30286090b2e26140c3402f803a0ca46d18247017a4c64212804d023a115c4e3811508b2099c00e83290892091c017875904f617642e085d30baa055c01985c90c964a7c11440338baa4cca017c01d027a007409c934d0556068c01783bf080a034415a8033028e0aa407b806b0e761dac393902b066240d2026c01d00ba0014023c71d0c1a0a1c1944035848a091c19282b107360e5428e873080570afc07c401d85f60072014c3990211007601480e3005200740df802b03d204c423e95e0805700a409a831d05fe00740df93190212033418282488053022c18e802b009a3c840d380351e1a011c70180291b8e00740df94bd06e64bbc91a8e7c809b4a2400e402b803a4a240458053034e06d4026802b05fe011c00e831d218a38c4b0c90bb00aa3aac3f980690ede4bc4aeb8087015a42c202ac31d0116014c0d382ff036a4314b0c90bb00aa00ac0238319026e14341d8405380560bfc023831d011600740df831500ae014c50e92ef009e371c133826d29ae38c491a8eaa80a700ac01982ff008e0c740458dc7003a06fc123805304ce09b4a6b8e31005252f41b9805880a70c5418e804f00ad00ae18e801d062a015c18c802b009f0bd417d814c808f0bfc027801d01160c7403b804700a6099ca6b806f1a8a0262037c06f04da42ec0018515217d014e00e8077008e0c740298cd1013201be001802e808f01dc09b8089008e108467f4053803a013c18e811100ee014c04c80030afe33d41554053996a3954671404f863a022c6e3801d0632344c786802b05fe01dc02380531d3a04447b880d12632022c9868761003a0c7418c804f2b924e4429f961920560b1c81f4053863a344c00e8077008e000a027c1b5034e414c7e9858b036d011e06481bf012e01bc17a81de8057099c91c9552803b0bec00e831d06320c54181808b016a013c02980c71c4203241b9802b01620c7418a805705ea0532015c01d063a0c6418a8303011602d40278053018e3884064804706e6015c7e0825d0056038c02c81c720a61a1c1bd847d2069031e7e081ad00ae09740f580850f6e0a9c1568267023202fe15985fa816b0bec0458315063a015c00e8303063202d408c82b302b502d605a808b062a0c7402b801d1f820974181846505ea02de2fb850e816b007418e8fc1062a015c0f58e2103c607b4045825d1a260c0c171823105a202dc17a82ff0b46053417986092546223491f883f042202d481f86272c322b6c96480dc816f0c5418e805705a200747e081eb1c42022c12e81ad00560bd4471811d209a02dc3128103240e038c7b88dc701f502de18a831d00ae0c0c2d1814d0d5e0b4400e8fc103da343c17182ff05e6477c25784ab1ee204bc82840b1995a554a00ec01d0116039c0d68315063a015c12e802b01d602c48f9858711320b4417a88e281630dcc0458315063a015c073825d003a0bec0d680eb028a1dc43dc82a7055a0174354808b062a0c7402b825d06060b8c11882f50b4617ec4df8adb03da054200ec15d043a04ac05882fb01160c5418e805701ce097418182e304620bd40988137003a05cc0dc819d0b46053435781db0402130c2fd8e3f04260bca00ec15d0262) (q (ReplayFast.packedGroup 6 0xbfc17d827305c612341fc813b01e2037c2d1804f0c4a1aa4a0081f280970c6c043808b011e09cc00e82f505f60c4c9c4801500ae0684227804a834300ac2d18625017e13ac1f684cd2379012e02b8059022a04740d089f70b46189402584eb1f4d081604d852c84030dfc1e280190a5907ce06f861904660dfc00c83c483e311e411984be83df4e7c5ef41ed815a10220f5d2550ad2056a0f4c125066d078e347855c83c305640e341df8006056a0eec29310cd075e134808680ab187c02a4017887a005a003c007002d000e001801680f701ec00b41cb8cde005a0e3d61b002d05560aa8016837f0ebc00b41b985e2005a0dbc61f04fd02f605e80168183187c06041b59bba005a008c011002d06b695f8016834f1d9400b41a586ee005a0cfc411002d06769ee801683372bdc00b4199af56005a0cbc36d002d06060c0801683275cec00b418d840a005a0c1d4d5002d05e630f959482eb49b400b416f8c72005a0b6c285002d004e009801682d3416c00b4165a84e005a0b1d273002d05868ce801682bb42bc00b415ba0be005a0abc61f1ce905466df8016829b187c50e41478fde005a09ac82b002d04c6b6b8016825b57d400b412ba762005a094d6e5002d049693280168233226c00b411182c6005a085d691002d041eb5b801681f7215400b40f986a6005a07bd2d9002d03be998801681db187c2d040eb8b16005a073c593002d03762c88016819b190c00b40c98c6e005a063c62d002d03163088016816f183c00b40b58c16005a058c5f5002d02b62f880168133187c12440978c3e10b2047c427002d022e2128016810f108400b40858852005a041c651002d01de327801680e3193400b406f8ca6005a036c6930d1e14f2034c4cf06190176080805d0dba000c17a82db2e0e002408282c5047e0c9c2e285cd018a592482f4063890214da02ec2f504e615f402ac10105b60ca4b83982080a71a5c1c040498cbe041a023c1650ab101062f083ac80771a7c45a40338d1e050a016c1c90735006e14e830a802f005cb28802c802f00b400b801b03ae15f434780490082014c4c8899316462de426780470542218c2508055177e0b3c9fd8057046a21fc43e800b0fee1e9c00a803b1466350c0d782c903ce5eb40194055805a075c0298b23003615f40768a3280a7006c3478439002e014c267803b0dc5014e43b91d7002e13ac9708253009b13f40d24049805a01240268b228093006c01681d725a601345df82cf049e1a3c51980492481013600b801b03ae1a3c26786a309d65024024c0f10845011e00d868f002e21a441392bb27324fcc01984eb044501060eb86a3281a2de201fc4fd0d82474201dc01b007e3c8a016c273005900e626782cf09a100ce5fa80af18a100b600b84a90856006c267802d183e00cc5fa80af18a24e64591825f03ad00ce00b801b26c61a5c591402d802e12a4215801b099e00e49e9802d170e49a438092e10c12094c5468033259e1c1c5ca402d802e006c267803927a612a416e80af0c562be401d82cb05b600b45ca403b91021ccc43e80af1816138400b84a90856006c2678005092e114c7368a0b082e30e4169930529ca2e548a9824b058100e600b84a90856006c34b86950082195c00b801b0d2e49a459992e10e02094c3048a49045e4b3c5114017988a006c00b85eb0bca012200bc039002e09cc21581d7003630f4133852700764b3cb898a98807700ec00d4017a40a285402382f5002e30f401c826700362c1416982db02024b3ca9782551532067c8508c30802f005c023d651240a2e849028c3d0072006c2218b048073011c902804708722d6c00d805300722e849bc856103ae30a4582868d142a0b4c493887f262650a4b859448807330f400d8b05059e013443b86710071014e02396f916b5011e6228b5b25a609cc00d8b0517420b3c60081d70d4e1a5c61e8c81008e2a6443b91d7045e30c45f892e0808f006c99586e5185217ac023404d80364cac2b880499852011e0578bd680832bac0578b0e807f02bca03401789fe0c0c16d8101002d00ee58282d3142900e6bdf8a98806f0becb87403396a208bc546402f865e0074194402d80363c8c34b8037006631cc017802c806f1b9400d4033806630e41398c50806709cc519402f80361a5c37c9511005e30e450a837d2a425efc505402f803630a419b952103c100b64da8c391545006e017817900360b8c017847500660c0c17f82fb08f612241c584908037006cae9803703ae00bc23a801b08f600b427197272f7e122201bc179005f00cc6228471003604049698491253a0b6c17a9673091247b4a9783c1058a138c1dc867508f617140bd802e806731141d5803280471a4c21886d30d4e216c0cc87ff0ad24f1ca39401b8066124c27684930d5a006c24480230922138c969847502f20f3201ac58d00c5006e27181d70d2609cc23d802309220be4249857d00ea0a642ae886723ae08bc00d4023804600ce139847a8047008c96780230202124c622847109de10c436886b509121824175870911160bd416d96732ffe0b141e084e30cea092c2e2859d005f5fec2454023892609cc23d847505ce008c2259323188a11c2011c27308f6124c35a84ed08ea0b9c3828889004602bc245402388ea1b5435a91cf08e210c498884e2802f327c9cd400f89ea) (ReplayFast.packedGroup 6 0xd1e13993b2868709cc35b433d84e62e7a19cc2730e1d0cd61399182866309cc3af432f84e6168a194c27317d50c96139858e864709cc4fa431f84e615da18ec2730ad50c661398564862b09cc567431384e62df2185c27314c50c1e1398b72860b09cc5cd430384e6306217cc27315250bc61398afe85db09cc62a42eb84e62f0a172c27318810b761398c6085ab09cc52742d184e62d5a164c27316750b1e1398ba6858b09cc58542c384e62a7a160c273180d0afe1398b60857709cc26f42b584e61302159c273097d0ac6139849e855b09cc24c42ab84e611e2154c27308e50a9e1398464854709cc58e429b84e62b82143c273139d0a1613989ba84ff09cc50d427b84e6284213bc273145909b61398bb084d309cc608426184e62aa212ec273185d08ae1398b148313074430282772a1612c407f410d80060a242e580d382c6129a062c24d2ee902f605e805881430be4062869f015a000c069822b035a02840c781890219034e34f81d903aa5fec013407b8d3e1b6c056800305f201ec12e85d703aa5734bfd80d284bb031436d8533035a0ed40c7802683c72e8c0f18b9084b3134c26684f484af50dc921934684a717b41bf417d853a1aa40be9476849317ac124425189a60d7a124c4d311cd091e11981d102ee0ada122c53d0466116a103c1d103a60f6a0e6c1cd0abe0b4c1688ad283db0bcc1c283c4838f021450f41b389361a9c34784690d9106a654b897d030d017602e82f2834f03c49f141978bbe27b4afe825a82af02f413740f382560072033c06704e6127c90284c1003a11cc1d085e10872013424c88950bfe148436a884f01e6210a0a9c2730b4606da0a6c01d08e606ec0d9406784e612cc622801d04e6019c23940f383a211e2033cd590981008e1278022803b007403382730909019e139816b07da053400e8af10d2e093c0ab8a030d0203c40cb8153003a05342ef816b15e20fb4aff806702ae280c0cb824f0d2e1a04078971717ba03d40798b4b0d6208bc5f74197803a280c0058a85046609a400a4067803a0b8c17f806682af05ac1f6801d15e20b3c0db814d829a05ac1f6414d803a05341278af0829b00740a68af082a7035416e414d829a0074501801d0d2e0b3c493815318722f9a0a9c2cf003a1a5c340892710fa209c3d380f105f62fe40a98bdd0dfe0b7492a856903c20992096c47f051a4a240964153803a2fe401c842305b9053600e8b4b0a56280c1678bf9043221f461c81ed17cd019eb2a8a84803b05ac00e403782021a7c16d82f529620f0420a82c4803b00dc0a697bf006e0fb4033814d01c20ba4171801d09ce13ac09e810314f1007600e83ed00ce0ba401b8a3f059e05340a9888925c2125453e41538cda481453c414d85ba13b4356801d07da08340a694c71179053600e82dd07da08340a98299029a222c3d388270aba076c167824f04c1054e03382e307da1be403a8269003a0ba401b95f305ba0834a90814d11124aec10c89270e86065c4d5414d85ba13b400e803700ce0b8c1f6820d2a420ba4970814d188a29e20a6c003032e069c5ea4067803a0fb40a9835d029a2ba43028067138105360a682dd09fa00dc0a6815682a7139c0a682dd07da0074275815303524a64444869b240a2b920d4d20517a9054e2008036829b13b400e83ed06ba1ab40a68704806f0fb400e80370886054c6228ae482a713ac01b83ed003a110c1738707029b2224aaa89c0806f081c1f6801d15820b3c34b80370caa2cfc9fd854b27a613ac43b8a5305ba475cba292e1168500de01b84ed0c8100de00e8103059e0d7413c82e32e2e294a00ec01d006e5efc122888923fa4b4c1f6843705d20fbc29480f1084600de122888b104e00dc1f7814d0a4a1a4c351800325a60b7424d86c9053206a40a982cb27bd06a60a685250d460fbc349849b048a222c41386c50ad2000c96983ed049e0be42ab83eb035212041d183f7015a071c0ce9289044a0ff49c44245806e053429286a300064b4c1f68705080e4b84171843707d6069ebfb8180829b4b4c1f683ef0df2180429282690d461a4c0a682cb190210dc17c80750532069c931803789da00dc16e41a78ad215cc2ab83ea829b0fbc29286930d461be4134813b05ba00dc962888b104e0bec194829917725a942b4942d07d500de275803707ed04ee351849b15b2222c41386c9053200ba00ec3f5034e1be42928621259e10dc30492a3111a48fc419883f003a0fbc1fa92a31116209c3d886af0d2604ec1508bdf053a02d42b482dd2d2a51da00ec2690b8e0f7c29284372e7208cc42983eb0c4e00540b98417003a053494b84a70345069e0b582e707d9055e20082dc818302dc0d34029818217e42a4937d02ae00a2121d1d726da4a8c17942418a620f2211ac00300ed08a65cd8b5705ca2a4a110c32b00ea0b2c10ec29904c1086e9d095268433083437242178936118a076c39901d9084e55d965517850846334809d06ca081a073c20d0dcd037607380dd00b1081e1f6824f1e8507ce0db800283e30f4c09c41a1841a1b8a0b5d2cf00b904ee1fa816b07d5021e0f981f0809f1a3c349850e80970c6c18982e300960bd417d82ff00ae007400a8273082e368cbb58097009e59246c193092aee037c2d18185017e1b32027c057003a0054139804f09c20012027c2f51ed2)))) (q (q (ReplayFast.packedGroup 6 0x428f8521063a072c156403d85fe02ac27e803d028101d643e86cf050e0c8c13d827f0d2e093c21880f52d2e0dfc117827680cf0cbc13d830527c60bc202ac22b066e09b44918260809f0bc418282f9045232c2020c099058d00f679b81fa807705ac0d8403589d6156c02e83c5071e05ec28740338b12081c15b402b8aaa0b9c2884029845e12e2005c22f0a79000619d805500ce0004005851300520814296802b2eca131c0338001239e13ec27581db045e135c05782970a6900a600e85e106760154000800b0a26019c30086d10a5a074462284fb0d0613ac1d0836310921964024400b8676015403380010052007420d80330ad215cc0058015013600ec04380cb05fe02cc0c88075006a0abcbb591e9012e120c0448c6680770cec02a80290b8e007420d80330ad215cc01d804f00ce1a8c30086d1000200f42ab80b3030e07441278c4509ca13ac26683a101fe023201ec00b06760154000803d03d9002e19d80550052171c00e841b006615a42b9804f00ce1a8c118800b03e6010409d8625240a073201ec33b05f6015401485c7003a106c01985690ae600ec02780670d460004062803d07b5031600e841b0676019c1748c8122e60b2c0bc832a807b007420d80670c0200f4622801d00ce180400085d10aa213ac3a883a100925e5c446403b80ce1804000803b0a1d013e033860100021a4c027803b8042116c22a8557007a14f2019c029003a106c2e380670d460cec00094e1030a214442682e3104e475c03a91f50ea20a6427386c727121a4c22f402986760154033800109c2473c0148033007606dc0058015013603145dc8299065a0bfc17d8086818b0cec033800109ce07fc17e409b80ce00042b485cf0af60e3c2d380190aae0cda01dc33b00aa019c00082cb0c4a00bc2758299177215ec1cb838f059a0bda014d1cf067601540338001261215a4014888b104e026c1658625005e13ac14c8bb907521a4c24b803b042d026e014888b240612f40a7930903864a241ab84e1067601540338001036e002c00a809b0042091417d822f044e03b4b40409b904e4c242b4869f0bf213843518693061249549e2829908720cb417d817f0aa900a61ab869f239e0cec02a8067000247d43a884e705fa0d7c200802880cf000415a82a70d26031415d829d049a037c03f833b0aba0154434806701361e94901832f2de1037e902843900020cec06f804d0559037e000805505620aa419282b5054e031415d829d0d2617fc83896a510de21a48fe82ab065e5e64be440c580024b4c03380c505f64c24901856905560cbc0ac848709f20aca062c001054e4b4c15882b5063a15ec19d82150555026e0008067056a0ac436a82a7049e0c748e782a90a3e1a4c35384310eee208c25182aa81330afc1618c990589017e5c882cf15e50006000868f0676026c07e829900be026417f832b0462031463780df092e0422062c6010bbe21bc4348867107e4aec8eb86270f0214148fa409980be000419d809b01fa0a64300868f018a026419582e3100e352c44484972576001426587808133000419d809b01fa0a640628231038a042411680988213017c000809b0d46180419d868f0bbe00142658781127a21fc273883f24b2042202fc0010676026c07e82990c021a3c2ef82cb2bee57f443e84e7104e31bc24b805e81fb00bc03a82cb05c60c02062c09b06760004062802f01be21a443392bb23ae1e0440391f509960b8c273847706560e548db40df867606dc04d80010d1e1a8c3238055061231bc24b80df2dee189206fc00101361a3c3518647067601543668019059e481456240c581360004300833b0bbe0b2c07e95fd09ce017a04dc33b00aa026c165800b002a031414c815301be0d4a0a9c1530002026c16595f710fa209c347833b0016031414c96a50aba5efc117830282a7000404d82cb2bee21f4413868f0676002c06282992d4a15740a9819705465d141784197867601541b5809b0596002c06282991291054e19d805506d6026c165800b018a0a6400a80df92920a1c11982d4818b0004afb8877242621f400a8055065a0b8c17f82fb06a6091c062828681370cec0a98055a59e0bd402a400183b6037c0cb825b188a0b94218820d00020bac12786cf0bbe531443e969705ba03d4189820f045e026a0cbc20d240a037c172800105d6177c26786e310ee484c0cb97bf01aa0c4c10780f12f95065e06f809b041d037e0f2801d0836134c19d81970c02177c10681db0342093c167887d161a1e9c06f82ff043a01d20f2c33b032e18042ef820d09c2076c16781b71336096c07e862e832f0cec0cb801d03ca27c404d82ff0c0208348e7802b03b62e8cc0281b710da21f400586630f4e08820cbc19703cb4b3c17a833b00a9065e300820d0056601443b91d703ca2e8c9c4920509ce065a0f2c4eb03c903161b594df018a0dfa109c21303b5031634980c4829b09cc0a641f384e607ca109c273042508a6139822886d709cc1c141d784e6075a0dbc273036d021e1398086804309cc010400184e60002040c273010102fe13980be80a309cc028407d84e601f2141c27305050d9e1398e3e819709cc065436584e6188a1b0c27307cd0d7e139861c86b309cc30c435384e623b20d8c27303610d2e13993b4800b09cc002434984e64b920ddc2730375) (q (ReplayFast.packedGroup 6 0x13840588003038e0fa4a5183e12c1e0cfc12187f5066e08f4b9240618002011c171843900060c9c030809300d2368c042804d2b55021600081de80d3000427080b1002a000c03984a506a20214a7e8165253e08d2030c00109c203ea023c001000600f40008061059610e403488892576011c27584cf1666207c00e80f109c2550c0d081a51e45011e000843900d2222c3d880610596000c31292d305ea59cc0808047064e092cb8f86af29cd022e2f581a080d301a494c804d1aea5b6c54b4061807e022c03080a710ee05ac12140a7800215c400e820d02561172045c0010006029c43b91d7007a022a053c2530431022e0348b5d0b6e295a041c45f2646118a040c55926461552038c00103b2029c0ba406f89ea4c8c288405da6ee007202bc4cf2811012e10f8a168063087c00e402f85a6083a00bc0f1020609fc34082c6802b00040178015000603bc00e82cb05b60bec17180170bd6134c10686eb10ee475c02582ff00ae0174037897104260a6c19c803080df2cdc2db82c880af0f5c33183392db605da025c2e3041a0bfc1bf824306460a1419c8148802b00bc08f800100060cb40258057011e09bc20b801701de00742f5802f0596134c10686eb10fe1fdc16d80b700de52b42228cd32dc601c40e080ad211a00548bf90c1237e0d0c0fe81e704820d2a037c057005e044c1f240578002000c025802f05b60b2c00b80570146229c0b481b502423cec5d940578002000c05b808313d60cb403781c9018202b42b4829901de0074137802d088a068c11c834903660204114404b8002000c045802f02c2180a017c02f00ae001426c80c50095015e000800306560bd4902804b8002000c19582e301de007400b8057065e2ccc312402f800200bc001832b016e0584253804b00de020c016949f252e09f4bb5404b8002000c0b0802f094e0cac077808f0166025400080b709fa5f8ca0f804a816702cc093812f009502ce227812280c30004001803c8067537c01980bf0a59005e6228061000201ac00b84f10d5a0314001835f05f6003c05589eb01ee06e200bc001018a000c27e803d02d2005c2a8845f09f6000427a800300d60d7cb9382cb00e50186000800301de0074062806b09d6018427e803d02d2005c05c82df09b6204c217865b0cc219a425d804d01e2165c05984230d7600841b08359111a222c00a9051068220cc3d388271bfe5e949c381ab04c502e6000800305c619fc01d40b38002000c01e806b09d603bc00e80c509b610bc330804d0b2e1c2444491fd0a26076ca6f852c80c30184059406d84b6144c26382e726450186000806b0d46000c077801d099a13ac05c849b26460d5421884dd00c20b8c1ad93c90c12105c19688670306289c14c806d0ab902e6062806b08c61a4c02480b8818b000400182db05ea0caa05cc0010d26000c077801d074201ac36885110032093c2aa81cd07965c9c2f78537031200a2059cc4509f6000400180ef003a1334035825b26461374171816b0c12181419582cb0a26131426b852d045e025a057c4f1093613ea052c6a30d2609340ee8862813710c42d885b527464ae204bc06b04b60d1426340878aae1392040c68f05ae476a03fcba3142e1cb45ae4077800202da035c09700ee0204052801d00fe026c00082ad00060aac03580ad010e0ae415980b701560bfcba0819c814b0004095806a813731141544081800201dc15a806b0256105c03f849b0101025e000807700fe000c15a806b0232105c24d8199010331140a64077800201ac056869f00ee0d5c270952d034a05b4b494077813602bc04382bb056a0aac035801d0bde029403b82b30076025c1568081054d025e000812881031484303817d0f6616ea03bc001056a01ac040833f00ee04a41564081800201ac34f8003010e05bc09a8081000201ac34f816f015a54b498e40778002021c15d86a900d602b404b856900ee4df204bc097015f0aac0e781d105664b3c158409780020074052809b000648140dd80af0c0e025a057c2ab0bde148404382bb251e210c3f8882f078e153c996841706b60dc415940a587424814154409b8daa0c9408782b080ef0004155806b06ae00742f7833f000602b405b920500ee0c9415481bb082e0e841e387f90d16025e01e82b281030bfc0d6406b813601fc040831d00d605ac197406b8002021c15d82b50d520a9c14e8699049a0aac2f4851f063e0c646a18829247a1ea43d185690b0615b43c987ad24260ab4085817304ea09c40b5803b0562025c0fb86d503a24c2c068877703ea5f7c0a5823b066601ac392409b81020c7404d80a50002021c15d82ab054e0ad46a187a324261ea43c9824d053a48f42c182a90d32147c05782b1012e1b540e89327261654540fa80b9086601acaec879a815f019406c40a581360aa4087832e8137021c15d82a70d32147c36984312a2a1e8c15a8699049a1bca04cc6bf0395021e15a82a70d2600fc03f86a7188a0aa421892d305621b541278087055a14843bb882301320b8400e408780021afc1538693007e01fc3538c45055210c496982b1049e1b541978087039602043bb87a304c9026600084e10256054418e833f23c20aaa01fc03f094a1b0407084fd05f60c3c05297c504de0da4177403f887200fa04bc2a705620aac19793e281131a942b681f8810f) (ReplayFast.packedGroup 6 0x475c38282e3003e0bcc5d1807b0121007e10c887d0f4e0834b9781da803700340ed92d300d60d94175802f049e083c900887d0f4e3c7c00681db00d64b4c175820f240230e417688772556002412d9203003a4ddc62282e4803300040068003031e07540d64017800200349698009000e0cf41b38c8105050036000800d05c6002400b84e70036007c27084d9003a0bd417f802b000e1c14444928b2576022c040806f00320d3a00fc017001a000400a8317001200140018f3b193a04dc9dd818d0325006e0008015001a0c5c00484cb000a000c17a801b193a4eec00e818d09a613340de835e802f00049c4800d05fe0bd400a831b062e0b8c004800301c6006c00e801f0996113c08a8457023a00b4015829f082601140038705111e1ccc00b8417019a145c28d909b028a1dccac68f9121b644fc729826b2225005e00a800d062e0b8c5c98009002d007e0008015062e00240018005045a543c64e88792776057200dc001002a0c5c0048003016213840028453094e05940b140178c4a4c8c0e6400d8012005400683211b06001427084d9003a0194010801700360d7c01b849b0a2200642aa401b8002002400a8017000e00341908d83000a006c26c806509c20074265829909ce000c10693690bd6088c43b9415104e475c01d8701015600f42d981f101e214e410883cf03c5005e0008015001a0c840048d83000a006c26c806509c2007426584e7000601ac1b2833926d2220401580ab065e07c400f801706260de4168402b80d617ac1b2800900824d8c0274021802a003419080091b060014032802100560cbc89a402b80020054010806b06ca003419080091b060014270801d26d2006c26c80652ed60a642738003007601c403a84f9012a033a010c001002a003419080091b06001400d84d900ca138400e84cb0532139c0018007004208349e793690bd6145ca0a8417007602acb719231244e0552010c0010012001c010835f074200dc3498c6f10d2219c94591d7101a00ac3824037801201b2006cc450002006c2738003064e0b2c16d8047001200340358339003e00da006c001003600242738003064e0b2c16d8047001a00fc10684430092096c31e89e68093548403f818b17be4e7c493403f801201341af82950a22144c24d8431014900360008009000e006c2738003064e0b2c16d8047001a0d7c2aa855b098e10c42c48693011a0a4c266886703d60072006c00100060c9c16d8009041a00345979521165900360008003064e0b6c165801b09ce0834004800704a6547c304803f0b66011c00680f101c658ea023c00903b600843478c45008e012400c8ac52a422b0a024c1db0d1e0024569952115a9011e6228339003e0c5201dc001007608341a4800910fa21dc41391d70aba0d1c11480072f9a011a00dc16b003500b6004836705060cf47a682fd00d5006e02480f1003601ac1b28339005a040c00483670d020cd2016c02d00360ce40358365009203c41658009002e133c90c80e707ba019a00dc02d002a0124165832101e24e24004801b041a014403f809d03161a044938b2f15aa07bc5c840518002002400384eb00ad006e0008009000e1b44010804d06be0bf400d824f052a025c2aa86930862026c24e401b8036156a024c13d0012038a01bc313057e0b4401c82c8803f01ac1b28009003e133c188866d00c21eac43480f504b609ec178829d0d52350c3638863006e09a200fc06b00120b14160827f058e0b9424d801e80370c94004802106be144400d8512807f00fc023c00905e60d641ae8443041a151ca908a54807f076c010868f007e1b94b898877048628ea01fc5ed04a600644df402d8002000c0168326807b00240e6820d26c61892016c0010012000c33b803d045a543c016932910f2057201ec00901c604f40288009a40a002201bc001015a15a43618a5c8067133c12b86690d1e4c12004c047009200fc00a8009007a007401b8033009900f600084e100b100ce000806b09d6000c26683a10bde00f4444928b2efa19843328032809b0804035403d800201ac001830d007a00ea019c82d007a0d62004c0010006002401e8032806b14b429a91dd0a2500ce010806b09d606c41ac8035284a47fc01940098002000c16d800905ea08fc082832707825dac21a80948093011c27d83d5007e0d7c16d82f5006e040422f80e504aa0edca6684e4808f011c026804904fd013600084cf007e011c21c83250006018443e87b100aa083c1bf8287009a00f413b828502fa05ac1a1405582d60004267806110fa21dc21c8003065e013401e805505d60b2431e829a80ab0ce42f688270f4e083426781d10d020f5c1a48055060e0c2c2908607284612d4947405580020ce42f68331053a0a844bf81af0ad2078402a4061841a039c0618037065d0126023803f057e01f42ee82c4808f10e40238061003a00fc0008003007a17ac26981a110ee05ac1a48343010a01349f9887723ae1a3c5b785eb09a613ac1d0804925c220b40c3801914b502162a3862504862cba034c001011e06340a3406180020054270806100b3480c1ab93090d3e03e40e180cd2d260162030c0010006056c0008061002a3c8c165821910fe4c4c43b820d06421384023816b05c6000c06380cd00d2045c06a803f074e090c0f440698002005406680c70ad2))) (q (ReplayFast.packedGroup 6 0x6c34980030069003e000801b0d26003417d8009000e4b4c27880af24aa15742b48299051a04b400783d5032a0edc04484e4804700040108867004e004c002824f188a006c349800d05f6002400386d10b6216b42fe86090c0a008cb1d80f1005249540158569010d00a60068009005100ae218821a804300040138005049e311400d8693001a002400391d705264b8438097090cca00842fe822f0045009e00080050012001c013886910ce4aec8eb93cb2989009e000800500360b3cb938c450d260034013802b014200b430292e12bfa22242f6866d135d00b60048a8b2a422a5a015c00101320032013c001000a006c16797270026093c6228693001a0bec00480071e461174a8f88770b66181490982bd01e258ec09c80a9004e1afc2b78a050055009e00692d300122a2ca9081a880270004002801b0d26002400380131116222441392bb004e0b3c02993f3287e10bc00e84cb278a1172013c0010026222c413880101ae0014622801b0d26003417d8009000e4b4c0018027005a00cc193800f05965c9c9fa85368067000400d800d00120a6414083090aba15a409884b8805b0004002824f188a006c349800d0012001c001802d2e4e100c16593df053215741e5402d8012018c2a840278002004c444928b111a20cc445800d000a093c622801b0d260bec00181f7003201c401680110b3600cc0558001001a0bec00c800300e2004400d8009044a05ccb888027072201741db401380020034002824f188a006c34982fb0012001c96980030e0a4b8438097090b6616b42fe801300661e443e28023003201c40088091005a02ec25c83bb070e02ac02d82bd09364d040fc858302be37b411b8e9e8047006c00680090a9a154429b86bf0936008a019c0010012001c36892fd004200b42a884310a6d00b6117800c8043139421884b88027000400480070e021694970800d01ae001462282fb00060b3ca62887d11021ccc009828b005a27ac010402d8002002400387010b4a531443e8827100217f4b8492e100361a4c006802b093654842378a9706b649542b48024805700040048a8b135a072c61c8a888043000400682fb0006209c00d86930012006403881950022009c00e84d30336126c5ff8c0900662822009c001000a002400387010b4a531443e88810e66209c16785fd2e124b840068c4505f6000c00996e30002006c3498009004215a492a8a871516133c0758a89114226b2010c001003600349698009046a04c420b8a8b0352126c7364013800200340018015015a032490b8131136630e455040058002311400682fb0012001c00d92d3000600ac2e280b1003a001406b802127e600f443b802d23ae0bcc01d81ac800b0004622800d25a600ac058801d04b2176c17d801b04ce002400a8013000a0b2c190828d0076222444792bb043214441bc84f48027000400a802b019216f400d8693001a0bec004800725a6000c24b822d006e004c0398299071a1b24012950110cd00de000802b015a003400a80092a1e05c424b8c4525a602c400e82590192176c00d869305f6000c1658321051a0b6401d888b1112223c41392bb0e6631bc10c85170a320a94280850308324fda015c0010012000c015807701a500ae622800d05f600ac01b80058002311400d8693001a0bec004800725a6000c00292e10e0200ec0c3860902620bccb7f80dc806f006c349800d25a600541658321051a00ec4448037257619b490089e8807700040048007001a4b4c9708701030e18240ca82f2806f000400d8009001a4b4c28884f50006222c4448827251600d692a9377005f15a40ad801c80570004622801b0d26003417d8009000e4b4c00180d7005601c417986090e02222c4008005059600b428893f509e90016000888b104e006c00692d30012000c9ef8005053213842ae801d0a2249a45c8402b8002003406b8c4500361a4c004800725a6000c01593df000a0a6426584e1003a00849f9822310ee209c8eb830925c215a406d402b8002003406b8c450012001c00d92d3059600ac00e802705e61824380888b100200b400793f50a2100b60008009000e182438088890036003496997130bda19b44f440278002138400682fb0032009c1a68150805700041658c4500361a4c0048007001a4b4c01085eb2e26199ca8f40218036003496980090a224e5c27a401f80020a242e184d900120434002401b8002007c00692d30a26002412d801b09da076c12784d504f2131400380210e02028401a4021803e006c0068605045e135a00fc0010012096c00d84ed000e00340ed92d3041a5484015801f02b21354a8f802d005e08bc01d401f800200ac010801b001a0834004825b2a4213b400381db25a61354a8f802d007600dc00f8ba28077000400d800904b613b4006820d0056001c0ed92d309aa547c3048219136e0bcc61c8aa4806f000426c801b001a0834004825b2a4200ac01084ed000e076c96984d52a3e00b4017821910ee475c38282e300060064bfb80e8805f000400d800904b613b4006820d0056001c0ed92d309aa547c3028219030e28a461c8c46805b000400d86050c12003405691e901d62ab403d8c328057006c106800904b654842f585ed003a012c79140218002006c006820d0012096ca9084ed000e076c96984d52a3e08642fe860910ee) (q (ReplayFast.packedGroup 5 0x2a009c001000a01ac00692d300120c1416793fb10fe000c0e98f4d0026181c105820306060064759811f1d590066000800d033e0bec96980150152028c20281330ade09bc0df944b0522032403c8110802f000400682fb000a01ac9698009060a0b3c9fd887f001e000c0c0813f05f202a405181d31e9a004c303820904060c0c021909480270004002806b0d9e0024424928d0bd603cc134400f8002001403586cf00360034969800909ce4e240c0833d06ce0a0c12782cf001e0b04267828f27f61484352887d10ee027c90984b12e09003e0008009001a139c9c4833d000a01ac9698367059e0d94007801d02560cd41948011874a1172007c001000a139c9c484e900361a9c24d8009001a0cf403592d306ce0b3c0c0828305f60d9400193f30bd6092408d856901e201a409f80a9066a0e9412e80ad23d200440b380bc801709a461c827a800f0014035801b001a4b4c26783f30072097c2b49399261209b2002c001001a4b4c004800509ce13b4275938909e2017c0c08016800b003400d92d30012001400780130a1e002c4458827003214f4174801f08aa10741cb800724aa15a4984801d188a020a003c001001a004c002800f0036007c22a841d072e4b4c28780190a7a074c174800b111247f4445880109360bec00480070006196c32e846d056e0ef406b82cb01e24f7c09c80a302ad007e000800b11162004009801b001e126c0048007001a007c32d814308d603ac3ea401f800202d40068013000a006429e800b1116209c40092d30a1e006c007849b05f60024003800324aa15742b48299004a0c9c1ad82cb08d619a413c40198002002c44588270026003c00d800d0032041c2ab814314090066000800d0026003c002801b0142115420e83968017000400692d3000a004c2878009000e4b84b84800b08a9004e0078005001a0bec10695210026006400f92e1045e3114581401f8002003410682fb0036000c4458889104e4aec2ae93f30532007419384bd05961172009c001001a08340079521000a0bec00d800300260c9c165801f11124aec49393f308ba00c44e2401f8002001400480070e0218246228a42802700040068015041a003ca90801b09360014004800725a60a6419086c9003e219c5218ad50c4a19c2007c005001a0024969846315a6003c52093611385003e000800d00120014231820d000e4b4c0e689c30bda547c3028824800b000400682fb0012001c96980050026009c0118701111247f400780212c760f2c0e681a68043003c01380050036003400492d30a6e0734b93400f8002311400980270042219c0078009000e008c38088892516) (ReplayFast.packedGroup 3 0x3114000800f000a01ac00d80090006001c17882c526ca00bc1f940078002003c05b800d000a01ac1b2801b25a6002c24d86a7000e0b1c1678011003a4fcc2f5824904a215a420b8235015a09fc1d2825c80230004002806b001a4b4c0058007058e0b3c1b2812b04fe004412e4007801e0014035801b26ca001c00e400b801e0014035800d25a6002418282c1049e0b3c267831127f6211443f887726264aac9ff80f1002a12dc3328005001201ac00692d3060a0b3c9fd800b05f2004c00b4015800202dc00a800500d60d9400480030b520e7c1d0801d09c204ac0eb812504d1002e000800d25a6002400283050142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36570 : (runProg 6 (evenMask 217) (s36570,get4 s36570 0) p36570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h74 h78 h79 h86 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s36570 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z7445 u80 80),(R u1 Z4 1)⟩,⟨Z1137,(R Z5136 u86 86),Z1137,Z1137⟩,⟨(R u103 Z2016 103),Z5792,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2808 53),Z6762,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z225,Z3878,Z7553,Z225⟩,⟨Z1375,(R Z5255 u124 124),Z1375,Z1375⟩,⟨Z2228,Z5994,Z2228,Z2228⟩,⟨(R u121 Z2940 121),Z6928,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4340,Z7692,(R u79 (R u78 Z628 78) 79)⟩,⟨(R u96 Z1588 96),(R Z5391 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z6330 u80 80),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨(R Z3232 u64 64),(R Z7195 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z940,(R Z4697 u124 124),(R Z7795 u64 64),Z940⟩,⟨(R u4 Z1834 4),Z5523,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2680,Z6550,Z2680,Z2680⟩,⟨Z3495,Z7347,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7462 u80 80),(R u65 Z29 65)⟩,⟨Z1172,(R (R Z5180 u86 86) u124 124),Z1172,Z1172⟩,⟨(R u103 Z2059 103),(R Z5814 u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2878,(R (R Z6792 u64 64) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z315 79),(R Z4143 u86 86),Z7588,(R u79 Z315 79)⟩,⟨Z1404,Z5298,Z1404,Z1404⟩,⟨(R u48 Z2261 48),Z6061,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z2999,Z6955,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z698 78),Z4404,Z7724,(R u78 Z698 78)⟩,⟨(R u96 Z1645 96),(R Z5413 u90 90),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6370,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7226 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z970,Z4731,Z7834,Z970⟩,⟨(R u53 Z1879 53),Z5562,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2717 u124 124),Z6602,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3550,Z7392,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3801,(R Z7479 u80 80),(R u4 Z144 4)⟩,⟨(R u96 Z1216 96),(R Z5199 u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),(R Z5836 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2901,Z6839,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z353 4),Z4200,(R Z7629 u64 64),(R u4 Z353 4)⟩,⟨Z1495,(R Z5315 u90 90),Z1495,Z1495⟩,⟨Z2342,Z6202,Z2342,Z2342⟩,⟨(R u121 Z3041 121),Z6995,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4504 u124 124),(R Z7747 u64 64),(R (R u79 Z756 79) u80 80)⟩,⟨Z1715,Z5448,Z1715,Z1715⟩,⟨Z2607,Z6442,Z2607,Z2607⟩,⟨Z3357,Z7268,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5076 u86 86) u90 90),(R Z7852 u64 64),(R u68 Z1010 68)⟩,⟨Z1937,(R Z5584 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2739 117),Z6658,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3589,(R (R Z7410 u64 64) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3840,(R Z7511 u64 64),(R u68 Z170 68)⟩,⟨(R Z1311 u10 10),Z5220,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2191,(R Z5867 u124 124),Z2191,Z2191⟩,⟨(R u57 Z2921 57),(R Z6873 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4256 u90 90),Z7667,(R u79 Z538 79)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5339 u90 90),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6286,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3175,Z7028,Z3175,Z3175⟩⟩,⟨⟨Z885,Z4644,(R Z7775 u64 64),Z885⟩,⟨Z1789,Z5487,Z1789,Z1789⟩,⟨Z2661,Z6502,Z2661,Z2661⟩,⟨Z3427,(R Z7292 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z1079,(R Z5100 u86 86),Z1079,Z1079⟩,⟨Z1970,Z5694,Z1970,Z1970⟩,⟨(R u53 Z2756 53),(R Z6698 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3639,(R Z7429 u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3730,(R Z7449 u80 80),(R u1 Z9 1)⟩,⟨Z1147,(R Z5160 u86 86),Z1147,Z1147⟩,⟨(R u103 Z2023 103),Z5802,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2821 53),(R Z6779 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z251,Z3882,Z7561,Z251⟩,⟨Z1386,Z5279,Z1386,Z1386⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨(R u121 Z2944 121),(R Z6934 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4365,Z7699,(R u78 Z635 78)⟩,⟨(R u79 Z1593 79),(R Z5395 u90 90),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u48 Z2459 48),(R Z6338 u80 80),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3237,(R Z7199 u80 80),Z3237,Z3237⟩⟩,⟨⟨Z948,Z4705,Z7809,Z948⟩,⟨(R u68 Z1848 68),Z5528,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,Z6557,Z2690,Z2690⟩,⟨Z3503,Z7356,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R Z7466 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1178,(R (R Z5184 u86 86) u124 124),Z1178,Z1178⟩,⟨Z2068,Z5824,Z2068,Z2068⟩,⟨(R Z2884 u64 64),Z6800,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z4167 u86 86),Z7600,(R u103 (R u79 Z322 79) 103)⟩,⟨Z1418,Z5302,Z1418,Z1418⟩,⟨Z2295,Z6074,Z2295,Z2295⟩,⟨(R u57 Z3003 57),Z6967,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4413,Z7728,(R u79 Z744 79)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z5417 u90 90),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6390,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3323,Z7242,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z980 4),(R Z5059 u86 86),Z7838,(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z5572,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),Z6618,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3568,(R Z7397 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3809,(R Z7483 u80 80),(R u4 Z151 4)⟩,⟨(R Z1231 u86 86),(R Z5204 u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5855,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z2905,(R Z6847 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z372 68),Z4220,(R Z7642 u64 64),(R u68 Z372 68)⟩,⟨Z1499,(R Z5323 u90 90),Z1499,Z1499⟩,⟨Z2347,Z6222,Z2347,Z2347⟩,⟨(R Z3075 u64 64),Z7004,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4600,Z7756,(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),Z5452,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2611,Z6453,Z2611,Z2611⟩,⟨Z3375,(R Z7277 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5084 u86 86) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1946,Z5674,Z1946,Z1946⟩,⟨(R u117 Z2743 117),Z6666,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3595,(R Z7417 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3859,Z7520,(R u1 Z176 1)⟩,⟨Z1346,Z5227,Z1346,Z1346⟩,⟨Z2207,Z5871,Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z6878,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4293 u90 90),Z7674,(R u4 Z555 4)⟩,⟨Z1568,(R Z5358 u90 90),Z1568,Z1568⟩,⟨(R u48 Z2402 48),(R Z6302 u80 80),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3182 u64 64),Z7032,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),Z4675,(R Z7781 u64 64),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨(R u103 Z1802 103),Z5497,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2666,Z6521,Z2666,Z2666⟩,⟨Z3443,(R Z7298 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z1090,(R Z5107 u86 86),Z1090,Z1090⟩,⟨Z1974,Z5698,Z1974,Z1974⟩,⟨(R u53 Z2760 53),(R Z6710 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3645,(R (R Z7433 u64 64) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R Z7453 u80 80),(R u1 Z14 1)⟩,⟨Z1153,(R Z5164 u86 86),Z1153,Z1153⟩,⟨(R u103 Z2027 103),Z5806,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2836 117),(R Z6784 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3886,Z7573,(R u78 Z263 78)⟩,⟨Z1390,Z5283,Z1390,Z1390⟩,⟨Z2239,(R Z6026 u64 64),Z2239,Z2239⟩,⟨(R u57 Z2948 57),(R Z6939 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4385,Z7707,(R u78 (R u74 Z683 74) 78)⟩,⟨(R u79 Z1598 79),(R (R Z5405 u90 90) u124 124),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u48 Z2467 48),(R (R Z6346 u64 64) u80 80),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3259,Z7211,Z3259,Z3259⟩⟩,⟨⟨Z956,Z4717,(R Z7816 u64 64),Z956⟩,⟨(R u68 Z1857 68),Z5551,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2698,(R Z6565 u64 64),Z2698,Z2698⟩,⟨Z3530,Z7374,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R Z7471 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1182,(R Z5188 u86 86),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5828,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2893,(R Z6817 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z339 4),(R Z4175 u86 86),(R Z7611 u64 64),(R u4 Z339 4)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5306,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2308,Z6094,Z2308,Z2308⟩,⟨(R u57 Z3013 57),Z6977,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4420,Z7733,(R u79 Z748 79)⟩,⟨(R u1 Z1663 1),Z5425,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6406,Z2576,Z2576⟩,⟨Z3335,(R Z7247 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z987 4),(R Z5067 u86 86),Z7844,(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5576,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2728 53),Z6634,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3575,(R Z7401 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3828,(R (R Z7487 u64 64) u80 80),(R u4 Z155 4)⟩,⟨(R u57 Z1248 57),Z5208,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2176 106),Z5859,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2909,Z6859,Z2909,Z2909⟩⟩,⟨⟨(R u1 Z398 1),Z4235,Z7655,(R u1 Z398 1)⟩,⟨Z1509,(R Z5328 u90 90),Z1509,Z1509⟩,⟨Z2356,(R Z6232 u64 64),Z2356,Z2356⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7017,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4612 u124 124),(R Z7762 u64 64),(R u65 Z845 65)⟩,⟨(R u106 Z1749 106),Z5477,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2635,Z6470,Z2635,Z2635⟩,⟨Z3384,(R Z7282 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5088 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z5678,Z1954,Z1954⟩,⟨(R u117 Z2748 117),Z6678,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3606,(R Z7421 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3863,(R Z7530 u64 64),(R u65 Z206 65)⟩,⟨Z1363,(R Z5232 u124 124),Z1363,Z1363⟩,⟨Z2215,Z5962,Z2215,Z2215⟩,⟨(R u121 Z2932 121),(R Z6883 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,(R Z4307 u90 90),Z7679,Z599⟩,⟨(R u96 Z1580 96),(R Z5362 u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u103 Z2438 103),(R Z6312 u80 80),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3206,Z7184,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R Z4683 u124 124),Z7785,(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨Z1815,Z5501,Z1815,Z1815⟩,⟨Z2670,Z6534,Z2670,Z2670⟩,⟨Z3471,(R (R Z7306 u64 64) u80 80),Z3471,Z3471⟩⟩,⟨⟨Z1099,(R (R Z5112 u86 86) u124 124),Z1099,Z1099⟩,⟨(R u103 Z2005 103),(R Z5702 u124 124),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2780 117),Z6725,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3671,(R Z7437 u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7457 u80 80),(R u1 Z18 1)⟩,⟨Z1160,(R Z5170 u86 86),Z1160,Z1160⟩,⟨(R u48 Z2041 48),Z5810,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6788 u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4127 u86 86) u90 90),(R Z7577 u64 64),(R (R Z303 u15 15) u39 39)⟩,⟨Z1394,Z5288,Z1394,Z1394⟩,⟨(R u48 Z2247 48),Z6046,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 Z2955 57),(R Z6943 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4392,Z7719,(R u78 Z688 78)⟩,⟨(R u96 Z1637 96),(R (R Z5409 u90 90) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6358,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3292,Z7220,Z3292,Z3292⟩⟩,⟨⟨Z966,(R Z4725 u124 124),(R Z7829 u64 64),Z966⟩,⟨(R u68 Z1863 68),Z5557,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2713 u124 124),Z6578,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3543,(R Z7387 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3795,(R Z7475 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1205,(R Z5192 u86 86),Z1205,Z1205⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5832 u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2897,Z6826,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z346 4),(R Z4192 u90 90),Z7621,(R u4 Z346 4)⟩,⟨Z1470,(R Z5310 u124 124),Z1470,Z1470⟩,⟨Z2318,(R Z6176 u80 80),Z2318,Z2318⟩,⟨(R u121 Z3037 121),Z6987,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4493,Z7738,(R (R u79 Z752 79) u80 80)⟩,⟨(R u65 Z1692 65),Z5429,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z6418,Z2598,Z2598⟩,⟨Z3351,(R Z7256 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5071 u86 86),(R Z7848 u64 64),(R u68 Z1002 68)⟩,⟨Z1924,Z5580,Z1924,Z1924⟩,⟨(R u53 Z2735 53),(R Z6650 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3583,(R Z7406 u80 80),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3833,(R Z7500 u64 64),(R u68 Z160 68)⟩,⟨(R u121 Z1279 121),Z5216,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5863 u124 124),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u57 Z2916 57),Z6869,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4245,Z7660,(R Z514 u15 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5335 u90 90),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6262,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7023,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z864,Z4628,(R Z7767 u64 64),Z864⟩,⟨(R Z1761 u66 66),Z5482,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2648,(R Z6490 u64 64),Z2648,Z2648⟩,⟨Z3390,Z7287,Z3390,Z3390⟩⟩,⟨⟨(R u117 Z1065 117),(R Z5096 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,(R Z5684 u124 124),Z1963,Z1963⟩,⟨(R u117 Z2752 117),(R Z6688 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3620,(R Z7425 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3874,Z7540,(R u65 Z213 65)⟩,⟨Z1369,Z5250,Z1369,Z1369⟩,⟨Z2221,Z5978,Z2221,Z2221⟩,⟨(R u121 Z2936 121),Z6913,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4315,(R Z7684 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1584 96),(R Z5386 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u79 Z2443 79),(R Z6318 u80 80),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3211,(R Z7190 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z926,Z4692,Z7789,Z926⟩,⟨(R u4 Z1827 4),Z5505,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2674,Z6542,Z2674,Z2674⟩,⟨Z3486,Z7329,Z3486,Z3486⟩⟩,⟨⟨Z1131,(R Z5130 u86 86),Z1131,Z1131⟩,⟨(R u103 Z2010 103),(R Z5706 u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2785 117),(R Z6749 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3677,(R Z7441 u80 80),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R Z7446 u80 80),(R u1 Z5 1)⟩,⟨Z1138,(R Z5137 u86 86),Z1138,Z1138⟩,⟨(R u103 Z2018 103),(R Z5793 u124 124),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2810 53),(R Z6763 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,Z3879,Z7555,Z228⟩,⟨Z1377,Z5256,Z1377,Z1377⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨(R u121 Z2941 121),(R Z6931 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4355,Z7693,(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5392 u90 90),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u48 Z2455 48),(R Z6332 u80 80),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨(R Z3233 u64 64),(R Z7196 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z941,(R Z4700 u124 124),(R Z7796 u64 64),Z941⟩,⟨(R u4 Z1836 4),Z5524,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2681,Z6552,Z2681,Z2681⟩,⟨Z3498,Z7348,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R Z7463 u80 80),(R u65 Z30 65)⟩,⟨Z1174,(R Z5181 u86 86),Z1174,Z1174⟩,⟨(R u103 Z2060 103),(R Z5815 u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2880 u64 64),Z6796,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R Z4144 u86 86),Z7592,(R u103 (R u79 Z316 79) 103)⟩,⟨Z1409,Z5299,Z1409,Z1409⟩,⟨(R Z2266 u42 42),Z6062,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3000 57),(R Z6958 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4407,Z7725,(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 Z1647 96),(R Z5414 u90 90),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6378,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z973 4),Z4732,Z7835,(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),(R Z5563 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2718 u124 124),Z6606,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3563,Z7393,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3803,(R Z7480 u80 80),(R u4 Z145 4)⟩,⟨(R u96 Z1217 96),(R Z5200 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2126 121),Z5837,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2902,Z6842,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z361 68),Z4208,(R Z7631 u64 64),(R u68 Z361 68)⟩,⟨Z1496,(R Z5318 u90 90),Z1496,Z1496⟩,⟨Z2344,Z6206,Z2344,Z2344⟩,⟨Z3072,Z6996,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z757 79),Z4508,(R Z7753 u64 64),(R u79 Z757 79)⟩,⟨Z1724,Z5449,Z1724,Z1724⟩,⟨Z2608,(R Z6446 u64 64),Z2608,Z2608⟩,⟨Z3359,Z7269,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5079 u86 86) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R Z5585 u124 124),Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z6660,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3591,(R Z7411 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3841,Z7512,(R u68 Z173 68)⟩,⟨(R Z1312 u10 10),Z5221,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2194,Z5868,Z2194,Z2194⟩,⟨(R u57 Z2922 57),Z6874,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z543 u73 73) u76 76),(R Z4259 u90 90),Z7671,(R (R Z543 u73 73) u76 76)⟩,⟨Z1553,(R Z5354 u90 90),Z1553,Z1553⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6292 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3179 u64 64),Z7029,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z887,Z4647,Z7777,Z887⟩,⟨(R Z1790 u39 39),Z5494,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2662,Z6510,Z2662,Z2662⟩,⟨Z3428,(R Z7295 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z1081,(R Z5101 u86 86),Z1081,Z1081⟩,⟨Z1971,(R Z5695 u124 124),Z1971,Z1971⟩,⟨(R u53 Z2757 53),(R Z6700 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3641,(R Z7430 u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R Z7450 u80 80),(R u1 Z11 1)⟩,⟨Z1149,(R Z5161 u86 86),Z1149,Z1149⟩,⟨(R u103 Z2024 103),Z5803,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2833 117),(R Z6781 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3883,Z7562,(R Z253 u14 14)⟩,⟨Z1387,Z5280,Z1387,Z1387⟩,⟨Z2236,Z6014,Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z6935 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4367,Z7700,(R u79 Z639 79)⟩,⟨(R u79 Z1595 79),(R Z5396 u90 90),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u48 Z2461 48),(R Z6340 u80 80),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3245,(R Z7200 u80 80),Z3245,Z3245⟩⟩,⟨⟨Z950,Z4707,(R Z7811 u64 64),Z950⟩,⟨(R u68 Z1851 68),(R Z5529 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2693,Z6558,Z2693,Z2693⟩,⟨Z3505,Z7357,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3782,(R (R Z7467 u64 64) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1179,(R Z5185 u86 86),Z1179,Z1179⟩,⟨Z2072,(R Z5825 u124 124),Z2072,Z2072⟩,⟨(R Z2885 u64 64),Z6801,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4168 u86 86),Z7601,(R u103 (R u79 Z327 79) 103)⟩,⟨(R Z1419 u32 32),Z5303,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2297,Z6078,Z2297,Z2297⟩,⟨(R u57 Z3010 57),(R Z6970 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4415,(R Z7729 u64 64),(R u79 Z745 79)⟩,⟨(R u96 (R Z1656 u80 80) 96),Z5419,(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6394,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3325,Z7243,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z982 4),(R Z5061 u86 86),(R Z7839 u64 64),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),Z5573,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z6622,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3570,(R Z7398 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,(R Z7484 u80 80),(R u4 Z152 4)⟩,⟨Z1235,(R (R Z5205 u90 90) u124 124),Z1235,Z1235⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5856,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z2906,Z6850,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z373 68),Z4223,Z7647,(R u68 Z373 68)⟩,⟨Z1500,(R (R Z5324 u90 90) u124 124),Z1500,Z1500⟩,⟨Z2348,Z6224,Z2348,Z2348⟩,⟨(R Z3077 u64 64),Z7005,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z833,Z4604,(R Z7758 u64 64),Z833⟩,⟨(R Z1738 u42 42),Z5453,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,Z6454,Z2613,Z2613⟩,⟨Z3378,Z7279,Z3378,Z3378⟩⟩,⟨⟨Z1018,(R (R (R Z5085 u86 86) u90 90) u124 124),Z1018,Z1018⟩,⟨Z1948,Z5675,Z1948,Z1948⟩,⟨(R u117 Z2744 117),(R Z6670 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3596,(R Z7418 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3860,Z7525,(R u1 Z180 1)⟩,⟨Z1347,Z5229,Z1347,Z1347⟩,⟨Z2210,(R Z5872 u124 124),Z2210,Z2210⟩,⟨(R u57 Z2929 57),Z6879,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4295 u90 90),Z7676,(R u4 Z563 4)⟩,⟨Z1571,(R Z5359 u90 90),Z1571,Z1571⟩,⟨(R u48 Z2404 48),(R Z6306 u80 80),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3183,(R Z7033 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z4676,Z7782,(R (R Z913 u66 66) u86 86)⟩,⟨(R u103 Z1803 103),Z5498,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2667,Z6526,Z2667,Z2667⟩,⟨Z3445,(R Z7302 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z1093,(R Z5109 u86 86),Z1093,Z1093⟩,⟨Z1975,(R Z5699 u124 124),Z1975,Z1975⟩,⟨(R u53 Z2761 53),(R Z6712 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3647,(R Z7434 u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R Z7454 u80 80),(R u1 Z15 1)⟩,⟨Z1154,(R Z5166 u86 86),Z1154,Z1154⟩,⟨(R u103 Z2028 103),Z5807,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2843 117),(R Z6785 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3926,Z7574,(R u78 Z269 78)⟩,⟨Z1391,Z5284,Z1391,Z1391⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R u57 Z2950 57),(R Z6940 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z4387,Z7709,(R u78 (R u74 Z684 74) 78)⟩,⟨(R u96 Z1633 96),(R Z5406 u90 90),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u48 Z2469 48),(R (R Z6348 u64 64) u80 80),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3260,Z7212,Z3260,Z3260⟩⟩,⟨⟨Z958,Z4719,(R Z7817 u64 64),Z958⟩,⟨(R u68 Z1859 68),Z5554,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,(R Z6566 u64 64),Z2699,Z2699⟩,⟨Z3531,Z7379,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,(R Z7472 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1186,(R Z5189 u86 86),Z1186,Z1186⟩,⟨(R u57 Z2099 57),(R Z5829 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2894,Z6823,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4179 u86 86) u124 124),Z7615,(R u4 Z340 4)⟩,⟨Z1447,(R Z5307 u124 124),Z1447,Z1447⟩,⟨Z2310,(R Z6098 u64 64),Z2310,Z2310⟩,⟨(R u57 Z3014 57),Z6978,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4480,Z7735,(R u79 Z749 79)⟩,⟨(R u1 Z1668 1),Z5426,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2581,Z6409,Z2581,Z2581⟩,⟨Z3337,Z7252,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z989 4),(R Z5068 u86 86),(R Z7845 u64 64),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5577,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2729 53),Z6638,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3579,(R Z7402 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3829,(R (R Z7488 u64 64) u80 80),(R u4 Z156 4)⟩,⟨(R u57 Z1254 57),Z5210,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z5860 u124 124),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z2910,Z6860,Z2910,Z2910⟩⟩,⟨⟨(R u1 Z401 1),Z4239,Z7656,(R u1 Z401 1)⟩,⟨Z1518,(R Z5331 u90 90),Z1518,Z1518⟩,⟨(R u48 Z2362 48),(R Z6234 u80 80),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7018,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4616,Z7763,(R u65 Z849 65)⟩,⟨Z1750,(R Z5478 u124 124),Z1750,Z1750⟩,⟨Z2637,Z6474,Z2637,Z2637⟩,⟨Z3385,Z7283,Z3385,Z3385⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5090 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,Z5679,Z1959,Z1959⟩,⟨(R u117 Z2749 117),Z6680,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3609,(R (R Z7422 u64 64) u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3866,Z7533,(R u65 Z207 65)⟩,⟨Z1364,Z5233,Z1364,Z1364⟩,⟨Z2216,Z5966,Z2216,Z2216⟩,⟨(R u121 Z2933 121),(R Z6902 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,(R Z4308 u90 90),Z7680,Z618⟩,⟨(R u96 Z1581 96),(R Z5382 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u79 Z2440 79),(R Z6313 u80 80),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3207,Z7186,Z3207,Z3207⟩⟩,⟨⟨Z917,Z4688,(R Z7786 u64 64),Z917⟩,⟨Z1818,Z5502,Z1818,Z1818⟩,⟨Z2671,Z6537,Z2671,Z2671⟩,⟨Z3472,Z7315,Z3472,Z3472⟩⟩,⟨⟨Z1100,(R Z5113 u86 86),Z1100,Z1100⟩,⟨(R u103 Z2007 103),Z5703,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2781 117),Z6726,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3672,(R Z7438 u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z7458 u80 80),(R u65 Z24 65)⟩,⟨Z1161,(R Z5171 u86 86),Z1161,Z1161⟩,⟨(R u48 Z2044 48),(R Z5811 u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2847 117),(R Z6789 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4128 u86 86) u90 90),Z7582,(R Z304 u39 39)⟩,⟨Z1397,(R Z5289 u124 124),Z1397,Z1397⟩,⟨(R u48 Z2248 48),Z6050,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z2977 121),(R Z6944 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z4400,Z7720,(R u78 (R u74 Z695 74) 78)⟩,⟨(R u96 Z1639 96),(R Z5410 u90 90),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6361,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨(R u96 Z3294 96),Z7221,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z967,(R Z4727 u124 124),(R Z7831 u64 64),Z967⟩,⟨(R u68 Z1864 68),Z5558,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2714 u124 124),Z6594,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3545,Z7388,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3797,(R Z7476 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1207 u32 32),(R Z5193 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5833,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2898,(R Z6828 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z347 4),Z4195,(R Z7622 u64 64),(R u4 Z347 4)⟩,⟨Z1471,(R Z5311 u124 124),Z1471,Z1471⟩,⟨Z2319,Z6190,Z2319,Z2319⟩,⟨(R u121 Z3038 121),Z6988,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4496,(R Z7740 u64 64),(R (R u79 Z753 79) u80 80)⟩,⟨(R u65 Z1700 65),Z5430,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,Z6422,Z2599,Z2599⟩,⟨Z3352,Z7259,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5072 u86 86),Z7849,(R u68 Z1004 68)⟩,⟨Z1928,(R Z5581 u124 124),Z1928,Z1928⟩,⟨(R u53 Z2736 53),(R Z6652 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3585,(R Z7407 u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,Z7501,(R u68 Z162 68)⟩,⟨(R (R Z1282 u73 73) u90 90),Z5217,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5864,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u57 Z2917 57),Z6870,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4248,Z7664,(R Z515 u15 15)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5336 u90 90),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u78 Z2383 78),Z6270,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7025,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z875,Z4629,(R Z7768 u64 64),Z875⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨Z2649,(R Z6492 u64 64),Z2649,Z2649⟩,⟨Z3422,Z7288,Z3422,Z3422⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5097 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z5685,Z1965,Z1965⟩,⟨Z2753,Z6690,Z2753,Z2753⟩,⟨Z3632,(R Z7426 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3875,Z7541,(R u65 Z214 65)⟩,⟨Z1370,Z5252,Z1370,Z1370⟩,⟨Z2222,Z5982,Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z6914,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4316,(R Z7686 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z5387 u90 90) u124 124),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u103 Z2444 103),(R Z6322 u80 80),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3229,(R Z7191 u80 80),Z3229,Z3229⟩⟩,⟨⟨Z928,Z4693,(R Z7790 u64 64),Z928⟩,⟨(R u4 Z1828 4),(R Z5506 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,Z6545,Z2677,Z2677⟩,⟨Z3489,(R Z7331 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z1132,(R Z5132 u86 86),Z1132,Z1132⟩,⟨(R u103 Z2011 103),Z5707,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2787 117),Z6750,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3689,(R Z7442 u80 80),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R Z7447 u80 80),(R u1 Z7 1)⟩,⟨Z1139,(R Z5157 u86 86),Z1139,Z1139⟩,⟨(R u103 Z2021 103),Z5794,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2817 53),Z6777,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3880,(R Z7556 u64 64),(R Z249 u14 14)⟩,⟨Z1378,Z5257,Z1378,Z1378⟩,⟨Z2233,Z6002,Z2233,Z2233⟩,⟨(R u121 Z2942 121),(R Z6932 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4356,Z7694,(R u78 Z633 78)⟩,⟨Z1590,(R Z5393 u90 90),Z1590,Z1590⟩,⟨(R u48 Z2456 48),(R Z6334 u80 80),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R Z3234 u64 64),(R Z7197 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z943,Z4701,Z7805,Z943⟩,⟨(R u4 Z1837 4),Z5526,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,Z6553,Z2683,Z2683⟩,⟨Z3500,Z7349,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R Z7464 u80 80),(R u65 Z33 65)⟩,⟨Z1176,(R Z5182 u86 86),Z1176,Z1176⟩,⟨(R u103 Z2062 103),Z5816,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2881 u64 64),Z6798,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4153 u86 86),(R Z7596 u64 64),(R u103 Z317 103)⟩,⟨Z1410,(R Z5300 u124 124),Z1410,Z1410⟩,⟨(R u106 Z2270 106),Z6064,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3001 57),Z6964,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4408,(R Z7726 u64 64),(R u79 Z742 79)⟩,⟨(R u96 Z1650 96),(R (R Z5415 u90 90) u124 124),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6382,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3319,Z7235,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5057 u86 86) u90 90),(R Z7836 u64 64),(R u4 Z976 4)⟩,⟨(R u53 Z1891 53),Z5564,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2721 53),Z6610,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3564,(R Z7394 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3806,(R Z7481 u80 80),(R u4 Z146 4)⟩,⟨(R u96 Z1226 96),(R Z5202 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2164 106),Z5853,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2903,Z6843,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z366 68),Z4217,(R Z7632 u64 64),(R u68 Z366 68)⟩,⟨Z1497,(R Z5319 u90 90),Z1497,Z1497⟩,⟨Z2345,Z6214,Z2345,Z2345⟩,⟨(R Z3073 u64 64),Z6997,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4512,Z7754,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1734 u42 42),Z5450,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2609,(R Z6448 u64 64),Z2609,Z2609⟩,⟨Z3372,Z7274,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5080 u86 86) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,Z5586,Z1942,Z1942⟩,⟨(R u117 Z2741 117),Z6662,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3593,(R Z7412 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3854,Z7517,(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R Z1313 u10 10),Z5223,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2196,(R Z5869 u124 124),Z2196,Z2196⟩,⟨(R u57 Z2926 57),Z6875,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4277 u90 90),(R Z7672 u64 64),(R u4 Z551 4)⟩,⟨Z1564,(R Z5355 u90 90),Z1564,Z1564⟩,⟨(R u78 Z2394 78),(R Z6294 u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3180 u64 64),(R Z7030 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z888,Z4648,Z7778,Z888⟩,⟨(R u103 Z1796 103),Z5495,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2663,Z6514,Z2663,Z2663⟩,⟨Z3430,(R Z7296 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z1087,(R Z5103 u86 86),Z1087,Z1087⟩,⟨Z1972,Z5696,Z1972,Z1972⟩,⟨(R u53 Z2758 53),Z6702,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3642,(R Z7431 u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7451 u80 80),(R u1 Z12 1)⟩,⟨Z1151,(R (R Z5162 u86 86) u124 124),Z1151,Z1151⟩,⟨(R u103 Z2025 103),(R Z5804 u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2834 117),(R Z6782 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3884,(R Z7563 u64 64),(R Z254 u14 14)⟩,⟨Z1388,Z5281,Z1388,Z1388⟩,⟨Z2237,Z6018,Z2237,Z2237⟩,⟨Z2946,(R Z6936 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z640 79),Z4368,Z7701,(R u79 Z640 79)⟩,⟨(R u79 Z1596 79),(R Z5403 u90 90),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u48 Z2463 48),(R Z6342 u80 80),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3247,(R (R Z7201 u64 64) u80 80),Z3247,Z3247⟩⟩,⟨⟨Z952,Z4708,Z7812,Z952⟩,⟨(R u68 Z1853 68),Z5530,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2695,Z6561,Z2695,Z2695⟩,⟨Z3527,(R Z7361 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,(R Z7469 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1180,(R Z5186 u86 86),Z1180,Z1180⟩,⟨(R Z2082 u112 112),Z5826,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2890,(R Z6805 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z334,(R Z4169 u86 86),Z7602,Z334⟩,⟨(R Z1420 u32 32),(R Z5304 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2299,Z6082,Z2299,Z2299⟩,⟨(R u57 Z3011 57),Z6972,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4416,(R Z7731 u64 64),(R u79 Z746 79)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z5422,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3331,Z7244,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z984 4),(R Z5064 u86 86),(R Z7841 u64 64),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R Z5574 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),(R Z6626 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3572,(R Z7399 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,(R (R Z7485 u64 64) u80 80),(R u4 Z153 4)⟩,⟨(R u57 Z1239 57),(R Z5206 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2173 106),(R Z5857 u124 124),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2907,Z6851,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z379 68),Z4224,Z7648,(R u68 Z379 68)⟩,⟨Z1505,(R Z5325 u90 90),Z1505,Z1505⟩,⟨(R u48 Z2350 48),Z6226,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3078 u64 64),(R Z7008 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4607,Z7759,(R u65 Z840 65)⟩,⟨(R u106 Z1743 106),Z5475,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,Z6456,Z2623,Z2623⟩,⟨Z3380,Z7280,Z3380,Z3380⟩⟩,⟨⟨Z1023,(R (R Z5086 u86 86) u90 90),Z1023,Z1023⟩,⟨Z1949,Z5676,Z1949,Z1949⟩,⟨(R u117 Z2745 117),Z6674,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3601,(R Z7419 u80 80),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3861,Z7526,(R u1 Z186 1)⟩,⟨Z1349,Z5230,Z1349,Z1349⟩,⟨Z2212,Z5914,Z2212,Z2212⟩,⟨(R u121 Z2930 121),(R Z6880 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4303 u90 90) u124 124),(R Z7677 u64 64),(R u4 Z564 4)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5360 u90 90) u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u48 Z2407 48),(R Z6309 u80 80),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3195,(R Z7035 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z4679,Z7783,(R (R Z914 u66 66) u90 90)⟩,⟨Z1805,Z5499,Z1805,Z1805⟩,⟨Z2668,(R Z6530 u64 64),Z2668,Z2668⟩,⟨Z3469,(R Z7303 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z1094,(R Z5110 u86 86),Z1094,Z1094⟩,⟨Z1976,Z5700,Z1976,Z1976⟩,⟨(R u53 Z2762 53),(R Z6716 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3649,(R Z7435 u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R Z7455 u80 80),(R u1 Z16 1)⟩,⟨Z1155,(R Z5168 u86 86),Z1155,Z1155⟩,⟨(R u103 Z2029 103),(R Z5808 u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6786 u80 80),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),Z3954,Z7575,(R (R Z277 u66 66) u86 86)⟩,⟨Z1392,Z5286,Z1392,Z1392⟩,⟨Z2241,(R Z6042 u80 80),Z2241,Z2241⟩,⟨(R u57 Z2951 57),(R Z6941 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z4388,(R Z7717 u64 64),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u96 Z1634 96),(R Z5407 u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u48 Z2472 48),Z6350,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3261,Z7213,Z3261,Z3261⟩⟩,⟨⟨Z961,Z4720,(R Z7826 u64 64),Z961⟩,⟨(R u68 Z1860 68),Z5555,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,(R Z6568 u64 64),Z2704,Z2704⟩,⟨Z3534,Z7383,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3792,(R (R Z7473 u64 64) u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1192,(R (R Z5190 u86 86) u124 124),Z1192,Z1192⟩,⟨(R u57 Z2100 57),Z5830,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2895,Z6824,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z341 4),(R Z4187 u86 86),Z7618,(R u4 Z341 4)⟩,⟨Z1450,Z5308,Z1450,Z1450⟩,⟨Z2313,(R Z6100 u64 64),Z2313,Z2313⟩,⟨(R u57 Z3015 57),(R Z6981 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z750 79),Z4484,Z7736,(R u79 Z750 79)⟩,⟨(R u1 Z1677 1),Z5427,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2582,Z6410,Z2582,Z2582⟩,⟨Z3339,Z7253,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z990 4),(R Z5069 u86 86),Z7846,(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),(R Z5578 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),Z6642,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3581,(R Z7403 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3830,Z7496,(R u4 Z157 4)⟩,⟨(R u121 Z1274 121),Z5213,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z5861 u124 124),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨Z2911,(R Z6862 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z405 1),Z4240,Z7657,(R u1 Z405 1)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5332 u90 90),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u106 Z2379 106),Z6253,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4619,Z7764,(R u65 Z851 65)⟩,⟨(R u106 Z1752 106),Z5479,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2639,Z6478,Z2639,Z2639⟩,⟨Z3386,Z7284,Z3386,Z3386⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5093 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,Z5682,Z1961,Z1961⟩,⟨(R u117 Z2750 117),Z6682,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3611,(R Z7423 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3868,Z7535,(R u65 Z208 65)⟩,⟨Z1365,Z5234,Z1365,Z1365⟩,⟨Z2219,(R Z5970 u80 80),Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z6910,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z619,(R Z4311 u90 90),(R Z7681 u64 64),Z619⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5384 u90 90),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u103 Z2441 103),(R Z6314 u80 80),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3208,(R Z7188 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z922,Z4689,Z7787,Z922⟩,⟨(R u4 Z1822 4),(R Z5503 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2672,Z6538,Z2672,Z2672⟩,⟨Z3473,(R Z7319 u64 64),Z3473,Z3473⟩⟩,⟨⟨Z1101,(R Z5114 u86 86),Z1101,Z1101⟩,⟨(R u103 Z2008 103),Z5704,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2782 117),Z6727,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3674,(R Z7439 u80 80),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7459 u80 80),(R u65 Z26 65)⟩,⟨Z1163,(R Z5178 u86 86),Z1163,Z1163⟩,⟨(R Z2053 u39 39),Z5812,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6790 u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4132 u86 86),Z7584,(R (R Z306 u15 15) u39 39)⟩,⟨Z1398,Z5290,Z1398,Z1398⟩,⟨(R u48 Z2249 48),Z6054,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6945 u64 64) u80 80),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z4401,(R Z7722 u64 64),(R u78 (R u74 Z696 74) 78)⟩,⟨(R u96 Z1641 96),(R Z5411 u90 90),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2507,Z6362,Z2507,Z2507⟩,⟨(R u96 Z3299 96),Z7223,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z968,(R Z4728 u124 124),(R Z7832 u64 64),Z968⟩,⟨Z1865,Z5560,Z1865,Z1865⟩,⟨Z2715,(R Z6597 u64 64),Z2715,Z2715⟩,⟨Z3546,Z7389,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3799,(R Z7477 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1208 u32 32),(R Z5194 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5834,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2899,Z6834,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z351 4),Z4196,Z7624,(R u4 Z351 4)⟩,⟨Z1472,Z5312,Z1472,Z1472⟩,⟨Z2320,Z6193,Z2320,Z2320⟩,⟨(R u121 Z3039 121),(R Z6991 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4499,Z7744,(R (R u79 Z754 79) u80 80)⟩,⟨Z1706,Z5445,Z1706,Z1706⟩,⟨Z2601,Z6426,Z2601,Z2601⟩,⟨Z3353,Z7261,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5073 u86 86) u90 90),(R Z7850 u64 64),(R u68 Z1006 68)⟩,⟨Z1933,Z5582,Z1933,Z1933⟩,⟨(R u117 Z2737 117),Z6654,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3586,(R Z7408 u80 80),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,Z7507,(R u68 Z163 68)⟩,⟨Z1299,Z5218,Z1299,Z1299⟩,⟨(R u106 Z2183 106),Z5865,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2918 57),Z6871,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z517,Z4251,Z7665,Z517⟩,⟨(R u96 Z1530 96),(R (R Z5337 u90 90) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u78 Z2384 78),Z6274,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z877,Z4636,Z7770,Z877⟩,⟨(R Z1787 u39 39),(R Z5485 u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2659,Z6493,Z2659,Z2659⟩,⟨Z3424,(R Z7289 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u117 Z1069 117),(R Z5098 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z5686,Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z6692,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3633,(R Z7427 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3876,Z7542,(R u65 Z218 65)⟩,⟨Z1372,Z5253,Z1372,Z1372⟩,⟨Z2224,Z5989,Z2224,Z2224⟩,⟨(R u121 Z2938 121),(R Z6916 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4324,(R Z7687 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1586 96),(R Z5388 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6326 u80 80),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3230,(R Z7192 u80 80),Z3230,Z3230⟩⟩,⟨⟨Z935,Z4695,Z7791,Z935⟩,⟨(R u4 Z1831 4),(R Z5507 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,Z6546,Z2678,Z2678⟩,⟨Z3491,Z7338,Z3491,Z3491⟩⟩,⟨⟨Z1134,(R Z5134 u86 86),Z1134,Z1134⟩,⟨(R u103 Z2012 103),Z5790,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2806,Z6759,Z2806,Z2806⟩,⟨Z3690,(R (R Z7443 u64 64) u80 80),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R Z7448 u80 80),(R u1 Z8 1)⟩,⟨Z1146,(R Z5159 u86 86),Z1146,Z1146⟩,⟨(R u103 Z2022 103),Z5795,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2819 53),(R Z6778 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3881,Z7558,(R Z250 u14 14)⟩,⟨Z1381,Z5277,Z1381,Z1381⟩,⟨Z2234,Z6006,Z2234,Z2234⟩,⟨(R u121 Z2943 121),(R Z6933 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4364,(R Z7696 u64 64),(R u78 Z634 78)⟩,⟨(R u79 Z1591 79),(R (R Z5394 u90 90) u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u48 Z2458 48),(R Z6336 u80 80),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R Z3235 u64 64),(R Z7198 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z945,Z4704,(R Z7807 u64 64),Z945⟩,⟨(R u4 Z1838 4),Z5527,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2684,Z6554,Z2684,Z2684⟩,⟨Z3501,(R Z7352 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3778,(R Z7465 u80 80),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1177,(R Z5183 u86 86),Z1177,Z1177⟩,⟨(R u103 Z2066 103),Z5823,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2883 u64 64),Z6799,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4165 u86 86),Z7599,(R u79 Z321 79)⟩,⟨(R Z1415 u32 32),Z5301,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6070,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R u57 Z3002 57),Z6966,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4412 u124 124),Z7727,(R u79 Z743 79)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z5416 u90 90) u124 124),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6386,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3321,(R Z7237 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z978 4),(R Z5058 u86 86),Z7837,(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5565,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2722 53),Z6614,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3566,(R Z7396 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3808,(R (R Z7482 u64 64) u80 80),(R u4 Z147 4)⟩,⟨(R u96 Z1228 96),(R Z5203 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z5854 u124 124),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨Z2904,Z6844,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z367 68),Z4219,Z7641,(R u68 Z367 68)⟩,⟨Z1498,(R Z5321 u90 90),Z1498,Z1498⟩,⟨Z2346,Z6218,Z2346,Z2346⟩,⟨(R Z3074 u64 64),(R Z7000 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z811,Z4592,Z7755,Z811⟩,⟨Z1735,(R Z5451 u124 124),Z1735,Z1735⟩,⟨Z2610,Z6450,Z2610,Z2610⟩,⟨Z3373,Z7275,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5082 u86 86) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,Z5672,Z1945,Z1945⟩,⟨(R u117 Z2742 117),Z6664,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3594,(R Z7414 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z175,Z3858,Z7518,Z175⟩,⟨Z1341,Z5226,Z1341,Z1341⟩,⟨Z2198,(R Z5870 u124 124),Z2198,Z2198⟩,⟨(R u57 Z2927 57),(R Z6877 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4291 u90 90),Z7673,(R u4 Z554 4)⟩,⟨Z1566,(R Z5357 u90 90),Z1566,Z1566⟩,⟨Z2401,(R Z6298 u80 80),Z2401,Z2401⟩,⟨(R Z3181 u64 64),Z7031,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z894,Z4673,Z7779,Z894⟩,⟨(R u103 Z1797 103),(R Z5496 u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2665,Z6518,Z2665,Z2665⟩,⟨Z3441,(R Z7297 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z1088,(R Z5106 u86 86),Z1088,Z1088⟩,⟨Z1973,Z5697,Z1973,Z1973⟩,⟨(R u53 Z2759 53),(R Z6706 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3644,(R Z7432 u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R (R Z7452 u64 64) u80 80),(R u1 Z13 1)⟩,⟨Z1152,(R Z5163 u86 86),Z1152,Z1152⟩,⟨(R u103 Z2026 103),Z5805,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6783 u80 80),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3885,Z7567,(R u78 Z256 78)⟩,⟨Z1389,(R Z5282 u124 124),Z1389,Z1389⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨(R u57 Z2947 57),(R Z6937 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4376,Z7702,(R u79 Z641 79)⟩,⟨Z1597,(R Z5404 u90 90),Z1597,Z1597⟩,⟨(R u48 Z2465 48),(R (R Z6345 u64 64) u80 80),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3258,Z7210,Z3258,Z3258⟩⟩,⟨⟨Z954,Z4716,(R Z7814 u64 64),Z954⟩,⟨(R u68 Z1854 68),Z5531,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2696,Z6562,Z2696,Z2696⟩,⟨Z3528,(R Z7369 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3786,(R Z7470 u80 80),Z88⟩,⟨Z1181,(R (R Z5187 u86 86) u124 124),Z1181,Z1181⟩,⟨Z2083,Z5827,Z2083,Z2083⟩,⟨Z2891,Z6814,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z335 4),(R Z4171 u86 86),(R Z7604 u64 64),(R u4 Z335 4)⟩,⟨(R u96 Z1425 96),Z5305,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2304,Z6086,Z2304,Z2304⟩,⟨(R u57 Z3012 57),Z6976,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z747 79),Z4419,(R Z7732 u64 64),(R u79 Z747 79)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5423,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2560,Z6402,Z2560,Z2560⟩,⟨Z3333,Z7245,Z3333,Z3333⟩⟩,⟨⟨(R u4 Z986 4),(R Z5065 u86 86),Z7843,(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5575,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2727 53),Z6630,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3574,(R Z7400 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,(R Z7486 u80 80),(R u4 Z154 4)⟩,⟨(R u57 Z1242 57),(R Z5207 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z5858,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨Z2908,(R Z6855 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z384 u80 80),Z4233,(R Z7651 u64 64),(R Z384 u80 80)⟩,⟨Z1507,(R Z5326 u90 90),Z1507,Z1507⟩,⟨(R u48 Z2351 48),(R Z6230 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4608,Z7760,(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),Z5476,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2634,Z6462,Z2634,Z2634⟩,⟨Z3382,Z7281,Z3382,Z3382⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5087 u86 86) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1950,(R Z5677 u124 124),Z1950,Z1950⟩,⟨(R u117 Z2747 117),Z6676,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3603,(R Z7420 u80 80),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3862,Z7527,(R u65 Z202 65)⟩,⟨Z1358,Z5231,Z1358,Z1358⟩,⟨Z2214,Z5954,Z2214,Z2214⟩,⟨(R u121 Z2931 121),(R Z6882 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4304 u90 90) u124 124),Z7678,(R u4 Z566 4)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5361 u90 90),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2413,(R Z6310 u80 80),Z2413,Z2413⟩,⟨Z3205,(R Z7036 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),Z4680,Z7784,(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨(R u103 Z1808 103),(R Z5500 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2669,Z6533,Z2669,Z2669⟩,⟨Z3470,(R Z7305 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z1098,(R Z5111 u86 86),Z1098,Z1098⟩,⟨(R u103 Z2004 103),Z5701,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2763 53),Z6719,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3651,(R Z7436 u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7456 u80 80),(R u1 Z17 1)⟩,⟨Z1156,(R (R Z5169 u86 86) u124 124),Z1156,Z1156⟩,⟨Z2030,Z5809,Z2030,Z2030⟩,⟨(R u117 Z2845 117),(R Z6787 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z281,Z3970,Z7576,Z281⟩,⟨Z1393,Z5287,Z1393,Z1393⟩,⟨Z2242,(R Z6044 u80 80),Z2242,Z2242⟩,⟨(R u57 Z2953 57),(R Z6942 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4391,Z7718,(R u78 Z686 78)⟩,⟨(R u96 Z1636 96),(R Z5408 u90 90),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6354,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3263,(R Z7214 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z964,(R Z4724 u124 124),Z7827,Z964⟩,⟨(R u68 Z1862 68),(R Z5556 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2705,Z6570,Z2705,Z2705⟩,⟨Z3540,Z7384,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3794,(R Z7474 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1203 u32 32),(R (R Z5191 u86 86) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2102 57),Z5831,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2896,Z6825,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z345 4),(R Z4188 u86 86),Z7619,(R u4 Z345 4)⟩,⟨Z1469,Z5309,Z1469,Z1469⟩,⟨Z2316,(R Z6174 u80 80),Z2316,Z2316⟩,⟨(R u121 Z3036 121),Z6986,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4491,Z7737,(R u79 Z751 79)⟩,⟨(R u65 Z1689 65),(R Z5428 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6414,Z2585,Z2585⟩,⟨Z3341,Z7254,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5070 u86 86) u124 124),(R Z7847 u64 64),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z5579,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6646,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3582,(R Z7405 u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3832,Z7499,(R u4 Z158 4)⟩,⟨(R u121 Z1276 121),Z5214,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5862,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u57 Z2914 57),Z6865,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,(R Z4244 u124 124),(R Z7659 u64 64),Z493⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5334 u90 90),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u106 Z2380 106),Z6254,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7022,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z859,Z4620,(R Z7765 u64 64),Z859⟩,⟨(R u106 Z1755 106),Z5480,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,Z6486,Z2647,Z2647⟩,⟨Z3388,(R Z7286 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u117 Z1064 117),(R Z5094 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1962,Z5683,Z1962,Z1962⟩,⟨(R u117 Z2751 117),(R Z6686 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3613,(R Z7424 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3873,Z7536,(R u65 Z212 65)⟩,⟨Z1367,Z5249,Z1367,Z1367⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z6912,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4312 u90 90),Z7682,(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1583 96),(R Z5385 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6316 u80 80),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3209,(R Z7189 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z924,Z4691,Z7788,Z924⟩,⟨(R u4 Z1825 4),Z5504,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2673,Z6541,Z2673,Z2673⟩,⟨Z3483,Z7322,Z3483,Z3483⟩⟩,⟨⟨Z1129,(R Z5129 u86 86),Z1129,Z1129⟩,⟨(R u103 Z2009 103),(R Z5705 u124 124),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2784 117),(R Z6730 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3675,(R Z7440 u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R (R Z7460 u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z1167,(R Z5179 u86 86),Z1167,Z1167⟩,⟨(R u103 Z2057 103),Z5813,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2859,(R Z6791 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R Z4136 u86 86),Z7586,(R (R Z307 u15 15) u39 39)⟩,⟨Z1403,Z5291,Z1403,Z1403⟩,⟨(R u48 Z2259 48),Z6058,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6954,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),Z4403,Z7723,(R u78 (R u74 Z697 74) 78)⟩,⟨(R u96 Z1643 96),(R (R Z5412 u90 90) u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6366,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u96 Z3305 96),Z7224,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z969,Z4729,Z7833,Z969⟩,⟨Z1871,Z5561,Z1871,Z1871⟩,⟨(R Z2716 u124 124),(R Z6598 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3548,(R Z7391 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3800,(R (R Z7478 u64 64) u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1213 96),(R Z5196 u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2121 121),(R Z5835 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2900,(R Z6838 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z352 4),Z4199,(R Z7626 u64 64),(R u4 Z352 4)⟩,⟨Z1473,(R Z5313 u90 90),Z1473,Z1473⟩,⟨Z2321,Z6194,Z2321,Z2321⟩,⟨(R u121 Z3040 121),Z6992,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4500,Z7745,(R (R u79 Z755 79) u80 80)⟩,⟨Z1712,Z5446,Z1712,Z1712⟩,⟨Z2602,Z6434,Z2602,Z2602⟩,⟨Z3355,Z7262,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5074 u86 86) u90 90),(R Z7851 u64 64),(R u68 Z1008 68)⟩,⟨Z1935,Z5583,Z1935,Z1935⟩,⟨(R u117 Z2738 117),Z6656,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3587,(R Z7409 u80 80),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3839,Z7510,(R u68 Z169 68)⟩,⟨Z1310,(R Z5219 u124 124),Z1310,Z1310⟩,⟨Z2189,(R Z5866 u124 124),Z2189,Z2189⟩,⟨(R u57 Z2920 57),Z6872,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4252,(R Z7666 u64 64),(R Z518 u15 15)⟩,⟨(R u78 Z1536 78),(R Z5338 u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2391 106),Z6278,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3158,Z7027,Z3158,Z3158⟩⟩,⟨⟨Z882,(R Z4640 u124 124),Z7771,Z882⟩,⟨(R Z1788 u39 39),Z5486,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2660,Z6494,Z2660,Z2660⟩,⟨Z3425,Z7290,Z3425,Z3425⟩⟩,⟨⟨(R Z1070 u86 86),(R (R Z5099 u86 86) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1968,Z5693,Z1968,Z1968⟩,⟨(R u53 Z2755 53),Z6694,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3635,(R Z7428 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3877,Z7552,(R u65 Z219 65)⟩,⟨Z1373,Z5254,Z1373,Z1373⟩,⟨Z2225,Z5990,Z2225,Z2225⟩,⟨(R u121 Z2939 121),(R Z6917 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4333,Z7691,(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5389 u90 90),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u79 Z2446 79),(R Z6328 u80 80),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3231,(R Z7193 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z938,Z4696,(R Z7793 u64 64),Z938⟩,⟨(R u4 Z1833 4),Z5508,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2679,Z6549,Z2679,Z2679⟩,⟨Z3493,(R Z7342 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z1135,(R (R Z5135 u86 86) u124 124),Z1135,Z1135⟩,⟨(R u103 Z2013 103),Z5791,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2807 53),Z6761,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3718,(R Z7444 u80 80),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36570 ok36570)
