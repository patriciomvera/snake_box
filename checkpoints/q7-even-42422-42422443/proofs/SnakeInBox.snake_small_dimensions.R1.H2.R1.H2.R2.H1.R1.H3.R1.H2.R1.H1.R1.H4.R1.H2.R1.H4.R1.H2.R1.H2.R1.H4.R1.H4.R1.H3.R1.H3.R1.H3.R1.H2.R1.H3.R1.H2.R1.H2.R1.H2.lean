import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s35843 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3440941) (lf 6051252714582900473878) (lf 155655)) (node (lf 11476983971) (lf 112155823800325) (lf 11476983971) (lf 11476983971)) (node (lf 103916332548268) (lf 8486511174787770613804) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725718556701) (lf 1022431475360464928) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1812045835) (lf 3473751) (lf 8560280126788628873242) (lf 1812045835)) (node (lf 11745452171) (lf 1144040758115811430) (lf 11745452171) (lf 11745452171)) (node (lf 55531042054213) (lf 9371981916323250487348) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 7010402336126691033100) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879587985) (lf 139647037456389) (lf 7969849220534656024624) (lf 11879587985)) (node (lf 3288719401) (lf 1144016568389681180) (lf 3288719401) (lf 3288719401)) (node (lf 100344237589254090412032012) (lf 1035940071327039564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449731119) (lf 8560145011103226118156) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 783720902088310828) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 1008908577555300382) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761491) (lf 1022435872064864268) (lf 1761491) (lf 1761491)) (node (lf 17114718399) (lf 6936651393026784149524) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1335435) (lf 3359031) (lf 6936804516513626652694) (lf 1335435)) (node (lf 8412526037914533249156) (lf 1135020364117164037) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341855) (lf 837765193840148526) (lf 8523341855) (lf 8523341855)) (node (lf 139653010866382) (lf 1022424878693253158) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 24740957921293) (lf 3506533) (lf 7010591498306157215776) (lf 24740957921293)) (node (lf 95119232770189) (lf 139646432690204) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 1144014369366638646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908967) (lf 8559955859918876213260) (lf 1908967) (lf 1908967))) (node (node (lf 12013756563) (lf 112155286536197) (lf 8117450201319434911804) (lf 12013756563)) (node (lf 12550840499) (lf 117653516222492) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898132676) (lf 1144027563506171982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723298000) (lf 6789077437138304417806) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 18143888187405) (lf 819750798618968110) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 139646433132574) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 1044959917650018318) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227913) (lf 6051252713483388846100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3408193) (lf 6125039693076896153626) (lf 188423)) (node (lf 8486322024707362447494) (lf 139646433132549) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1144019321196298414) (lf 1008901980485746734) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101206689) (lf 1022431476971077688) (lf 15101206689) (lf 15101206689))) (node (node (lf 43433863553039) (lf 3285391) (lf 8117423164328507850784) (lf 43433863553039)) (node (lf 8707709974640019669132) (lf 95663149137948) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028805) (lf 9371864826031473524794) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 8559982881516640485388) (lf 1941707) (lf 1941707))) (node (node (lf 47832447049751) (lf 126452763508764) (lf 8117540277710028996676) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 1135032458745249820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858267791) (lf 1144040757645852756) (lf 114912858267791) (lf 114912858267791)) (node (lf 1728691) (lf 7674539167076483022862) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121435) (lf 963869285229969460) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911276699) (lf 8412499018511429255212) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 1022401787874983958) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 7010510426915794632724) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3408207) (lf 7010555466210603302938) (lf 1253511)) (node (lf 11879653541) (lf 1035951068658057312) (lf 11879653541) (lf 11879653541)) (node (lf 499745) (lf 7896125296833490157620) (lf 499745) (lf 499745)) (node (lf 59930162274341) (lf 1022431477776384068) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 2214731791) (lf 3473789) (lf 8117414159328276348964) (lf 2214731791)) (node (lf 97318524477583) (lf 1135006070465789980) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893214411) (lf 8412724206189379584058) (lf 13893214411) (lf 13893214411)) (node (lf 1941733) (lf 6789149493632830849036) (lf 1941733) (lf 1941733))) (node (node (lf 2214797333) (lf 112159112134686) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163456660) (lf 1135002771930857502) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12396644407632368042000) (lf 9372081023002843512934) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1900728) (lf 7010555459613533536270) (lf 1900728) (lf 1900728))) (node (node (lf 2214830105) (lf 1026920779524898870) (lf 2214830105) (lf 2214830105)) (node (lf 68723570860077) (lf 7896125292435443646508) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832787611) (lf 1022413882771505178) (lf 14832787611) (lf 14832787611)) (node (lf 3440927) (lf 8117450179329202356244) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548883) (lf 3359023) (lf 6936696430122569564182) (lf 548883)) (node (lf 55528894275619) (lf 1008918475777507404) (lf 55528894275619) (lf 55528894275619)) (node (lf 1135011022429913260) (lf 9298185928430976794668) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980353229) (lf 1022408385884373028) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3227993) (lf 7231862355198526914592) (lf 9597722763)) (node (lf 1417261) (lf 1144052852877934716) (lf 1417261) (lf 1417261)) (node (lf 125907840311491) (lf 8412553067204515938358) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 5682263784414951669772) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 94566925828124) (lf 8117450194722365145136) (lf 1204243)) (node (lf 97318524526737) (lf 1008918473160097820) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082885) (lf 8486466156383682871372) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958063) (lf 8117540246923703418892) (lf 1958063) (lf 1958063))) (node (node (lf 12550627467) (lf 837764097616855084) (lf 12550627467) (lf 12550627467)) (node (lf 105015642742935) (lf 112155823800350) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995625029) (lf 1022401787338113038) (lf 51132995625029) (lf 51132995625029)) (node (lf 1024097) (lf 5903651739295679725588) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1597603) (lf 3522871) (lf 7010609507207108591638) (lf 1597603)) (node (lf 56628540153895) (lf 1144027564110495822) (lf 56628540153895) (lf 56628540153895)) (node (lf 34638576082975) (lf 9297996778346138517550) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321745) (lf 1044959919260631078) (lf 6510321745) (lf 6510321745))) (node (node (lf 81000833945388945089052676) (lf 3424615) (lf 8560118000500578123808) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 927836086473162780) (lf 130304007577765) (lf 130304007577765)) (node (lf 7896134315035445444742) (lf 8412724203990356328502) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241449) (lf 7010438364923710062604) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801187861) (lf 113258623778844) (lf 8117540273311982485564) (lf 46732801187861)) (node (lf 12282388643) (lf 138546787287068) (lf 12282388643) (lf 12282388643)) (node (lf 8707854107422429315212) (lf 9371972923417646891086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857454665904) (lf 7305586271203111387150) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 51129505521677) (lf 1008901982968873006) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638710399003) (lf 1144031961552699422) (lf 34638710399003) (lf 34638710399003)) (node (lf 12618104419557713788998) (lf 1022407285298987028) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195149) (lf 6936696429023057936404) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3547567) (lf 7010483408616565243930) (lf 1237127)) (node (lf 3825541159) (lf 1008923973201428566) (lf 3825541159) (lf 3825541159)) (node (lf 1144019321196298414) (lf 9298167915131978907694) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123709622460577) (lf 1022425979681292348) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81605370723237347941498886) (lf 3424627) (lf 8117450185926272122912) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 1035923578652311580) (lf 34637904994343) (lf 34637904994343)) (node (lf 13490512069) (lf 8486430117691059191866) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 6936696424625011425292) (lf 1958059) (lf 1958059))) (node (node (lf 118209782161559) (lf 138547525812252) (lf 8117540284307098763344) (lf 118209782161559)) (node (lf 101716973740197) (lf 1144052852273938460) (lf 101716973740197) (lf 101716973740197)) (node (lf 113813078204559) (lf 9371972927815693402198) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 6493974567954688507918) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044242358287) (lf 1035926879268028468) (lf 17044242358287) (lf 17044242358287)) (node (lf 855787295844155546) (lf 9297969755648862617644) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691760790363645214744) (lf 1022413882503069718) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227927) (lf 8117360107336654782484) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253509) (lf 3211601) (lf 7305757414586021543962) (lf 1253509)) (node (lf 15637815465) (lf 1144037459715145824) (lf 15637815465) (lf 15637815465)) (node (lf 401441) (lf 9371873829932193398836) (lf 401441) (lf 401441)) (node (lf 107598382910851810972958756) (lf 1022431477910601798) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3288473613) (lf 3383707) (lf 8117360117232259432486) (lf 3288473613)) (node (lf 105015105904783) (lf 1008906378532012060) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893197963) (lf 8486529196882861523002) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 7010555458514021908492) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972959257) (lf 9060384798) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930775) (lf 1008905279020367902) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101206735) (lf 1022399588180606988) (lf 15101206735) (lf 15101206735)) (node (lf 1024123) (lf 7010609502809062080526) (lf 1024123) (lf 1024123))) (node (node (lf 6509830161) (lf 1144014369970962486) (lf 6509830161) (lf 6509830161)) (node (lf 8389107765) (lf 8265069181109560524844) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 1022424877887946778) (lf 1663131) (lf 1663131)) (node (lf 3211553) (lf 8117540251321749930004) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 7674566193072293806102) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1135019265209892940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341807) (lf 9371756733043346669614) (lf 4228341807) (lf 4228341807)) (node (lf 1843407) (lf 1022424878559035428) (lf 1843407) (lf 1843407))) (node (node (lf 10403045515) (lf 3375457) (lf 7010510433512864399392) (lf 10403045515)) (node (lf 33538124849165) (lf 102258473943068) (lf 33538124849165) (lf 33538124849165)) (node (lf 1026932878448541828) (lf 7896125297933001785398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071983720075411622) (lf 6789068428839538032652) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812127763) (lf 98959536390149) (lf 7231970454783723536440) (lf 1812127763)) (node (lf 11879686313) (lf 1144026463994478620) (lf 11879686313) (lf 11879686313)) (node (lf 121509793849485) (lf 9371954907919625748556) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 6124985643284297842702) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537319477275) (lf 1008900883457245228) (lf 33537319477275) (lf 33537319477275)) (node (lf 855785096552431766) (lf 1144026463994478622) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48933972254741) (lf 1022408384407977998) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 6936669407425293664276) (lf 3326211) (lf 3326211)))) (node (node (node (lf 172037) (lf 3359035) (lf 7231979443291280621590) (lf 172037)) (node (lf 88859811084653856798556166) (lf 123154228576340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672815) (lf 7896125293534955274286) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288929) (lf 1022424879364341808) (lf 6510288929) (lf 6510288929))) (node (node (lf 112711552868493) (lf 3211625) (lf 7674692299359418548256) (lf 112711552868493)) (node (lf 103915460010125) (lf 1026915279751708700) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489704943750) (lf 9298185933928534933558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 6493947545257412608012) (lf 893027) (lf 893027))) (node (node (lf 83418980840616371656237060) (lf 9060384796) (lf 7969876249829001691198) (lf 83418980840616371656237060)) (node (lf 6863008549520194945170) (lf 1035945568885194780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12322920481182758551622) (lf 1144031961552699476) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974947) (lf 5903651735997144842254) (lf 974947) (lf 974947))) (node (node (lf 51131384569877) (lf 1135002772535476270) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178115550791936065562) (lf 1144037459110920222) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384979) (lf 1022420479438716948) (lf 14564384979) (lf 14564384979)) (node (lf 3162383) (lf 7674566191972782178324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3162439) (lf 7969714100451206758426) (lf 204817)) (node (lf 7046766629) (lf 1135024762768031830) (lf 7046766629) (lf 7046766629)) (node (lf 516153) (lf 6863008549512073887796) (lf 516153) (lf 516153)) (node (lf 843875) (lf 1044959920737026108) (lf 843875) (lf 843875))) (node (node (lf 113811198697611) (lf 3252619) (lf 8117540257918819696672) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 837768490630152220) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399365) (lf 1008908577555513402) (lf 14027399365) (lf 14027399365)) (node (lf 1071986468854513834) (lf 7674566187574735667212) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 7896026202252887867526) (lf 139647037456412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 1135001672419213342) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040714383) (lf 9298185957018279116896) (lf 16040714383) (lf 16040714383)) (node (lf 8523800679) (lf 7231844330904412749838) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551816850933027127318) (lf 1144013270459334708) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4094124085) (lf 9297978762848117375020) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 1022421579084578838) (lf 14564384969) (lf 14564384969)) (node (lf 3277083) (lf 7674692292762348781588) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384593) (lf 3375445) (lf 7674701303260138422298) (lf 1384593)) (node (lf 3959791659) (lf 1135032458745249797) (lf 3959791659) (lf 3959791659)) (node (lf 13356277955) (lf 1144013269855010868) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 1022438075651555408) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5436219409) (lf 3506559) (lf 7231970444888118886438) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 918836583665713180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388921925) (lf 9371981919621785370682) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484269) (lf 8560081960708442816524) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416393367) (lf 125353386082334) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 918834384642424862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432081) (lf 1022408384273760268) (lf 14027432081) (lf 14027432081)) (node (lf 114852565098911132447113276) (lf 7969849201842958352398) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15033704600) (lf 1008908580172857402) (lf 15033704600) (lf 15033704600)) (node (lf 33538661785629) (lf 1026915279752036396) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555767885) (lf 1022408385615937568) (lf 53332555767885) (lf 53332555767885)) (node (lf 3260709) (lf 6789095455934860443670) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 8117306065240637866006) (lf 1204359)) (node (lf 125906229469349) (lf 1008919575154917454) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 9297978763947629002798) (lf 4228309023) (lf 4228309023)) (node (lf 17114603727) (lf 1022413883576811558) (lf 17114603727) (lf 17114603727))) (node (node (lf 13624369291) (lf 3375461) (lf 7010555469509138186272) (lf 13624369291)) (node (lf 97318390292645) (lf 117653515780124) (lf 97318390292645) (lf 97318390292645)) (node (lf 56630687899719) (lf 9298086854736732602422) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621353597059530792) (lf 7305577262904345001996) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 14161191059) (lf 100064618266652) (lf 7231979464182001549372) (lf 14161191059)) (node (lf 3691421747) (lf 1026933971449659420) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 9371981929517390020684) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906709713) (lf 8117234003248553295886) (lf 15906709713) (lf 15906709713))) (node (node (lf 51129237069845) (lf 1135001673023848492) (lf 51129237069845) (lf 51129237069845)) (node (lf 11511025036863824265240) (lf 1144027563506122782) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 102762974726248130400632900) (lf 1022421578547707918) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3547567) (lf 7674539170375017906196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3506491) (lf 8117459187627968741398) (lf 1220741)) (node (lf 127005875364007) (lf 126450682986501) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551866551) (lf 8265069182209072152622) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305041) (lf 1044959919931719728) (lf 15101305041) (lf 15101305041))) (node (node (lf 918828891648401540) (lf 3391851) (lf 7231979448788838760480) (lf 918828891648401540)) (node (lf 6936768500368374268044) (lf 819750793317302300) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973286983) (lf 7896125300132025040954) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 7305604284502109274124) (lf 614443) (lf 614443))) (node (node (lf 810731505810817156) (lf 123154362794012) (lf 8117504245614475083838) (lf 810731505810817156)) (node (lf 33538930286613) (lf 1035951066443415580) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912858300615) (lf 1144037459110920276) (lf 114912858300615) (lf 114912858300615)) (node (lf 679987) (lf 6936669404126758780942) (lf 679987) (lf 679987))) (node (node (lf 85837127663780156267462668) (lf 1144009971924451374) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648939) (lf 1135033558256893982) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441649815) (lf 1022431474555158548) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326223) (lf 6936714443421567451156) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598057) (lf 3375437) (lf 8117306067439661121562) (lf 598057)) (node (lf 11342766245) (lf 1026943869269082208) (lf 11342766245) (lf 11342766245)) (node (lf 4094107681) (lf 8264979113515059462196) (lf 4094107681) (lf 4094107681)) (node (lf 1859747) (lf 1022435875420307518) (lf 1859747) (lf 1859747))) (node (node (lf 927837190414786694) (lf 3375485) (lf 6936768495413189017636) (lf 927837190414786694)) (node (lf 97318524510375) (lf 963869282075574300) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638077641) (lf 8265105217603160948794) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 6493992581253686394892) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 95666571690014) (lf 1677910037) (lf 1677910037)) (node (lf 846777897163571364) (lf 918829986595848222) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 44535523155985) (lf 9372081019704308629600) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986798647) (lf 8117288046444081840142) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846493) (lf 100064484294710) (lf 2214846493) (lf 2214846493)) (node (lf 33539064504365) (lf 8412553061706957799468) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008925627905540248) (lf 1022435872735952918) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490077) (lf 7231979442191768993812) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646761) (lf 3490133) (lf 8117459189826991996954) (lf 1646761)) (node (lf 12550774955) (lf 1135033558256893957) (lf 12550774955) (lf 12550774955)) (node (lf 14161600707) (lf 9298167918430513791028) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 1044959922884509788) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14026940559) (lf 9059926021) (lf 7010591507102250238000) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 1008908577555300380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 9298086866831360507980) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 8117414146134136815628) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877013) (lf 138547525812254) (lf 14563877013) (lf 14563877013)) (node (lf 101717107957927) (lf 918836583665713182) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 1022421578413490188) (lf 1728595) (lf 1728595)) (node (lf 16980345020) (lf 8117459183229922230286) (lf 16980345020) (lf 16980345020))) (node (node (lf 2617548835) (lf 1135009369605242938) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665325) (lf 8412679162496524402732) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555702301) (lf 1022421579755667488) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260711) (lf 7305604289999667413014) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155659) (lf 3457325) (lf 6125039690877872898070) (lf 155659)) (node (lf 12013854883) (lf 112159112200268) (lf 12013854883) (lf 12013854883)) (node (lf 1135011022429913260) (lf 9298167914032467279916) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718491165) (lf 1022435873407041568) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 1812062219) (lf 3490135) (lf 6789140497428692369440) (lf 1812062219)) (node (lf 12550758563) (lf 1144040758250029158) (lf 12550758563) (lf 12550758563)) (node (lf 55531042086981) (lf 9372080995515052818484) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 7305550241306580729868) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027071633) (lf 8925724700) (lf 8117423173124600873008) (lf 14027071633)) (node (lf 3288719377) (lf 927853678659469340) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947084) (lf 1135019264605585484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958119) (lf 8117450174931155845132) (lf 1958119) (lf 1958119))) (node (node (lf 32437673631771) (lf 810742499852582956) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642841255) (lf 1026922976333217822) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 1022438071088152588) (lf 1728707) (lf 1728707)) (node (lf 17114710206) (lf 7010438369321756573716) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1597579) (lf 3408183) (lf 7010591492808599076886) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1135020364721520718) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148527) (lf 7896044228741662457902) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1022425978204897318) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 3539301) (lf 7231952427191074488352) (lf 42333143965709)) (node (lf 103915460059277) (lf 810742494416699420) (lf 103915460059277) (lf 103915460059277)) (node (lf 98531217821735768226848774) (lf 8486466144289054965814) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 5682272791614206427148) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161240211) (lf 112159112134684) (lf 8560172059089269456956) (lf 14161240211)) (node (lf 12148170915) (lf 123151745450012) (lf 12148170915) (lf 12148170915)) (node (lf 8117504253868195217548) (lf 9371909873022863589454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723297968) (lf 6936651389728249266190) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 33537319477269) (lf 837765197128482862) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 1008923970718318622) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1022399588717477908) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 6125039689778361270292) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3440961) (lf 6493974574551758274586) (lf 319495)) (node (lf 8486322024707295297670) (lf 139646903238740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139650796044470) (lf 1135002771931168814) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709890961617) (lf 1044959920468590648) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 43433863667727) (lf 3482023) (lf 8560145022098342395936) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 963865983540641820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973352521) (lf 927843783457488954) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 6051252709085342334988) (lf 1941675) (lf 1941675))) (node (node (lf 84022336846697872777953286) (lf 126452897726492) (lf 8560280149878373056580) (lf 84022336846697872777953286)) (node (lf 93091568025196665124454420) (lf 1144039658134208540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448463) (lf 1144052852273938516) (lf 14027448463) (lf 14027448463)) (node (lf 15168323762) (lf 8117261024846317568014) (lf 15168323762) (lf 15168323762))) (node (node (lf 18144022421519) (lf 1008905281503756340) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911211163) (lf 9371729710346070769708) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348821) (lf 1022405086409916438) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326229) (lf 7231871355800711905300) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384583) (lf 3440975) (lf 8117360110635189665818) (lf 1384583)) (node (lf 12416524453) (lf 1135030260326170720) (lf 12416524453) (lf 12416524453)) (node (lf 3825606689) (lf 8265060178308352278580) (lf 3825606689) (lf 3825606689)) (node (lf 64328208785445) (lf 1022435875822960708) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 3288473615) (lf 3506557) (lf 8117423166527531106340) (lf 3288473615)) (node (lf 105015240155279) (lf 1144013269854748700) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679563) (lf 8486511182484352008250) (lf 1679563) (lf 1679563)) (node (lf 2072813) (lf 7010510422517748121612) (lf 2072813) (lf 2072813))) (node (node (lf 3825410069) (lf 112159246352414) (lf 3825410069) (lf 3825410069)) (node (lf 1499191) (lf 1144009971319816222) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 124807858315334) (lf 123709085573325) (lf 123709085573325)) (node (lf 1769656) (lf 8117360104038119899150) (lf 1769656) (lf 1769656))) (node (node (lf 2214830097) (lf 1135007170581987382) (lf 2214830097) (lf 2214830097)) (node (lf 68723570860061) (lf 8265060173910305767468) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832722075) (lf 1022418280818081818) (lf 14832722075) (lf 14832722075)) (node (lf 3473695) (lf 8117459186528457113620) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548899) (lf 3408175) (lf 7010483406417541988374) (lf 548899)) (node (lf 55528357437477) (lf 1026932874152804428) (lf 55528357437477) (lf 55528357437477)) (node (lf 138551150149804) (lf 9371972904725949218860) (lf 138551150149804) (lf 138551150149804)) (node (lf 139103322218701) (lf 1022418281489170468) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 10403029131) (lf 3277145) (lf 6494001599448057430048) (lf 10403029131)) (node (lf 24741897609229) (lf 95660598870044) (lf 24741897609229) (lf 24741897609229)) (node (lf 918844288368394372) (lf 9297996782744185028662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 5903624713299868942348) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 94567060045852) (lf 8117459201921619902512) (lf 1543675923)) (node (lf 11879702701) (lf 1026932871938015260) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301387) (lf 9298122895628379537484) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718439) (lf 5534689832924518449166) (lf 17114718439) (lf 17114718439))) (node (node (lf 102264984453258) (lf 918828890909671468) (lf 102264984453258) (lf 102264984453258)) (node (lf 855785096552530086) (lf 963882476215304222) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 46734814781461) (lf 1022405085873045518) (lf 46734814781461) (lf 46734814781461)) (node (lf 211114689265760) (lf 6125012668180596998164) (lf 211114689265760) (lf 211114689265760)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 7305757412386998288406) (lf 7158066364012550996100)) (node (lf 56628003266595) (lf 117653516222469) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823216705583) (lf 9371783754641110941742) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321697) (lf 1022418282294476848) (lf 6510321697) (lf 6510321697))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 7010609512704666730528) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 94563637493788) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486430125394151096454) (lf 9298167919530025418806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908937) (lf 8117243009348296425484) (lf 1908937) (lf 1908937))) (node (node (lf 83417800140907063963435012) (lf 113258757996572) (lf 8560262131081817030716) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 139646433132572) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 9372081009808703979598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 129757943038128) (lf 7674521152677973508110) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 51131384602653) (lf 1008901983103090734) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665770) (lf 1026943867054456862) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12618104419557713788950) (lf 1022408384810631188) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244301) (lf 7010483405318030360596) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3195205) (lf 7231844337501482516506) (lf 1368199)) (node (lf 7046766631) (lf 1008923973335646294) (lf 7046766631) (lf 7046766631)) (node (lf 4228358193) (lf 9371954891426951331886) (lf 4228358193) (lf 4228358193)) (node (lf 1013430876934635680) (lf 1022431477239513148) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 81605370723245044590043142) (lf 3473779) (lf 8117459193125526880288) (lf 81605370723245044590043142)) (node (lf 26941189316623) (lf 1135002771930857500) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399367) (lf 9298086856935755857978) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 7010483400919983849484) (lf 1859787) (lf 1859787))) (node (node (lf 118209782145171) (lf 139646432673797) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740181) (lf 837764092583575582) (lf 101716973740181) (lf 101716973740181)) (node (lf 13893197967) (lf 9298194958719975735382) (lf 13893197967) (lf 13893197967)) (node (lf 7852564565) (lf 6789122473134578204686) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696870935) (lf 1135006071070359604) (lf 34636696870935) (lf 34636696870935)) (node (lf 846779546229620890) (lf 9371756731943835041836) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12691792317210438467608) (lf 1022418280549646358) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277079) (lf 8117396136133673811988) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384581) (lf 3244369) (lf 7674692296060883664922) (lf 1384581)) (node (lf 15637881001) (lf 1035953265466703877) (lf 15637881001) (lf 15637881001)) (node (lf 11806195463340117327904) (lf 1008905279020630068) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 107598678058756990325784612) (lf 1022435875957178438) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5435957261) (lf 3408255) (lf 7010591501604692099110) (lf 5435957261)) (node (lf 105015105872015) (lf 1026920777309929500) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663171) (lf 9298185936127558189114) (lf 1663171) (lf 1663171)) (node (lf 15906676941) (lf 7231916387398939181068) (lf 15906676941) (lf 15906676941))) (node (node (lf 5973155865) (lf 123154228576286) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 1135006070465789982) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027448465) (lf 1022401787203895308) (lf 14027448465) (lf 14027448465)) (node (lf 1040507) (lf 8117414147233648443406) (lf 1040507) (lf 1040507))) (node (node (lf 87046200935750735069642768) (lf 918836587491065914) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4094009373) (lf 8412643133699505373228) (lf 4094009373) (lf 4094009373)) (node (lf 14161633435) (lf 1022438072027676698) (lf 14161633435) (lf 14161633435)) (node (lf 3244321) (lf 5903651740395191353366) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 7969714098252183502870) (lf 1335429)) (node (lf 99517413499043) (lf 1144026464464650316) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341791) (lf 6863008546213539004462) (lf 4228341791) (lf 4228341791)) (node (lf 2089185) (lf 1022425978070679588) (lf 2089185) (lf 2089185))) (node (node (lf 11476787339) (lf 3473761) (lf 7231871362397781671968) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 112155286552604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026932878649892996) (lf 8265060179407863906358) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 6936642381429482881036) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 98964972404764) (lf 8117414170323392626744) (lf 10134659219)) (node (lf 11879686289) (lf 113255335444508) (lf 11879686289) (lf 11879686289)) (node (lf 121510062301381) (lf 8486529206778466173004) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040927441) (lf 6493920524759159963662) (lf 16040927441) (lf 16040927441))) (node (node (lf 51129505521691) (lf 1026915281966759980) (lf 51129505521691) (lf 51129505521691)) (node (lf 855784546461073558) (lf 1008919572671741982) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 64327672045637) (lf 1022413881966198798) (lf 64327672045637) (lf 64327672045637)) (node (lf 3416479) (lf 7010456383720266088468) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 3391803) (lf 7674701301061115166742) (lf 303109)) (node (lf 88859811120682653817520134) (lf 123154362794068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216672799) (lf 9298077843139431333934) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510223393) (lf 1022425978875985968) (lf 6510223393) (lf 6510223393))) (node (node (lf 774698310208405636) (lf 3309929) (lf 7969840204539308245024) (lf 774698310208405636)) (node (lf 130304812884133) (lf 1135001672419213340) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 9371972910223507357750) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 6789095450437302304780) (lf 893003) (lf 893003))) (node (node (lf 99516071190675) (lf 117653515763717) (lf 8117450202418946539582) (lf 99516071190675)) (node (lf 1482805) (lf 1135024762163740700) (lf 1482805) (lf 1482805)) (node (lf 12322920481182758551566) (lf 1026943867054456916) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974899) (lf 6125012664882062114830) (lf 974899) (lf 974899))) (node (node (lf 51131384569869) (lf 1135002772669693998) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559987) (lf 1035953265466703902) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441748119) (lf 1022421578950361108) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 7969714097152671875092) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3211591) (lf 8117288053041151606810) (lf 335889)) (node (lf 3825606697) (lf 1135024762902249558) (lf 3825606697) (lf 3825606697)) (node (lf 516145) (lf 819754093865517108) (lf 516145) (lf 516145)) (node (lf 1876195) (lf 1022424880303865918) (lf 1876195) (lf 1876195))) (node (node (lf 783705509597364358) (lf 3449251) (lf 8560280130087163756576) (lf 783705509597364358)) (node (lf 91277957943850287122169870) (lf 918833285130780700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564270277) (lf 1035930175722389562) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 7969714092754625363980) (lf 1941613) (lf 1941613))) (node (node (lf 963870386017198214) (lf 94566925828126) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916265447573) (lf 1144008871808172062) (lf 103916265447573) (lf 103916265447573)) (node (lf 8781587041621250719886) (lf 9371972933313251541088) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800663) (lf 7305631307199385174030) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551816850933027127310) (lf 918834388467810358) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4094124077) (lf 9371765739143089799212) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 1022424877619511318) (lf 14564384921) (lf 14564384921)) (node (lf 3391773) (lf 7969840197942238478356) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1646737) (lf 3391829) (lf 7969849208440028119066) (lf 1646737)) (node (lf 3959808043) (lf 1135032459349426276) (lf 3959808043) (lf 3959808043)) (node (lf 13624713411) (lf 9371909858729212428340) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1044959922079203408) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9731956877) (lf 3539327) (lf 7231979452087373643814) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 927843783054671900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132458688581) (lf 9372080998813587701818) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906480301) (lf 8117396131735627300876) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877015) (lf 126452763508766) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 1008906378532012062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 1022413881831981068) (lf 15101206729) (lf 15101206729)) (node (lf 139104127525053) (lf 8117423154432903200782) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15033704592) (lf 1026922978548154426) (lf 15033704592) (lf 15033704592)) (node (lf 68723570810925) (lf 1135001672419541036) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057749) (lf 1022413883174158368) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162407) (lf 6936669408524805292054) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 8117315072439892623382) (lf 1335431)) (node (lf 125906229502117) (lf 1008919575289135182) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 9371765740242601426990) (lf 8523341879) (lf 8523341879)) (node (lf 1761487) (lf 1022418281623388198) (lf 1761487) (lf 1761487))) (node (node (lf 7453250302387237781643) (lf 3391845) (lf 7231916398394055458848) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 123151745007644) (lf 103915728511147) (lf 103915728511147)) (node (lf 56630687948871) (lf 9371873831031705026614) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621353596925313064) (lf 7674512144379207122956) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10403111059) (lf 102258473926661) (lf 8117423179721670639676) (lf 10403111059)) (node (lf 3959857203) (lf 1035941170838618140) (lf 3959857203) (lf 3959857203)) (node (lf 121509793800333) (lf 9372081008709192351820) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906709681) (lf 5682272792713718054926) (lf 15906709681) (lf 15906709681))) (node (node (lf 33537051025421) (lf 1144008872278605868) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416639157) (lf 123151745450014) (lf 12416639157) (lf 12416639157)) (node (lf 102762089264516544363790356) (lf 1022424877082640398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3383707) (lf 7969687075554907602964) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3522875) (lf 7969930271034297679894) (lf 1351813)) (node (lf 6715398561535624495238) (lf 138546787287045) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551866543) (lf 8412643134799017001006) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101304993) (lf 1022420481854636088) (lf 15101304993) (lf 15101304993))) (node (node (lf 1171471) (lf 3457387) (lf 7305766425083811184672) (lf 1171471)) (node (lf 8707709976289488486564) (lf 837765192095219740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 8265060181606887161914) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 7674539165976971395084) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 98966046916740) (lf 125353251864604) (lf 8117540274411494113342) (lf 98966046916740)) (node (lf 31339638464533) (lf 1135030259721961500) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448523) (lf 1135032458745249876) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 7010456380421731205134) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663781805736230924) (lf 819754097153851444) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399648923) (lf 1144040757645852702) (lf 103916399648923) (lf 103916399648923)) (node (lf 14430134423) (lf 1022435872601735188) (lf 14430134423) (lf 14430134423)) (node (lf 3178773) (lf 7010501419716539875348) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014184452) (lf 3440973) (lf 6789149501329412243482) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 1026943869403299936) (lf 11879653543) (lf 11879653543)) (node (lf 499769) (lf 9297996781644673400884) (lf 499769) (lf 499769)) (node (lf 1876069) (lf 990896378270679102) (lf 1876069) (lf 1876069))) (node (node (lf 927837190347636870) (lf 3391869) (lf 7231916400593078714404) (lf 927837190347636870)) (node (lf 105015240155307) (lf 1008905279020367900) (lf 105015240155307) (lf 105015240155307)) (node (lf 15638143177) (lf 8412679170193105797178) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 6936714439023520940044) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797335) (lf 98964972404766) (lf 2214797335) (lf 2214797335)) (node (lf 846777897163571348) (lf 963865983540641822) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 101553310987325458780586000) (lf 9298194966416557129828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 6936714440123032567822) (lf 7986667575) (lf 7986667575))) (node (node (lf 53328528793629) (lf 100064618512438) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064504349) (lf 9297996777246626889772) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810643) (lf 1044959918186889238) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 7969849205141493235732) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7379454317793767374980) (lf 3359063) (lf 7969930273233320935450) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 1135033558861054054) (lf 11611234443) (lf 11611234443)) (node (lf 14161633475) (lf 9371954894725486215220) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 5460875833932270125068) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 9060384773) (lf 8117396151526836600880) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 1026922976333217820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140365) (lf 9371873843126332932172) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927727) (lf 8560136003903971360780) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458905) (lf 139646432690181) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957911) (lf 927843783054671902) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167571) (lf 1022424876948422668) (lf 5839167571) (lf 5839167571)) (node (lf 139104060407996) (lf 8117540248023215046670) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 11208532131) (lf 1135009369739460666) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 9298122878036193493036) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057693) (lf 1022424878290599968) (lf 68725987057693) (lf 68725987057693)) (node (lf 3309863) (lf 7674539171474529533974) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286731) (lf 3506477) (lf 6493974572352735019030) (lf 286731)) (node (lf 8338730055520019054755) (lf 963882479503720524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150198964) (lf 9371954890327439704108) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101305037) (lf 1022438072430329888) (lf 15101305037) (lf 15101305037))) (node (node (lf 5033287691) (lf 3178841) (lf 6936714450018637217824) (lf 5033287691)) (node (lf 12550758539) (lf 1144052852273938437) (lf 12550758539) (lf 12550758539)) (node (lf 97926090784102505085681668) (lf 7600896327959819272246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 7674485122781442850828) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14027202705) (lf 9059942428) (lf 7305793455477668479024) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 112155823800348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100344827939107644646129676) (lf 1144026463994544204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2089199) (lf 8117459182130410602508) (lf 2089199) (lf 2089199))) (node (node (lf 10404098780955983101962) (lf 810742499986800684) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642841239) (lf 1135009369000722462) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728659) (lf 1044959917515800588) (lf 1728659) (lf 1728659)) (node (lf 1040509) (lf 7969669061156398088212) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1335443) (lf 3424567) (lf 7305739397988488773654) (lf 1335443)) (node (lf 8412526040113757855876) (lf 1135020364855738446) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 34638576148511) (lf 8264979110216524578862) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332555800657) (lf 1022431475763118118) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 42334217805837) (lf 3359079) (lf 7969822190140798730272) (lf 42334217805837)) (node (lf 103915728511141) (lf 837764092583575580) (lf 103915728511141) (lf 103915728511141)) (node (lf 118211393151171) (lf 9298122883533751631926) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908965) (lf 5903633720499123699724) (lf 1908965) (lf 1908965))) (node (node (lf 7748434236364146507923) (lf 112159246352412) (lf 8117459208518689669180) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 125351037141020) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 9298167932724164952142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469257216176) (lf 7010438366023221690382) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 51129505521685) (lf 918829990421299246) (lf 51129505521685) (lf 51129505521685)) (node (lf 833265998702641304) (lf 1035945568885194782) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48934106587159) (lf 1022401787740766228) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293449) (lf 6493974571253223391252) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3473729) (lf 6789122479731647971354) (lf 581639)) (node (lf 2751782949) (lf 139646433132551) (lf 2751782949) (lf 2751782949)) (node (lf 139650796044462) (lf 1144009971320127534) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890961569) (lf 1022421581634715708) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81604190059559036492267526) (lf 3359091) (lf 7674728328156437577760) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 1008901980485435420) (lf 1433647) (lf 1433647)) (node (lf 7047094345) (lf 8265069188806141919290) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 6125039685380314759180) (lf 1958115) (lf 1958115))) (node (node (lf 84023517438318590189256710) (lf 138547391594524) (lf 8117540278809540624454) (lf 84023517438318590189256710)) (node (lf 93091568025198314593222676) (lf 1135033558256893980) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131405666967695) (lf 9298167937122211463254) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566565) (lf 6051252710184853962766) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121431) (lf 1008905281637974068) (lf 34636831121431) (lf 34636831121431)) (node (lf 855787295844221098) (lf 6862999537914772619308) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 48934106603545) (lf 1022407285433204758) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162391) (lf 8117315071340380995604) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3457359) (lf 8117396139432208695322) (lf 1646727)) (node (lf 15637749925) (lf 1135030260460388448) (lf 15637749925) (lf 15637749925)) (node (lf 466993) (lf 9298077846437966217268) (lf 466993) (lf 466993)) (node (lf 107598678076773038304280644) (lf 1022438074846249028) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957263) (lf 3539325) (lf 8117459195324550135844) (lf 5435957263)) (node (lf 131404458762415) (lf 837769590141796380) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893198019) (lf 9298167921729048674362) (lf 13893198019) (lf 13893198019)) (node (lf 1941709) (lf 7231871351402665394188) (lf 1941709) (lf 1941709))) (node (node (lf 5972893717) (lf 113258757996574) (lf 5972893717) (lf 5972893717)) (node (lf 31339772796967) (lf 837768490630152222) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448525) (lf 1022395190134030348) (lf 14027448525) (lf 14027448525)) (node (lf 15571026104) (lf 6936804512115580141582) (lf 15571026104) (lf 15571026104))) (node (node (lf 6509830173) (lf 1135007170716205110) (lf 6509830173) (lf 6509830173)) (node (lf 4094074925) (lf 8412634126500250615852) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1022420479841370138) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 7969930269934786052116) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 7231844335302459260950) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1035940071326973957) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 9371981911925203976236) (lf 1564735) (lf 1564735)) (node (lf 138553499295948) (lf 1022420480512458788) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 11476770955) (lf 3342681) (lf 6789149504627947126816) (lf 11476770955)) (node (lf 26941055082509) (lf 98959536406556) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 9371783759039157452854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071984270166999238) (lf 6124985642184786214924) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1812111379) (lf 95666437472284) (lf 8117540266714912718896) (lf 1812111379)) (node (lf 11879702697) (lf 1035940071326973980) (lf 11879702697) (lf 11879702697)) (node (lf 114912724082829) (lf 9371909871923351961676) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 5682263785514463297550) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888236565) (lf 94566926155820) (lf 18143888236565) (lf 18143888236565)) (node (lf 855785096552530070) (lf 1008918473160097822) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 51133264076869) (lf 720654013959503886) (lf 51133264076869) (lf 51133264076869)) (node (lf 3162371) (lf 6493947549655459119124) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3277113) (lf 8117414151631694954518) (lf 1089541)) (node (lf 56628540203047) (lf 117656670355540) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705567) (lf 7600977388355065577518) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288977) (lf 1022420481317765168) (lf 6510288977) (lf 6510288977))) (node (node (lf 81000834017453136398098436) (lf 3506535) (lf 7231970441589584003104) (lf 81000834017453136398098436)) (node (lf 130304812916909) (lf 963864884028997660) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 9371954895824997842998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908905) (lf 5903651734897633214476) (lf 1908905) (lf 1908905))) (node (node (lf 83418980732527781374738436) (lf 5637373957) (lf 8560280145480326545468) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 1008923970718318620) (lf 12550824099) (lf 12550824099)) (node (lf 1695823) (lf 1008923970718318676) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 7969669057857863204878) (lf 958563) (lf 958563))) (node (node (lf 33537050976269) (lf 1026916381478387758) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 1035951066443415582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12618104419557713690646) (lf 1022413882368851988) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3260685) (lf 7231844334202947633172) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3260741) (lf 7305631313796454940698) (lf 1630343)) (node (lf 3288670245) (lf 1026938371710943318) (lf 3288670245) (lf 3288670245)) (node (lf 4228358177) (lf 9371972905825460846638) (lf 4228358177) (lf 4228358177)) (node (lf 1859683) (lf 1022435875286089788) (lf 1859683) (lf 1859683))) (node (node (lf 96216999387275) (lf 3506547) (lf 7969930276531855818784) (lf 96216999387275)) (node (lf 34637904994319) (lf 1144009971319816220) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564270279) (lf 9371873833230728282170) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 7231844329804901122060) (lf 1859755) (lf 1859755))) (node (node (lf 819738705199775878) (lf 139646903238684) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996995749) (lf 1008900880973791262) (lf 103915996995749) (lf 103915996995749)) (node (lf 13893165199) (lf 9371981935014948159574) (lf 13893165199) (lf 13893165199)) (node (lf 7852564533) (lf 6936696425724523053070) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870927) (lf 1135006071204577332) (lf 34636696870927) (lf 34636696870927)) (node (lf 855786745484361882) (lf 8264961094718503436332) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691792317210304249880) (lf 846759199962005526) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326231) (lf 7010609506107596963860) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646725) (lf 3260753) (lf 8117414153830718210074) (lf 1646725)) (node (lf 1400875) (lf 1035953267547095140) (lf 1400875) (lf 1400875)) (node (lf 4765294659) (lf 1026919677798547508) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1022438074980466758) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288604689) (lf 3441023) (lf 7231952430489609371686) (lf 3288604689)) (node (lf 131403384938639) (lf 1135007169977434140) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 9371972912422530613306) (lf 1663115) (lf 1663115)) (node (lf 15906676909) (lf 7674638245168773726220) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893333) (lf 123154362794014) (lf 10268893333) (lf 10268893333)) (node (lf 30239992635415) (lf 1144013269854748702) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 1022405085738827788) (lf 14027432137) (lf 14027432137)) (node (lf 1007675) (lf 7231979438893234110478) (lf 1007675) (lf 1007675))) (node (node (lf 10805772432) (lf 102263507550266) (lf 10805772432) (lf 10805772432)) (node (lf 8389107757) (lf 9371873825534146887724) (lf 8389107757) (lf 8389107757)) (node (lf 120960373571738) (lf 1044959918455324698) (lf 120960373571738) (lf 120960373571738)) (node (lf 3178789) (lf 6125012669280108625942) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 8117288050842128351254) (lf 1597573)) (node (lf 125906229436579) (lf 1144026464598868044) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341883) (lf 7527091332868290822190) (lf 8523341883) (lf 8523341883)) (node (lf 15101255887) (lf 1022431475628900388) (lf 15101255887) (lf 15101255887))) (node (node (lf 13624270987) (lf 3490145) (lf 6789194540624220913696) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 113254932398108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 9298077847537477845046) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 7010429357724455305228) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 98965106622492) (lf 8560136028093227171896) (lf 10403094675)) (node (lf 797232803100295312) (lf 963883575726948380) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130306155323589) (lf 9371972922318135263308) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040927409) (lf 6936642382528994508814) (lf 16040927409) (lf 16040927409))) (node (node (lf 15944730714125) (lf 1035922481221517356) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515577) (lf 1035941170838618142) (lf 1515577) (lf 1515577)) (node (lf 51132995510293) (lf 1022418280012775438) (lf 51132995510293) (lf 51132995510293)) (node (lf 3449251) (lf 7231817312605183361044) (lf 3449251) (lf 3449251)))) (node (node (node (lf 565253) (lf 3440955) (lf 7969849206241004863510) (lf 565253)) (node (lf 88859811120685952419553286) (lf 125351037140997) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823216607263) (lf 9371864819434403758126) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944727638820388896) (lf 1022431476434206768) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 918813498284261508) (lf 3342697) (lf 8117414157129253093408) (lf 918813498284261508)) (node (lf 130303739076749) (lf 1144008871808172060) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899528773) (lf 9372080996614564446262) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 6936669403027247153164) (lf 892971) (lf 892971))) (node (node (lf 810731505810817156) (lf 117656804573212) (lf 8117459209618201296958) (lf 810731505810817156)) (node (lf 29140480991253) (lf 1144031961552699420) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920481182758518798) (lf 1035951066443415636) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 811091) (lf 6493947546356924235790) (lf 811091) (lf 811091))) (node (node (lf 85837127663781805736280084) (lf 1144009971790233646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105016045559979) (lf 1135032458745249822) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384967) (lf 1022424877485293588) (lf 14564384967) (lf 14564384967)) (node (lf 3244303) (lf 8117288049742616723476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3293511) (lf 8560009910810986151962) (lf 598033)) (node (lf 7046832169) (lf 1144031961552699397) (lf 7046832169) (lf 7046832169)) (node (lf 516129) (lf 8486322028001467220020) (lf 516129) (lf 516129)) (node (lf 1892579) (lf 1022431477373730878) (lf 1892579) (lf 1892579))) (node (node (lf 927820697673220230) (lf 3187075) (lf 6789149506826970382372) (lf 927820697673220230)) (node (lf 91277957943850287122137102) (lf 927840484519739420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012101) (lf 1135009369000935482) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 8117288045344570212364) (lf 8389501029) (lf 8389501029))) (node (node (lf 963870385950048390) (lf 94567060045854) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101716973625493) (lf 819750793317302302) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 9298194964217533874272) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 7674566188674247294990) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551816850933027094542) (lf 927841587722567734) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4094124061) (lf 837764094328520748) (lf 4094124061) (lf 4094124061)) (node (lf 15101272265) (lf 1022425977131155478) (lf 15101272265) (lf 15101272265)) (node (lf 3440925) (lf 8117414150532183326740) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1384601) (lf 3424597) (lf 8117423161029972967450) (lf 1384601)) (node (lf 11745468587) (lf 1144039658604183652) (lf 11745468587) (lf 11745468587)) (node (lf 14161584323) (lf 8412724202890844700724) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070778040516) (lf 1022438076188426328) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10805715087) (lf 3244417) (lf 8117423167627042734118) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 102260219002908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 927853679062138956) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 7231970430594467725324) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 138546786844677) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730988573316399126) (lf 1135007169977434142) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101206673) (lf 1022418279878557708) (lf 15101206673) (lf 15101206673)) (node (lf 16980476124) (lf 7305793436785970806798) (lf 16980476124) (lf 16980476124))) (node (node (lf 123156108083344) (lf 1035930177802911802) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570810909) (lf 1144008871808499756) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555767837) (lf 1022418281220735008) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211559) (lf 7010456384819777716246) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 7010555464011580047382) (lf 1597575)) (node (lf 6641602578041397330052) (lf 1026933973664432206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 7527109347266800336942) (lf 4228243487) (lf 4228243487)) (node (lf 2089175) (lf 1022420480646676518) (lf 2089175) (lf 2089175))) (node (node (lf 1155085) (lf 3424613) (lf 8117360113933724549152) (lf 1155085)) (node (lf 97318390292621) (lf 125351036698652) (lf 97318390292621) (lf 97318390292621)) (node (lf 98530627489893313900199942) (lf 1008906378532257846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 7969660049559096819724) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013723795) (lf 102263507337244) (lf 7305793462074738245692) (lf 12013723795)) (node (lf 3959873587) (lf 1135020364117164060) (lf 3959873587) (lf 3959873587)) (node (lf 130305886822541) (lf 1008919572671791182) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906513073) (lf 5903633721598635327502) (lf 15906513073) (lf 15906513073))) (node (node (lf 51129237069837) (lf 1144008872412823596) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416639145) (lf 125351037141022) (lf 12416639145) (lf 12416639145)) (node (lf 102762974708232082422267924) (lf 1022425976594284558) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3178761) (lf 8117261028144852451348) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3350935) (lf 8560280124589605617686) (lf 1613957)) (node (lf 8486285992611741450374) (lf 138547391594580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551833775) (lf 9298086850338686091310) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101272273) (lf 1022421581366280248) (lf 15101272273) (lf 15101272273))) (node (node (lf 25840603766799) (lf 3506539) (lf 7674701306558673305632) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 918829986595848220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416069) (lf 8486421110491804434490) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 7969687071156861091852) (lf 1958125) (lf 1958125))) (node (node (lf 98966248267908) (lf 125353386082332) (lf 8117459212916736180292) (lf 98966248267908)) (node (lf 33538661720085) (lf 1144037459110920220) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300559) (lf 1144039658134208596) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859795) (lf 7231817309306648477710) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454295) (lf 837768495797583924) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399583387) (lf 1144052852273938462) (lf 103916399583387) (lf 103916399583387)) (node (lf 14430036119) (lf 1022438071625023508) (lf 14430036119) (lf 14430036119)) (node (lf 3195157) (lf 6494001592850987663380) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1106053) (lf 3457357) (lf 7010510430214329516058) (lf 1106053)) (node (lf 12416524455) (lf 1035951066443415557) (lf 12416524455) (lf 12416524455)) (node (lf 4094042145) (lf 9371783757939645825076) (lf 4094042145) (lf 4094042145)) (node (lf 59930430971941) (lf 1044959920871243838) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1187857) (lf 3416479) (lf 8117360116132747804708) (lf 1187857)) (node (lf 97318524510351) (lf 1026919677798285340) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 8486466146488078221370) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 7010501415318493364236) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 98965106622494) (lf 3825410071) (lf 3825410071)) (node (lf 828761849185206420) (lf 1008901980485435422) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12396576851988690042896) (lf 9371981942711529554020) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15638143161) (lf 6789149494732342476814) (lf 15638143161) (lf 15638143161))) (node (node (lf 2214846481) (lf 1008906381015384118) (lf 2214846481) (lf 2214846481)) (node (lf 68723570860085) (lf 9371783753541599313964) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810635) (lf 1022405086678351898) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 8117423157731438084116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138699) (lf 3408215) (lf 8117504225823265783834) (lf 1138699)) (node (lf 11745452195) (lf 1135033558995271782) (lf 11745452195) (lf 11745452195)) (node (lf 8338874188302428700867) (lf 9298185932829023305780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427989127207) (lf 5682236762817187397644) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879456909) (lf 138547525812229) (lf 8117414165925346115632) (lf 11879456909)) (node (lf 1450033) (lf 1035930175722176540) (lf 1450033) (lf 1450033)) (node (lf 51132458639373) (lf 963882476215369804) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735119) (lf 7231979437793722482700) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563942553) (lf 139646903238686) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091751) (lf 102260219002910) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933443) (lf 1022425976460066828) (lf 5704933443) (lf 5704933443)) (node (lf 2089087) (lf 5682272796012252938260) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 1144016568860000314) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021037) (lf 9371909854331165917228) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718556749) (lf 882793496149786656) (lf 68725718556749) (lf 68725718556749)) (node (lf 3375405) (lf 7969687076654419230742) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286739) (lf 3522861) (lf 6789122477532624715798) (lf 286739)) (node (lf 1351717) (lf 1008918475643289676) (lf 1351717) (lf 1351717)) (node (lf 138551150198956) (lf 8486529189186280128556) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980386013) (lf 1044959918857977888) (lf 16980386013) (lf 16980386013))) (node (node (lf 5033385995) (lf 3211609) (lf 7010501426313609642016) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 1144052852743716988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 97926681115941660810297348) (lf 8264979114614571089974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 8117206980551277395980) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7674638256168252850316) (lf 94560953008133) (lf 7674728336952530599984) (lf 7674638256168252850316)) (node (lf 97318524526761) (lf 963882476215304220) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114897932) (lf 8265105227498765598796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958095) (lf 8117504218126684389388) (lf 1958095) (lf 1958095))) (node (node (lf 12550627475) (lf 819749699107340332) (lf 12550627475) (lf 12550627475)) (node (lf 100617327796375) (lf 1144016568389681182) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972369477) (lf 1022399588314824718) (lf 48933972369477) (lf 48933972369477)) (node (lf 1040481) (lf 8117243013746342936596) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1597587) (lf 3473719) (lf 7969822184643240591382) (lf 1597587)) (node (lf 1368103) (lf 1144027563976278094) (lf 1368103) (lf 1368103)) (node (lf 69823216705591) (lf 8412553062806469427246) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321753) (lf 1022435873809694758) (lf 6510321753) (lf 6510321753))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 8117396142730743578656) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 918828887084204060) (lf 97318390243469) (lf 97318390243469)) (node (lf 127007486173379) (lf 9371909859828724056118) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241481) (lf 6124994649384040972300) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220629) (lf 113254932381701) (lf 7969930291925018607676) (lf 1220629)) (node (lf 12550856883) (lf 126450682986524) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898132620) (lf 9371954909019137376334) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857723101360) (lf 7231799294908138962958) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 33537319477261) (lf 95666437783598) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 1135024762163740702) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 1022405086275698708) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 6789122476433113088020) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3522881) (lf 6936696432321592819738) (lf 1171591)) (node (lf 3288670247) (lf 139647037456468) (lf 3288670247) (lf 3288670247)) (node (lf 139650796011694) (lf 9371909855430677545006) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709890896033) (lf 1022424880169648188) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81605370651179753903570950) (lf 3391859) (lf 7969876233336327274528) (lf 81605370651179753903570950)) (node (lf 34637904994347) (lf 1026916379263352860) (lf 34637904994347) (lf 34637904994347)) (node (lf 7047159881) (lf 8412643141396086767674) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 6493974566855176880140) (lf 1958091) (lf 1958091))) (node (node (lf 84023517546404981246148614) (lf 138546786828295) (lf 8560280150977884684358) (lf 84023517546404981246148614)) (node (lf 103916265447603) (lf 1144040757645852700) (lf 103916265447603) (lf 103916265447603)) (node (lf 13893198023) (lf 8486529212276024311894) (lf 13893198023) (lf 13893198023)) (node (lf 8389566549) (lf 6125039686479826386958) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121423) (lf 1026919680013271092) (lf 34636831121423) (lf 34636831121423)) (node (lf 855787295844221082) (lf 8264952087519248678956) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103971162662587912732344344) (lf 1022408384944848918) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211543) (lf 7010555462912068419604) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187973) (lf 3490127) (lf 7010609509406131847194) (lf 1187973)) (node (lf 12416589993) (lf 1144037459580928096) (lf 12416589993) (lf 12416589993)) (node (lf 466977) (lf 9371864822732938641460) (lf 466977) (lf 466977)) (node (lf 107598678076773038304280612) (lf 1044959921273897028) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731789) (lf 3359103) (lf 7231916401692590342182) (lf 2214731789)) (node (lf 131403519221903) (lf 918834384642424860) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695947) (lf 9371954898024021098554) (lf 1695947) (lf 1695947)) (node (lf 1941677) (lf 8117315066942334484492) (lf 1941677) (lf 1941677))) (node (node (lf 3825475609) (lf 8926167070) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930791) (lf 918833285130780702) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027448521) (lf 1022398488668962828) (lf 14027448521) (lf 14027448521)) (node (lf 15571026104) (lf 7010591488410552565774) (lf 15571026104) (lf 15571026104))) (node (node (lf 6509830169) (lf 1144014369836744758) (lf 6509830169) (lf 6509830169)) (node (lf 4094074909) (lf 9371864818334892130348) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 1022421579353014298) (lf 1728667) (lf 1728667)) (node (lf 3522847) (lf 8117504222524730900500) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 7305631311597431685142) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1135019264605519877) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341815) (lf 9372080991117006307372) (lf 4228341815) (lf 4228341815)) (node (lf 1843415) (lf 1022421580024102948) (lf 1843415) (lf 1843415))) (node (node (lf 13624254603) (lf 3318163) (lf 6936723457217891975200) (lf 13624254603)) (node (lf 33538393350157) (lf 100059182252060) (lf 33538393350157) (lf 33538393350157)) (node (lf 1026930679425286276) (lf 918834385179476022) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071984270166999206) (lf 6493920523659648335884) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5570207763) (lf 95666571690012) (lf 8560280138883256778800) (lf 5570207763)) (node (lf 11879702673) (lf 1135019264605519900) (lf 11879702673) (lf 11879702673)) (node (lf 112713566560397) (lf 9298167931624653324364) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 5903624714399380570126) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888236557) (lf 963864887183458348) (lf 18143888236557) (lf 18143888236557)) (node (lf 828762948696850582) (lf 1135019264605519902) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133264076821) (lf 1022407284896333838) (lf 51133264076821) (lf 51133264076821)) (node (lf 3195139) (lf 6789095454835348815892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3309881) (lf 8560136009401529499670) (lf 106501)) (node (lf 88858040197222780681601030) (lf 117656804573268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638307647519) (lf 918829987132964910) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332287299617) (lf 1022421580829409328) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552835723) (lf 3539303) (lf 7305757417884556427296) (lf 112711552835723)) (node (lf 130304007577741) (lf 1008900880973791260) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489772093574) (lf 8486529194683838267446) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 6125012663782550487052) (lf 909421) (lf 909421))) (node (node (lf 83418980840614172431630340) (lf 8926167068) (lf 7305793463174249873470) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 1026938369496236060) (lf 12550824083) (lf 12550824083)) (node (lf 44535523106831) (lf 1135024762163740756) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 8117243010447808053262) (lf 958547) (lf 958547))) (node (node (lf 51129237020685) (lf 1135002771930857477) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 1135030259721961502) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12618104419007622332438) (lf 1022418280415428628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326221) (lf 7305631310497920057364) (lf 3326221) (lf 3326221)))) (node (node (node (lf 139271) (lf 3342661) (lf 7674566195271317061658) (lf 139271)) (node (lf 3825541157) (lf 1135024762163740677) (lf 3825541157) (lf 3825541157)) (node (lf 4228325425) (lf 9372080992216517935150) (lf 4228325425) (lf 4228325425)) (node (lf 827491) (lf 1022438074309378108) (lf 827491) (lf 827491))) (node (node (lf 113811198713999) (lf 3539315) (lf 8117504229121800667168) (lf 113811198713999)) (node (lf 34637770711055) (lf 819754091852234780) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012103) (lf 963872580610719802) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 7305631306099873546252) (lf 1663147) (lf 1663147))) (node (node (lf 963853893275631750) (lf 139646432673799) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995733) (lf 1026915279751708702) (lf 103915996995733) (lf 103915996995733)) (node (lf 131405532684431) (lf 9372081014206750490710) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852433461) (lf 7010483402019495477262) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636696838159) (lf 1144013270325116980) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 8412535047308448284716) (lf 1548349) (lf 1548349)) (node (lf 15101272279) (lf 1022420479572934678) (lf 15101272279) (lf 15101272279)) (node (lf 3244315) (lf 7231970434992514236436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1253521) (lf 3342673) (lf 7231979445490303877146) (lf 1253521)) (node (lf 3154485291) (lf 1035953267681312868) (lf 3154485291) (lf 3154485291)) (node (lf 5570650179) (lf 1135006070466052148) (lf 5570650179) (lf 5570650179)) (node (lf 130307766132933) (lf 1022435876628267088) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5436088337) (lf 3473791) (lf 8560118003799113007142) (lf 5436088337)) (node (lf 131404458745999) (lf 1144014369366392860) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 9298194943326812946490) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 8117360102938608271372) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780631) (lf 125353251864606) (lf 10805780631) (lf 10805780631)) (node (lf 34638307581975) (lf 837769590141796382) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101206733) (lf 1022407284762116108) (lf 15101206733) (lf 15101206733)) (node (lf 2072701) (lf 7674701296663068655630) (lf 2072701) (lf 2072701))) (node (node (lf 123156108083344) (lf 1008908580038639674) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107741) (lf 1008900880974118956) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1022407286104293408) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 6493947550754970746902) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 8560009908611962896406) (lf 1138823)) (node (lf 125905692598437) (lf 113255335444485) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 17114603735) (lf 1044959919126413348) (lf 17114603735) (lf 17114603735))) (node (node (lf 11476885643) (lf 3514795) (lf 6936768493214165762080) (lf 11476885643)) (node (lf 90673421238057828838834188) (lf 5637390364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834058006599) (lf 9371864823832450269238) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498665) (lf 7231790286609372577804) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013707411) (lf 100064484048924) (lf 7305793459875714990136) (lf 12013707411)) (node (lf 1466419) (lf 1008919572671741980) (lf 1466419) (lf 1466419)) (node (lf 121510062301325) (lf 9298194953222417596492) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040730801) (lf 7010429358823966933006) (lf 16040730801) (lf 16040730801))) (node (node (lf 33537051025429) (lf 1135001672419213317) (lf 33537051025429) (lf 33537051025429)) (node (lf 3825655861) (lf 1135020364117164062) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 1022420479036063758) (lf 64327135043605) (lf 64327135043605)) (node (lf 3514795) (lf 7305604288900155785236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3473723) (lf 8117423158830949711894) (lf 1155205)) (node (lf 100617059360931) (lf 125353251864660) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015911309487) (lf 927837186387722286) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305049) (lf 1022435874480783408) (lf 15101305049) (lf 15101305049))) (node (node (lf 918828891447050372) (lf 3359083) (lf 8560136014899087638560) (lf 918828891447050372)) (node (lf 130304812884109) (lf 810743593928343580) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436416071) (lf 918836584202731578) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 7010456379322219577356) (lf 811051) (lf 811051))) (node (node (lf 83572884127876) (lf 123154228576284) (lf 7969930293024530235454) (lf 83572884127876)) (node (lf 33538930286629) (lf 1026943867054456860) (lf 33538930286629) (lf 33538930286629)) (node (lf 12322920480632667160590) (lf 1135030259721961556) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811059) (lf 6789095451536813932558) (lf 811059) (lf 811059))) (node (node (lf 85837127663781805736280076) (lf 1144009971319816199) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105016045559963) (lf 1144039658134208542) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384919) (lf 1022425976996937748) (lf 14564384919) (lf 14564384919)) (node (lf 3260687) (lf 8560009907512451268628) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335897) (lf 3342663) (lf 6936714446720102334490) (lf 335897)) (node (lf 7046897705) (lf 1144031962157006934) (lf 7046897705) (lf 7046897705)) (node (lf 4094107697) (lf 9371765743541136310324) (lf 4094107697) (lf 4094107697)) (node (lf 1859779) (lf 972881979761164350) (lf 1859779) (lf 1859779))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7010510435711887654948) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 98961684070428) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564335817) (lf 1144016568389894202) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 8560009903114404757516) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 95666437472286) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 837765192095219742) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750412365) (lf 9371981940512506298464) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798679) (lf 7969714093854136991758) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 927841587856785462) (lf 1318945) (lf 1318945)) (node (lf 8389107771) (lf 8264979109117012951084) (lf 8389107771) (lf 8389107771)) (node (lf 15101272217) (lf 1022431474689376278) (lf 15101272217) (lf 15101272217)) (node (lf 3473693) (lf 8560136008302017871892) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1646745) (lf 3473749) (lf 8117450182627737239578) (lf 1646745)) (node (lf 11611234467) (lf 1144039658738401380) (lf 11611234467) (lf 11611234467)) (node (lf 13624729795) (lf 8486511179185817124916) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 1044959922616074328) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11879456911) (lf 3277185) (lf 6936804530807277813808) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 963872580610506780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132727140421) (lf 7896134317226884448332) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735143) (lf 7305757406889440149516) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 138547391594526) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091763) (lf 1144014369366392862) (lf 105015777091763) (lf 105015777091763)) (node (lf 8265082710607389065360) (lf 1022420478901846028) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980476092) (lf 8117450176030667472910) (lf 16980476092) (lf 16980476092))) (node (node (lf 123156108083344) (lf 1035930177937129530) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570745373) (lf 8265105209906579554348) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057741) (lf 1022420480244023328) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227943) (lf 7231817313704694988822) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3522869) (lf 8117360108436166410262) (lf 1204363)) (node (lf 8412490009117514285188) (lf 1035941170838618117) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 7600896323561772761134) (lf 8523341871) (lf 8523341871)) (node (lf 2089167) (lf 1022421580158320678) (lf 2089167) (lf 2089167))) (node (node (lf 42333143932939) (lf 3457381) (lf 6936804522011184791584) (lf 42333143932939)) (node (lf 103915460059301) (lf 138546786844700) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217785703672605851654) (lf 1135007169977679926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 8117234002149041668108) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161207443) (lf 102263641554972) (lf 7969876248729490063420) (lf 14161207443)) (node (lf 12282405043) (lf 1144027563506122780) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629901) (lf 1135020364117213262) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638077617) (lf 6493929531958414721038) (lf 15638077617) (lf 15638077617))) (node (node (lf 51131384569883) (lf 810743599364210734) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416639129) (lf 138546787287070) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726246480931749908) (lf 1022431474152505358) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211529) (lf 8559982885914686996500) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3375425) (lf 6051252716781923729434) (lf 122887)) (node (lf 8486322021408760414342) (lf 138547525812308) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015844192430) (lf 9371873826633658515502) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101272225) (lf 1022424879901212728) (lf 15101272225) (lf 15101272225))) (node (node (lf 43432789811215) (lf 3539307) (lf 7969849211738563002400) (lf 43432789811215)) (node (lf 8707709976289488486540) (lf 927837185984806940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286981) (lf 9298077849736501100602) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 8117261023746805940236) (lf 1941731) (lf 1941731))) (node (node (lf 1237015) (lf 126450682527749) (lf 8117504248913009967172) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1035953265466703900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448519) (lf 1135033558256894036) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 7305604285601620901902) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454287) (lf 918833288956182580) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911276715) (lf 8264925065921484406828) (lf 105015911276715) (lf 105015911276715)) (node (lf 972895731106496662) (lf 1044959918052671508) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227925) (lf 6789149498030877360148) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3490125) (lf 8117315074638915878938) (lf 1187975)) (node (lf 15637749927) (lf 1035951068523839584) (lf 15637749927) (lf 15637749927)) (node (lf 499761) (lf 918833285667848244) (lf 499761) (lf 499761)) (node (lf 57731139018789) (lf 1022425980218163268) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140973581) (lf 3441021) (lf 6936804524210208047140) (lf 1140973581)) (node (lf 105015240155303) (lf 1035926877187244060) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302231115) (lf 9298122885732774887482) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 6494001588452941152268) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893719) (lf 100064484048926) (lf 5972893719) (lf 5972893719)) (node (lf 846776247694688404) (lf 1035923578652311582) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12396644407632502259728) (lf 9372081021903331885156) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1900760) (lf 8117315068041846112270) (lf 1900760) (lf 1900760))) (node (node (lf 6509830175) (lf 1008906381149601846) (lf 6509830175) (lf 6509830175)) (node (lf 33539064438813) (lf 918828887621337132) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810587) (lf 1022408385213284378) (lf 1810587) (lf 1810587)) (node (lf 3408159) (lf 8560145015501272629268) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006739467) (lf 3424599) (lf 8117540254620284813338) (lf 1006739467)) (node (lf 12550791339) (lf 1144040757645852677) (lf 12550791339) (lf 12550791339)) (node (lf 1613893) (lf 9371972909123995729972) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 5903597691702104670220) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940557) (lf 138547391594503) (lf 7231979457584931782704) (lf 14026940557)) (node (lf 3288719405) (lf 1135009369000722460) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947140) (lf 1008918473160163404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 8117423153333391573004) (lf 8523735087) (lf 8523735087))) (node (node (lf 14564139161) (lf 139647037456414) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 963872580610506782) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704933395) (lf 1022431474018287628) (lf 5704933395) (lf 5704933395)) (node (lf 14093884496544902529086) (lf 5903633724897170210836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013838499) (lf 1144016568994218042) (lf 12013838499) (lf 12013838499)) (node (lf 139100905971885) (lf 8412724198492798189612) (lf 139100905971885) (lf 139100905971885)) (node (lf 51132995575837) (lf 1022425977802244128) (lf 51132995575837) (lf 51132995575837)) (node (lf 3391789) (lf 8117261029244364079126) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p35843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf4531897703ea077c95789e3029a40040a0861d14a14abe2068395087210f41cd89f91362272c3b6827306360f4423583ab202f45dc41f5001807600f480b900d0cbe400243fc26f05a1218e4318a230e0e1c842b492ae90c71e1c53186fd0ed6218c381870914f626c43a8841f0efe23b4469887f0ebe173c95992b690c71e1c53186fd0e4215542b78a1109be4ad4298886311a621fc3af92b78b82173c5288a3d0ea6476295ac4950ebe1a342e78a7b2567126c52852ad8ca64ab2958c8a911a6218a957c78714c54ab63528674a5571e2453352a99186227a3d0c8d10f42016a92ac55f24aa016a953c89d11a6237a952c17100f54a8e16f823ca5430e7c03d529f8f0a2ec2932d26724ca1d8a94ec8850f8b23543e2529b8bae01ea932c17b24c94a663c28d04a52f1be43ac9229114e0db4463c8dd118e1cea4ebc52f13ad49d60f592750f914a56945812d110e4a4e46b87bca5231e14947c78914d14a363c28d38a51712fc2e6528980b6029c943d2690f3d4a160858144a38f05cc0a647a9a38e1ea2941c5d7250315d403d527f883e30a293eccf3081e32d2412c8d310492f261f383eb179149ee469927991921cea40cc8dd103122264688888a4ef23543d8527591a21faa939c44305e549be3a886f724de16fa938c7510dee154c937c4950efe47cc340526da47620da935c7570b524784340486990d249a646b87a8a4cf05f4932c10100f5498e26b875ea4c3040c03d525f927a01ea92ec5750e4d496e52c8a5b00f549662e687a380b61e8c4455255a4aa1e8292bc4c302d218bc2e6856111124956468886aa4a70c4c03d525194ea29dc03d524f81f201ea926c17f00f5492e185870905ed49261c9838b023605c40a75203a45a17b436885850b0609ec13b802a8fc71c3c90141d58fc614d431686330b5a075443f88d30fc11f8e431886511a6230c43f87e30b5a18c40ea52478e161e0a915c75b24554916469887ea487225c433524182fe099c082807aa47f212441d523d904e48ee46188aaa3bb1aec8ee8836a4731c04061923785fe0b4a91ac76d063a10941d55233a2ee23628edc76d081e476a918d1f10da1478e32891e2a45f03dc06a522d8d961cf42f6522b82820dd2914c49b0d01489e3718776a2eb17e436f80a522e948960c981a51f25488e05284830a094886474883ea43f3f740d190c0a43b15942a951f589aa01ea8a9d14d0796454c196832f23e9486e3d1805aa29b1b3c14182852299218645c88dd10c120be447882e8f371e6c3fe52198dca1c8290bc7090e4d485645d86baa4271b9c908c4e709d1483e0ec8141018607523c9c79311b5483613f86d0a4170a140c483caa41301cc03b81ee912b1c1c8da47978f2e2252903c11b02a948162e185aa89d31c1c36844e589d2139401546858ca21a12901c43b0f05480621e8782a3ff097c12c8676a3fb195432c823c916f1e6c45b86baa3f71aec16888b911ba202a8fcc25b05be0c528fac4ed23e947de04c818723eb13ac015447b813211ec091802aa3e7479c47651f18cae196401551ef91c22176461885ca3db1bcc8da51df8ca61ba433b48138ca61bb48da47998f32204a8eac76b23bd1e563b5877f11da1e5441288eb0f2620cc139831d23aa0eac22b8370a3d71a0c8f4c80d23cf234c45451e584e60b428aed15d0d75478e24d8684a3c322ac4618880a3bf09bc20f82ff23ab1dfc8ea82d0a3bb230c45d51db863a0eaa8ecc57b0b51407606d80d9012203d407b9099203a06f483051d79186203a8eac80f118623ba8e9c23b0e1a08fa3d1c8c10f45474623884aaa39f00ec12c81fb044147361bf83a4a39704040fb51c98096096c16f823a816700dc15580b2a38f235c3f451c58232045c3a151c386420f128e0c31f071946fe32087268b6316c43a151bd807205dc03d51a38d12133c8d1468b8caa1a2c36851bb83f6087a8dcc04d08ee138425451b7a17612ec86145478a8e11dc25451b584f21b428d9c17f09b646c28d1c04b234546c6025825d00f504d608a8134a35f062c1e191ad8bd21b428d5c11502ee04d28d4d191016a469e13a86f3234b138c36851a3847e00a425651a182f607b28cfc04d099e01ea8cec2b12321466e1af83a4a3330d441d25197a32202d437982baa32b0edc0c5519381f607b28c8c03701651fbe46b87eea317012c8c5518d84b246328c7c17b03e9463602581fb047d462e11f801300f5214646a88508fbf20cc46e87dea31310a406181d2a30f08341f8917aa30b1ba43bb51838ed61d54219877ea303136403d48c58e8e1dac3a9857b0d631ac43b888d90f3620c446283ab0d6e1cea358c6b10d6a1cec1d5917f9192234c41a517d822604ea8b6c76b085a45b48b3877ea2f717fc241874b014a193c336889d0f2a200442d91630d7214128bcc06f0bb145de4748830a2eb155c26f8502a2c71b7c8b1515f8c9e1d3436c915ea2e70c841af51718ca619d28b7c4e30bd945b63b5842d03060f7c13883aea2d7134c3af5169828207428b3c8eb22cb23744195163814a0a5a8b0c31b0755457e106866ca2bb237445c515b864e0cb411f515991d2239a8abc79711e145560528ec8a2a717b43a083caa2a30fac05281b6a29f17c42cc514d8bda160c2c2802a83e7195438682390d2107c60f8806f03e5452e26f849b0a61) (ReplayFast.packedGroup 6 0xec035806d041a272c47f89e323160db4393908906ba0c5c190876313f21db48828831106a23a4469889911222324877820d139623fc4f187590db200dc01e91070cc6426c1468ecca20f17042aa864f0cca1cec31e8a630c6a162451e50ef8c7a4b0a844c999041a272c47f89e30d261d743ac8999041a272c36c803911ce27e43b683d3063a4414418883511d2234c44c88c9147a193c3a586650e7615e42c585870e860d1c7e95017880e0d7a473c067001e017413f82f50da220ee29e80d486db04c43508a7b007a4ab453982d51e8a266410689cb11fe278c3ac86d90e12193c01c803b06da0d74190884313f21db4882883b109223cc455878321122a1a455cf451332278c4fc9105106e230c45d82710eda1c2416d86d109ba1aec37c84e714450db610689cb11fe278c53d8693072a1d74421836d10c71d2c51e4845a26244bc2d390309087103420d8783150d0db64f1820d13961b64327803911ce218c1b690bf1f56164451e436d85fa278c034801100ba0b6c3688977029a13741b689f904e20f4c91a901708d50db63ac8039006e00ec19087e306be1d0c54383cf0af21dac37b846b108a210c46188d3115622ec46486830d761cec145836d1d49239e3ac86d90c9e199444c88e91062239c88290ef13f1441613883d323b543be3f18a8721cf1dac844c6f70efd3d1601b803b061609d415e4ee58e9a193c36c82ff04de0f943338293108f2274469880085ab0b547a28847007600f47724f4580ce003c02e803b12ee034c9668f449dcb218c84447b19dca1ec44cc887f85fe21fa772c9b100ce00dc01d806b05fa0c54168826d04e60b041fc89f89bfb0c641cb837085ab0b544238dfc9b1b1b243934847936200f49568a73006e28f42418a11108e4b1c292484789c24ada16ac9b1256a04c43508a7b0df61a4c01e92ad14e6193c42389e30eb208b416a868305fa0bfc453899911ba20cc3d84847807a4ab45398037007623fc4e5820d13323b9442390ef0e4d211e01e92ad14e637f447f89cb0cc626c495a81310d4229ec37d806b00ba004c11e864f00ce003c17e90e7220a218c42380d31e9d211e4d886fb11fe272c87387430af2019c01c800f00ba4abc0698a871e1e36343a892bd066a211c39d8849119d44169678762a1cf0c5c19389f90eda09cc1e883ab05a6424e8eb88369dcb00f49568a7311fe272c1068999026200dc01d871f057a0b0c13c8ee49f873d2c19d8f0e9dcb23fc2024dfd93624ad4035805d02621a84009823d14f600f49568a73002a01b48f592c91bfa1c9c87387070596288c25591070a5e44126fec9b100ce01ac17e83151dca23fc6fe874d13953b9601c8037007a278c1168fc31dca4b2c8494dfd8d26193c01c803d11fe272c96888631f5a37f485c92af257a0cd41bb8a8710861d0c3a888d30af249e2968c8ff0ec6272c3278037007600f49678317064e27e43b6827307a20eac41888e91132199436b8a110a4a1b3c20282c0a59f01a4008805d0e860e3c2d9814ea59b07644a2517fa2fe1cea964c06b00ba04c43508013047a26c453d803d255a29cc38f90e7045a278c47f89cb0e9a4b22873d09308d2439a964c03d13624ab4539820d13324ad40988693007a4ab4539864f006e00ec38f82bd058609b413c83cf13f21db418d83ab106223a444c86650dae2844963c565256f288c0618976a3d7017401e8067001e218c0698f5091ff00e401d8481863e120216ac6fb0eb208b48f582d490c725140ec89768f7b23a440447b1807200dc01d82bd058609b413c83cf13f21db48ed83ab13c60c5c18d89cb09030e6c1ae413180d2019c43186c50e421d7c098820b8c9207da098c8630ec2195453d803d255a29cc47f8069007200dc016803b00d6082c70b8def1ade36a470886970d2a039c0b081a100b61e7c46b87bd08aa4b247078131025a0ccc08591cd1b89082e43187610d8a1c84391865514f600f49568a7311fe01a40338039006e01ac0368481058a0c2c4cc820d0416272c1cd918b258e4adc3d8865f1b0a381c6df92cb83422512964c8630d8a1c8401e92ad14e6120c508856f25874b0c53147b18caa00e401b802d00ba005401e806d1af637ec6da8e671c4201fc0b086950cfe016c72f879d0956235429687b101914b1e963865f1c0e368422a82e31cb94b1e6fd8d9b08aa0b8c7294481a592120451e52c383be25da240c65514f601ac02e8013047a4b0c47f8481258d4b26033806b05120c52961c697251309147144481a56e00e401b802d25121204241865f1b0a381c6df816103424b0a944c039006e00b401e8d7b1bf636d4733807f02c2068434a9288a50f4a1c02d52c78caa29ec033800f00ba4b1c241865f142236842b280d6a58f01ac02e8655002608f4033800f007a366c7338e2101ae19fc2a08e5ea58b0b7417183cca587016c94380aca5831c1c2b48720a57f01a403381eca57b0cec19e846aa5771c2413f843705f54ae6033806b06294ade01b803d01c2037c766865f1dad4ad6206841f150e4ace3828782a48f00dc01d872321df1b2415e50ed807200dc01e8ea10cbe3a5a86ad2470b6a0df43b350a9807600f486a90ef0cbe43b2851c7030d1d400601d803d210642a432f90a290c700f49568a7300d2019c008805d10c62a1c382875f0ec21c8c39087830c7a)) (q (ReplayFast.packedGroup 6 0xe44ee891712be18640ec89d501863f0a770c05d00d6004c11d89e7136a25345408397045a3b827ddc6a121453b8601c80371f7e42340d08ee09f73416c7df818d21193bee14d86d085ab4afc098803d255a0b5477d8f5b8f0a29d2780c8ab044e0bf41684efb8c263b763c48a5885ab04c4199806700d60b5418a88ab1dba100c3c2806700d60c5436a864f00763bec1f9820d210a11a486c4efb8026003c1438769133626244c089950e0a0f5c139831b08221bec36883ab09ba477276ec7b10f0a203a464c7070ad21c9a455c6a10e061c8a407c06700d60c54199803b136a266c1f482ff041a102c86c47b188724aca16ac1310f0a04c416a87b111564acc4da89fd07d2104440748ab881a04c416a87b10666019c01c80370022003c02e803b07d2203c38280d3235e101482b90851f723d6c4218f94901f1b5432787490ed226d44fe827306360eac41888e91132205c46c866d06861dc42ca8a428f6300dc01d827905821ec43c292b3136a25344078039006e00ec45547b188720edc3c284f3807200dc01d894d207e25f216ac13105aa13cc95987b10d421e1454047b18f0a4acc3d8486591862192279c3e925663b743c289b513fa232420892470d2613ca4d1c41f082a268a464c3e90daa193c3b4803d136a27f420888c909e60a6c32f91189dbb00dc01d832704f20f3415e87850f621c543a185eb23691ec64da894d0f62203e20e897c8f6300e401b87b10cbe3f7c78081a121851ec601c8037007a3f6485c81a11df90b56098833300ce003c02e82d50d423b743d88785101e2a023d8c7850f613b7602e82d50d261034098833300ce003c1f487850f6213cc407c0d3080a0fa401c80370022003c0c5880f1f223ea478a8e93031e3e52407c011001e062c1f4803710c61e24407486390863b240ca9046908706340d08eb4901f184c49b44f38daa193c3a48769006e00f44fe8863136a09cc18d83ab09ba20c4474889911b219943b885ef09e614a450947b1806e00ec13c8439057a0b044be8715076e46d44a681d90f6200e401b8e8b1f1206742ee8fb48f6304a45214539807200dc01e8fad1d9a065482542d582620b543d8865f248e0bf420683330ed2019c03683e9101e14e477d480f806e00ec13c843905820edc3c2894d150225f476e884321451ec692382fd081a1da4033806d07d21ec47dd853985361e143c485390e0a1c84368853b0c26297c2bb868d214643548dc453993fa2a044da827306360eac381868d21461a2c41b87210a72089c4618a27101e1c041684fbb807200dc01e90ad1dea3f3c23381a122220df485189408f6300dc01d827908720b041db87850f613e560df89028f632a044a6897d21461ec4421c1d906fa0cec80042d582620b54421813106660fa42028efa919300dc01e886309ba1b443838717144e14944644efb80d200e401b802d007600f403582c1216e448c7eb8efb0d92119c0b081a10f121c8488a91cd205e042c772912b0c7a24da772c5912529210e21c88429dbb00e48768fb7031e3e7a421c7850072290c4be894d025207647db42d58262197c16a806b00ba004c33d823d02620fa442183330809232626f8a1290c727f44da827306360eac37d91dc908719ec01b805d002a00ec01e806d058243c4364867f0e42447429f84aa85ab197c21c82d48f6300e401e90ed1f5a063c7ca42d58f0a00e401e897d129a290c0ec81291f5904c616a86c50e7e04c43508a7b0d2600f49568a730c9e00e401d87b11e8a266443189e30eb2210c45d89cb06ba1d7451e85871dba27e22c3c74b0db2193c3b69105063a20c441a88e911a6226446486650e76162c2c38dba9dbb278c39e80690022017495f87e3150e25144bb814d0ed607646e1926f0282294245dc20d2135218e4cc803b11fe272c10683e5081638323d8c2d502621a8453d8693007a4ab4539864f00ba004c03589b1047a4ad43d889cb1176218c4cc8a23841a3b92431c9b10df61b2c36686930c9e00dc01d803d057a0b0438f83cf0a4a284427a89f9257e251443188a89177272c034806b13c60e9411683971c3522a601c80371b6635e40d08df889eb1b5c3a6864f0eda09cc18d83ab106220dc47488c3113222ec33286bb09ea13c46bf486393621b143658067001e017421c8a8712ee034c4a2876b24e2076451180c31b1520ee32291ca906708b41cb90ea8f6326c437d88ff13c61d641168683114e22a446e88d3106620343d8436da47a37f216ad2bf05aa1c241b6883b13c6218c01c80370076251442188ab9f76421c0d08edc90c700f49568a7302621a4c16a8f4513320db441d89e300ce01ac03486a100da462c36c87090c9e22ac39388e713f2441441888e91132218c33348ab807a4ab453981310d260b547a2899906da20ec4f1909b13961b643508a7b0c9e25dc4558039006e00ec190835f076e251481fc1d91d873b0c7d08195207d426e36c864f0e9a0f9418c83970cce0cfc44fc89f1186207241dc36d05aa3d143848131007a4ab45398067001e017484d82fd0e4e43bc13f84370da220ec17b50ef933200ec4fc83d311fe100c2349084a137266436c86930c9e23fc4e5874d07ca199c44e88d310020a4c136827113f24226193843708160f121b6c2d51e8a266438481310d4229ec349803d255a29cc03480670072) (q (ReplayFast.packedGroup 6 0x5264208393071649240a48989873a01ea4c1c6ad073a1d82473c0630036088246dcecb1f5606bc86048418092012c1c948339e6239fc0ca8f0e90633d4480681c920952026829901503923d623cdcfe120ee065478145eb8bd607640ef8b3a8bd72ebc0f28a9e8ad71c1c2b287268acf1c1c2b5872689e71c1c35585670e410b5632886fb0eb208b434141d78f3620c2098c64f1132205c333833f0d2601761ca8760805b19547dd401582621e1401681311e8a13cc02e8789002901761f683d713110056098802d1e8a13cc16a8fdf11fe075c95985eb10120044034805d029a005403688410e7e20cc309861f0c3a297c2548a191492126c0a084072055210601c803b202d2026309896a8bd7184c4ee41d78ed200f495689fd14ea266c4f383d70daa1d14882883111d223643b887890bde299c0eb8a130bfa290a279c2d5005a04c43f1878504fe202438489cf09e609fc19083cd129a23fc4f3806900ce25f40f6841911521b442f5874289e73efc4a6803b064200e41ae8395007a4ab453a87450daa23fc7a2899b0e121da40348067006e01ac036840d257e0edc4be84f303b21e2453389830bde1dc446d88dd108211ac17e828d11561c9c6b6918b11cd260e01b81d71426180c0528ed485ab04c4199802d1e8a0b5420183e900d20ccc03589bb074a1e243c28f45007a4ab4008805d130605344c789c1041a278452c896f072e185c810814114992706034833300d60e94033803b21be119c0f69084931f0044034805d029a261c4c88953072e185c8108141131d260e7a2803d255a260c53a49bb9e8a1c2401e92ad24023d6c4c1c3e90e921da436a878513fa266c4c1831b041a09c42288453067e0a4c4d0c81d1007230c401498393fa266c18d820d04e20eac41888e90ffa205c1498465067d0b5616a802d026200f495687e31eb600b43f181311e8a1e14034833300d60e944f3899b1176256e349876090671c24350868f05be22aa16ac02d04fe0ccc7a2908883af00dc01e856f0a5500b6098803d255a0b5401681d70caa20cc21f92b30f0a2702419c8ff0f0a3f7a0ebc13103ae1e144ad89b483af0b54016833302620fa420286c50d9a019c01c8037007600f40358e471b620b047eb83150e4638b43ae82ff1c9a16444c6402d85aa1b3432a8131007a4ab401c80371066260c3c281d725664afc404802d133e255c7df83b7121a25ce0ec8da71ada22e60ca8ddc901300dc01d83cf07da3efc45c402d8caa26ec02e806b23fa00e4016880914da0edc1168dab1be2377c0c6893a805b0044034805d029a01ac8fe865500ce00e401b802d007600f44dd8809076e268411689c912e60fe418a899512820bfc0ec8df2934336ac6b88e211c1237c46e38ddf0f12197c0ad81a108ce04447728e291c361d7471348098caa38747df822d1391075e76f81d71011260e47f87b10f0a273a45cc2c1130520ce16a813111721e14034833300d60e943b086930ec6195401e92ad207e3b844d08069066601ac1d28763007a4ab432a8833256640fc1f48fd7076e01748fe89d4a07f01a403390018c7e07d24eac00f00ce0174069803d255a20cc034833300d60e944ea4fd7807200ec6d88e0d067638ea45cc13105aa1ec43c2897d257e290c01c894d03b204a46d342d582620b5445c4fbf807200ec8b948b98f0a22e402e806b0026400411d8fbb007a4ab47e189c09dbb1e2449b49c180ba01ac009823b007600f44f389b514ea2a0422089fd082e193c37d8759045a43cc86b83d704e6197c8ed926d0d0522e602e806b0026400411d8fbb00d2019c45c81d71fae202601c803b13ce26d44e78a81082e0c8437d822d06be0d741e783f9072a266c13782ff05a211ac9108808917301740358013200208ec7dd8edf256622e44adc6131f7d22e6008806900ba0534382806b002608ec7dd803d255a019c01c803b1376256c190835f07f20ed418a86d10e4613743498613138222e476e49c18f12297a45cc6d50c9e1da437d8759045a1a0c45388dd11721aec3c4826f1321256e4e4895b045a40fc80187890282270c30b89c0a07f256c0ec89129377019c01c8037007601ac4dd895f06420d7c1fc83b7062a261c48b82ff03b240be8218fa5032a3b1a76fc05d00d6004c11d8067007200dc01d89e7136a273c5408321045a0d7c1fc83151336253417f8edf1f7a0684845500191fe3f7e4e7880f8c261e244e142d582621e1402e806b00260b5411d8fbb007a4ab40348067101e20cc7ebc61303e920ce034833300d60e9402e80130476279c4da8a751502105c18c83970c9e1bec3ac822d21520dc434988290d062124457480f80ba01ac00982d504763eec0348333074a203c7e189e7088226d4540841710653f0e21f92b29f7f1e244d44fb984e6476a7cac27322c13d768208ec5032a3e8a407c05d00d6004c16a823b1f7601a419983a5026200f495680670022003c7708315101e1c1495987230d26034c8d789d5134326b44d088bb1301203e4078a749dc301740358013047601a403380370022003c01d827905823b8495983b7029a034c4ea89a1121a255c1cb8f9493ab0044034805d029a27541cb8f5d128225cc7cac1d91d87401c7a581c92089275601c80370076245c4af81d90f1227547614f5d80720e5c116908d1f72416c7ca8f5c93ab) (ReplayFast.packedGroup 6 0x4b66061870105a54b5e0de81c120693b7e06187011dbd22f645e85aaa40b05043ad857b24094b5618e83aca5a705cc0a9481f903e1cea968c25d04814b3e038807503dd4b363878782a46306240c383c324614b2e0c183ac85670acc36852c982de0532963c21b0dda19e2961c3fb0ef54afe13883aea57b1c4436852b78af6166295ac3b708854abe1908742a55b0f2c13f8446a547024c06d529b84f2470a94bc08d23214a5610982baa50b1f640db52838e8649e623a848aa4e3176c3a1526f8e1a1a32936c1ff043921e609483f50b3e1dc443c88e2a4d703e417b51ab88e212a243bc6d70b861d2c2bd85f10906166427f885d10ed22f644188bc8c17182c8d5525787ea1dc2925c6e90ee9492626684cf0ebd491e86a85528d4f1e4c43e46758d4e19d2917c09101a548a63b084db0ec5488608d81710299485601384aaa41f099c1d252078f3e1fec11751ff85ee0be413e823ea3fb05dc09c51eb84fe0f128eed04d0b4e41428eac20d0261474e04880daa30f1b5c8c351d18bae1d8a8e6c6dd0ee1453e24185c30af61d2c8a751c7828e1f143c851bb8c0e1dd28d5c6ef0ee946a604880d4a34721e445048d18aae23428ccc0f901b1465e37786090ee9462e1308224a30f120c332517d8daa1dc28bdc0f701b14586137889ca2b711c4256478d8f1a1e42098c74d0261455e3289296a2971dac93750d7808a435a897c419241d1e5621587948d631da435850d5808e4352815c30920553c0e3298f02a0b7194493550578ae64a0a7cac8412491272601b91a891d300dc8cb46758ca619d246ec0ef24ad235e3ab922891ab1bfc8ea48d38dbe45ea468c6f92295233e285905a919b194482b48cb834a2722421c1a31085230e3b68f949183010494248bf80964a8a45ac1712399229613191989137022c8ca43af8eda0eba332c64f0cc904ae018812a8d031944340421180660842107c033041d121601a8484890f00d424340ab805e02aa053c02f014d02a601780a8815b00bc05641478082051a0a2c0410289050e0208142825f00c409740c5807e0312064c03f0191031e01f80c6819700fc0654231808608c2119c043046508be021822e846b010c11a412d806204b224fc045093d128602284a0893b011424e44a3808a128a341c6510d051ffe46e87fe8fa723743e9487391ba21ca44bc8dd113521ee47488a490db23a443d482191d220823eec8e90fb92136460884c8ff323043fc47f191821fc23d6c8c10f591ede46087b69093230443647f791a21fda3e4c8d10f911efe46887be90532124414481f9092207a403c849100d1f9e42487e68fb721243ed4883912e220a43cc89710f1217e44b885e8fcb225c3f247d9912e1f6244ec8c32429206e469881a90eb234c43a484f91a6227241ec83d109d22ce41e88b4911b20f4446486f907a21ba42bc83d10ad223e44788b2902b223c40a47fb911e1fea3c7c8d70f1d212e46b884a8f1b23543c647f391aa1fca39dc8cf0e7522f6466873a8f4f232c39d46bb917e1aea3d2c8bd0d75016e3d3805a8f3f1e9402d479d8f3e016a3c8c79d00b500363c8800c8f1f1e3c00643ab8eda0eaa1d6c76d07590ec63b683b08ee31da43b8477f8ed61dfa333c64f0ccd19ae327866a8cd3193c334466d8c9e19b2895c6df230d405e02390169a971b9c6a551278092471a891c047245d428e32a90a28ad71b942b5511d84ea492a88cc04b23a502ce07e80b2a22b194c8ff5111809a4742883c049240d151e0268546a1ef09648dd50f3807246aa878c25f234504d601c81348477012c11d423d809608f211fc04b047d090e0258242895b013425644b1809a12c2255c04d095512a602684a8895f013425742418096090210fc03b043d43be025915a816f00dc05b40b5806e02d2102c659040911f632b847c827700e409d4137807204da06bc04701ad036e02380da8d23195434850ed807245f20a7c049029d0546024815082ab01240aa41538092054a06cc04701b1034e02380d281ab011c06a40b9806e02e209cc03902710536024814c827b00e409e46778ca619da347c6550d1d1a3632a868c843b00ec10e422580760892110c03b0441088e01d8222891b00f4246448b807a122a248c03d0921123e01e848e892700f424946798ca619e281fc047207d239e01d88e6a1d71b849564f458dce3d1286fc04b23f9218643086ba8f1b1e3400650d781e2435a86cc63f0bb1435e25b9254a1ab034c04990b7812a1b42856c4ad0cae11e43a150a99d4a3dfc0ca8feaa1371d0c0929088a11b37e43198e54a117422c858862d2165422e3198631224d422636690889dcb059401a8ee4a1131b2c04d91f0a0ef41dc84f8465212d41de233846921ed14ee29d86130aed416e29d86390aed415e37b868290cf1dac37e85330efe455c433503f81f214f480b502b84ea03e407f82f5231a0af280bc09501a93f7e13f843705ed3eee023804b05e908e632a82391f753f5e32986770ec2098c4c74f5b8d4a1d7a7a8c6d9041a0a4a781c6590d9a088415e4d5b8c9e19446ad4ee188ce427276fc4df0aae14ca6a5c3130acd297e3a887531a9526261cf89888ceb45ac33a4a4d93aa192a50cceff1fba068486049e182fa07da4eac5d5253527260c681a11d7d27060b981710ec526ee2e985be931f1d7c3b0817f0749)))) (q (q (ReplayFast.packedGroup 6 0x41429253e38dca15c407d8526a7c303d491753df8e3a1c5c36853dd82022782564cac915972b2c56653cd805a22ac9ed825b27994f6e38186a10e412b26564861d15854f6637193b987f61dda564cac915152b2e9dc93c50f0a2b2a9dcc78715892b26564872ba78a2b2c30993b88e531cac35e8728a7af1b942b7872091af194446b4ac9958a2b243c38acca4e3073c7a64ac98c3e2afc3828ac50b464c34938815502a6009c0128585065e01dc03a816f095208ec0ef86911592126c6ff8742a4e31c149868ab902821c149868ab9158a077c20c81f11b86402c3c48acb0dc61ddc3ba83b324e14f563a085db0bce45341e653d382e2054a9d6c21327594f462f39152a79f098418a53cd820a0c529e5c32707894f2645b87fca78f22743d353c58c0e4efa9e1c66509fe228642f88a0a783124c26a916aa77f1b8c3ba53bd89aa124a9ddc6e10d4a19dc1aa8766a7731e1456653b78f122b2a82dc49b20b54ed618f8742a76709c41d553b183f608ea9d7c43322d14eb6190917306b205dc09b53ab82fa4ea608181f4a74f0e6c8e053a582f21762970c6ed25c10dd616a822d115e20a41ba4385a73e05cc0a791270b660e143a153a38d5a005403d53a1859e08ba9cfc11f023a1d0a9cec08901e6464405a937701a613843888562a73703d40f6412f821604ba295c6bd0d8e1492291c52b0d82148a9ccc51f0a221b429cbc32d05060f2a9cac175026d4e4e33f8230a7231fcc117938f858a034a9c6c02f01d61e429c5c6c30d9e149a9c4c17b01ea47d2056c1a101594e0638c87130da1498e086818d0259129626a84a4902b215c3e643058f3e2054182483d883e104420b8c8c8f5f121441e87aea36f136493146898286001c117466f899e12ba2b1c6f325f514560bd88a48a270c7c1c5450d8de21dea1c8c50d0a321b42108c1650216169c0a3405989661a2484c8391020a42f425b84bd217642e4238848b042242fc02c86370966084485f868921320e4408290bd097a42e426290c3096e42ec23884a501fa149c2da91b8894b19bc24740598d1242641c88105217a12dc85d8211217e016425985b50bb10e463449099072242e426084bd21861c7c85e43918d12426402c803d072242f425b84c52176430c134919e872300f4344909900b212cc252851304d201ec02590910966084485f801d0092402c860848b0a2a18f43ba875d072242841b589db009601241ca836b0722277c2f989e48a27084485f8059096646dc238856309664e02252c211217e016425986430a26124c2ec85770d4a1292344c211217e01642598689218646dc26284c1217a42e4238848b0ac716d42ec856309514e1e0908742a70b07fc11053838256000c053537f822a04da9bcc37b0e851a26108937f217d19ce339848e80b3016485f8211897e42e425c90bb08e2130c85e84c7218612cc108848e894f022c05a42118a7e1a74255405980b212cc0b9817f02f2402c8508fab0ba64e0c9bc90bd096e12f426290bb2172430c8ad84a70d1219ec848836b091e196c3399087067607e410882330fe61fb29bcd38302fe42849bc853f236d4e0e2e984b3270642e426084b5218642ec35084aea707174c9c190bd02fe428425991ab26f246da9c1c4b3096e12f485d91ab21714e06238848a894b12cc86191b70982129424590b8a6f31c7c9bc40c980fe03229bfc75d26fb1194850537ba1424de623290988f9f04440c281450f921f3a9bbc08901e603529bac73f071d4dce04680ff01694dc61308220a6df098c10f536d86320e5c19f536b8202463a8fac03d23e94da6261862f01de49529b3cbd707da33925fdc3d717f54d968bf88c2a6c7091c11a53618b1e04b29afc0f705c643529aec37f02a51a6e3cf888f0d3521e63a4887885a709cc169515b8992456a9adc1f9041d4d66153821ea6af0f441f283e715494d5617180f706292fee1e98bfaa6a70fb41eb83e917894d4601e80370a494d3e1be82df25a14d36214827323121f7c1d7534b86420f2c3668742a69305e409e534784f20f229a2d1c502754d0e05281baa63f0c9c98f5341865e0f2a99fc0fb01714cf60b78152a67703d406c53399042205a99bc0f301714cd637f877ea66707247a7533187f60c843bb86c307954cbe3a78397063204a41a0532d883a030c7a7531388324c4a448c8910c694cae1e6832f02a94ca6128921aa64f1bf4992c7530efd4ba63a392e8a39b0fdc3a391cca6470c9c21c83c6a5e71b5c97947ad8f5a1f02990c31b07a20eb298fc437263b09fc1e6531382821d6c989531b8de20ff43bb531981d6158498bc86901554c5608d814e912321b44485313872e0c641b95311883a09bc96c530f87364c0a986c4390f054c2e3788776a6130c9c3a15307841a1d3433347338e661dfa982c3dd11854c0e18f835aa4031c3c900530187361d8a97fc31f07360d6297ec275057d4bee13a86d0a5f3083419f52f781864bd624d8536a5e7120c33652f1872a1d8a977c3bb0e85139627286d08e7720a439d47998186137c16b87990d754bb643988ea87e71d2436e83f2a5d7022401552578e92495a974c6db0ee14b9e0a0849b0b5d4b960b6814ca5c70c841e552e1843619da96fc22d05a148f691e837087e70fcc3b852dd8ca21d6493d51618e02458296dc2fd25b148d613883e12469) (ReplayFast.packedGroup 6 0x11be32e846e923f194c32c82650441244e3198e409153099415e464d8c9a37ea447cdfb0b22380a34bc54326ed19f66d386311b750c1e1898726810b501418383fd07fe1bc4042464d8c66398227ac6530cae123a237ce010c5a380a0f4c88f0f3d079e32a86570b6a12b2042c6c5010a07940f387610ebe1c8c45493490556369c0f48d6c83cf1b1435681e700ce0c4c78182d581fe1c9a0f3c6530cb21ab411086ab03ca1b1436686550cae0a240f38def00660b54a038727057a37cc3ae80370a2e02d41268e03091a005c0448dfb131201ec6c584bf047e055c01f80e31be20dd6165830485ab0794155871f1ada38043168e032692369c0f4c1950bbe37720f3d3fd282502161e78655010a1a4c35586ad03d20dd417e82ab06260c2c38f81e708de13d456f8acf156e0c7420782d504e6229c8b283aa89eb079c326890d1572504c20784f48c9b0c6c1398411075645dc41f864d0ec60e5433e464d93c213d621f908c88df196432a823d0d2e244c27a894112861934237491392262454326822a8d2f2434487810f0c9b26244e094150ec513d618d869304e6104437d83ab09ea45dc41f864d26ea0e543ae867d88d6197631886331cdd19363658049138247d403d85251245079e32c8655047a247c55d8ad115fa247403d89c106da079c572436d8eb2105c16a822d06d90dd632986590d5a088435586c50d9a195432b8727057a00dc28b80ff016a505c2469413002e022c044940700f61d744c489c1047e0bd430d843f0c3e14fc1ba8af115ea2a4424181df10610dd63c38aef166a2c44595840f090621120f4c6ad0d561a4c36286cd0ca6195432c893b15f62cfc49e8add063607a43938f030a2e03fc05a941728260224a038989047e2bac17a8759081e186c5638375153a050459741e98ca624f432a8b3f12761964189830b00f608f456389c104e610441d5883724760b5457581e7873e4dd2042c3cf0d8a1b3432686530caa0a243b0875f0e421c8c1ca88a9281605fc09e84d705fa0aac189830b131e043c115846f0df6197420888c3106e475c16981e7010a24ec92f41e786c639746c28e071b7e0dfc0f481e703be376c085814300fe1f1c93480a68cbb247c48e941a810b1044042446f9282250c03d422b9226245403d410f921a243c03d40858e9a0c6c34b86950eda09cc37d88c3106e20d48bb91d7103620fc16882d306820cfc2358043045619f401881610cba07a493d889d0f3a043c23780850f1d5076268848ca8170c441358722a80b1bc43ba540186d6370a9fdc03927f5390e70b8dbf0676390a9fec06700d207da9fac177027939e6475916507591e5673c8e07032606943ca8ded1b7e018409a4307860e4fd26ded3f71b0606846de53f7834a06a46b348a9a7ee05ec03381f68f2b39e40c993fc860f0ffc3789401060e22a43ca82ab082a38bc23284691c7a4fdc6fc47958de21b143ca91b728211e56183940107fe1cfc32a86f128165074a028a61108226ac4ef87510dee08b43ca541d915201c41898f02a80b502ca00830711520ffc36686f128265014a0d84151bf2119c71e541b82fe01ec133941aa80b22a432a86590ebe1d8c1358989047a1054a028e1f16722b141168ae8a83308b470f5405882a5012a09d3f7281f27843b148a980ce01a40fb88a8a8170c1c1ff86f106161b143668653057a473c17948a9926e1054454430787fe1b3432986590de2502ca0c830704420c2c15e540b8efa0ff422282ab0d8a1b347dd94130de21df41fe83ff03e2110ca079406860f1b34378940b060e506e13182bca8331df41fe8444a82f03fc2bb54158e7e195432c807502fe08f41c754138de21dd43be83fd07fe0194036807700f248a492491b7116a504c3af85d1027a188436286cb0e7a1cfc2a985df088a049406891f0a8270ffc03c9229116a194c32c8221236e492403986f10eea1df41fe86c50d961cf4366875d0b7e504c2a9844505c6034430480b50579504e3be8620a8231aac390540f8ca619641be839d04420c2c36286cd057a0bd401b80f3131150361318220a8171d8c3b0807104d22784a0354099bea37bc19d8da6a80f501c6fa84651be5501e23384691c5550169fb8df908d238bc1558d79031e06846f390f31b6550061fe86f107fe50045c053f7a7ee463aa01c30b0e4550064f889ef15f21df436281d9084207c46fc844508860c2c4c187270e461aac6f98f0301fe26242328df4a7eb0ff432993f515f233845c081f103b2465c65d93c119a2120c6fd53f5a7ea2cf43298b370caa2ce432b91970c3a187c58493c1165a12c458b8b230906126c72f53f5a7ea060ca008bb10ca6195432b8bab232e187430f8b8d278212c45cd84831cbd50065d88655175a187430f8ba309362e4a86bc52f21ad4ffe13583a4a7fb37b473c81a5035236fc6c293fb822a4fe604591f0a7ef01c408080fb1e054fd61ff83cf0de24fd463d8bb10636104c0ec83ad10721f643ba85ef036a04a469c53f583e20ffc36286f10f061dd420685df1bba0f3c32981d908ce11a45d58b691bc21d3418d9321055620d46b5881b03420d023d1c7a30b8d4fce35e86c305ed4fc6238848e909b213444547e98fd24a4c09553ef84ba08fa9f6c1fb04394fae07e9190a7d30cb414183c4a2e319e41329170a7cf1bcc16053e581fa)) (q (ReplayFast.packedGroup 6 0x46ae26491aaa223132488850f7807643da97ec43927951abe19294f68ac70c2c97e421baa322c8c3578d390e0a547410d8cd12a3e34dc36a8d330ca61b6c67f8b230ac6060c5cd456389c6187c2b18d1d173631040ec934caa3f547c69986d7232e33faa8fc6af1a721b4c3bb95190e0a547c15294b4aa3f1b4c9f3c6a50ced204e35292e0843754643578d390e0a09e4a8f8d370daa1b6c6998cff102654841fc821b258e143c9f35521aa3e1abc69c8d370daa34cc36992b30d4a10e47eb551fa6365462357cb232a321abca8ec3d507de334498d8d368d5f546435786d30d6a1e1469b931b19a21ddc20a83ff18d60c6c1d5923f11e6465c67f86d71a661a9433b82a5115634d43a8877eaa371a94390551997de1b7c67f86dd2a2f465c69b524d84ce4932243c15f08da169c2435515918e208c1b851c986fa4722426c17729491896312884caa27130c0788790aa2303fc05c53fd87a24ff2a87c4cb0a7e12baa86c5a70222051aa85c04102be1e82176c28105da42daa84c0f90a8646a29b0c10d02ca06649b0550784ae05ac3d055058dce1c92a81c0fd29c5540607b922ea9ff119c80454fd81fe145c25353ab8c924eaaa7dc01d091d53e635e86c9057546063bb860c813309a48c040978132025c36854f7864600aaa7ac54329e703e42bb54f18e0e1384a77c6e50da14ff618d88c327fa0d02930c16f24c1213625e858d09ee12164268484a9db0b9ca75c0f721a94ade2fe92b689ff137c27f54e9899612aa17cc17503d90bc617c86c905e1539e2f685810c414ebe21a80c31e2d1f9e9d787e711e6460a28cc519011648b4a4d54dfa9be14828f5c32723d55396a7281d2a62b047c98a85eca9cb1f94478411982ea04dc9bf81190bd9538e0459190a9c3538459185fd16115386301860119fd537e37991910a455376381868ca9b705c41bf814ca9b303540a9861503e902a603f80a8a98f0b3ca6340a981be02a2a6bc2a10da1535603a807103d9534e260921aa9a30e4405a47a98f5202a2a67c4cd00f553360419496909719040f747c3a436222c2e545c98f8604b2243c4871096221c2e454cb8c7607c2a24c0ff289153262a180f901a9531e33f8234a70f18fc0f850d9899a05f42da90d88587150406a412382464e1a15cc2b90d860b0aa62c14729872054250531782fa4c5a3e1c7c3111a1722a60c01f2321213642685c68fd31fa40f554bf89aa123aa5ec0fb232111c623884c9091552ee04080a8a4eb056c0de9275028952e6135807aa96f01fc06f80c6a96b1a943708722a9674e7c0a754b1811203cc05a437786ee1d0aa57c265233d52b64bf897d00f552ae08a9484a953004400c807a866307fc19854a7801e005c03d54a5a38a04da9c1c3490e851ebe93493828013002400184fd0f5e02a2a51d39f291552861a48220869704e41a58742a93f0d4c8fe526382c2498aa4ec35321e5526e046808f0da152562db9494a933135c0b985b70bb119ce26a8672a7db09649f654978a5e031aa30c03128c1127e236867f093d0c1e3738306a92b05cc98a549381e6464298bc03701f601ea2aec4bd01ca13e403f93170ab914f629e85450da1127625a846d093a1214425885291870f4420888c28a9f1b8496045498a92153c36842e785ba0b9c36854918b4e0512a47c10d067604aa055c28d0155523631d81eea91705cc2db814e8ff71fec11953298066057c02084c72651047e2dd811f029d52262a59016a90f046c893548582f204daa41c54d095145e60399178a903188427385eca8ff0084069547d84d6098c33b547b8a9a46a2a3cc5770dca14a28c0c105230151de01a84bf243551d604180c49087210c74481911d25021637880850eed516ea2d81a7032235aaa39c2bb058203f405a54718d9a194c32c9465016a01c407e82210575116622c8e2d08c638ea056c0e70159116622c845d1c5551be04891f0a7f350ec9fc54658d9a5192a36c39b280951ae024804b26e951a6656840f19cd512ea258e0b1c760cf46d7546781c2367aa32c2c126e20afaa23c1590216050a739d4431cce12f47395289a88e4a2470b5463867a4d6aa30d21b0f8204b2a2fc0f328bb0224069545b9bca063c6bb54599c76069c6ba54538d9a1cfc3298659057e0aec9fd9452a8af039ca2ac081014d4dc6329865926e1514e1ad8220a8a305b40898136a89f05d40fb544d86d6314aa25d44b1b620cdc6d4544b86720cec70654498a2e02d2a23c25104963822a22c03500663842a21c4c509823982a20d441034606446d254419b6206346f2543f81ce03bc6bf47ab8f421e743d59383a5264e0aa1ec031006a36d2a1ad4351aee06846d85435834650d2a1dc01700be02d2a1cc355280950de04480d6a86b069c6b35433a86638e41238e28a86709541258e1883cf13340f354319bf606346f44085810a1bc48dd4da39b6e169c6d1541581ce0204a0a542f831a50b60868ee49bb3056c0b08dd921da36eaa15c6470ee950a60b781eca84f36cc2c88e52a84b05d409e43ad875a06d43ec8838a847045409d542181be486aa0fc88d0b99506e0c780e7010206f4a0ac0a70f531ea40f554138c6e1d8aa06c4b70f395016329865928194ff68bb8816a4bf007c05a51f58cbe37ea846c15b02892bf602280411ba92ade39e86550cae16fc32ec53f0955) (q (ReplayFast.packedGroup 6 0x58b638084df116d58ae36482beac531b9c15e5123846e448ab13c6e7057d45c6328917086571774368432986520caab12cb3d03b22ec2a34c41528d15886b03962115f154e613a9538ac471bc41ff8776ab2f060cacb562187ae2ceab0fc0b72a8e023c2f6561daa22557c393561b9612120c59b5619869a1d0ab0bc07309154b7e13782ff25bd58562ff8b3aabbf577c56d83e5155d584e8ac87fcac2334446a98b3d225631eab07d4e10bd5583601d803906bd54fe0b6953eac17582c1f683eb16754c4617f9310a3f7194437d822d23f5582e60183ef155d31d62418c74ac134ef424984d10e4157f6afe8c5907d23392b03c3ef07aa3392afccb8d09062eaa9b3d5f926cd57ae3b691652bd5566691695990bd930e637f8c38ac0b0c9c21b920d108247c2b01c3ef15f1469e38491a6ac030764affc183209130e637e8c38abfb0f5c1e88c78a41b1c2490655278e12549aafdc25b062957e61eb83d3180557de387920cabeb06240c391f0abe71c3c8d355ef87a257baaf8c0d900de04f2af7c3d515b54d360c1934cabdb0fbc1f48adaab7b56f41e655eb8d6e231a34ec69d0e4957a620983aa875f104c1d755998b061614acc86d0ab031b942b2958088f311e425455e79926120c65455e59ee640dc0e190c0abc715942708524abc3134424955df87d60f9c5e355dd8306411aaedc1ad1d594bf613c92fcabb31c2c34652fb8de2021497d55d789a6124a33cc03d007619e23f4c18d0fd157562088b62aba7448c11b91f6aba309fc384830b1f763d1421b931f05e606240c3823723e247dca9355cf8ade1b9430295cd89c6149aae5c0c31e9957262fe86011621571e3848446ab8b09bc17f957aab87526c05b55c1830607640db55a1863a1d1cad055bf898e1f0aadec279081556ee3578742ab7315ecac446b78d6e1cdc1d555a18af65682adbd451274d56d61cd8764ab670f341e48321081556c62eb85cf02a156be5a981d91569131626287a0ab5356a486055ad832a3b52ad5c1870bce47c498455a9876e42d2ad3c48309fd569609489ceab47137c44e55a18eb61ac2acfc04b009a1a42acec6cf05791fe611787f90f9521a6434855a83f707ec11e559b88724a6a3d4c08101ce063c3d447e9821a05843f455898ca2562292fc06f24bd5666140827d005545fe3b6831d220a1d6c8bf5597882209cc1d75595a476235aac9c59121a1564620792d4ab1f194437c889cab1b16043a151718df222da244c029091245c2195c32b0055201638884e70da10a5614a81b70fb22012ac5c18d20c956263ab927aa3d30b448f48682aa670c8ca9955878e161a3aac2c4d3091554ce13b9532ab070f541e98ab2ab031384293557daafa2e142088b60aaff2e141e98b50aafb104c20e8c28a34b1b948d2557b814a1b7c14a557980ea01bc18a557789be1412abacfab032a3b2aab9cfd51df2068485a55718dbe2272ab7c267062955b608d94daaad706b40d790b4aad305dc9bf556784f20c841fc83caa5370fe494d556587d62d42ab1c27f07913f6e2ca8fda8a3b3f2483181951ddd143e287851d0da14c7621d931caac3526c05a5473a8e6022c160555f81fa02e2aabc4d3091d55561f583e717952866aaa9557034a2862aaecf6b216a070c81651eb886e47aa239c47309154ab695683c6aab706f484e555980e601dc0f64a19aaae066482148db9432236c0d281a91d29555e7c681931f49555684e8fc9031a418a779cfcb20ca0654779555381fe538a923c6c90d9a1b3c9235551820207b2aa7c741077617b2891c2f322460beaaa6c02301a9445688a823c9833306420b841916c130665ba841d183145c633c917104391a1691d86849f2b0c9c98f85810312160c7ca82370055552e8868fc90b224422aa4c8371072200c3ec829508d206daaa3c08b016d55163738726aa870dc41689541a3ae209a94ac277252954fe089814eaa731c2418586e70e460aec34982072a7154f627186e5246154ee17e8728aa731b543a28666aa6f138c8f65535807601ac01c806923360d82a99c213040954c6373952f84f20aeaa96c3e505fe09bc7a8552b87ce0f9455551638dae193c106826f07e222dc3fe9162aa5309e49e54f019e0200b2a93c2750dce1b42a92c4cf0951225637384e71129539637f80c329ca1dfaa91c32707953b6e05283f11db5548640388e4a50315cc940551f86360f6c96553b386360f649d947998e021e629d1c6ab2745452e328914a890b12fc24245c982ca17221a5c1770695514e35f9452a6d305a49b450ad809a42b280ec04720395476037937e890f12e42435507898e541a95bc747256d49d60889274a98f092ca635415831e5052a38c6bf28e14f462ed93d09e071afc781550d82be5432930c04924c1523e0b1948e8a33145c28c54cd81ca5332055c0e90155525e0729496893f130424f549182be5242a31c24528c537660b48dd8a837056ca0d53f9806e4fe2a05c6e728154e261359388a727092c9c955198a864662a50c2632941526631e9498a6b709149ad54658d7e5192a2bc18f28ad144e1cd851291af1be446b40c981be03228e6c60123994d661309358a6bb05c49ae48cd8ea22332460c159118122fe12d88be95772b2455d54938112524a9d8c25927614fc60ba937e899313249f8543781e650daa7bc4d309e9) (ReplayFast.packedGroup 6 0x98410f56f78c8a07c2b7ac31b0e9a09c41068f5113420cfab45cdfb1af637a407381612d155bce29680d8ade3071c0e08da11bda51be08d946eaddf38f471784631bf15bb66d08e5d059e38a2b75c6550cae14b4061849b09623672b74c1df03ca2a82ad2c6530cae381c3ae94bf111d4526ad2894ca19f433c31986312291433e868862d219d5b9e6418b490252350ab72c6c30d921c8a7efc7091fbd5b8e080956ea49f135c92747ff8ffe202aaded5bd078d5b863c38990adbf273c3c389c294b329d43c38a58a203115488056dd8e8e33a2a57c353074948de1948742a43b234495888d693e31aac356807a8f1b1c1c026804709c24872346c78913e115fe385959e8afb1a84346420982fe17620dcc03b295d06d61379236813f04a492b88e30fb206e404f80a3036a237c43a88e125521d1c36d848319d24bcc43c85a104a2131c104857d0afe05a43c653ada3e21d0c2c193ad00555b6e0948f0eadb30b9c86a54e5886a5392a67c0b501721b9ca4d52e582264b9295fc04d299d4a161ef80a5250a4afab42c5f12d095506915954105ad4afe1ef92beadaf44847ea85912251075e46181d72a59545618c874f072e5452168c6fb05a15b561f38fa886e31bec1398370ac6f217cb1b56d3899612b21b8c2d108ca0dc2addc31b0e9248ca8f1c75723c5439e36584ed2b751cd63ac83708e6348fc479872d8ea2439a283c7350e5a1cc439b86b08a03141c3598500ada323849549306ac93104ca8f56378c9e1db413896369f73040c8c742d188463ee4116909305a14c1618d930507ba1d24b2456cf84ca087ab66c32d05060f32b65c0a51d5940867b490ab038640a27b2cf65038640828f1c6f923c55b263a7812906854d0609d94232681495e30186db24ad5b1e3f2912ead8b022c0154cdd87f23372b61c6ff083e1dfab60c20725e55afe216877ead7b59bc58083ef19e5583601d803906b93376190960d19b9447e7e98595223d5aee7ab81cf20254866382921899bb3374ab356b9899e12aab5bc6fb0d0113fe36b91870be213fa2b1c6e70ac558b63b6962cad6b1b942b796b389c6181429056b1853a4faa66eccdd25355abe3908723020a15dab56c0f705c257eab55c42b16c1334e1138cd2ad530a5c074829286070c0c90d56a78be217d458756a584e61cca27fc8a109fd5a8e0da85910c695a7631d85ec85171ae414551f789063c9a417c82f0731479637394f90e4d1cce3b586fd09be227441b88ef0e660eaa678c85d0fad1a1634285ae99df15ec2e188bd8eda0c740a0875b117933a62fe9187254e1dc2671c709234933761e1923128e6084c8fb471b8e361b42669c2fd23c93326372920c93ef55e48e549f593ea33bc3c48ce30f0a27da65ec6a50e5127d64fa93be93ef184c678428b851614124fac6090c0e338c65e89f519d25a74669861f0c3a332466e88778aae137c43b49f58c0e338c4fa89f72d3a5a86382867483d307a434c569f899a12b2920c091031519d637086a5296a3d6c33a872124821d82a5cc4d929715a763c38cf0ad370c643a788c685b31b8c3728cbe8403096c10082d904755a6643285368fef108458046898f921fdc344569780fe03129f6c2a527d953ae07b94eb0e0e0362b4ad39f02995a4e2d98742ad230aaca81568f89c21594290568d816e551c14283caa57b09fc95e56418e1209d41859640ad174a1ca2b42a98e1209d418582a9057d5a261ea83d315695906b2082f4acff1b94b3f51dfa3be4fb4347540b8622502aae2c3eb2b8955ae0d0956a89131bac244558387ae560a34ec6e10d394bce3a592f2abc71b94af151878e96461a983c6d9260d4e260239388a94307fca5056878dca1c8ab42c6d709fd0dc618e83711f715a0e2fe95a0ad03135c2bb567f8ade1c9a1f0c6dd07c159f6b3e85ff0bfa2b82b3ecad30c023192b3dd67b0c0217f4583567b966617fc68556798c3e15da33cc6e90cf113fe24184feacef01bc2bb44ff8aae13fa965c31d084a4b2a430c64f04e61c0436b8edf09be2182b3ac70b0d1e5764113849505ae14d4b39d24310213dc685f81c31ee159c613983aaacdf0f541eb8b48aa0b0c2ca82566d89ce0f6ab35c6930aaa5412b34c3d507a22b82a01c6e70e12500ab33c7090e451a76381869c89cb1c1c272566583463e1aad1c6db2b455926b248834acc7598c0d981ab1d95598e86081a71dfd598613a870906160bcab2fc70905e959763038c6a9393526c4e4565baae220dab2cc0f10f3930f637f8c3cacaf09d417a56558d821b1c3915285a50a20e2154d4b105e90a6614c82a90da130f637e8c3caca715bc39456519f5606ac7e6416d82da0542b27c27906291c462f4923087b71c4497d434182520f6c1a0564d823a0552b25c6e70e4548ce91983aa87c30f8491a9233a4661dc2b24c81b067d591e11689aaa817098ca7c940a86e308b441a882506e15846b088c04ac8b00940c55643a73e0552342c68511015906a5882bcac7f18041f195a0a3ff0bc412f91feac7b13642bb562d84e658b2b1dc4e72a4d55c63b6827109be55c2b1cc25f0481470e1fd91c30d864ee2b1bc6d90f4958d687b838eac670834983889f068539e637e8183085a39e43bf553b814a120c36c92a910ba200c8c385072af61a4c2aa953aa22b44541c756318b024c22b17c0970315))))) (q (q (q (ReplayFast.packedGroup 6 0x6840c78da4a33f19546068be717fa2fb424d97069b83194c32c96f8871738546b784f91c210b566bd84fb1cc10a3e6e08a89051e0e2c36286bf233e5c9407e82d4a33f370495050f380e615b405a4dc1871637041cd93f49ca31b3439f93fb07965af26e0cdc11ca20a3c1c5971301fa0aacb48956f263e101a728c28f26ea1b1439f86530d7e196472883e907de2b8c1af93590e453706147803707161b14366873f0d7e09ac6e0930523d64f2c1e5837f07361aac8cf872701fe43cc4c483e913a1467e3ae86ab073e09ac01b86c50d961cf432a80fd0e3e54044c4919f295a154c54189b90b7e28a4b758a56a60b37041c5826b051e1b1435f83cf0d5643cc39380fd05565a4498f956ea1e70e2c1cf839b051e00dc9ba865301fe262492889d1148e1d3436a8ce9252215bc50a4dc19b820e2c1cd84049b830e2c135828f006e0e54329839b073e1aac6e082fd01fa43cc4c49251061627444ce89ff1bda5bd26e0c38b28da0a3c01b86c50d9a1afc15d87271bda03fc71689891b820bfc7dd89b8a4bb35dc72384f91c9537b61eb83ed17b92f2e36a8ce8851f0a3c1c593750ca61afca36839d07360e7c5e58ded0512100cb8483ed1ca23834355972524a208344e84deda6ea0e2c147946d073a0e6c5e586cd0d7e370415e830b21e637b45448ddaa1e70e2c1cd93750d8a1b2c39e86bf0caa1d74b92871f0092011c02689d1150626e44ff85530b7e230c5148a572b2a20da6f6c28f07160e6c35f86cd28da4dd41ce8bcb1b820af4b8a8ddb8d7e0054b884dc187160e6c9ba86bf133a100c607972526a639425e5c3950d8a1b3435f8dc117960af42018c0f26a638b43938469020637da5e5c65302020c3c18984031786302c6078bcb17ba104413986d526a656ec9828d771bee06a4b854dc181ba01cc39f86550512100cb8483ed1ca238346bb875d00660a347268e2d0f12040407b8105061e37dc6cb8e4b21be05a401f84c31c3a09143e193690b4614bc8568e48851f0e2c9ba828f1b820e6c6f68dda9c731b64b6e4ddb87160a3c6ed946d1c720c4cad74e398d8a1b3435f82bd16a6077c92e8c049bb737046ed838b051255bc9ba865328da0e6c1cf8e39136a26e46268c1113e25c0271cc38b073e0e749ba865305fe43cc71c86ab24a143ce1c5839b26ea1afc51182ff13a25c9471c4ded85121b3439f865308160f2c879943516862b245118ae29bb71afc00a828f2b5e0e2c1cd838b051e3704b76837f26ea1b3435f940528ca0af41db82672dd2376c355839f13e252b40ec89509bb736146ed941b1bd95bb61c593750d9a1cfc35f8841079a4a6c9179405057a5c34133839302e201ec3558e5d2dda5bc45b14dc1851e0e2c36686bf23d63704ad7830b07f2501415e571f9e8a266a6e0c2891b8247aa147c38b0e7e0a3c21b88412e3e46841c593750d7e5c94703572989f23412b92c39f27455c7e36286bf061e3f7c1aac0f90e4d0a3e1c586530cb20d54144828f00e2087c1cd840b2e3e35b46fb82911bdd5c7e36286bf2dc65c3e0818726851f0a24ab7828f08160d448d08e439ada37cc1468dee851f46846b68df7051e37ca1aac355079e390a1aac35507161b3435f8ab528da0b021aac38b0d9a1afc72183cf07de0f9c6078c8305820afc1aa971d1b4e06b46b64e438716390cb87971d82f65542b87c6c50d7e4fde8df81f09c870e2c9ba86cd0ca61afc32c8e071bee09ac6e083f91c86088415e4e4387160e7c9ba8e0704d61b1436586bf06261c7c00a89f1233e011c4dc855312fe362c0618a289b830e2c1cd840a87175c941c59406836b475c0da4d899b8236240e18ddc8ccb097c11e438bae4a5c741c6838b0cc925ce6f78df5066e37da332c73f06b243b4a258ae319060fbcb8f8df687170e34b92971d26ea1cfc1e7972905565c341c5970f07f20edc876866515c625cc5b648b99172369a332c6cb0ca61afc32b94091c861c7c3328b4927ee2c44a5f8524a7ef194c5a186d50e9233a459546658d96194c35f93f703b22ef45db87490daa1dc447092a90cca11fc2928b9119d22e82b87d7292e3a5c3ab95c25b21bd5ca61c6971d0e7e5c5c20557098ca6303c6418cf307a65c247065725ae4a0e34b93c16f2aa15c96a35972502fa1d8ab92c6c50d7e1c9c391972382064e8a715ce2b1c160a346ba57218d8a1afc393571f88ce38eab8ed71d0ec200eca3586c50ca61afc32c86ab0d5a5b3c183872700f627041c6571d8ec64eac3b0871f280d4dd634993750ec15c6e6ab81e5168d494e329865900760984929821eae33195432b85b909593826704865f1c415c5ea28835cae1f1cfc18583110556437cb87838aae271b1435f8722a6eb1a4c36286bf0e464dd434986bf2e2a0054b8957158d8a1afc94887210c7a1d7ab89c6932e231b1435f8721236e04144c453758d264a8636286bf15122a1c390872313061d848db810525410e3639f86550cb20e3445f9374a3eb47d46f7570f8d9a1afc15e830b08895c3636686bf057a0c2c18890deae172ad41068b42ae13357c1068c0eae0f39a472f84f91af95c16042860b17ea120c5f343dd86360f7419f57039b5a16447185701841a385ab5cc6550cae5ae2b7fcd5303be2edab7ec1e51bdd116639f82e305c20e2a22bc4591bee37d422b8df2adf7194c32c82a52df3) (ReplayFast.packedGroup 6 0x326e02183010e3e0344311875d0ca6195c6d98e0f1cb239540188165048a130c64d8df901de52fc02d9427283d326e3ae8e5906021aac135938924ca509c5214587891a0a3c2c386550cb209ac11f83552341161e2468c7f0eba09ac349828f0ca61afc32a8c9b00d2279c53a8a812e3e005452183a50eb2161c9dc89fc9937034463f875d06021c7c325848d05c619641858655051e09ac11f835513e20e8c4e084430e7a1cfc64d85df2135326e366873f2a060f2c205860b2abd123663f83010d561d741358693051e194c32b89b524ca52fc2468c4498ff0c0438f86ab04d60a3c36286cd0e7e1afc0bb91bd295e0c3c1838777088e306c5e18c4f078a0fb4615840f1c892126180826b051e1b3439f82c5109201bc0808c7f295e111c1e2883d1bf211847224c7f86021d7442481010caa0a3c16286930ca6195ca5f888b091b12342e648498caa0a3c16283010d5609ac35f91bd062a02149d1817b1092222e6a0822d194121263ae86930ca6195c2e694bf09191736ad28da6891b115424684471cb11236223942686031aac06886230eba1954147865904d608fc36286530d7e195c393967f119215d424696b9109231fc8de83011116326c1168cb313ce32842e68c969937194c32b86ab01a21b14b3f848d04d61afc39385750caa0a3c32c823f0eba2324b5c884918fe35745408d410b9a3462445c6530cae1aac06886c52cfe123413586bf0e4e15d432a828f0cb208fc3ae88c92d72212463f8c4d136a30d462285cd93e2120c0bd8e31060711a46fd4301a87a389c70c8e211c4636ac25f804502ca164462285cd06020c0c4454c7f851e195402489e9150626e455b822d14ae389c6e385a71c45212632986ab01a21b1413586bf0e4e15d43668fbb237a1d74349828f0caa212494083a5274649444f38a811e8a266c52193d90eb2161c4fe484981a21b14b3f826b0d7e1c9c2ba86cd0caa0a3c32c823f05e60bd446483a3123e212463f84430d9a1cfc8d483ca98ff1afc20586390ee9212635f964081a31954147865904d608fc34986c50d9a194c35f884901a2299c5348d53195a0d544f883a3123e31ec45d8c0506160af417a94b10ad64dda1aac6c50d9a1afc187835505e90346424875d0caa0a3c32c826b047e1b1436680d105e60bec07b918f0e3e11ba068c6ab0eba31fc13586cd0d8a19541478659047e212438f82f501f219f455b950901a119f60b894a929b50346355826b0d9a1b144248c7f0e3e3eec32a828f0cb208fc17a80f9237a1d748c7867d14461a4c39e873f26ba049431080d123e200ec01b8f4508d24a8263fc75d08de4dacb904c73a5222a22623cc1b08322d8a511cdf30c6238da424c849051e111a424c655051e1964135823f1092355c6258cad082e5062424c84907461d74147826b0d26194c35f8a23188e11bc26c871f18e632cc4f489e7194201ec2b38571193613fc64b4c73882e38bc2348df8988f1b1435f8c471f721c9a623c3a30d7e5b8c080808527461e245444a2390920e8c3ae89b5188a26e4511846f0d5630fe13592652e41288e4dc89b50ca6313413586930d7e026426c807b0ace15c461f84ff186921263ae8655051e1964135823f0d260e9403b89c102f605dc424846f0cfa1c7c55b89ff18fe288c6228c73188d31fe3ae867d0d260a3c6508ca718e756942e184692201288e32a822d1a82353420b85c31cb127fe71386311be1212663d8d5718960db4656428f8cb2194c14780851306087c35f86c50d961cfc982884928d60e3491487610ec605ccb8c84f50e3e27fc4f8926527ca03f407b830f0aa65c5c147922909ea1d8cb8c81730cb2194c0428983043e19545118d5d18fe34a468a9707093635242e7814b02725bfca044a238ec21a4c3b186530caa37645118c8118ce31a4b83849b18e6173c63884ff26e937663b086930ec62f9c5f6919f0b9e2fd427f8c049447288c106838b186927fe365873f0ca61afc01b960d14ea266c4e79351041a0e2c5094849a60a1964329828f010a260c10f86bf0eea1b14365839b073e4f2c42487210ebe46dc082864324a2529ca548315239637644ff9605139e253410696fc93ff0e7c14786bf0d8a1c848db86531306041492893cb07360e5417e8777079e27fcb8889fd2dea273a4ffc9d12dea27fa6ecc28f0d7e1b1439087750ebe190c5338a692e212126982839b27ea0a3c35584f50e3e02144c1839f11ee1d74349971d109123de07e8889a94e4642424c6cb0d7e1494147846f0736196432980851306087c3b7878b11ea23dc444884925163764ad28e011ada5ca46fd528b9ace36ec6da8db901d613e426185609bb33764329941b2ade06846c08591251555be5a18b2b09062c42a0dc6531af638440d0970b15c54f2e1cf839b051e260c04286531336267460597110e3e1aac3ae936924ca13d423780fd180a5c1409e8ab51af636d40d08dfaa60b0a3c35f86c50e4e1dd431c9304a6d3266c4ce89f0a60b0a3c35f86c50e461a4c3938653010a1ddc9b480ff020603e4a03839b08023f7c9ba93f526094dd66028d5318f6288c6255369851e1afc36287230d56260c04281f1280e0e6c1cf94a7295246448fe930514ce29a44f85305851e1afc3628723280e1d7434986590ca602144c1821f0cfa5ba4950d5a51c862fd245cc8b91b4b)) (q (ReplayFast.packedGroup 6 0x4c68bb81309937173c0a94bc38ca61b1435f865919362f0cb6787229787090c64d8d4d051e034439f835d178611942238e2e97872f0c4da89b901a238aca03817501f627c4b894d4d9786194c62680d10cb2088c6b18c109937326c121828f061203441fc8c11072e111c71e4c9b851e03442208e3d08ca38ba63fcc0d0ec1244e63f830912260fec04280d1051e1cfc32986590ec248a43b186ad2d9e30341ae8179290a52a41aa84411a9931fe184891301a238f41fd8c7e9227021412180d10ca619641118c9b1c16244c6b08dab1b5e1b1435f94070e4e50ac0f84daf810a0c341878d9901a21c7c720899b133a27c435587630bae49946d78c049b57194c04280d10cb2088c64d8e0b0486244c6b08e3d0612358c6df8dab2e2536fe3298659010a088c068828f0d8a1b346068dbf1c56524c17a4dbf8ca6021406886590446382c6d5c2e31b5636526d7c6331be936ae04280d1051e194c2218bb7076e5c2c6f181d9039237d4b938dca9b3303443b04d61989a08345e149139936090c60889cf13a2034414792290ec21d8c60686ad06aa275403d8c7b02fa501c6fa871f1225353635f87750ec611942338e2f1bf2329e0be883a99371afc3ba8243072e034414789d11822273c57187610ec62db460681d92dee32063b194071be20c3c4f8836b02e6370a606c6550cb20d9612f823e86130c2472280d11c7631fc1cb828f01a20d9439f86cd079638ec60686c50d961afc4e7923086cb1cfc71d865506b20d6c8c6836498ff0a3c2214c0d8092012c64d430986123034042955515c60f9455a4c0d981a320c1f38b48981b0fbc1f48ae28b4b27543b14309851e1954068873f06b2463412186c50d9a194c32c830900c6011c4dc821f06160bd2184c0d10e7e0d6c12186cd06120f2c2d2876f07ae37b472885631855169639f86cd04860c241e5828f0caa03441ac918d0d8a16946158cf3010a37049394309981a0c242d2d689010a59ba184c73f051e1b3418485a518550c26068873f2c1a0d6c08a91f101220a3c32a8359231a1b1436682f51b820c240428b49177a4b9417c81d9194e31cea008df0981b034439f835b27f60fbc1f68acd0ac62ad21b2d2e51935090e14786550cb20b141218d4d0882387c1168c7306ca39141eb83d31ac2021460643658caa196414782c5048635342208e1f045a034471e8397190231cc13986531aba0dac6e883650e7e0f3cb388837100631fc6b08085181a0bfc36c8293040e5c5a63fc655051e196416282431a9a110470f822d18fe31ca6b1c397041a382a6a6c6550cb20a3c16282431a9a111c70f4d4d9a9a0b14068828f0caa08b42238bbb168e38f40ec836b1bf25c9c6e84d4d858a03441478d4d1ac6111cb778e2f27c20b2c6cc4d63851e0b14366873f088e0f326a6c6550cb20a3c16282431c32195432c828f058a090c06884651c35329e71d8df5034651649fd8dae9937373c1b58e1c98ff19543298d5d01a21d8c139831d074e0b1414787450daa48cc2f7922d292a11246e8836b1c7931ce4fa822d1855198603b80790749034633084f50cc203448b549019bfe37c433f8e0691ef13042638e6291bb195432c93ee9177195432b84ad0c3612aa331c66316562d242f98b3c8cc7198c69c86011ab1198e2fd85f51a851986331866101a20a3c36286530d7e195432c87210e4646dc13381052df608fc4808775117623740bf864324a238248fa971b0cfe23dc95f8a6703ca25325e5c5a70f85240606889010ebd29de2558e5e92031954147865901a21afc362872304ce08fc33196fb0e4204148db86610ca605fca5494a724a200548f88e09257e2a0c33f88f79cbe197c709488b9af636042c88d668cc7237406886c50d7e198c31e87208cc705fc06886c50d7e196432b87210e461ddc8db8267020a52a4a53801518e600aa330c0d1051e1b1435f87210e4604148db8267131e1984042877706a622ec6df8e070ebe099c068817f11ee36140d08951129a4932330c0d10d7e1b1439182670e4246dc0828e670ca619644459403043e385c46e817f12024944544899d0cc6198494883ed27ae28546748a4691bb03443af488b81a2195414786590d7e1b143918267047e38a439091b7020a399c46e91bd1b7e240473b859111163112480c0d10d7e1b143918721236e041400a924c91bb27a4541822d137122ee8c786490ebd223e4478da690930d4c9fa45cda3ea381a2d2c4470789161e3a58bca891b021430580b886035c0c71b40d181a2188c3ae8655051e1964135823f0d260c0438f848d051e1b14365873d0ca619540248047009a24044f48a771506154c2df8a2914ae126c6b18e691c4636747358dd5098608a407285a52a16455c47a87450f151236180871f0d5603443ae8655051e1964135823f091a389c712858724ca37c42e68177295e118470e45cd8c46194c32b8dab297e38842c8942f11ba377c23084f91c3a5a446b845879c4a1b2c35f803d006e4d445098e2109f235c2246c3010d561954147865904d608fc36286cd0ca61afc4248c7f091a0d5418596cf0b0e0bec64d85cd02f649941d293a313ce4f6420789fc8b9b212463f86530cb20c04246830b2d9e161c32a828f04d608fc36286cd05f6326c1aa8693117611542e648bb8d26290c5fa8d3d194227c445d83a318e1) (q (ReplayFast.packedGroup 6 0x36be07780eb1bf608d68c98d7a80af388402b8dae846703ac3ce405786fe394c1b187f50466015c0b081651bf6398c86c948b1cbe007c11a85bd8eba399a11ad4c70cfe366c11a80f5271d08ce1bf8e5306c61fd401886530cb2382c0dc8dd11cce358c443823303f2384401d940504c6087c1a8929b1c8e16f46cd80e301be383a2dec0490caa195ca378de9075227d433f8e5f0a9a16f42584233a74208cc1178d9b0cfe0b1406c854d1cbd3746705837f1ca605c41b180430fea09aca368e1103f24e841178d9b058a0b240698e31001e0224a538d7b096637443ce4e0f9af64d6471841b98ca619641228247049638447188e672df64d6438f81b91af5382e0b8804900e6382c12282471c22494c7184e0b81ba0dfc729836300861fd43ce8d631cce51b43ae8e111cc607e426193a11cc203e46cd4daf86c6388402187f50f8e00c439f86551ba60e4c0ac810b288e051c2d18e091c62091c7078d9900e603746d790ad0f3a366c72f82cb09324d8a6cccd991c16366c0e18dfa9c1f056408581470b461cfc32a807702fe42b473182111cbd36be39f865500e6037407c90ad1b5e1e726ccce0b1bf603b40de879d1bd25424730947b1b31382e0fa863f0c82398c73084c32cb138266f68d9b01ee0b8c9178de9037a37d68d08dfa9bdb070c6efd71d1bf5261613386550cb208fc9a790df07020b841b18e531ba6366c0e79446910f010c125879c8523010c0208e210702374a0dcc1271c8e06e404e86bf0eee11846fd817b02020e6ca0294651c220a4419e8985274506e67308267110e391c39f84611bf605ec08083a5233654d40dc8c7f0eba397c731862d0b96168c2d381531ba531fe32c865304c6087c3628adf1cce1c7c1838e610372366256fc8f7288612ec08292bf1cbd1fce6da83631a9a388439f8655072a1fcc415822d1c220d7419d8ade9077040441d836b18fd20ee080883b1bbe07b26f1c78701a1377e1ca89d782fa1d9241dc269107601dc034806124c920ee1ca86c50d9620ec38f8047009a51ac7308d9b0aa6275c72f4dd5a8ba366a41dc1010d7e1d8c9d1883b0ee9374607580df1cc2366c02380989b9703ac73047f38fe6119c6fd81752aa136fe0218e11288a07e49034daf9cc2366625b8e5e8fe71fcc2338dfa9ac712cc47b84bb19035c6472f47f3872a20ac3f9836b2e4e374a415c73f2df60d6c9b847f39b6a058c1248e1103f20cec11787f310560e6263fd4291ba5315e04493ea983702240594c13adf637047238289034e029a326d0ad1cbd0d562318dfa85e7106c609428f81c203b46c942439b7e06f40df8d8681a30a3c6d78243081a1b14366828f0c9a311c17d8c1b05e60d54068873f083227a44be8b6d079a0e5ca378dcb06de386a60dc6c50d9a2f0e023804b05f519361aa841704850bce1aa8243082e0bcc121828f188d0bce121840d051e1b1436686550c9a4634179830b1b811936121840d051e1b14366864d061636bc179464d851e36bc068873f06ba0d643268243081a1b1436682f305f6011c6d5891293d310642078b868c9b0d54121864d081e27a2326c08506aa090c20686530cb2470c11184190c9a2db24f4c355048610645c3464d84860d5406884190c9a358c5a9464d8ca62eda2d2c7610ec605e44f843558c9a0a3c1aa8c1b061a1692489d2c5080d16961478913196a1934121840d0d8a1b346a6835518360bec07b89e713d203443c485a51959244e121840d0d8a1b34147864d1a9a0d5460d82fb0ca632cc068873f010a2f4c6e08bc31c16083422a8c571bea0d74577949302ea244c6ba4bc388a2090a489c0a52396182c64b464d84861034068828f0d8a1b341aa8c1b18fe0bca1aac28f048610745bb424381a21b1435f83550c9a501c1218bc30ec65c3c4f04243851e090c65a828f048603441aa864d280e1b1435f8789195a377c3934355851e090c35f83cf0eee0d5465a464d851e090c4f389e901a2193471d84671bee1d8435686ab24c91936121828f122632d41478243178632b46cc871f04d2279c4f48653196603443b186ab29ee499c3268c81192e120c6504c8181a21d8c147824313ce366413489e90d56499ca7b8bc3195a1c7cb7d873f1baa2bbc0bc81e506ba502462b4bc38d7e46ea489c0d10ec20a3c329824319661d1436a89e713d2034436586bf0cae1a4c1348789195a1d8c4ea8ca1297e4f946748c9686ab0fbc57743098d8a1afcb91872684872f0c1848913048637441aa8c4f0f12312a1aac0d10ec21aac13486bf002a0a3c6a68355151235645de926503be32046fa4355a5221afc185828f1a9a0d5406887610ec65bec39f93a302f237661ae840a9ba3244c5e1828f1a9a0c241e7824301a2194c32b87610ec61c7c13486ab0bae52fc6ea8dd1189a0d549284dd58d961afc9f28525294e02ca6e8c0d10ec21a4c6e88c4f186a161c6224dd181a21d8c2eb876104d21a4c35f8015051e35341aa830b13aa4da45448a471c7228526a6c6550cb2096c11f4c7398e637d25e1c28f178637446a6844306120a3c5e18dd11a9a0edc6ec8dd49bbf19243b14dd981a21b2c39e969d280d375606881f1280d37463498d989b8f5ba4b1242f981ea0be26dfcdc30392362a6d7cc0d1b3136ae01c86590cae024408a802a9ac30edc2024d4d8d8a1b341798c0d1cb9) (ReplayFast.packedGroup 6 0x472a056cde9042235ec0ca810d00ae002c949926902c2515c117812b0512032c72383331c62099c082871f015908466f4823504210916021829111ba388211ac05701fe002c949918f0c92191c73193611cc908be086800b2526065c0958333067a5014708421180ae03fc6f4810d00164a4c6fd943102c204ac19994051c220cf472383031c62099c38f82ab015b0c544c7931f0801015e0568e3100ae0c0a0f5c199035e37a42538d7a818f532c732405780ae468407d8d7b03e206bc063405782f602b4718800b0fde015c71080bd24d208d406580a700fe366c07a91a08197194c32c8289051a4dbc70840ad815a377a063c63b1cc902b60568d9b019635ec03f800b0fde015c71080bd0086125c73092690062058460981a11c2202a412287a10fd61ed406381c70372394a063c0c70aae07aa0dcce09037e374cab68de8819702b46cd826700161fbc02b8e21017a010c24b80310ca619649ac80fd1c22091406582ab2d220c546f482c5010646846fd8161037e1e843da80c48197196432993591c2202b413380571c42002c3f79293024e1b14366873f1c8e0d7c19e946305124fac0458de9021a065c095816102b237ec6e996e3116a0bea056c00b0fde015c71080bd2526011c0648e112e3a37ec0b080ad006e02248f881091836391c19e81a3025502b601880571c42002c3f780bd01923844122849700865c746fd816124d235ec06582892d1602b416a85df1cc9032e708824501ee099c18a9355058a394c6df92b308360342064c04704ce002c93486530cb200eca02821f26b20d4419982891af6391c0d687af28aa05646f4946f1ba502f673086530cb203c407280eb1c62366c6bd8c1b26b2315c7238e110512518a02bc4971cc2097486f805701e2039471882e11b35015e02b88dd0702374c0ac837d1ca60a44018921b0f9626146e8405784ba437c16288dd06fa394c1c08dd30ca6196402b87cb0f6e02f471882e11b36073cb4b80cb1af614b429793591cbe3844b5c82511ccd02f646e837d1ca6194c1268e11239e0d442258e4680af23741be8e530702374c12e90df06c61b143668985288e38c417b81c50396093412a8dfb1bd2384473380f528f600ec72f91b30422398a005c0310d8a1b343e3800b11ba09741c0837d130a0d8c14890df1ba619347298e31288e0bdc0ac81c5039637ec6f480f52a1251ec7308e5f01e208443ce8e6304aa16f2005c1270062388402180570192374c0ac81b90c9a1e740058e6101d619f46bd400b801638840648dd302b206e401880430c9a1e7406e810b0cba0b1406e87c710a6135c26584d91cc6397c73394910b4e19fc05e84a32de6366a005ce210192374c0ac81b90062010c326879d01ba015c093822f1af619f40058e608cfb1cfc329865901e203940778e311b3637ec1339359183605ec8cd400b819219346e98e210fea214c32e84d7099613647318e5f1cce169c9c9867f0016128232ece210192374c0ac81b90062010c3e3864d0f3a042c39f86550cba398c55b90ad1cbe0844a48836f1ca6382471880ed1be9197671080c91ba605640dc803100861f1c326879d02fe19742d1863d0bb119760bf810b02b223040a3836f1ca6382471880ed041637ea326c6550cae12cc24b84990eba399c25d865d1cbd1266259873f0caa1934731422f9c4203246e981590372010c018873f0caa1264117807702fe05ec7318dfb01ce1e7424b864d89722adc32644998f6603743ce849701f2040c6cd8dfb03865a5a24bce131cc108be71080c91ba605640dc810b008600c41178e310cfa366c074879d09661f1c39f86551b3205142d190ad1cbe12dc24c84971cc2150c5ca467d81d21ecc6cc9696845f03246e987b3045e366c06f8ded2d2d08be02b822f019e394a117ce210192374c0ac81b900861fd43e3803106de08bca2381f9039638446f4803b18fe54246e5879c819f099c17183a526aa10fc91795668193015c3d981711c16394c45880cf1c62032433e8d7b14ee366c17180d3003e053233ec7b31c16394c45880cf1c6219f4259806d019205c40248e2100861fd401886530cb24d6470881f9048a08c44f88e670cfe397c26684cb1cc639840b28daf0f3929de3d98e0b1ca622c40678e310cfa12cc0b880571c42010c01880df02a6174473181651c1d19f606482670cf9032632a865700e603dc08280fd1b3639846bd80c90a5a14bc53b40cf82e2015c710804300621b1436686550cae0bf41238c9b05ea053400f8dd51c2e01cc06780f501f212ac6fd8e611cbe0584a064e1780ae05c47058e530d9a1b1417e8c9b05ea053400f8dd51c42091c02180311c2e37ec0b08e190f39385e0b880570d9a1b1417e8c9b05ea053400f94d89bab037407880d50a86398264dcc9b01ba03a40718dd51af5326e71082471c16394c0b88057008600c470b8e190f3a05840b28dfb1cc6326c0fa4e198966358c733826b0cf9385e033807100e60bf4b909261060522c60b880571c42010c01882c5116238c412382cb1b36053400f80d301ba03d407c8dfb1cc205843ce8e13898639cc3ae8e629c1722c46e8c4531c6122c60b880571c42010c45880311ba239846d78e0b1cc605942618e0f83721e72705c1e70eba397c7338e730cfe092c34c4dd182e2099c38f91b7020a1d7ca5485b702a1)))) (q (q (ReplayFast.packedGroup 6 0x2a08cc0bd0d96000408c8db4817b002c05e863b1bf506166f494ab000236d497895691c7d032e00094511b6902f6005863725e238fc0008db508c2212472340818e7a012402685be80fb011c975400b810200046da800b1bf605d412285df1bd2032c36286cb03de4824a9f810301ea22ec6e98e610aa6366c03e8e5e810300046da800b1bf605d412285df1bd2032c30d81ef241203ec08180f5117602f47308d9b1cbe374c03ec52f03922a52005c0011b6a002c0c28e6302d209142ef8de901960d5422c83031176397c2d38b2d0f9e18bc03e80811cc251246bd44598b4611643e780831b350c0e8db8355030a398c0658e610c5e2a6a0c2c2450bbe37a406580011b6a05e4a288dd302b60d540c28d9b08b2176426b830288b3168c30d87cf26ee02046bd43038d8a1afca084185800236d41229485021251446e981e71cbe05e42ef8de90196020c0c287cf0fa2168c3db85d9299a135c73042459cca07c46fd862b03e237ec0008db50e7a1b2c2f681eb1b36032c54d81c30015032e0008db50d961cf406582451cca17b41818381800236d40d581a91c8e35ecb48949d1c62118c71f4245819600046da85df1bd20e04a4282451bf60644723949f0ec50e062ef8de9019600046da801f289235ec0c7830281970e040008db50d961cf435f80cb1cca17b429081a9022a4fe46bd40cb800236d42ef8de90322032c723444b8a2e18321c0c1f11bf50d560008db5037a070c6f481eb1b350c0e6fd824582ea4ea211ac6bf10921dda117c5172a21032e42480ca841f1afc3ba41eb808e36aa0dcce5f018f195432b96d2817b05d401c80490226422407a81ee814f05d407d81f6801751446e94001801638fc05e8e3106aa07c40638d7b01f6029c00086cb0d7e18ec3208e650a4207aa063c0a7018e000205ec0a7000202f46bd80c7834206bc0638dfa817b002c71f86550cb203f40dc883b1c42096c11f80bd071a0e040b7884b1cc106e605380011bf650c40d196911c8d02f605e800b1c7e049c4158e110676029c0b180310caa1964025825b047e0d8c1c681b9243620b41cc41b981fa00dc25989c100f502f6021803f0605029e0058e3f024e094c1278e3110563842000c1b91cc2002c71f81630002374c085820f1af608bc09587c1014e1fc407880bd1c6238841c68d4c845f002c71f86530cb20ccc19d83391c22391c1588222841f00046e9810b037239840058e3f02c6049c07580a702560cec1178e10814f042c0208e61001638fc0b180310caa195c3dd87c10f8a486c2598e73096e397c25685a3028e0d8c1b58c0d1c4100060dc8e61001638fc0b181270062012411a8245105a1f041c080011b3600fc3ce87ef014e384419d948f025637a40848007041e0dd46bd828d1c621fcc1cc43758cb2195c01b96c4814f06e47308381006208d40058e3f02c600046cd803f0f3a49a412287c10092049c36286530d7e196432b803b10560dd4199812b0212000c086802b1bd2022c6bd80a705125b3c39243758016049c4158e31007e38fc0b180310ca619648e782231c420a241ba4001837239841c082450f8208d4024800b1c7e058c01886530cb2112c71880011c2200eca378de9021a04ac1998339239e247c1118e471c42399c14482b1110e35ec9348210800309143e0844b1c6206e47308381046a01240058e3f02c600c419d948f025637a4000800728de1e7401b87ef1af60a34107444b8092002c71f8163024e20ac708833b291e04ac6f4810928de01a4a80845902990e060058e3f01ba03c407280eb01de38c46cd8d7b1bf620ec0448e2105c2034a122c1b91cc21fc412280f101ca02f471883039b363884148c25b05c2437a122c1b91cc208d40058e3f02c600c490d80451cbe091426684cf0ec9091601881b91cc208d40058e3f02c6486c01f8d9b008a397c32a86570a9a12aa11ac4b3098612dc6408e62845f20ac2328e30837308bc0dc8dfa845f002c71f8103045e20ec7108d4d071a05bc425422f9c62002c2328e3e8423020407480a68373002c065c4671c7d032612b82531cce1c7c7184057845a243a005c00b1c62015c18140ad8dae4f0a02bc057020619048c7400b8016377c0568057034206946bd94fd1cc9002e02b80ad00164a4c093873f0ca619640648d7b006e022c9ac96911c22391c1af833d019637ec0b0812b0212042c8f880491ba5032e35f969129fa1dec38f826702f60e9448a8dda8193015c0828df50422002c93480c91b3601fc053828900ae04141338dc11c220c54162871f1cce09440658245252600c436286cd02c204ac0858dd31ac61e8490d87b50f965a5c4c281b905f5032610880cb00ae1c7c73380ad00164a4c02380c901223844128971d1bf605843d7812b0512042408591f11ba601a495c8d63029a5ab416283631b7e3882108c057015a037c10840cb80ae041406580e71be9032e02b80ad001649a406580a700fe0846a848d9a84170b8c91740cb8666501470880570e3e399c128824500620834065815702fe23dc34d40cb866650147088057020a099c38f820d1cce094412280310ca61d7c1058dfb02c21a6c49d8ade815b015c00592691bd208446bd8195019638c438f8e67001649a46f482111af6065406580ad1c61032e07480cb28a902b60568dfb0d26015c0bd875f0c92) (ReplayFast.packedGroup 6 0x1c7c2e680a3010a544428b8774851f04cc122c0070d961cf400f94490bd907763ae9406818f000470184850b1a031c69785a71bfd04ce0958ddd000e0374366873f1c0203940788d8b1be60a44a498c1b1be202146fb83cb0b3e37e41c9836f0752322a067c12b1bde0a446f881f900a6037439f833306b204cc9ad87ed2722157c1b180cf1bf1028e6ee82430ca62ed203ec0370cb2195c03e400783ba03a41478245089a121406380071c6637240748e370b4e04ac6f980dd289e03a406f8d9301ba000423f8dad06022c840ca80a31bc2127429691a8800f11341228485018e0a3c0ee80df02560374000847f0ca6195438f8499000e0d8c6a6918f1b86362c7018e071be224046ff836f0b4e37e46a382e323ea48bca1c88b91661001e24c828f03ba037c09580dd000e0a448c78d8a800f1264226871f048a1214063828f0256014402a805301ba0004256918f1c0637c44808dff08da169c25094c510aa001c3fd44ad89320a3c09580dd231e370a24cc44d0e3e09143b244858e7a12142df444d848a0a3c0ee80e901be03ac09580dd00021cfc7008dd71b3e38d473782911c4a463c720838d06d607d40ba8db910560d742c88e150676314a122c44d03ba03ac0958e01051e0912226c0dd051e2784226424582fa0912226c4d703ba03a406f812b01ba000423f86530caa362c6f9804709321c7c14889010ec2493401d85cd14d90a3e0ee828f0c7a03ac095863f1c010a3e39e86550cae0a3c2df8615249212aa147c1dd02560a3c22684b10b7a12b43208dc28b7b190470144b1800211fc36586bf0c7214a2256c62301d2037c095805100aa000432986550c82362c6f98dff0e3e0a4423685a7120212846848d4710a2120c44285c6889b0a3c0ee80eb0256000423f86cb0d7e14947008dd71cd239bc2d3863b1cde000473884fd0b1a33f2147c1dd01be03ac32a8657018e12c42a68d9e83bb35a40ee8d7d089a04ac6b680dd000211fc36586bf03ce18ec3208d810a52360c6bf84f70b1a03946b2947b17120a3c6b5448589962ada226c1dd1afa195432b8485018e1134258448583ba35f40f3812b1ada195432b920909562adc226c54d1afe03946b2428f81ba072c0e48d791aca12642a68d7f01b203c41718d7283bb0774000846d1ad204ac6b6805108fe0a3c6b2844d1afe03c46b982911ae216f425686230c7618fc6c1888b1b0213dc2d384848b7b359c6b4800108fe1cfc0bd817d105635d41c6888b1ade0d7419d944c895b04ac1228d6c889b04ac6b6864103e10a3e0958d6d01ba03940718d7f1ae619040fb871f02f6275a0eecd69025635b40ee85a71b0218fc0958d6d02ea091606e81f483bb000423681dd1afe04ac6b6817500a2037400082451b0618948008d80848b05d4a4641dd825635b40ba80dd109504ae02a800101ce0384122812b287e359438f82911b0a35c424c8d7d08da19fc0ee8d692a1235ac08881bd051e113425088152119113624c8d7d0b46169c6c0863d09ae4e92147c12b01ce07746b48055287e03846b28245052235c438f8d85093235f433f95091ad606f4147800108da011c06e873f0caa359c22685a71b02135c926882b1aea0d741c68d6f06760dac62a444da98623020eec0e702560914a1f871f1b0a03846b282911ae212646be867f051e011ca3781dc851f000432986550076113453641dd8256039c12280e11aca0a446b8943f0e3e361424c8d7d0cfe1b3439f86551ad607746bb83cb13ea0ea4147444d8cbe35ba0eec12b01ce09140708d65052235c4a1f871f1b0a12646be867f0002194c32a96fb1ade197c0ee8bb2851f35e417195188257091407780dd095a04ac60d80891c960a3c2268e548b3f0224147455f80a603741b79390895b12b412284cf8e3e1d7a256c0e10d2e128c6ce8001048a1c7c6d086590ca64d646c7865f006e037432a84d72932361c2568d910cfe29bc926838d1b2a0dac65744ad80963534926838c894714fc24b44998a82125e32a865729d10a3e17180d282871fe40a1424581da0a3c12280ef0d2e38d21e2c0e724c61eb41e244638976486a22cc6530cb250cc9ac9288878b063ca5d4381821a51821aac6c50d9a195432c825d047a08fc8d8837d020a49aa181ce75034a36ea16ac2d50326064472742d59bd606ac6f2424581da039c6b9412b81de519a079cdf91bde0a446f881f9021202240798da70e7a1b3439f8dc3024a0e4c1b79691272237dc1af83c50f761fb419e946302560f7c62841b984d646f20c2d44b1229046e3c28b32823315ec2cf40cb80c207ba064c175232502f6024811b06e9002e6d38e05035e35b2000c00129ee000427a84d50ebd00060008db5030a02f46cd80c90016188c31f863d03ce37ec7308e5f01c206fc25b94cd0a5e1ee4437855e817b032405e8e650016188c0008db5008e36ac6f481190196374c31f8dfb02b60d540dc8d7b05aa1ea20dcc1190d7e02f4365852129610466064863d0015032673180011b6a51446e98119037203240848499001609143208dfa8373168c2d381b8848b0d540af800b0c4605160a287cd111a172a064c0bd0e7a1b2c2f68e63017a00046da94511ba6046409b8077156e031c72f85a702ee38fc06493951bf612640af80411cca002c31181eb0702366c49980e10f85046605e81190c96)) (q (ReplayFast.packedGroup 6 0x3ab419e904e81834f143b780c113de24744f589ed03b6120c29c43938e9a4be219ec4f908d903ce1438a43050e19e453a833d072603cc9e28a6700d2019c01c803d129a07dc8a483e281e70a1c04489b5007a588c07988ff13364ae4220883d05fe43fa250c347131d0e4e1438a130906290a1b8c6190c2e12a2143c4a10f0e0dc451882870efa0e4c33c8a590e9a01a403381f70f0e24dc04489a9007200f4241912b025226447d6931b08ce4ff44f74371a78a0e4a143c28707261b8c3ba83710c0e5b821b8c3930dc61dd43be96230c0e5b7a143c4ad072619e43be8089006e0a2495c84a1050e26b449d89c705fe0dc2250c3930f0e1b8c3ba84a1067a281a250c60707250a1e1c9808900d2019c035806d244e0f3c14384a105fe043c46989a68943022414492b9006e00ec01e90db09463b62143c3930dc61dd425684a1050d12b61c98089083e268c079899e894302241c9878705fe181c4d4428781120a2495c83930efa01a4033803700d601b4143810f133e0dc605293d911fe110477442878726489c1e7808905121b8c9e6806900ce01ac0368287045625049ec88ff0ea224741b88916850f09bc37f83930dc61b64327808905124ae43b58037001e004c01e95c5014a1ff47758ee91ae622dc278865f09ba3bb477887130da20ed414343938f0a022401b803b13621bfc20f801507261b943738a1113324ae417f89452b8a02943fe8ed90f7a0834250887e88db11b450144a38906029449744a1844e272c01688ff14f608b44f1449f82523ed224ec7030af9126637286e7131511b64918129137d02a624185fd01511136372801482671b8c35081330ec10f8e0f28fac83c7456440b40a987e64a9c8af408981521e140f183931e8a005437280891422120c4cc8067006e00f44a2912b07d602944e58ef5080e0c84b0689772342076476641e3867a02a43c386e30eea078c3038a0683c71b8c3ba80a90f0e078c47f86071e8a19e404480a90efa2964b7089c3225624da0f1c6e30eee0f3c3ba85ef1e8a19e4054878701121df40348067007200dc01e860703ee24dc4ee8a592dc244ac052841b09061b5cb6f8e971d9a4f640f1812b0fd227bc96a82712a910ea636f9222811302a404480a90dc61dd43c3860714610e4e01e90eb14e50e36350875e86df00b44ca433d8dde00dc01e84e30c1214a2148c041238d0a3e1068eda848b3ecc769819520a108c620995832155082e841833d213d07e61eb9668829f4124999900a8257077c0ec8936815302a4008800f02561f8c0c5412b825601a4033892f12ce07640f6896700d200e401b801124021874516814f13b2050485441eb9f6a56b4829412b80d201b4309812b0c3a1762095c613025624dc0f58679232e187c49d875f124624a434984fe83d724dc3c4894482a34324ac98fb4825704ac03480670e1e184c0f78011001e48043f1861d0f06062c2068151149227bc4ee8a632c0e1804ad0415180d200440a88039006e0794854878913c629440a08976825701a4033870f0c2607bc035806d232e48043f1861d0f06187c2bb85d9081a1d8c1d29623277e17bc2ed812b08de1b8c3a18133868e1dda095c9ef12d6264450381d903064a12054c12b01525c7c5219149129a19e453a89cf00d2019c01c803b041a44ac509860b14ce07dc0f28fa08257290c054894d2c46266c1f5867914ea1d2c47f89e727b21b8c4fe8775220a09c42f788372a76465c50940a994862a1c3a380a914ea5c7c00a86d507da1b9450985fd09061dc447092a910ba4bcc145953b129903ce1fd8fbe819f3a4c7d4818f1f21031e24d91d8818327cc33c89f8815300f487540a3863e5632044c7851479020e02580470d9e1b1c17d407d815214bc4344053805e00fca1040518842104c615404f853a4a5a006c7851601001e0068007025607c46e14007825600346e18007000211fc36586bf0c82375c0728d87296218ec290400d801a0144320804e80a3001c02880dd000211fc365873d0d7e148425385ec80a3003431d804f83e20036003812b0e7a1b3439f86530cb2028c028800d1c0203940788d8b1be60224148807d29264d6460d812505120f2c06793f51bee0e344b98c7318a20f8c567400d8256028c0288ddd022209140958ddd000e194c32c807d1b16038c0418df326b21c7c6f7804f09460032027c6590ca64d64000847f0e3e17346ee807d048600dc362865700963534b95802b263e2e0c54e83e31bee0aac28c9510801b00040958dff08da381c0278053006a37c448081f9001a1e3c42b87f5093e03041184051800e04ac000847f0ca6195432c80511c02031c1ba807d009601346c580e31be64d6438f85cd120229ba063c12b00a2380400386530cb204540798d8b01c637cc9ac80c681e704ac02895091c01031e00094fd1c0a369c2ca847f0ca65a4438f8df70b9a06c45924051800e04ac028805301ba194c32c80f28147001c095805100a6037432986590146031c70080f381ca03c46c58df300fa07ac9ac820b01e5031e00380dd0146538c042812b000211fc39f865329fa381409981151b4e16540638d3b165206c46fb82b10b9a1d741ae940918dd04ce095865506ea01f4025804d14fa362c48080e30e3e37ca051c0070256000423f86530d7e1964099828f00fa362c0718df326b2) (q (ReplayFast.packedGroup 6 0x1d821eec6a500c24dfc4b68019002e011c8d392e11272062c4d589c5078204a49d743b189c61b942904381803a0194504848b076229942fe8381090643ac52d43b1803a01942458a0900c2017c031924b24b6120c1c085ff12710e060268047227e3ddc297913c86ff003c384918d0d42500c33a90f686df15442a586d0868716dc969411f82e2047c9bc969480231b9424e802d0caa22ac9ed8011040246e49ef433fa07e036406a857701261c24a774297801e52e2143c3e907da2a8a096c10b292104ae34092b10a61043e89a8f730a5e44e206bc179294903061cd8327261e0d741fc90f68133003cafa958c81130b3416590f480db3d8c7af82c91ee5017602e8d590bf22d2202ec5f70c062cf2004cd3d041a1d3436c831b04e20f6400493072c6622644519177100e0ec414b8195165500261ec82711a7a083436c86930012075c622805d103a200c14982fd0dc6599a02ec31b1a7a1d3402e833e80130f64138831b1a7a08343a686d9148a350c04483f300da0f741a1809904ae058c1d888372552200c8af96a9052e13040d7800880db1b64522808907e617bc34983d904e2083440e92a91006457c149829708fe0bf404e84fd1a0a01b4394856b2ca615b4363857128f1026636c8d43148a02241f983d904e20c6c106874d14820f741a1825702c604340cc812d0f82026441b92a91006457cb5494d2813311449d9408987b209c418d820d0e9a1b6447088df11b24aa4401881b22ee457c14996a9052e0f741a183b10982094c0ca8163070101b61ec8271041a1b6440e881b2552200c46f915f05260a5c1f982fd09fa5a1c682406b84e20f4caf440698de609ec05782bc80cf0dfcb4a403d87f645ca01dc5a10e5e166a01cc00f00f649341348760806f003c0828099249a1d8200ac6e127cd004e00780492549004637287030ada1a8c390400f889a23fc044800f087e4acc1438089136a004c4cd82ff0021004e06080130db60a1c04489b5001e27f420883d704e611340348067007a01ac03692c724a21d144a6860324660c7447f89e680270a1c04489b5018200dc01d803d1426004417e82ff1336126415e86cf0a4a15bc9554011889a23fc060800f050e27f41eb8089136a004c035823b13ce07d40168a80801f03042268039007645cc1fc82870022266c4a68089136a003c50995c5100623848e68a42801f003c01b803d2bc5003e1438011144e003c033808901ae11344da8039007645cc1fc899b05fe253495c806912fa07b40ec80c31e91004622688ff0256113401c803b22e60fe4044806900ce01ac0368011021e0bfc4844011889a00e401d917307f204ac25680690022053403381ed001e0224069803703b20dbc4c092b3002a0edc37290a9106626940e496ca86df04ac2268039007645cc1fc84ad03b2019c03481ed00d60224009823b006e0bfc1b78987045a4acc7628fa3076e065482044ad8112255c17f8952825712b430c844d00ce01a401c803b22e607b404483f9257200dc258812b089a022401c803b22e60fe495c803703b2255c4af84170a323a3c77483b705a114660d0818f1f8e0edc7c644b180d200440a6844d00ce00e401d917303da003c04480d307f24ae4035806d021e245c4818929082e030c7b08f491e3e0edc0de8f34895b030476e844d00ce01a401c803b22e607b404483f9257200dc256812b9d8e3e946f9812b035e4abc2f0909c895b07940ec896a89473c4c7de82cf1f8d030606084a3142211342568039007645cc1fc8999128a029404489b105fe12c40348067006e25dc0f681d91d8d13c675181c31cf912b606089f9096200dc01d84ad079e0f4c15c8998895b12b406089f909e2278c0358089002608ec4d881f5005a29ea256c0c1011226c417f84ad133113c647f844c896312b404492b8895b1b9c00a44a38dca0056060801488db1b3c292444d850e11344e780c1101e272a226c0c1050e022401e90eb089a2a1c4d88a7325661d3400a86e71332075ca96820d07ca27e4400843910364db44f1444d81820a1c2368a43089a0a1c035806900ce01b401e90eb24a20304054899b0dce0052236c749007a43ac06080892566005420686d30dce11b425189ad146e264c1f485fd04de1dc4470861f23ae287491c896e894711b404480c1002a1b9c95c84a3134e02a44c044a38182005437386e50da64acc3a4806700da0fa4251898d19d21a4c39486132cf1128e1f4874903ae54b410680a913da200421c881b26da2762236c0c1002a1b949598749007a43ac0448499134a282c1f481d72a5a08344f588010872206c9b6846c889b1134509446d818211344e94131a766083409843e3805a1a84959837d0ec10026004946081e703cc31686311f6103ce7f286331f65030691380f311fe0302079c0c101120fec7e180f2867b103c39a42d18342063475841f78eea1bc420041f584e60b42060c0c1278a01a403381f7011203cc98d92b900d601b40fa83b508720e9438294070dc61dd439388cf0da107d695980f2825700e401b902e818301a403393c503ea003c008818b0182240c4b581e50a7219e44b7919712c2120c4b340c1801e00440c5806900ce4f140fa80f300da465c30f857701820f8c095833c87c71db49e286790112243449d893712522184491433d807200dc0c185391f12) (ReplayFast.packedGroup 6 0x207e385885487b3207cb6441ff83fe088a098c3d902612006b4284831001219e06188668ccf1d2c333487f86465b3c3b048798726227c8af400998e22fd40048cd690d31b0c35e8bc290c351fc11d48578db2475242ac69f23bd214e850908706763eaa428c8510c6218cc89b4851a17e18b485e484f80f201d42ec484b8dfa1dfc993872d0eaa328a41ec65f09821a6a41dc2e9207e1b42289c51321ee12023fcc323043d07560ea8c0b0f0a1e1c60493c517fd07563098bff03aa2f043f1883d17b1075641d8bcf169e10bc3fc8c070c26187c30e8bff17d62fe438080c30eb605040ea849509391fe641d8bcf169e10bc3ac861d17f205043fc861f17d51fe637d80c3093607543fc483d8f121fcc604483b8f622f643f98c090f121fe2407c39b0ec11fe63098bfe8feb0c6c1e883aa8fe72d3c9df8ab10c0e2ffc0f2919703061fcc0f887f50f0e302a3facbff17e22fe42e18be50c3e177c5f590510aae45e4b40904e8fe718743038c0b0f0e2ffa3e7c4eb0f9d1fc603783a484cb0994135835c8fab0d4410e44d589aa11d424746eda93653422b0c15f0972169c2e540f181e215820a2c15f0289113613f931f086e020c22646898ca61d0a0a1c7510ea62e9430787871759001637686768007091c34487b5018a000c00281428fa310ac99a46ebad3623aa336c69f0ec11676265854129e5140635088ab27b6567c3b0875f09ae05fc01b4259893a1a8424a875f0b8216a20fdc25903f5122637586d123da0a14244802a830f022c0c540338b3a00cc1e783ef11f20fb41eb83e9120e246c488956703120c840c387d08067167401985010f0a184c4a545018c021e143098a4080671674280892d0066249c30c8785129500ce3a3876f0cda00cc490466d8db61fe48f787708067181430784e30ade1b94b5a8527006624ca280c59d0ede19b43ea8a170fe2280430284e30ade1b94b5a85270fe600ce28080330062168c24d915b21ca3f8c89282b106ae102a3f8c8fb0db61fe442d884f0fe228d43c287c114811f5630c8785148119b601780310cda06ec0ec86130f0a25ea336c747006a00c43ea887502321e14307861314a919a636a87f50c4916769e2850111fa19a42e085cf1476293c3ab880f132e18f42ce8a710a9e1b843e08a21150a126c8ec888311e21a9439096c30e1226ba2ceca3b006600d43a586d90cda468c2ce480f8a0223f440788170dde0c4440ec63d0e51205e2ba83130e51203e47e85d7102a288451d85cf149e15ec2e086930d5a1fa4407869d060e1c1454248158dce352c3f492c08cd3184433446b3aaa21ca2335c41b264d19a63af850114421be401a800100661a4c3528a7112ea19ac527849b11ae229c4568897248619a435986d70db214dc50789970186469c4d7466b8df200d40198617150a1d44210877f11de4aa4335874b1475203e37b905a8a9f1a942a746478862191a3f9c60f1455167601a80310b82173c2ce857b149d14063f98a790a024f1452e4501927e14042fa8a388a031fcc53c8501232e2832280c7f314f214043eb880f079e489a280c7f314f200bc01980352552217428085550aae287c37187070e4228e435292f314d5203e49f802f006207940dd48019142457a3fdc74926d91fd695387f08fe71fd43f947f9805e00d4abb47f58f0a184c53f46b5a82209a435a47f38f1229723f8c033006a1d1433647efa3de1412033c17100cd08460748247250e08421aac15f02ca3e1a007c00f06a9169600785a48fdb003c92747eb801e30fa3f4c00f13e11f4600793ac8f9f003c87347c7801e4afa3e2c00f246d1f0600796a08ceb003c33a44e5801e1392388c00f0e210ca600783288f7b003cacc47bb801e56aa3dcc00f1f291ede007953c8f67003c94047af801e4982357c00f0d5d1eb6007924c8f2b003c3ca47a9801e4f523cec00f27a11e3e0078f028ecb003c84d447b801e11ea39ac00f14991cbe00789888ddf003c4ea46b5801e4992351c00f24cd1a7600790568293003c0a44697801e4532340c00f240519fe00791528cfb003c8f8402b801e00aa03dc00f00f519169f886448cbb30c417f8be08c8b1974081867d076e07c43098443088a4c043848645060e4efc203467d8cba03ec080810301ea4c3c3178679088e110c2b183c322e60bd487b869d231919e630981f08cbb46840f891d103d9193603081ec8c8f08b412f462f8e0a571a312c74522f9097e8f191f3264d090612092d104be1d9a30ac64f0e9a0c6446345f78e7a590a1bfc37f2761178636b95a685171ad414545cd8dce5902154c6e70551171e20d89e88b7b1bf4b5f45a18be65a9a1a0c74f06810b0e07c82c28b3f037cb4b459b82ee05e43b34097812e46ba2bec6c3248d157e3b495a286830c6c1a0455987aa57022a9c60110f114e600784db04d2499a299c35727d914661539502896355fc1eb83ed16950a1e1f78286895b4c0499883fb29564c3a24cc3fb23d5113600781890d8e139cae943dd801e57d491643b1837e3cba00dc3b10e0e006a1d8c047009a006c27385528037006c1d893bf15110ec6947801b8f0e006a1c0c1c7039e40421a4c04d009216042df401b9436188400d8a32817f137c2ac80bf0a65006e2c0804d00360074024806300ca16fc1c0916f076213d424785b10d4a00541ee821d0692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x279e230845b21291e063c086d093c73d8c80f81c920c52776171917a931b069c4c690b493b303f401c49a38a965b62418d2290bb10ace159926c885320c421481bf037a3c9a469c59509ee2c1244bc2ab2abd12863a184a10ec1210e4698843037e06f478f48439e920724802480981ee00e21d8d01f2ab6418a167d0111eaa072482741eb908607aa044c9a3112e0ec4404406d811201b4167910293af56cc20349d588aa119c87c49d39fce3c1c0ca907c939f07140e38f22939706940d581931f210d361a6926c938f40540e78f58938742f480881cb209d26fe012891680070574001446d8d8611b24c9d4f7135d069e0d389931df2063c83641b3833e06cc75641a7832206ac0d349b587de0fac5ed499f808240e24cbc997136a3e7a168c99f05a2063c74749b583423b024d8c18d03423aea4afc95f1e3126be35f86cb0a410d861b0835a8ff30a1c55983e515c10d863fc8360935b0edc20342cf859e43a233ec73f0e7a19f20b6c19720a5044e089816c9353019403085d8934f0d6c1b0873f0569000e1b580029247010449149a589a611ca4d1c8971ffd218e1568efa9087232c7ce818f1d3d033e42180cf10c6576c7c4499f85a23e324cdc3d507de2e124ccc1e503b22e024cbc18d031e3a824cac6bd0d921b14b0c82bc917322e46b68da51ace06346b549938352064c75a499184d221520d3c1a71d7d263676a819b20a5262e75581a11f0d2626a2d89879c0a37dc0cf8ddc81130224036498583420694782498186ae0af24bec1352b7a10124bdc1d903ca25b2160c6bf0d9a0b02157c29d055e1b424bbc6bf0d9a0afa4bad4df016925ce7e8818d20d525be35e962a92d725cc4b5896f1d1606cc7da497392e6069c0d181ab1d3d25ceab981a503523a4a4b7c1b12ad63b524b5cec92ad63ea24b3c1232c5d25867db8ed7032a4152266c4cd095d0ace14f82b28d170654768433bab0e576419d868a92bf06840d28e8692af025406d49538b8e2dbc20a8b76856b0ad4a6b43378d825672105c20b1f423e9c19b8fa886f30de4451494d838a070c7b74923808a248a4a5c3c10e85053e7bf8fab039e3c3a077c0ef029d19f6092867c928b072c82344299e7a070c7fb43819e560e04819414f829e10a479881cf1fd525061d98742867711dc254433980822502105c20b06720cec842492f9ece0714790465f807e3cba243c65f090d1fce3f9892e928300fc78e493f9ffa07148394855808e215249dc04b00f51fce3f981bf037a3c2a3f9cf7f03923c3a077c4290fe6071c0e28f1a81cb03bc072893a926f24dc7aa40e581d6039473f493b9da2037c7aa40ef81ce03bc0708e84926f0e0485e4917843e0d7248ac917122a3c2a445c88b0efd24ce22f9076923b058448e492f9e1a3e240e18f7c925b0a0485b82f49253070c7fd4927914646341af4923807e3ca2490c10b028d24760b281592025246e0ad81691f09245e0e181c71f05118e0228462922b071478b491185920b34788490d85d610fa484c6e52d1d241e35f86cb0a49240e2dd85f684af095c26249018f8e136c93748ff91fe2dc42188b5891ff10d42198c149087033c0d3884291fb3d3482381c9201121fe9ab8ad107a62a8a431c19703363a2a067c863019d109621295748fe73fd482481c31e7510a621481cd0382072c78e4429829e06fc0de8f2480070b2c0014425831e06342338e90826704cc5b481e5151904ce0ef81d915b501ae8c7940e801b588c00686e30eea1ddc1a39412801b10a4006831f00d62ba45579227002a44141a38b37106e1d8495486931646461c8cb8b0880d701ac8cb8429244e00541a387610d2604cc30f8a95153a2a4c27f8a9682670c7c0999227079e10a400a86e3001a109419183250e7e0c5c43f83ab220a09b448587f311fe2a9a43fc83725521e1c5a18b11230e2caa099c78715dd01ae099831f0646489c1a387610d260c941e78429002a1b8c00684250e7e0c5c8cb887f11fa0eac035826d12161fcc47fcaab09ca13fc55448fd906e219447e8b270f0e2cac30e861f1642234458948fd906a491441b92a9230e2bac59f87871686187430f8b2f116e2c6243fcae7160a2c34585874b0ca233bc58387870c3a2c42214c73f0e824e0c1a69623230a21fa006c321001a2bfc2148af90dc61ddc3c38347069a2c043b080150d262bec8cb861f15ea2bc427f8af2904f184c5804429864200349e28afe801b0c8400683210c261e2457c4427845a126c4134425863e23f42148427085a109457744279542109c5474429863e23f4211840d2599108e2118429084a2ae2211ca8b08462a3a47ec40d063e0c845488ae5085e10cc55d92cd160123ee24d88d72cd614d247cc17b02060a5a413c0c30e0248acaa088270d725a623f6c0470fd923de0fe821c8a930a6c15685488f5700c43d548f181ea520c2a6954c8b93169c08585c891bb05f42ec48d39e6a410c0e18fee908f08347a8884725e5231ea8f9167264922ee3a9916c916f15ec3ad92e6916b19443ab85c30af6126c463887d23b122c67c9904903423ada456d0c11fba063483a48a3840608fa43cc48310f122865738b11084e2bc244fcbcd02822fda44bc13f101206f40e18f4291171d543a887531945221e83d863320a12216837907109f23ada441c195031e3eaa42ac0f700f5) (ReplayFast.packedGroup 6 0xd061e780050dc6563418b861b00760e0c2e9821900d22e0454d8b5d082a59c4054883508d2119c40d89d506820d1c09943838ba60014371958d043201a401d861b1762371c02880a886f7137c8b1403b8f0e00ea163c415083e2d5a034c8ab0e121c8c393875d0d5a1fb488e82f123fe0e1c451403b800a1b8c9df861b03e256348cb85810ba6174401d92af07fa4c249778a1f0766284c0ff8dc700d203bc9bb85dd29ea4834394869314860b1c16bc41d188d0b1e4f8909880d32e445cc8b6d16a620045db403b800a08641e785d10ba61b8c06b9197277e17bc0348dc72b1a1704054841300a2333438494b500750866ac69197088611141c180a313061c2420094b5270a1732054c1f12b1a465c06b85d1213201647d58465006242843ae837b068e1ca4861900b08025a0412a804102b2298c06e865b0d3501a66e381f1115625fc5508bbb00d21c243918219015101a65c38b63082201a2054cb9917225abca5a869309fe2eda034cb87088a2d8c84c8fab08ca04a419e90a116da0e6c5bb40058b02001403482d7255e02a43c28d0f18f218340f880d70bd62cec2ff849e8153160416b92af00d2186c00283cf1ab22ec46938d1118f61da43a385f30db6137c3b888e111b221748eb86350b6a12746ab917101523014a93860d03e2371c62594e7213a0b1cad440a981524c446a98c4b0dc2483216bc0690c3600142c083cf080629bc21087850ba2343c6728d250dfa0b5c62485071aaa194439688ef255255c460186e72a4e09d44d282b321d6505c6a896c10579141e2da849c85af137c37e827301860b5c6aa86510e5a1ccc47586d722ca3544449967085af00b424e8227092a0b5cb398536880701a430d8005079e35645d88d271a22339c3a385f30db6104c283877111c2236442e962d189618d4a938403180a028c1f08cac8c6b34444d282b321d615542f08d5280d300142c086351282035c53784210f0a07c49578c790bd62cec0948068928318d400283cf0b6a12745378785084233946aa872d11d645944a0818316752506990959118f2028c6554893862e1a2231ac4e3000a16045d88893255e332463d81f101ae371c59e8c4b025218d2449c0050ad6349c6738bb1079e371c2038b3d234e4d3462540058f0e160400292af14e2077c44986630c1a07c406b8a671f69224e0028a7103be160427181f119921e2406b92af2dce313c31ac41d00d325047d540058b0229c40ef80690c361e2400242b38d821b1c39340058b82346c69585f10aae18d4449885d10ca178476f8d5f189e005487586890e120014b0c89a5056501a653885810ba615ac202840703e2028cb0c91a708865a5403480db145a03ba538c789177929be3c28bae94db1d246354a6b8d4a3f5a533c7892dcd298e37187610e525b94a5094170579216e36384ed066e5124393403b960233046769685090613fc42d869310ea1d8401d834702523172285c50b0e4d29763c28d368433159c3f44005800a086252cc4112ce129561d0807a94a318048e6862503a9293e8b387d0949b25b409487f294832ad45718b1101522d0a509c6e1148251f45094a4980425912522c58703a9290e5f68be709fe07522f9c5fd0be63442520c01521d60d349414a3d8d4a53ec3f44a3b84c20d3251cd01705cd2026023880885cb0b6c17286d0946f174c01b48a3914643bc8e08400946b11a44ea4a3194623d4c80781c9209928c65188f3f03863fe2518c1bf037a3ca2278c18d09e128b6091818b07765632515c58122dd27e60b980ee80fb12dc03e43a98bfe0ea2280c6e30a010dfe025837e92430f9c997412f82b204ba48dc12113f11f560ac892082c3058448d46a984c61f52002c6a9000919a62fa96a2813f19a404f4a278e0259d201bc4d7006d1ee621b87b882571be4095407d81d601f23ddc1890f750dee2e9969306f65a52510c193031e360a50fd3092d29287620b841116dd014620e805093cf526c4f34a178b6e1d924cfc5d32d2a16cc9da47f788261fda022c045133d284e354876094233f8c5089078843308642014a11832a3c12507cea5035e3dfa506ce7f035e3c3a4f8cecb051a421a4f3c9f1232126164f38b8f0bfe2e7a070c0e101da3d8a10bc985042d27ce9bb945f2962524c27083da9397111411fd523088d067e083823e82db28340b6819f1f6a06447ce419f9396067c7c4416d941a27cc0d1816c941b28347d489cb1fa928364f990b5031a41b2465d50312d5085e74c81a91fc507ae0f588cb042e3ab40d78f88842f06740cc8e8a800b085c0024a0b86c20892503cf191d0e06547a149ed833227b2501d0d308d2443a4d8c407080a0ac41ae4933926626c2500c83b21a907de0fb840489e3068427849e78c0618045c449b193ce41da345c68b1f3226c4827468b8d1626c40c78e9a8d171a2c7d848a9a1260b4a11fc8a900f508f611f92010479265623384611ec91af6010836486631b2435e82bd132a0cc24fec32d0055109e217842693f3022c1dd818a93e706c44e58199208d19f6ac18aa507da2bfa057c0af0cfa27c637982a30da10b46168902e93df1cfc39e87648487090c6c448cb919607ac0c981a91d1127b60d781b11d6927ae0ca8199032e3be2494c1f926ae0fac5e242cf859e27ac0df892893d73d040de8f2a93d31d841a5d1c50695)) (q (ReplayFast.packedGroup 6 0x18d694b839088631cc431a4423884610c2338d37f119510c655d8671086a10c4547467195de10bc55042158ce2085488a4a0981fe129a4f8c1c5038e3cb24eac15d202526d63a387450e9231b23dec7090f7926ae68f8c431a5e327c3238d3e8ef749fc21696aa80bb26d402e862107ba000423f86bf0ef624244d5867d1c9e583c6fb49ab800211fc484922d1356352c3b183a312bd27163188e74936b378c02e49aba8e2022ca3249a5a23606a4855499faa562b5a4c5d0152196169c868497186360f44af54963882632324a0c31f073658d497f405d8ef20172442d30108851fb62fc8d0a8fa32fcc1e98cd48ecb2e141e88b6a88072214867405d8eca017433f84030fda582c4a087d1216925063b2805d0cfe100c3f687850cc5224e3c28b3c8fdb582c6ac8c03175e17ac59d8421215618841e194f12a8e455468744038fda01720dad5ed16760f9c63c405d80ba1d944499367216a100c0da87d18f0a371a0dad367036908e613e8ce280bb1d94201889312821d940da929f0eca250444981b50c421c1c273878500ba371c68882310dca159422282e50e4d06d66a28d5918062ebc0da85eb167608c445d84430dee08e46aa43af890610a20dac2711ab210546a28753175e111462483af21561bfc3e881bf036a23ba449c6e712821d94310889309ce1c1c27495270d0209b40c083af0f0a2ec40288dc721550ebe6a28ce51ab22ebc6248753149e0eba4a0c7652c4120061eb96028ecb1d944a089630cfe18d431090cf0aca551c4004965874629524b1c9410eca18d433ec67d2b0626d2488c3a3074224424afc7e90ebd25063c38662922315c42b6807a914701dcb3b47658eca1fb644a86208ecb1d943f648938c4258ec222483d84a220f23b2c7650e612216314862b0c4e433242bc1152c5d200623087870f123b5468d8b49014a303a3f6c6350ecb1e1cb5e47338d5628f2398c6270c5642ca31ad1290c6242d22f9c78519cd100e2018ce68ba32e648ba8b5289d31b9c274452b93164052283c95f1eb113fe1c88726859b3f7483a81951dfd0b2627f82c9059a3cca27fcf3b0596417227ec9111f820b2c78b44f5800213f427b8d7e867f03e419f449f8e0a5512212c1cd039e3ffa192c4bb098244f2184c70923fe1c8a10ccff11e6e070c82240e781ce07140e18f7281cf40dc0e38f2e807b00f484e80e91da900f607680e71ddd00e626d84d70e5100162e885d3000a00e401e861b277e006409b801700be02148c889e10092000432986090bbe026445c8425126102a61218904813328cc52d8483141100f601c8005041e001401c81f1010a0004362873d0e7e194c35f86590ba61744304961d01521d7435696cf007a0e1c04c937f28a2090cafc8b9a81531c8c51b872081330d742008099142d00e6002821900720c9453240398ba200142e9849f0c360f7405484f50d8a1afc01c96af0eba0c24a03449f8c1a00142e884f50ba600e636586bf093e4f9401c449f8d8a1afc39187270ae24e8a212c6c50e7a1cfc32986bf2d5e1a4c356838704861d944b2897109fe258a1c3c8090fda1c9a195ce710c663812192c7850c3a034210cc005007b18746f140058ba617440028219070e035cac686e3277e2024653842514760c9401e9631065510969df83ff00d2012451989c51272177c5264325870e465c00293bf112e329c2e985d110121b8c30e958d01ae086450984012bae028c1a38325001a1d8438a871f224e110cb1780ef17022e34a34842511090e1e2c08219000a174c2e8861d070e4abc9ee849f06220c2c44a806910aa26ac06b893912da28cc4e28a1b01860764b6d449f8c3a0e1c2c092af08150e1e2e885d3000a0864203838700d1100e3c28ce4870f29943c28a68843300142e98219070e0fec37193bf2c625634195d20f07721d8438a832a870f086400285d30ba21604957838300be18741c3861b003615dc38b916f077a46921c3c5d10ba6001410c8581255e0e0c00b80b3003a183420584e305360a94a9b93df002a555c295438380d2102a1bdc78729590d063c28b9e8433187400285d30ba208649df8809194e0d04188830b062601a422294a7009228b4077878712fd0d060028219277e329c2e985d110121b8c06b958d232e186c51d8a13080212044cf8347064a110c3b086930e2a58bc077878717422e445db84ff173108663c380050ba617449ee840706220c2c189806910aa529ca548445295a01240c580ee83ff0c34187807a8153101c034c311062601ea01dc84308ca11a476140058c3a17441e78581000a00ec37193bf232e563430d88ab062e01a469c8b9b1646347469a84210ea21cb473c915919a24abc1fe965d17de284c42b8d3280d300ec0f886e32b1a465c00285810ba6174405492af07fa0ecc50981ff00d21e1c5d08c4518e22fd469e8dc7083a083484340a980761b8c30d958d000a174c1e7821900d21e1c66b8ba11a422cac6228dc7269900ee002803b14ba34e201dc0050f0e1e246a140058b02174c2e880050dc6465cac681f10c3600ec05492af07fa4bbc50f83b3142601a4b08876b18720d0421080ef23324074394875d08d24df21a0cb93171a2a6c5ae8b69169a0dec5d540a980760014371861b2b1a0c5c45585d3079e086403483830682108405481d915f22ce456287312ce1) (q (ReplayFast.packedGroup 6 0x28845f58a79181603f4155848d080d302e60486392e4129e653c94411bba065c6d34c09a45a301e51085df12ae061c00c8beb0d8a2fc42eb85d50c7a2764aa24bf18d8a1d7c325871f2cfe2822510cbeb180e067431b8a209697516c5a58d6d03363772510c8b90ec650e435f88490eee2fc45a5419d944235b4702819d1bb9301e5f585df17ff002c5fcd4ab2ad21d8a5f5c63f17d61d8a5f8c2c10cf92fae0bd864117d52fb60bd8beb8d8a1afcaa88726854f0a9c9e74be58e12549cae14bdb8032018409b404f81fa013ca674bd980165a449164bc58a4a1832510ca211bd606a46b54309a7e60c225cacbb1082a2e02592c70516490dbe38286e50a964a8c1b7454b8a961c1c2a18b25a9da1c9a2ddc5bb255d1c6e38a871a894b008c2524a3b81b203ba285c6e50a161b42252c6e10dca1294a0e872890af1b243618856941f3c24592907e82c305843914957800211fcaa39553135d2516515862089ff1c1427f478187861e021b3c94506d20d9c7538fed031e400a4a2c94506d63b8c848818f20b90dbe368836f12ad28369088620928b402c754818f1fe9086610c89451e9607248034945837e06f47904887a86a35b46fb81ad1b4d002e6de800a8ddb1bb42fc85fb171d1bb65c68603175d141e28388db038e073c50780e68a0f141c3768a0c83832e540e0894520111cc651d888689cb008400b801f04f61392079c97321161cc4079862d17892f3e37387052ac203fc1834b31811210a427b82ce89fb033c2ef896a85932cc47a6418d8592063427e41c59fe6070c79c41c1838a07047f94b95a15640a40de9066896b12d425f8e6a95033da481481c920cd27b64f68e93033a3e424eac6e52b99085e54082171f5e06bc7674731972a03ca0b3c73102ce27548524bc9822a061a5e2c19720a12f0e2e7876296df1ddc0028762932f09e494b41a19d723e5c0d0904c848b2dbc1224961932e25825e0c68b0c5a18cc1224bb3a1c6440c1468efe974b1b0c6c64b958c6618c40c6907a96e303f4aaf8085299d2cfe90f911a94b704f409d806f29811bb60d481a51cf50ad607f86ec8007000c8324161aa5e247c15a415f82c2057a50fc6cb14b5263659f8f5c8fe30a8c15b86d083673be43f8906c80073ffc7a190630006417a0cccef3036606740cc8e9083673acc0d78f8e834f26340d381b3143d28de82481991f55247648e81ab034a3e0248ed6652059057e48e8a3702be3dfa5b7cb6f1d3a063c7cd4b6f8342063475e4b3f967e3a340c78f8a967f06840c68eae92e72cfc4b944bd897a433425f90c4897b130c25e90c68e6305a43984b5780ee04e25aad0ab20ce06347e64b4f850e2f224b9c97321612d2ea2d8df685e710541794b3f967e06440d18f98967f413c0cb8fb0965f0f9c59747a389861e8a598cf15031a3ce2027c0fd009e4e623f8c1951fa9146e03887f08a231c14372816d019e144428d949b2892486439386ad27ca0abc18a42d18646114c1684b2f87aa0fbc62d47ed8bf61fb2593c26f15e31d6457840cb80be032a592c1951fd12bc637d8af0954b0c641cb8aa4818f1d5c0634b2184e21db48b843d986360f62280c7030a012c667f490d103423c22589c6e12a352bee6948c6919f62fb48958d2083ab43ac0ea419395f62c4c0d281931f1d2c4eac58fca95f7411485381991f4d2bd60f583b711b52b9636f865104de1bec5724af38baa1eb22a9c57b0aa52bc6116841706320e5caa143f1882e1bec96f43d98e9e0fc41ec45278ade1b942934ae787ce320a572d3c92b892b7e3a9841515be4c9a1ecc64f041a0f6256fc97111d52b3e4b2876285e7107c1794abb8dde1d7a056c48301592ae6b1b83a8815b1c24373830b28061c9c349855501592ade3b6831b0e9e4d9255ac4830aa52ac698080d7261d1ade8bb84110d6e58b2207c40f2c7d1ffe20b87fe9553596c882433786164474b3095272962463419b4aa58eb608b420b923d23c52a8e19395bc951b200cae24a8b89da13ac041802a8fff57143ff92de92e315ec4b84a87893604aa542c1f70ef107d619e846503e929b63a38a6c8a1f02e48c886352732143c372808f0a412a0610b90ca94ff09fcb274a7b80d21fa4b4349718e9e25c253cd4411bed29de384830b2a8929d61fe93468a1b0ff428648b1ad86584cae2488392ca102a191c8b111063b2c0c68e9484271014203832304260d72539c4651dc11286407876107421282538c0fd054e2222533c283065a0812001c0e30005298e36086c70e4129769f9921692fb25f44c089d694b71b0436384e32ac12956371935e946f058448e8fb2920f000423f8906943b28745ab840f16a9270e3d485ec884b28dc4e141cb83963dcc81b81c920e9072e2128f4303963cba3b2c76507ae0fa45b2493f927e414485f81cb202528ee3188a3a88e713442394125a72e0efc14281250055293e81f871d0e2e53b2332c6a10cc92936028895293e327c4b5d4a4385ca11124edc9db028228ba51ec62d202128ee316904e946f28dc0e081bd206528de83881c51ff528b60df81bd1e4524fe96b893e942f18c470249c7942e5b5a073c0e7138e579250fcec9033a411a50dd4e11a1e585469b4a17a23e16342c78fce94273f6c89844bb898e12ec8a2473182be1cc231ac0ff0c6a5442398c16b200d059e0b3815b204d) (ReplayFast.packedGroup 6 0x271202bc1090d7e015c3bb80850102002c22580070cb21aa43af871f144611a405e8e431555015e040860d09de002c22586cd0e7e015c1e580a90cfa133c4bb40a9800237dc7268db11bca35dc2c883c480af0204306800b0896042400386c50d9a195432c875f0e3e09ac054860b27de24444ff89431f76015c48c41098102001c59180bd0016022e000847f0ebe1c7c045400b88de002c040815b02e2001c39f8939015e241c28c83752a060d7c0848085036a079a0b8c081000e000423f8b23127202bc05e8301120e11741ba810903cd056e0058081000e000423f8b23015e02f44839691011711a4180400b88de5c840408007000211fc36586cd0e7e194c35f865900160f2c3bb815b2bfa0d7c9ac8525015d002e3af97210102001c00580491382022c057c0010ca6586c591408b800211fc36586bf27ca1fa2005d72104ce020400380010d8a1b2c3298b23166e24e405e848308aa2c240058907015e4d541218a9a81031d8c040828701150206045800108fe18e411080070d961afc3af808117e21dd438f826b02e20e8c294860b11921e3c24b8161043e39247268db11b9e271c2e4428782ee02062aa80070d7e19543af86930e3e09ac464856f0f66250c0408935125624943ab849b09be04aa132c75f01fe05dc5ed8296846b24f449884831249088604586392459087e25a80008117022c3b1407d800211fc92e8e4b1aee365c03e8e48826b0b04366873f026a08d4068c3cb0cf9022e06895690d7e022c3bb80d1043e1b3439f83cb044108d6160800108fe1b2c35f85250ca649747068b0b15a608345534221a8720b04000847f0d961afc2928177000e04f41cd86130cfa110c92e88a11c8905a66fb81691c99087e0688177033a1afc04587770ebe1afc5ed93a2833b1b1435f80fd0e4d0346068875e82c300043298287133e2d042418b0e81a3188c0b0808b0c961b3439f86530cb2184c2ef83cb033a51b4b67856301a106760ad86cd0e7e0f2c35f877706be0b040ce416182c21d7a0f3c007000239347728db082c3192c2ef8160833b4d4c3e8846101790586311808b02b61cfc32986592e424d641af80fd0d9a0f2c35f877704d6001c362887f06165044009945f04861d920adc0011bee39346d8942f1bc90346068844105e6002a054c39d0736182a045c7632e42022c11a88830909022e32586070ec602a41d193012e421d7c135864b000e1b1435f88830c1e177c9e9941110aa022a054c64b0c0e02a205ec00108fe223a054c6c50d7e001c3af87632e425044135864b1106102c5f5830b002618442ef917b011702a44f7400b800e000472c8db3285a379a003c007033a07c2003c265000e002c39e800b000e087c132819d089652ac16a8986801709940ce8005000e09940bc821f09ae0c0a003c26503ce0f742e9800b110e087c53c955301fe129c04584d70d8a1cfc53d80190316001c1af835b0a321d74b2540078d8a087c005888701fe29e4253955304ca0f742e984d714f6012c03194fd113602f457e815b0b461b2c32986bf0cb208840b0871f131e1e5422c8363000d056e4438a79017a056c6d381591b85056e0ad891c800f001c000803508c620f43e58dc50faa36a21eec00b110e087c53c955304ca135c0ce89a9109e0824a29820f8e3e1d82005c7eb041e09940ce821f09ae00143f582090e7e002c4d483dd1361226e6ff8db7034a39b23f5cc07033a112c10f473da9562d2a10fc21f05771b1435f8720843f087c132875d033a000423f86cb0d7e0aec292873d16de00143068bf913111cf6132821f02f2136c181c19d0bb10aee132817909b61b1435f8bdb0605087e60582650eba1cfc3298659043e09940f3819d0e7a0aec2db8005137629e43f585df13251fae13284db0d8a1afca1d830393b21c9a15dc91f04ca136c0ce800108fe1b1436686bf0bb226a44e08727057626bc9168bd928e6551a15dc6c50d960aec2ef860914f202bc20542bb96e21832132c76304ca1d8c15d95690ec60aec1818849169512163af826b06a647f400c81770d7e182c205871f17d64e8a181d22d057605dc3af87eb090a0c0a3f5c51701fe50ec14b44858d7e021452d83530eed0c0e3af82bb02ee1afc5ed972101fa4e8a15dc76305760996132807300be040c3f5875e84cb06748c7421f84ca0d7410f835a857719544ba88b9001648b405e84852a1e282407f895706061d7c3b191b70e3e0aec000847f0ebe1d8c484826b12ae02143628bff11361e0a15dc19d0d9a1afc15d891f12ca28843138a16944300045198a211495226e44d8d61074652a25ffc19d0c4125d645c800b245a255c000847f01161b2c4ba8beb8d8a0c1a45cc19d1172301c225c44b010a08ba10fc2b1043d22e62ef8beb1172021436286bf232e58725f5c76314f2302445c460b8f1e102a181c3031c05123639f86530cb25b3c6ec419d97d6182c246863717fe0672246cc0d17f21d8c2468c0d8c162fac605c00b180f177c45c448d891a1b3439f88490795182e246800108fe182c31b863d135e50ec1ee460b8d8a1afc603860b010a5872603cc07245a18e4366848d0e7e0f2c3b18c098d8a1afc39388838d8a1afc05980fd0556005ca088882980f2fac2ef8bf0944316446d1448d981218dc3b18639144212345ed81772e4203f44af448d980e)))) (q (q (ReplayFast.packedGroup 6 0xf62004c5df03ba1a8434990eb136a18442f786db0ee2238491d8785001105a6221816883bb1d9c39493f503b9002657d835f00110776aaf80ce828743ac980838d02860fbc3c2832b172105a621081ba828700041c6930121d6050ca938a4d07de077414382c111d61e4c97481688583222c39686ff16bd0a1e5d08b77170e103c5d441dd949a11240dd82870f0a0772143c84927a609a20eec7670d2658040ee41d383b241220ddc1c128a22d520a1d0eb028619f41814143a602110c203867d038251440ce80ce810f00042ee86110bb6177c87586230bde0b0408b82890dce09e4a9391b527b61bd41a583272b7a0f2c20683cf02860bcc3c28cfb1a1a346468a8c671a0a30d40ec849b0c4a04a406184bd11c2236447188650fba1f6429a853703a606ec0439318828700042ef85db0c220b042f7811704f243ac2ee95270dce46d49ed834b064e0f2c1e795bd081a1bd44da86db0ee2237c46c887522b20a1c1a981430efd0d4e5b68ba1176e2ea4094848302310a1e3c280010bde43ac2ef85db0c220b044da811704f21774a9386e7236a4f6c1a5832707960f3c36d877111c248ec43286f506a6137c1ac835f0d261d9c40b872927ea036444b8245050e0dd63f9859108510d7e2c38d4911ae35721accd311a824bdc62243538db634846918d2918d215ec55a434b888e0f243b183cf0ebe4f4c28d869301b203bc3c28184822f00042ed85df261200042058301022e1d8c067851b299d0b0687593010642559c1c6934b06820b041799301079e0e342f78785065733ec6868d19192e345468288b70d4e1892160c3cf21d617bc16083038f0a1b6c5d08b53176e2e6452880a50906137c3f742c1860243ac11a827f009e1e140ec832b05820c0a1a0c00128a25a549e9815500ea26fa181cca117a60c0c659432b9a622ff46a48303814a120c766404f800252c402780b70e521af417a42358002111c0f38235174a03bcabc969486031b2431795b285e71e145c842d580020d2a160c1411d4a404427c900c822f4ab49a5811723fa1d8a15dd17b000203dc51c4297883245a2146d5b528a2183c2ef85db0c261d9c424934b2d7a110c0e08b77170e2ea45d0840f17790a1e9e9935d154509a619194b101dd0996000884c848700042ed92ae846b4a8c0f342218fee1054548421f8842106c547421186362312107cb2f16a908365cb8ba716c22dd43238bb883cf111c4eb41dd99da161c66b4185972206145d041b582c21d8a0cec15324be05520c2cbb70b0e2ef20b8c341174105a65ce8625173d0586000811e82b700043f895c2826b2f0c5b7407980ee01e2098c50908e5034637c88fa817b1b6409840af805e084204fc603013d02a63ab8684811716143dc4085919605b203cc079120101f625c85c880af10b4463400f955e0f4c57c400b93362a7c1eb8a90800f45ec4ee830b13ad0006007800b000e000423f80570c7619044d7808480af003c065800a806f31bc632848318f9003e007800b03e218fc005400f8ebe002c00788f90ec5003e3b18bed0017003c01b873f00ae0d6c5ed800a80af002c0308019027202a49b880370016003c0038184801702a401b87610e3e002c26d800f0d7e1ddc0038057015e4dc403e808b02f2276409a408b800211fc4d7944b01160cac3158da711a63802057c73f06b60d640bc925280fb015c0548037001e1afc003800108fe1b2c9b8807d27ca1694a2586bf0eee0206570878915b501f60408057815200dc3b082690e3e002c26d800f0d7e1ddc003800108fe1b14365873f0caa195c31185cf0bae1bbcb4f838724a601a44ec93e506b2058403e40378152003c00580070d7e05fc3bb8057006e02bc005863d00ad02be49c8789129102a6007845700161afc362875d0e45022e000865318d631d463140818d7e4604007c081001652ac007922c81030204007800b000a022c4c9871f0ec2135c2b782088117003c040800b000a001c35f8775011626a4057876102fe00dc05440af801e022c35f87750102001c38f80a9815e225c19585a109ea2c12045c00f001602042ea85d70d7e1dd4b7d80070d8a1cfc042803707061c843ae835c810b000432982348103002c04584d70102001404282090ec1022e35f86c50e4a02160ee800a8103002c31e9720801f002c002808102f221240078830800b173c002408181020214107808a810b02043b080810152177c04240a98d8a1afc4158726810b002c0078005011609a4040873f06ba136c36680a9010a10041e69355017a17644d4817313dd02f630488968153000423f86cb0d7e12341558bc48117501c040c00b00ae190c00284d70411015e005875d0575003e31b800b8ec6002c0bb937f001605dc02b91b7001e50e43af871f000e099442480810d7e1ddc16086cd0e7e0342040c001006a39346f281691aee38347168e1d097e0a34021821080af002cab480070102015c237808b0d9a1cfc1e586bf0eee002ca1c82c1000211fc36586bf0a4a2c249b3925c811711bc000847f0d961afc02b8525001650e404080070ca60d4c56d8b09166e0e2c1068aaf010a121202bc00b010211bc0ce8177000e24e44af400b80ae002c04080070152022c05e8b228117001c045410980ca017c2bb408b81162c8a02bc5df0212015c054c0a91c06189c70240a98c56) (ReplayFast.packedGroup 6 0x1e02272c00109c9157e00093808aa7000438d42b580020ad2285c0010a1513fe00084fe8a9300045e7453d800228321b7c00106dd14a600088568a230004288452580021fc2287c0010a1d128600084a0866f000419b451980022ac2284c00114a914160008a4289eb00045274239800208e2274c00119c50abe00082ae899f000431a44bf8002484a25ec00109d10b9600082e4896b00044f344b380024bba253c001296512960008a00892f000443144918002268a246c00113d11226000896680cf00040334485800224b2239c001107511be000854888c70004244446180024af222ec00119910a660008298867f000419f40a38002028a06bc00101ad116600089c888af0004a67444b80021f12224c0012b1910b6000969488570004a7543dd80024d121ecc00124190f160009630872300048d3438b800257da1c3c0012be50e16000880486ef00048d2435f8002549a1a5c00111290d06000953685db00041764335800253c2181c001255d0c06000949a85cf000429e42c980020b9a160c0012945048e0008122851b00049c1428b80020dda143c001294909a600093de846b00049cf422980024e72110c0012769083e0008384841b00049cc41e780024c220eec001072106ee00090d4834300048f6419d800216c20b4c0012369025e0008096826f0004368411f80021d0a003c605000d045e45b91e111ad002637293da800f184c30785ef0012001c08b811f08e21844110849d0f0a2ccc57f8b29153e2c745a2932715be23b45709245260222dc576411f823e183c59a411f95422cac2bd8b490e8e2c04238849d168e1d5cb5e87f72b421ac4577831b26022b8a08bc00908e2001c3078611093a045c3c28b0f16662ca458e8b45153e1bf426f849b08424c9c12f88ef11da089c43292450a6e22dc05d80c315da4aec56441178002176c2ef8b3516562d245508b1f04522c4c98482c10601001e309800681cb52c40dd404f8e125412003c0070012013c2ef811714ee11fc307899b088a047c09b840501ca0b1c107413794ee4c044098a1d277a0c8c5aa88970e51047e11a93bb09224ef4013859b026d045e00085df000e559c13c804f001211fc3738a7727b6183c2ed861101ca4c241068f5b069503965c88bbd17522e845b686db0aa5001e2ef804f0012001c20380e50516033a072c611046a4eec9de83030f0a0a32003c5df009e00243118471022e183c2ed8611093a0c849a5930100660c04589960909224ef424983410d86008c01487670e5212ccad9800703ce02dc42491c901ca248c162868b048a25840af898d049656fc92a805b0f2222cc93b869909360684a3a8e83031e3d4a027c009009e177c30786110bba05a40ee8a77088a01441918269033a0a1c000831f023e26c41ad41dd800219f420384fd03ba02dcaaf84a517c905a6a28823505921b9c53b844501de52c40b492a301b245ec1a7806f12f90b2633e8407110a0702145c0b70172008cb0b4235827604f4013828a809f000430885db0bbe183c00484710c46127401993090582045c180832126962c4cb04823509224ef424983410d8600a43b387290966013cad98007117e2124122898d12c2039449187f302be0b22160ca772ace0b02164c4f1049642a441987c303924772145c077091502a639c80a8838f071c81141198002252a05fc0cf29620b22004c6130c1e00241af876b0bde18443c28b29161e251c5998a9f163a1d4c37e84210efe23bc4768865017e04648758b40823321d442e92a909be15ec32786d70e96120c8c392f30bc2227493d85990a0a046419a825109860a2c2e287aa86bf2cd42ef8611163e2a845a48b110db62cac2f790eb168608a4b5e8b010fee5a0c312858715de236434993010d6e1ca4520830b159908a65a18b1109be17bc1149301263e2b8c5208ac907d21b9c38080c30c4a4f6c4708b4710ca4bd2114c94f0bde2bbc114838d168d08a60a0875b0906193c26f86db0ed21d1c2bd86f9093622dc054888110fa08a4954885d10ca157c439861525e6461c28280bf02324adc145869502ca1eaa1acc84b0e5a2c6a1a9c6e719ba18bc94d432b8dc21c92179c3ef2ac908463738275061626042b14087863e0e3a004c60f000243ac00482110bbe18442ee80870dce549c9ed8d5b05e62ef45cb800b171e2ed45c28b610ef61b5cb5242f385e60a1e597828685e7014422286e726020bcca5892a322f605a415e835706450bce22282f3037706740774169a9624a8c8bd9626810f000430885db0bbe43ac18184070cfa05a49808087084206ec1bb876282d3110c0b4927d03750c0e5cf8bbd172e2e3c5da8b51170a137c37e8ab8810f021c68d42f3888a0144077953f06450846000800921d617bc2ee824304221b9ca9393db05e62e7c5de8b6b171e2ed45d38b6114be1d3c09484832d864bb408c42f38002177c2ee9527048618442ed9309058300042238763023e146c51d42118486045a0a1c20d1779021e6af8c0f190644ac6a14009800217bc2ef86110bba021c0a180092a4e2cbc160828717222d645b38b7917122e2c215821085831b6c87589b50ee2237c43a82870f0a0d4a143c40503bb111402881ba801317bc2ef86110bba021c0a189290812177c0ee86a10ed243ac00487851a1a346468a8be718ce3304682857b0eae)) (q (ReplayFast.packedGroup 6 0x1ad4390421b9382129a0e8c23502a904be20888a914b103460688cd10012489c09783fb18d504be10d8c9d03a204ba10dc15b1a7203443d88cd0825f0ccc0ad8d39001204bc6208bef05fe09bc18c839715e207d469a881f1a6507d61f2952d13420e4a0e8c0d119a24c6c004c15b1a724acc0048bef02b634e40e882fd0e0a592c0688cd102b634e4519812f00122fbc0e882fd188207d46358439193a1a4c1b686a11a6907d638282790dce04dc1fc9567252a11ec08c41d181a233440ad8d3900122fbc38286e703a231acab38123012d074669b815b1a7203446688b9b0872327420683e9072e074441f846b03b22c8a0e8c15b1a7203446688b9b08723274410872480132c8c519815b1a721f0469992b30e0a34dc1f680d119a2002447086250bde286c37283770e221a5a004c0d119a2056c69c92b317361ec464e840d025e310417f826f1006475cabd92d907e233fc68e8d350aca00220adcb9b1646056c3c2951682b7034466881d109ce1c1c1a58cff17de02940978c41086a034466881f103b20fac17f87850c2a34dc371815b026e0ed476541d18efa034466881d118d60c84224862083a333fc68e84df025e310406184350dfe1dac0688cd10436074469b81f511de219429b8495093a34d4328916126362fba0fac12f188210d439685011a69074667f84df025e310437f925711c2236443291590a6e1cb424a849d1a6904be09793bf0dc6034466885dd07b104be69b80d119a21e143f18d3881a3074469c861d03ea0344635812f193a203c98793010d564e92097cd2d1736104c09783d703ea074469c84ff01a231ac1d38a3306c60c743ad8141023a40a46e6843f057a15e43e7835f17de44141f08835107217bc41287e50bda0dcc0c08467052d0af651981d11a7204bc3e08d330eb60c740fa84ff0eda1e9c8bf92a92a722fba0fac33d025e0f3c1d686a11a6a074469c86ab193a0c7427f80d118d61db40fa8c410dea127c1a38351023e0af42bc8bef25ba20d4882449f9a3a2e6c69a8763000a0b042668d2d11ba050424d900f08ce40921d6c33d01a231ac1d6849e89ff28cc3a287c11a65127e18f8a332602260c35086ab07360014160917900f60e3c0fdc17903f612021d6c1d1240234e219ec1d11a721c1409780d118d628cc3e0880f0ebe1d846998c9d000a193c3a28d2d041212848db80390af2298c8bf849717dd07463c2812f81a231ac69b86e30a021ddcb118d3517de04bc37b81d105a700142dd41d1964634b445d8b9a825f03446358d370dc62c8c9df85ef0eee0f3c69c92b3081a04bc64e85db044104be0688c6b1a6e588c5f78271063a476c41c87e5173607640c183ad03a21e2c09787bf11e9034619983a701a21954068833305a63104a018a7709b20d7c13a830b0e121b8c3ba94b510b60e148e7833f2cad0b4e068871b1a7210541e8831b0dfe296491f88f317364c9469686e31466140491381351a6a00141ca8751067a1d7c2de8c9d0d5634746a5872e81a30f4418d8a331a6e1e1469c87c125661c14699840d093e48043958c410ffa2e6c37a8a5904e654b468e883717de030c38091d710ca48ec37382d31e02187417e8d3501a234b224fcd370f0a34e451987c11a664acc1998a6d07a20c6c1d38c9d072e127c41a881b26da0e4c1038bef087e0af6373830b04ea500c53b86f5057a1aac27f9416893f34dc3c28d392566103438283d1063629649d98c4117de0c2c373849f28061bd4455902b070e58f2395c31b07a245dc52c8c4124024a3238dc71b0c3e347238dcb9b0e3620dc3b6821b232e33fc26f85011a6a563c395827318811cae38d8835104a480464e8725a6261874696471bac922c8a37ac61f25191a9e2bc811e847f08fc1e446698116079a06dc5591a1a036c68586e30e361dd22acc6130ab11976305864a88eb43ac3448f5b08ea561208ec155023a1a9a2accd070dea343432e8c3103e22c1c5c5870f0f0615642f793bf0fd9156621d8cb907aa10f464892cb10721e5c0c181e5081a1f6418e870f140a15641d6809d024e1e2468584fd277e1dcc3e085df0bba33f4b0486a92096155433446f58f0e341a32ec6f50cba342a37ac7891a0d197616285012566342437a8c91087e4f6498d8c6117c2197459346f58f6232e437a8c31244e4efc1e7871b1a1a19e45c586bf1a0e077c5c58b07269a187c67b471b8f0e181c68346f59a16036e3c287891a1a184c6834095a546025406d46d18e06428c66987228d9b2b2c3958ac5276e2b0430e8ac30c3e2afc3958ac5121e1f048cb8ac710ee2af2365ca350d96114422990948d9728d49bd419388ca064a362c78518511af63c28b988cdb2e9417a421587360c9c40786bd0902129c33682148d7f18dc30546bd864e0e6c06084a7071d1ac63c28ae28d530b9439346a7a5ca4f4c1ad46998dce05a234ac73b26251a1653b835f207e447204ac095026d182e303860a8a931c142a4961c8cb3248499c93128caf0f3c3bb46558802489a329c1d907aa5772321c1292da918d623084468c2b3b24aaf90968c1718e40034331866225ba108c4050422101a2f0c757150d174e21a88668b9f29fc13445c9a3320bbc23945c5966a2cac5778b1f1542045c5a345bb8ec60d1c2244001800246b22d8c0011649152e000854a8b4b00042dd45a18002) (q (ReplayFast.packedGroup 6 0x47a22cc90506da2524023804908ce03bc2ef93be87cb013402587030d210db61f2836c881f0134023804914610f96309878912710f7e2c08688824304844fe818a87ab1abc08f43c58e9e56e219dc1f906750ea6382837687031bfc992433b86762cbc57f433b87ae0fa45978ad0862f27341eb89bc86270a2c3b142bd899a19bc3af42af8dce29dca01835f061622ac81584d9119d0a6e31d86be852f24dc4a6838084b70c841fd92ac837f42647b081bf20c1042604a848501a902f6084801a815b0f540ec818325961f7c14b400f801e2a6c59680ad15f2104c12d8adb017a2ba43ad9313104625c406840bd815a2be412d8adb2bde003c54d8413165a02f420086f101a20a6c18d87f514b209b4562838524022c5c56f8b3c8537096c56d800f015a2cb457c831b01a21d3c2bd876d106a562414d40bda30a2cdc0568af904b62b6c18d8a9b08264c2c05e8aae84b7003cb11825b07360c7c980880f0436035c1c784810d4a43da12dc0ad2c462abc0078a9b15f2104c5968ae902820c743ad9105106a20949228373072a096a14dc5011671096e3b185c10b56003435341f5823a53fa056c0ad27b22b6a056c00f15362cb40fa87e3167a09fc0568ae908324c4c41288ed0dc614041c2835883eb2b149ec931b155e0bfc13780ad15d22b6c18c839715e207d459c8b370d3e1ba47eb40ada32e2c2498d8aaf127219a425681e7158a2b6c13782ff01a20f944238b370bb6492a007c00f015a17bc3bc82d303ed003e2248317232e2c242c080d1078a4c6c1818ae9155e003c56d83970dc629ac43c8b36815b465c068861d244e2be42248317161205a459e8421079e00143af85bb0d262b6c200874f04b61fd452c86b9158a3d6c0568b3684b720dc95491871eb62cda007caaf001e0f941818ada842307640b441e18de24bec2ee877482d305a45a6820f176225b43e08bab03c20f7c1088b730f6248045c08b5d03ae2da410d894084232a6c0f09227175e0f7c5d182111702103c068421183e22a6c0f083df17461d6c1b1820f17624acc2068169169a1f8c5ae826f05fe084437284e3002216845d68511057a035c349875e84232a6c0f09227175e083c5d8896d0f822eac0b48b4d07d62e3437695c52a4218920f0c20f17622a6c9598169169a1c140f08b81261a0ed43f18b7316ba08445d7840b0ed20f7c1818ba30af21d6c12d8bad002209645c68a8d1101096e0b48b4d05fe09bc1078bb112da1f045d586d9256610343828a9b0df647ec3ff84dd171a1b9409b421182d22d341078bb10fc62d7417f826f0e0a4c345b9850127b22eb45788b6883c3083c5d88169074e101c200850103c22dcc90081fa83c305a41d384070a022eb49df86e30802083c5d88b4d220a20dc91d85db023e12841a38693026a2e8c46b861f172505a60f886e7041e2ec43828a9b12da1f045d5864f07be2e8c30f8b9304b62eb43ab86f902d22ebc9df931b2c46465c2ee8b8116d203445c681370eda1d3418d857b09be1b5c13693c682d3083c5d892b303e21b9c382896d0ede05a42a480b1143e11641a083770a4a0abc21f96e52e4a24ca0b4ca9b07de1dbc1ef8ba3041e2ec430f8b9303e2096c5d6849b12da1f045d586e705121c1410887210d2619bc46b81e1114e05a43c989d507521892108ca9b07de1dbc1ef8ba3041e2ec430f8b9303e2096c5d6849b25660a24382950f03c205a410b80d704220d041fc88a3027908462028211260210fa0b4d2b30dce1c142ee85db02d20d7c21f8221080907868578ef703c250540d490690bbe449212dc61f0dce1274350802d11564f6c12d8313099624ec19d859b05360a7427e43df841e18745d8420f841e29bc373877d244e140498d8b95079e0ffc5d68b8116d219443a880d107be2e8c09a80050b0205843af869322950f7e2bd8adf156e2e4cb368b5c841f29bc1078b81169a2a6c9df8501175a1d448cb8b8d116217742de8b5c875317bc9df86ec841f29bc8cb80d10a022eb437b83a70efa2e540f886e3169a1dac54d896d171a029410784dd09be2e4c383961d0cea2eacb0484831dfa3b3428284691dd5083e36f865115360f7c1388ae50d761e945ae880710be1c24abd83a905fa52d45d541fba56610fc1cd831f101e4c04355820f033a0e3c0fd85d882d7130c0b5879e8c2b00148bc45478c2a151ca3c46b5803e2d5a34ac34f023d19de2a1833e8c2b14fc8d544d18a8618e4268833e89cb1b9c27245bd8dc60f622b2c22d05fe09bcaa145278e121ecc0ff87268a4317f497444ff8aea0c1a23ac6e1002a1a9487580fd1eb629acac2847513060074377881724d9138604483b72ab913563ad8694893f1e14681448f8c821ca223dcd430e5a34fa235c67d138d0e4e234954a86031b9427087070ad60c0415793ea81fb18142b7839301fa192cae786e52d6603ec399817b0ec503f6ae783930d4a15bc37285d70eba138cb59860509aa1ccc9f185ed023e03f448d893288cf018402f81ec87e31e144bf4007800e192a1f0c72f0ec50eb60bd920e854f03f415343938ade594c53186050a4e03f41c9875f15e61d821c9d6530ade298c30285270dca1484032801d072619dc247439380c2018c0328a7086db1e144a8433d8f122a7a15ec6fb045a47a211ac633202501ae11a806b02025c3a11ad1bf0c82) (ReplayFast.packedGroup 6 0x184c0b482af153a1824549861d0c3e2a6443b8a94802f005c09043d5802e0f521f0c01707c101ae00b806a8947005c3344467802e149a1a9c01706a5118e00b8ace8897005c47c4437802e2aea092c0170249103e00b89c287ef005c3de43f1802e24421f2c01712bd0e9600b896480bb005c02e41ff802e07fa034c01700d10e0e00b8382833f005c0cf438b802e19d21bdc01710290dd600b846286db005c98b435b802e14e20dcc01703710d2600b87e88653005c3e74317802e112a168c01719b90abe00b87c0848b005c1944235802e1eea045c017011507ce00b87b683df005c3d9418b802e1aba0a4c0170f5904e600b87a88197005c3ce40bd802e1cd204cc0170e5d021e00b86a28107005c34e407b802e1a5a032c0170d01018e00b867e8057005c0154061802e01ea02fc997271501363c48b3280971c1402392b3076a0dda024c0490c6228f2024c2352075011e00b879d060500760f5896b076e141a00bc05f0c9a005a00dcf9d03923e1a00cc0d706b5005e065801d0106006c0f9806100be006400b806300ca012453485fb008e02d450a818b295a076c2ef80bd1daa0d2c052899c808f020c3c68a2903e6006c0248a690bf60074030805f0032005c023806300ca062ca5684e303b611744dc80c30bbe3d62024c01d010607cc030805f009a006400b804700c60194024878d0dca15bc514818b295a183c30284e314ae573422e888913720d0406187031506126c0ec8f52809307cc00d8083142a180c00e806100be012c00c8017008e018c032818b295a18445148087257626e40618049076e0fbc0ec8f4c8093011c0248098810f020c02381f3003a0184031805f00ca52b400d8a150c06012404380998bbe039a043c06100c6017c0328083295a07cc00e8019002e062c00d8a150c06011c0248139076e26741fb85df2ab90076041801b03e6018402f80470092018c03280870132032ca568a6902922854301801d0111052604180cb013203f4534401d8092011c30781f300be005c00e80650c6e18145ed848b016a1fcc214824509e216444ed90a88273020c28284468133188c04192910035021e030801903e6021c09c8049008e020c04c87f3019627440948a4681971e1400d409981060fc400d408380361dbc0f9806100be184c04181ef019602641b6808702921a3420283172bb9032e0f9861300c2017c0f792b30e0a006400b85e903161a641db85df23222f6c4b540998c26020c0a4806100be07bc2bf801b019602641a4414992f607ca065c0830c2601840f9805f03de006c3b792b30876141434684070ca502663c48a612c8e277a041c613095a006e04c804d03e60abc065849d14ca079402582d106ea17a42f3801b02921c1404192b30d320c0c1c583b7169e423a0a4c3a514c9006e0f982af01960dd42f385df003217a4168809900c2017c025801700c601943d88327010e006c0a486890272358447385cf078623a427e437585a20264026849d055e29941ba87b1086d0dd602381f301320abc53281e512f20124065834901de0e2c21d84368693012c02380490a210b4604c897903e60abc0658019002e011c02489fb0316194c0778407080a1414043843e855f02640f98019002e011c02482d113f6119c0c58979081e03bc32984070a0a11141f28617055d0b46030805f03da02640f9804b008e0b440c0897903b21844512860f0c26294c544875329ca1bf44d987e706910b4604c8979013207cc030805f008e0124031806505a22f6c51f81eb0fe62224094956713990abe5298619055d0d2695d89e485a3012402386390c6e0b3c04c81f303b2103c02f8017003a011c024806517b628fc3f98129139a559c8c88833048a14bc1ba8a250f1a122a04cd3bf03e6006416880170316017c03081ed0c1202d45ed80cf0692005c02f860900320b440c5806103da0074032848b0c0e011c02490eb06f605a404c842886f707cc5ed801700be02d403081ed1352091400e80650916011c024862d0c621a2c85485770c3e0dec20783750b4e28ba17dc705026d0b469ec806100be018c03282d128762224304850c85a307cc168854900c2006409c805f03da011c024931b05f6128c2ef85068947011c02582f100c200640f9813912ba25544b4895902520bfc25142d18a92018400c81f30272017c0f6801714ea464417d82d08a931b8c9df9227076a152431785dd026d15260f385db277d0dee030805f00c601941bd415b8f0e056a288d0031e8e0724820450584ea0c2c3848fba855f0abc51244dd8f0e05a2041c43b01050c5e18b84dd07a227ea26ec3e9062d12b63c48168871726cc53e822d13c90db621c836c8107020c434838a86f70dec0b442fb80be018c53f82fb062911664779326810f012c0248086886f4a441d2c78715110e16384866c86db0c9c42042fb8096011c38482fa855f126c53e41f388ce07cc1b69227129108ae9df82198e120aba0f9c4590032005c8ca8905081e12b410c822b080207cc2bf89430c3a187c49a849b125507ce1b689490de21164026844504ea07cc4a183851256126c49a8349800a0d22115c45906da25241fe843709b9086602f806500c2018c1158047009224641d2839704311376485805f008e012403186cd062a0bfc42140878736021a256c36d129200349df84818bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f24a11929b2a3a538a074c0a125ca07c40748041005e05a400485df027a52740ec805921420574a5590bf031a063c3e1921b028220b4a1183330731063e12781a3210d063606f80eb1e9e542485e413d813a598c4d240e9a01603961088008814307c405040b382b200c402084b917950286050800903a605a2050c169001202cc0f8832325ca06440e0818f0142212485040a182d207c400480b306464b94077818f1d9603a402c81910382065c017900b008206340c1839502ba0284843824f0f4221ac365816901de13d421280e522f610ac296854d0afa0ab42ad83cd014a2f5a072d2c505c20392074c0e901d6426427a90bc8143402c0ae8ecb005e03bc004832306ae4d2449f81a3027a03a405090990a660a941b38bcc827b016402087c30b46169c09e813b217601dc01394828347094c12490990a6642420cbc00906460d3c1ee418f837a063c754419183360644765418d83e20024059832300de0a1a072c367190d02ce0b48009030607c40b48229014e002407783d1009a065cb2693d302a605545aa80e500ea01bc012801f01664674271851f096a06fc1ae86c922320f3417884a518b2063442940a7a5ca029c077419782d207c407785b7036901360cb819103463e4a00cc019086610bc6254019982e10d4656400f8842107420984191896339c98f8cac8013109c00486cd001e0e441af830b0dce1c2495988ab087a29dca01902b09b214ea007c16900322be4209804d1002002436681f1001e2abc20392b30c3a10f45968ae9063a1d6c0a09235106a2094989837303ea2b6a00cc0090d9a1f8c2134009884e006457c8169083a01343b487b1055e2ba459b83410c9e1b54004804b06a62c24557826f0f32187c58b4009809a0abc59b87450c9e006457c87b115d205a43b4800f15b60c6430e8b2d09aa15ec0044019884e18740268893074e0b1400792b3055e10fc59b8481063e4c041cd83e31306086c00c80d7071e084c11e4481809a1c1413983d7074e05a420e82c503e2003c56d84050fea075c41b8aaf23ae1b9c30f8095162e030c96c84691e99109e59e878500990d06113822d005a2ce20f2c16903ca12b2054c4270282126c054422b8b0205842df41219606478c586411b963a478c5a2404d801e2cea006c11b166a00343098b2c801b013457b811b166a003436681210c3e2c52006d3bf02362cd49139201045610040068480825f1614015411b82361e1c9e28b2c8243048456c88c3106e21942568613165a3b7c1a041218dc6588c5568657024204bc1a0d1970ab10b461a082d08a4f0c2c13a96288a230fbc5734007a692509400343f3ada20fca286d5792aa10b6630f8b8525661c14665850d075e480465f82d9191618742718cdf00220b944fa96870d26045c66a450d99962e1438284a50a1a32fc07e8ce50c3a0ddc66f826d19aa1c04959840d0b8615ec28886930d42416c4fa451181861c14b43921905fa155496c8a27101a031c4fa450d855e33ac30e861319be332c672887719a90cae352832a875f184c1d743658d420d9433643af8a1a0ebc30e8cd8875f14341d7861d0f12337a1d7c50d0e1e1e0c9008679055e4efc28485df0c3a2dfc0e88cdb09de333c9e083ae8a1b0abc2d1920109de14442868c8719c205040688483240219e40e893c1201a266457c450d8c3e1444900850d0be2170c2938cc71912077c2ab88912409149e8a7887710e2321443692048a1b330c3c48cd5277e489c28681e10bb61282288c1691706187c5bd887716f9118e231807707c914263718509072e1c9a286c6930d4248744fa44a5894a30ac28893c50a19144625286c5185514363c38c24894b1874611861f0c26307c61282af184e308443b8c1d232e1e2461441dd85460772226d45101ae04f409d85bf00ee485220bc3a700a257521e8c8ad244a28da0cbd049032e3eaa0c3c123030d031e92280c6872f03e4252415b81861becb5b85370d26056a12dc0c30df6126c46b85350a6e1a4c2aa815b8d724b6c39440ad9712056c1cb825b01a202b461781df082e317c3d88cb707a2187c67a934d1609105e1cb815b04b602b424f87b103f50e5e24f8d01191e1d640568c2f082e096c06886fb089a32dc3c48d030dc64ee49138c5f07fa0c641cb856517bd1136056815b074e3f0a12dc61302b7144468240ad84b6340c056815b1a0a078638492270fc60784200415b84b6340c0568c5f02b633f424f8d010dee2c145c48057084232dc39685bd11da11344129313191d12668f595d1081502b60568d0304b71e1468286130a1902b65c4825b196e056c67e849f1a0202b464792011a0a1bdc9138b0507fe22ec5ef40ad99fa02b4582425b8fc6149c68186e3258612642de85e304b5149e3f1929882b7056c30e8d0482b7183c0ad449f893e341430985268a731274350838d0ec216d4427917907461f1a293c0d10a021e24681449f8a02127a0a4c8170292592a288c7851a061e1c9e280d0825f137c061870104e61db417f86df262204bc405873722b914363c480d0851f2e9422596e48447088c14745058d921b0c07c81ba821f3bfc89c810f17663dcc2ae9132895b14142568a9e8a0b048455084dda78a1372278d5b7261d12b6090878515410eae18e83aa86a7566c02583528243048419ec61302d1048619e93bf152e) (ReplayFast.packedGroup 6 0x66e384940309fe0d220ccc0692c9505f61809580810302040be93bf15c10206040817d15c102060408ae30c0e06563c3800882fb1ac4040c17d15a6184c8cb808082fb05f456c8613055e002430f8add15aa21dc56b417d8c2e05f20c8c789001105f6040800902fa1e1c571417d80122b5c30e8ad9055e465c30f8add15a621dc56a416fa17e402c2d390ba82d71a44a92868e82cb035c9804163a77a5784394415981061ca20a6d30101ae144a0a3c0890c520b3a09fc0d90e0e06ea096c0890959049e2c1847c805308748c58029091643aa092c1bd0c5a3d5a026c04d16a903a60748b3e82232bd44b540f1876a03c2075c55101d503de0018a0680f31084163407380e601e2078c3c3024903ae07b8490815f14944d34043808602ba04fc3f5013d03161b086a50ec102ae89a913b206e3f74899859100f902763b1835b0ec101fe94b850e80ef24a499f806793da06ca01fc00320da07347b540038452000c01f81a710921d8c06b800280b71514239850505cd01560028762807f0be400140219dce06547e24003800607ac01f8055004203d48d081f103320da4166861108ca277428e40559f0e06547554021800607ac07a942903da07c40be8623141e016c0ca8eab00423c14a86929d0ac100860f580f500420b34001805b13d646840cc94d500a9016e0f580f503da05f450781572ab250a40018f870222016c0a3950d0b46019a02dc0031d3e066c0d981eb01ea008416694291f0e46840cc81ed02fa283c0f8862329aa1f3444685611422015603f935508de2772010c1eb004205ec228819880434e6c0f5400383d603d40f681eb03e2055c0f5816f1ffe3e7475f8003021601dc0a387cd111a05f4507817b033206b40d9805500b6008203bc1eb02fa283c0b78fff00ee168c2d3806791e2284202dc07504a6093c831805b20b1015631180550b9500860ab81eb02de3ffc7ce8ebf0006042c0a387cb00ce01040be8a0f035a06cc017829128ee130c25c879b20fa284481f854105864444264847103ee4664010801f0e1a0dd2033c1eb02f606647ce8ebf035a06cc03a806720b2016c03fc4650a39019e19981eb02de3ffc020817d141e05ec0cc81571f3a3afc001802f049e068c4e980eb105e05aa02dc2a5069a55e49df89128007049c04e819500b6000a01fc0f52851000e093809d03d6000c9c38a0e80070654001813f00ce3ffc03f85a3007d01fe0ca8127013a07ac001813f00ce3ffc085817b035a06cc1b188a520b2281c06f805311821f2c99490810896274c261862d028900fe093809d03d6281c029803f0b4e52dc508852d03e246acaac86410f36148c25789d30b2213e424f403f82b20654093809d03d6000c0bd81ad03660d8c4529059140e037c01f80530f6a49dc3e4807f141e03c44e984c32aa24e34126851c80ff049c04e81eb035a06cc0ca80312756274c8d081010a3a1d740df84c52101000e0ca809d024e06640f5813f000650a47ff836b20be281c02983632ab253540f681f102fa283c03f87b50c82031203fc19506d6417c06f803f00a60d8c04e812700621f24a8388c1025a0592001c09d024e06640b181eb035a06cc09f8a0700fe037c01f805306c60654018807300e20404081814d0a3a274c31181bf0322417c00182cb267a167c2d187b501561e8450784b70b7228420c8c127013a06540d681b3027e0d8c0df89d302c6281c06f803f00a600c406287b524ee1e8412b81912a2612dc8408fff141e28442dc90f0818b02744e98a0700fe037c0629497058a284411d844700520dc20c8c16301be00fc0298363032a027409380310f921e8412b88c1096e05960e99080829b027409381c0827f04fc04e8127059a07ac0bd81ed013a07ac08084530a3904fe04e8127059a07ac0cc813f0202113c28e413f824e02740f5819503320da4a148ffe80a70274093813f140e037c029413f824e02740ca805b83d603d41b194d503da46840b781991ffe0dac1b4905f059a0bac4304053824e02740f581c100a618fc5074053824e02740ca83630382188c503807f007e07ac09f81f501563ffc32089d300a6016c28e40ab824e02740f594d52ab205940ca803102de019c0a687af2aa2066401389d30a3a094cadf81910f46420493485910f36122c33984ef015641620fac419059907060f881ea827f168c1b18141267a3ffa029c127013a281c01f80eb035a06cc0f5819500620404aa891a103e2055c0b7817d0332188c7ff81cb141e130c09f87c30282014a09fc249049e417c82c82df054a57ea029c03f0062014c92c882d02520e6202dc09d024e0654503813f0396130c075805b20be07040fa837d08ca06620fac19500b6417c04e812705fa07ac0d681b303e2188c07585550216056401881bf0e52435c14881d39422168c87841c1813a049c0ca81eb035a06cc0f8862302b200c4020836302821f0c0dfc1eb04a609340cc851520b103c6093809d03d6040c460812d0b46284429f84cb0c82151a02dc09d024e037c0f5815908ca06641658247006201040f891a10c46040c31f89d3141e130c02d830510de029407841a585ce50da0d1c5430c82482419f41978e120b24391419182ca00c42618232831b07f414f96ce82bb098404340ff81fe0182074d651034a06c485540e5814207c407480e51d96)) (q (ReplayFast.packedGroup 6 0x4ac8f384f711da445c228847a812317bc9df860f000e01ac69780fd015a137c3b5809100ae34fc3ab86510e521d9c2eb85d503fe01a46218bf32d861b7c8b088ee8123015c2f793bf0c1e001c0358d2f1a7e03f405685550ad2347c26f895b0bc1015e2f793bf000e01ac3078d2f1a7e1d5c07e86130c22350c68f86f70936022c048839b18de2ca44c280570842335423d849911de310c8eb88652476056a04dc5ef017a0d24359409180d6001c2f793bf0c26350c3088d1f1a7e1bdc3078d2f0936022c07e80ad09be327c4d5841b0cd6097c477822710ca14dc05d8385061e099c8d080bc811703f400380ad09be17bc9df860f1a5e15542ba85730a6202644328c9f11de19aa035c00701fa00de0cf86130f0a2caa014c64f0ca2344a003c02901fa001caeb85d50bae17042f793bf0c1e59ec03586130af600dc0ff81210122026c366861108421d4c1c0917b011504862ea85d700d2554407e85ef277e01ac014860f024205643568991094e0a1c1b08a0b0285056607e85ef277e01ac2eb955102421d820a1d67d132a082a090c5d70baa07fc03485ef277e03f4307967b0af6184c01495d70b82099440480850c22026c36684210ea60e04045c8ed248a16a412c84950f0a048201bc007006e022c0a1893328161d740ac4143800e175c045819b06f600dc07e85ef277e184c03580290c1e18f439482b3174a1d7498a86cb088a111c19383b72ace0e3c01d91cf26ee58a2045c0370bde4efc07e860f2cf615ec309806b000e17542eb85c10052050c04d84210ea6046c49986cb0c7a102c20389ad0766184439482b301ae17b40c686930d421ab41ae808b08ce0d6410386d311de23b495492450cce16ac0a08aea82870244499811b8eba207201bc63f000f00a42f793bf01fa183c01b93010ec60e541ce839f03de1974b3d8007234259f4aa8806b0c26184407a80fb0e520acc5d281630d420af408d83cf08161014aa7819b2c5208d410395bd081a06f43a781210bfe04a46198d1b068a078c1c041218d9a2c745a28b0f1682030c24d84831ee9046eb1389c7169e1fe201bc6110bde4efc07e860f2cf601ac309857b006e18042ff8c9519f2346c3aa81410cd623b492285af071a06ca01bc0fd0bde4efc309809b043e0e3401b409bab922d2201bc5ef006e026c9df80fd0286184c307967b0e1206ec32e817b2ab246840ff80f50e522e9417a8693044e17141ac88ef2476046c2fe8120837703f42f793bf0c26183cb3d803701364f4c38480290aea15ccaf0950f074a4fd40dd89c70886102c34c83b30bca047a0a1c709277e03f41e781430c9615d42b98457074a158c3fc4143879e1c24320817b2ab253548d08a7703fe03d433e8ba505ea43bc08bc0cb023d026e07e85ef277e1d9c34986a10c1e59ec03581170c26171410f80290135045e30085ff192a33e408b8d16813717141ac88ef25521e145879187168101ae4c284ac806f01ac2b98575039a0e942f7809b005203f4af08569277e183c9e995190c26111c01b814303a623fc16b41d383ea16340ae414397221e145c740378bde4efc2fe8037176a050c5d38bbd16ea2dac327802d183215ec3a9876b044e545201bc5ff0bfa111c21181d3187a07d42c68589006e120c72b8cb10ed61d54375918283eb40c47b681c32171074e65a8d4f1a56357c6278141018647da0e6c76700d61c7c04d8613088e1b2a04dc64100d71974035809b0ece0eb4394409b80d6183c32e80fd0bde4efc99e80290d424ef4003967b0c261844223809b0cde06ee422858d1fb501ae03587628137108c3008c1880d717bc32e8029013606ec30984470cba05ec1a484ff01fa4ef49df806b0bce4fc408f8303068e11aa0ddc7290e421b9cb71406b8cba05ec9df80fd07ca01ac9e084ff0d860a1cad989d708d5026e2f780fd277e19740b0817b071a0904014860f0d921b1c38287070c5e1d7c99d8349277a1c5433780fb024e0a1cb3d81bb2d3a026c2078585149a00ac42295330b1a16544eb867d1fa506ee2f38123023e0c0c1a3833108d504c600a826321d652d458981050ae604c413483a5053223da014c0291eb505767b89034805303f48758471093a0abc2a780150d4a17bc9df860f0bae1754ac2815d0c7a009c5898cbd0e1201a413082a70052215440795b10c5e06ec2fe85ff0286108c14b84fb03833a0475481c31d9506ee06d81bb19f21e1467d41bb837606f63c295c88377346c64a8c330c8e345a0aec0150c92057465e41b381fa183c06d849b1a2e184c3c28d18835b1e14588419f8c0618040564107830a1e145cb40918baa175c048837b00d21b9c0cd810723a618fc31e85e70e522e9408f891b033d041e31f86370bae1754048806901ae286431e87290eba064a048c6370bae03f4048881d2aa2557c083828703d5041e0838091103a184c2ea85d70c6e4efc1c1880f088e101c09c84b28123041c3098637277e17542eb860f0eba1a9414380910706101c0c689ad034704e41814091820e175c1a4857505661a84143860f0d4a03f49de875d0c2618dc9df86110c7e19bc09380910319041e31b85d50bae03f4307870903fe52d4aeb881d0eba0d2435082870aea0acc308863f0cde049c0488193143102462f39547023e041c0488016831b101c2058321042a0d74223818d13ad) (q (ReplayFast.packedGroup 6 0x176c091810f025604b40328101278a07c4098413382e6129a098d3c509e6152c4fc85d8825b139c9df861f244e1dcc2ed810f02464f140f88043010212b411083430a9603ba032d3bf0c3e489c09184e70ee6176c08793c50c2a07c4304870708ae0192095d3c502d2109c007812a821f043c22384610885043e11081e7021e1002095d3c502d207c406b821b064627cc0774123a77e176c9138773278a07c430f804309ce048c0958169084e003c050822103ce04ccaff8c58825706d4273861f277e489c3b985db0246186c9e281f1008604840f2812d020304ac080822112a504ae1fd812a825b214429f878702de2ea2095c78716d9048e01b83130c69048649f80ef0c5a150c212410f87b6111203cd3730569010e03c861f0666139c021844507b61952021c0790c3e139c3718707026e4f1405581f106664efc91384f30bbe100424b82a305120d7c6a582770e461b2c0198665069206e402c8ecb2092426484881570646010a03cc4e70dc61c1c09b93bf244e176c1dc811e806701e4019410182022db42098c5c80fb5b3403e83cc821b0f8c0fd410b8c3a4efc2ee861f232e1b8c38292b3055e0784913850105f658242ed843f08020af413d8127062d03b607690071e96073c85041078e121aa2020c4f523320104a6440378626110a010c021006d040e349863700ad040620a842116c902ae05581e503be002203ad33714ee55143839436804f474c7a783b71e9900960a9815500ea009c012823b02d503e61d784a481eb1f441eb83ed17a903b649781c3038d038ea2f82dd26ee0c2c19a933681c316cc11040dd868e047a05dc37d121902b62fc85f5015902ce067851712e501063848040815707640f2409b8f1232a404d86131965026e9e287851961025e19080918bce047a045d03f01f20f6409f407d850a00aa03bc3490e5101c61f383ef18f101b630080d080d70bcc256402182f60082032c0d70645015e009876680a3163c0684045a6aa0b8c373842a80830a0424282ed05ed00f6010803783e200d631f87628067014420b8b868063184c2224021aaa207b408181f100261d7439440178ec6004e308829b002605ec132800701fa183c31193bf006201c42ba810101f603d45d28cbd0e5205843508033002e0de408f85e700420e6c1be91cf03960f34b1484ad080a01da010c227197a1ca4350866f0d262e949df93ff231a0904493962914ba101c206843b004217141ac88ef247623343c28b4480430f3c4e9851d141e03dc50883550a5e435c083824d037e072480c4017820232f439493c10d4219bc3498ba5056603d407d93bf070a00dc01080350bce00f408f847d2566528400b9629021e062433e807900a2061201ac9d301ee28443cd852f186e30b42418c3a8043058407a80fb02020374036803d0a3a00d4010905e806f058407a810101ba12b4366806d006e00f632285e70516146a01bc9e3006a406c7af81c920bd00d612382cb1ef63de478c80b31e5d00c68d0801384ca001c07e860f0cba15d42b985690132182c01886a10d5a1c64389871f0cde004c22b80352a12048c04b830901ce58e403686cd1632085c29585a716b500d632e857500621c4c07e84570ae6182c13286a52bc21ab400986a10ad2183c3378719277e0e9400381eb006a019480b812c806b102c3fc8fd5225240b489289c700f900c632e85750ae602641d282650062099c01b8717002604c401a865d0e3a182c07e87172c1215a43078573095e4efc0038041044a102c01e80850ff1010632e85750e2e03f422b871d2806010413c80008083182c9df8007080a10fc4b58613084602aa01ed0e1225a44a48169121224a271c243403584ca19742ba85730c1600c413380130e2e00d400380fd0112115c0f584ac806b197438e8569057500c632e85750ae6026430582650c1e00d4a8493d3000e000cb7296550062197407e862302be010402290d1213a434c80a825502163b94864816300d61b8401e819703490116003808b000e03f4311804508d2418a022c10d285e011481e910f228603b423892750b4e451a022c4c708d2407c1d89109028a11c42d3910a80833ed42348fc8806b099432e85750ae602643058031008a0102018c00701fa00c401a80331fc211c424e40458cba15d42b980990c1e4f4a020c60b000e280c305800700820954128824b21ba0dfc8744041800e182c020815f0cba03f4307862300ae038403580452a1e19ec0f484c709824502020c0410cbd011630580e102be188c022832501160e4c92c408b88d24432035c47102c6011432d84bb0d35015e0af90d1067242747ac84c701c61f0c92c898b08e2054201bc49d005a183c2ba85730ad20264254820108ee09a2003c00701fa00dc02b849d092a1a8400385ef277e184c6a1809100d61ca42b48d1f0dfa022a035c057005a024412e80070bde4efc3098d43093a125403586111a3e1bf4045865d020205ec04d406b80ae00b404885ef277e001c3078d2f0c26350c3a982270e061a842eb85d5029201aa048c5ef277e001c02b860f1a5e184c6a18753005a089c38186a10ece175c2ea881d033201ae0ff8bf311aa310a02bc0070bde4efc03580570c26350a02bc6110bde4efc003806b1a7e1df402b860f1a5e1d5c07e80ad1a3e137c24d80910d261a949de866f11ae) (ReplayFast.packedGroup 6 0x8b4127822503fa1e1c13881c72566480420681f7095a07c411583ab106a209430e800d02824024989811d010108b638480bd0dce0c2c53b835f04ea013c45582b50ac604f41a8805501aa0dfc81594892cad02f605e81ad8c7e005a043c0130eba0e842ea93ab010e1ca205ec61101fa02f40f18613035902f60f7860f001a05fc05e81e509be051432786d7045a1b3411b8613038d08de26f86fd082a4c9c477957103fa29dca0185550d261a842f081e8845b1db413987010822184c44e8459038d02f605e87850c262c7a05ec7850c2607bc05e8b4283df03f487580150d4a3d6c269876108ea49e414640bd8c2605fc1eb86db0d7e001c31288d90d6e1b34116846903de0c3418780bd0e3e10da0f7c1ef21f908b685a81ef827a08b4112417f82fe0024413878503dd05fe3c481ee82af02940ab410982fe474c1e6404f8e121b9c13a8a77056a149a021ca770616013c0218aee809f3f7ca84931e80870c2c38486e700865984b2b83972a89010e373830b11561b9c185836304f204248c6804f008658a2084c391115e20a4453881906162d1c3ac8363038e0cdc2068109044e46346fe953107f20202084c2a90b9a0f3c1fc82070ff60202027cb470eb22c7c37c8363009e0424b30404f86161c243738279044e463434196290d260ad4027410986161c243739657072e0c1c084422d8e120d7c13a830b14ee1a1427584ed207e0bd42218237025d05561428cc10f0a0552054c22d0df602a2142c1550f12184c65d41a580060a140f5418d831a34443c281a4831b1e243c3818c8513324c2fe81de81ff53e415c91e52816592c26c80fe82ff09fc951406189b605fc0304285a8a2022213dc0770692483c3b3409388da024ca64427788861174223412f825e0f52134c5e50651008e01187f880d7008c0354071804601c2133c02305b1098e011849883f3008c0fc426180460cea0c2c0230309097e011851082e3008c0b8400b8046002a12ec023169d095e0118b2e84ab008c50d425380464d9a128c02313ad093e011867c849b008cafe424b804626b2124c0232b79091e01184b08463008c11842458046198a120c023187908f6011957c8477008c5fd42338046356a115c0230bd508960118406843f008c645421d8046329210bc023174d084e0118b968423008c5b0420b80462dd2100c02318b507f60118ab283ef008c57641f580462cca0f7c02315fd07b60118b2883d3008c5a241e580462c720f1c023161d07860118b9e83bf008c65541cf804631e20e6c0231779071e0118b488387008c64c41bf804632d20dec02319c906ee0118d448373008c5c241b380462ee20d2c0231a1d067e0118d248337008c62441998046313a0cbc02319e506360118d1a82f7008c205416b804610220afc02316d5056e011860c82b3008c5c74157804632520aac023197d054e0118b5082a3008c601414980462ed20a2c0231681050e0118cd4827f146c3308576827b008c2024139827204f4899858f1fb104f62c8858d1fb904e6509913a826f01ecb66840f079a13ac2768135865e00aa00cc01902d104c60b6818712d503561cd813102ca4c0c1fc829f01aa1b9c29e4131a6020e6c18f80d706b904b69f48a48811b2e9404696b082571384073412380060222085c02302162f4c3c28bd08217042c3098bcc8217008c3c48bd081eb008c07a40f9a9ba11e418140f1804605a43c4878717790356900810c816b0014980405b80b61722059c0f91975010e27283350ace02d2020c0b302d9008e0858123278a07c406a8023008603c431084490dc64efc91381350bbe00141d981610081042e0858a8502164f14021812b0c3a4f14304812d0dc6176c2ef81f101aa489c09a800502c208ac01b859d01dd04b62ed8123278a07c4011812d0c3a489c002803710a104b69e280430c4203c608580f0825703c4310404190a201040774123a78a034408580f10a02489c9df8009015607c401180430c42176c2248005089a06d43af8693024604a47d583b3006d048e63d914b18ed043e09e869511b5042e02193c5244e0b4c31093c503e2489c16993d9277e140437180d50e0a4acc2ee81fb043614242ef85db05ca037401d40d580864f1406a91970c3a042c9df85dd0dc61c14157850127b2582417d82bd0bb607ec140812707a9042e06a80f18c3a086c8cb80430dc64acc38282af0a024efcb0482bd0bba0f742ed8127021603c417d40d5a44e4f140b4878701aa0ff41fd83cf278a02ac256816900862db45a993bf174217bc304812917224d0c67885d081ab4f1405584ad03e205a4011804301aa1db426e8b990a024efc5d08bbb0c122e4408783ff16da0c6c3a78129116a2ea42c08005089a00dc7d5410f9732137c5a985d10dbe2c8442c40d5a78a05a43c38b868047010c206802301aa00cc0808123021e489c019835f0801035620692b280471034959840d0272079c9e2922703e20ff41fd80430c42001422484b3065e0ee409d812b025a18242ee81b5026e01543af85bf0d0e146c330963d017212ac01180d50b7a03bc2118bc102d104b6913840d027212cc3ba812b80864f14360877329cd048e02193c50c42028c080410f8d9e1b1c27684eb224609145458585023d04062e3895300cb10844b14043a77e177c30d93bf244e1dcc30f804309ce)))) (q (q (ReplayFast.packedGroup 6 0x76c115801180221874126800d0016005462c8cd90c3e331409e81f1133201b46439201094a030c7a691d32be20dbc05f406d801619640684015827a07c4005800d049a194c2ef806d017900462f9800d049a047418d878501c620d491f881b11ca034412280110c4a081c00a8d5281c75924005407982da07ac0ee82b700f100461fa96c8801700443c4800b02d1004600880f080eb038c03a411b865a04d2056c0ad04a904361938248820f0f1c03d824881970c0c03d80ca80a706bc02940f1801603c2011c25d004501861358060820713ac09340eba6ee02aa070d0150c4e404a063c1f5028207da04fc2410efd0216042800c80ab058402a403f807e027c3c38421041d027e95980f10826107420c809f0e121a140708197018e06fa070d2b301e2107404f86850e121064209878919ce32b4063d1eb018e05ea04fcc4b0f12066201fc00b08a6115401f409ba74e4c04070821a807f107421084130c26183c00380fd007e060404d81ef01d600cc0cc86cd136e30d462680c11822027c62240eb8d0a551c0a6817b23d604b4006815517ba31741118cec8137106421082d715de06fc64b86850e121b6c01280a522a20a543eb87db0d72217447285030c4a1554589809a807f1084309803f02020b5cab1827f0d0a094201fc60f0c2600fc01983270182092201fc1ef0c26104c210841d083203ac0038685263e0894012814d001a317467683f3020600fa075c19703324c7c0df40c7a5360e2c0a64083819e0032035c78703bd01a631586292179018e07582ba8097118c3b084d7074900c60ab810a8027041408583d3043d002e0d6800b000e04cc06386bf0095002e00583cf00c603f4003801300ae175c31b85d500d207fc0b5880f087e28743098e5b02fe18440e681590372054c105810704822aa2009c0130016018c355871f0cba175c0348224802701ac00b400b8016004c018805700d7175caa840318016004c1ad80168027002c00980570e3e1972009c00b00c6001c2eb86370baa01a40ff8247216a1154018911a8017002c499811b0025002e2478063000e031c005810c80c7020c063806b00c61d8a035c083018e1ab43558149126601ac3738279057e0db400b406b8106031c0a4800700d6043614d90fd08ca444a041c14901fa015c31b80630e52020c9d58047021a24cc9fa84ad2a2225aa031c5d50c6e175c0a4806900c612b4aa88670829303f4307815f0c2606140e68159042e1dac3a9814900ae175c2ea806903fe054c10886df083e09bc308810709be4c9c46a88ef044e563c01681b28293183c0c2821701fa056430986930d4a1a840a481b302a205c20c2c61302be0f3c07e878502fe015c34986a5030905fe07e878517221b6c3078ba905fa001c2e085d70baa05c403481ff0e8e14842bd802516c6238446f826f100621d41498599040e120c00a8bb682bf001c09980c7053606b40254151a30e226443d88d70c22041a099c81d00ad031e3ae8012809729cc853846921f50046063861302d21874157861f0fc61ec410b8149020e084410581e110ee0564025801102be2a940d940c78c3a085c0f0870502660ddc13686e503721db40638211047a05440af831b0fea20dc41a861f23ae0f1408381b30e021a8436840c78c2605a40f0861d042e170c09981b9072248040a9820b0022441430f81b3106a031c08341518c26051629c81fa826f09f4140812e8267056430981690c3a085c0f0861f020e21dc1578148820f084c35e833d0f12084a055c8fd145a0712012c105004a1e243c28c050c1e03f45fe8be717ea148446f88750156015c2e092b708fe120c0ea40ab8d261a9452240a9844a0c0c0bd4027a5661b942718106804b1e240998105028a0094112843f026d00960a28133020a184c30f8169177e107430e8bf7113e02ac0f8800902162fa489780a901861f846008027104a1c2c0129313201201ec5e341458266051419384390c26187c5df816903e202ac5f48109265905163098105026600345df816901562f5cacb818310721f9430f918917d104de3098bbf02d207c4055841d215504ce082861302d207c40558133021610f409b8bd7044a08c209bd1eb034605ea099c61d083204cc21d81a302f642aa099cbf702820d8c0048bd7044a194c8839008823b1e243c28c7a821b0c44a058932820b0fbc1f4810501020f3c023410587de0032039c0730ebd01f608291b70aed01ee08680d100fa01ec3008321089207c408e830280f70434190807d0892559c0a881bb00f64c7430f81a30336067c21c931103be5b1c408407b801e18842738133066a0ed403d85db03ce0282099c1f104aa056c2f6811d8bb6086c091410d864201f422481f12ace090c03d8137018218bc1bb80ad034a048c2fb961e81830c84980880f0736035c09986a501820e3a03ec195001207c419095670322071c11581fd03da187498e811f03ea1b342c285830b860bfc03e843903ee07440a09013200a18544278314817b07c405590b4801b05fc05e8009001a1b340fc8789023a07f415792b3028a075c040810d087d07e60068237256610fc0bf80bd001200343668789046e1c14373822d095a07c4115813d03f2187c0f280952b9508de05e8009023b1e2408e422d8146035208ec787038d003600680bd0321003605e800902fe) (ReplayFast.packedGroup 6 0x9fc1bb84a303c6031c00481e90d4201cc07c40098086004c0e387530936235c46885ad0d26012c00440578c1e010c009805680b700340218013038e0654021834b03ca004c0e386e70c1e03f40fa800b03c61d4c26f804f08421b3404f85d311de15548eb886524764f6c12d81e880af06540e3404faba2009a021c7850322004c027800d00b64a6c0218057088d016e0058013020a038c36e805b15de001c3078b350eb6184458f80610ee2237c9228b2b0af622dc12c8b4680c3004c3a38b2a80b7013c00680578c1e0302027c01301021d2408281910c1e03f40038b3516221b6c3b888df10ea07bc5958b430906161c95b86930097170402b4037ac9a03ba017c02f00b600dc04b8641005e013c0259340806f00bc31e803680970f0c294402f8c820a6c017804b0c825424017800b28a202f4ab4845b01d900be005860f2a1218f4320829b0c460184a28949d01da01ac228802e80d7554c5e4929b07b90186030806592360242030c3cf0c820a6c01f88da80b718f402d404f8c7a013c02dc3b7006f184c2f38036809f0a6c025c96b01fa2822018c03100770a6ca55864a80630a6c2f3811f078204c2014c08104c64c4c0fb402582f625aa00bc027002e0094009800b0062003403281d90f0a00a4646800701fa060c9428c968063005c0128105002600c4307800701fa1e145778c97014a0a6c005803b00060114b0f933f120604aa022c0030016069475f8e87267a0724755403baa8e3be495a803f1dfd00c600b801300531e243c28cac802f004c0df806b001607dc0ec8013037e108430881c30dfa183c10e932511d61f4c013810b07d622ec10f827f09d200c400381b70302005c14d863f25a6048a013c6e704ea013c1858a770d0a016c1bf965e8027184c0f88029004e177c2f38013002200343b180dd2ad204c2014c0270bd2179c38283030d32508c0f8817b005213f4959803983e6551a014c013004e179c18181f10e0a17a434c802302f6177c2188008804f009c0098762804f009c3d8801301bd009e01484e307521b9430e93d30c3e1c14016802726ee02542d8809309a20fda016d36b051d00a630e93d30016187c0098029019604fc28d827b231e1f8c0bb80d9007100a60f880130c3a187c959843f00521d7c13482af278214e415e8103026e157c1af846327a6002c1328045005a094c01d4045826e01d405d80cd010604bc0c58351040900ee11280aa80534f4c09f851b14ee463c13d8177005100e601c8363004e002c3f9802d055e4acc06887050196198424984290b2a02242ed85dd0d32577c05583b3023d009e01692b300161c141d484e3004e1a6406583b52bbe02aa013d2b3087e009c1f880108073004c01d8039075200b4959800b03be041405583b5087e0e1c112403b855e002c01d93c1085100ee00587f3005a0abc06885950112579c2ed828b256500b6009802d00734c0401c402da566002c30f80130e0a011401685db0bba012401d85710752118c0088699076a047201dc00b009201f4421803b08be04fc06e80aa80930124167873103920492022c013036900e63d88010805b022431580e080271c1430e884f22f2004c1d4802d2d0e486453f804b002100b600983a9256600b41da83bf022d00b630e884f22f2278400982c100c20d240bc812d0c3e0abc959843b070e08e4b67802d023e0d742f38028805b4acc1c3843b0c3e1b943a0802d005202a4062402d8e0a1222009c7050c3a187c95991792d0200b408c920100261ca401c85e72352047c1c2820306c900e630e91790c3e5a04009807702f200e410492b3005a0464900834314ee10ec4f0884f005208940624029801609840b580eb0105004e30e92b322f2187cb40802d023210ec16d80130aa609a400840138c3a0abc30f917913c2002caeb9681256600b408c82c50876480453b8343109e011401485c10ec20824330848d0942004c2ef8084802710a43f980ab01ea094c2c58597055e1e240098267046622f411d40298c3a15e42f385db0852051c0448b3101a202cc14480db00522f8c2c9917e805b1a8401693db0e521b9c8fc41198c3a45e430f80d92d020abcaeb800b13c24acc2668103023600e403b820902e6049c08c812d828a004208cc1190075049e2f3803a82371c1430e9179109e0c5409380110d3213b42f2811b023d049e373870505a207ea070c0890c4e03847ab81c920a1047601180aa82131504265833e81e3183c99e40e3804a07f206fd3010021030e4f8815c80b324540a7402f81de141ca4e80ed02ce039c0e080c3005e06a429f91ab1e9e016419c90bf031e074c06f9258818703b40b3892301ce070401785070352063c7a78059217e05bc06f87c280330064050408b876e0eec1fc86e704f2022c11480c30d8e038c25f91d281c70c2c29396610656473a061c279097a0d7c08440bf823a073a05ed021002b273c00a401180420042036c1ab0362053a00ad271201100460088187001a04f427e9423002304f40108261001a002c05e8015208e060c14d801100da033c87693490156422c33b86b5299101b6010806c802b02f414d8014817b0084130800d0016069c0b690ed045202aa02ec16d01ae0172036c229001a002c12b80ab21da05b414d8015208e060c00887890402190c0a14011802206f200ac00d0016)) (q (ReplayFast.packedGroup 6 0x4a6c190800b000e000422491070a7a1b94aa380190256005c01f818d0bf2039200cc003000e14f43729547079e542400c8001007e236c03480e48033000401f88db2272430431980e4801f177c00140078536000c003802f0075001e0018001001e03f4003860f0016441c00c801d01ce551c00dc027088d0066001822912d60eec04840178016000400e85a50051003e0018001001b110c08080e900ca236a001c0170006559c00c80130002001c307800b0536003499e84430065003600c829b002e000cab380130036003a001c019002600b400080110536183c00380030042006c223800c803307c400c400f801e0004526844107a1006600d80170dce00b4007800100260064ab38a4d08820134169853c8033004c00d80170dce00b40008011047e14f42238019000a16040da80408037005c00780010e12086403c8a76802f002c00f817b044a01ec00f802d04a2008c00780010026001c307829b088e07ac078801b002d008e00f802d0002008c128862f00fe01bc216802b000e1afc018402b803e089402a817a80474cfc07e81f08037002c0078001008a03dc029801a803f00b401192e3001e007c06781f1049e00d200fc02d00564cfc37294bd011e0bec000801f2592524c005802325c6093c13b8101150100ae007816d0d7e00aa011c011005a0f240118037001e05b400086bf0c5e08340ad4037800203ec317807e8047003c067802303e200d614d8066805b003c364802d006a00f401b80ce807b00d43648037005a003c1e78035044a0ed401f8322806b00b436786c90d320d7c01a82a30026003c0008441149a0c8a01ac6cf0d921a64008802d001e033c14e82a1015e0e8c07f402d801e1b3c364802d0d32004401a803d26d6027201ecba5051e4eac3b1402d807a00d401682250d920a0c13f8321259e27dca5a828f122d00f636486c3002209fc28693f6805b00d401692cf018900d60438034806f133c046400f806e0a6c01b81f10bb600049728013007a003c06b8041801603bc49f862d0242109431081090b7d003e01e80130016000400780e4807b00dc009803d00820b8c17782e90a16056a020c001088d00f601b81f10bb60004972800b0002110c223804f00924d2c08e4037807a032401b403d800200f400592e5000e048a01ec041006e004c000803d0226002ca4080a70246179413b80ac808308a401b403d8002002c9728123145602b201bc0372b02573c0098944806f00dc056803700024b9400581f1024500de00092e5000e00c600581ad02450036006800a8057056c0b6803700810006025803d00564c3c0088001008600c40f880cf02da08bcb46803712e500f60188001044a05ec01e805580f6002a015c001005605940bd402b808651440154043864e0c7c008402b805600c40f8800100160a1c037804326464c7c905805501a60472015c115005604ea018c031009708d402b403d8496026a018c0010016183c14d80310c8218f40259301263e05ec0119519007a05b2025c0010016089412781a702da524c01ed53f015500c6018829b0c1e000432e85d7007a00441128518807b000498f828702da08540bd40318536000431f930102f6004401e8023064e01bc0ba80670796017c05c4001800206b402d40018096016c02b80012a5200bc018405b80ba016c030805b00ba004413c8001009607c42ef86e70a7a0c9c031819d0861018e02e801104f200049a0804b03e2177c02d80bf01a204a47d48fd50c0208aa030c0710f0e097a02ec0010a31016e025800125fa015e01580108097012c00093230085012e025800100ae09e411f40578002012c008844509e1012e000931f0087146400840338006072a000c0010066010c06a8010808700cc00087b106961882019c1ad00660c9c1fc8043046a0922021c03305360fe4000800b076e0f740f582ab1432001c0c9935d024500ce0008011260218dc01580130c7a29dc2228033274e54fc1e8402b8bce0882000c60f03e202d40088279000a160425f80010bbe056c01b85dd03421c0c226802b0d161c4c2b6857100b900ae00285170095000605a801104f2183c19383df0dce160400283cf0056010ca1180010312016c02b804b01621c4c879805d81321d9a02dc1f1007e044202bc1f1079e0aac50481630806034401f8138805716040f8801100160edc8b785ed09da13ac01580ad024500ae206801121da052c1c4811100560ac45334055814608842ed805c809305ec03d8224806f00dc2ef81f10012138c0098555009200449a4805502f6033c22e808d047d015613c86f308ba14f4002823e809300dc0f880130aaa176c11085df09c60124372800b0686018c13b80ee80931b942ed82210bbe00242b58727023e1c2419080d70066110402680050c4100de0f885db0bbe00da021c221021a004201bc0370aaa004c02186e50012002c02b8bc10452023402480550a79015e0058013001e015c050930100220c9c08340578026138c189827680970aac05887290d560f82021c00b001200dc07980cf001e023402684e9139500de16a8762802b005403680e68053441c995400d806e0f32004c0430026071c00584210086004c0e380090c220652004c04300ae07d4006800b0026071c02d81fd03ca4c9c47788ed23ae219491d8825248a4c4436680290e12) (q (ReplayFast.packedGroup 2 0x141db804728460014000862f000610342ef8039022100160078007002e000c0008019003a0014a4392210ec500160058003002a0f3c0bd80050116030c09580590c4e014200ac00b12d603a41148014803b006400b8003000e18840be8189069602dc0124019802e508c0014017801e000c02383bd079e) (ReplayFast.packedGroup 1 0x2401080130002001422180050006001c08a92411792000497280110016177c2f38101021e0702003c005000600042ef800c800b0004002801b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35843 : (runProg 6 (evenMask 217) (s35843,get4 s35843 0) p35843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h109 h111 h120 h122 h123 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35843 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3530,Z7188,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R Z4473 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5173,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2367,Z6326,Z2367,Z2367⟩⟩,⟨⟨(R u1 Z180 1),Z3721,Z7393,(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),Z4706,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1726,Z5411,Z1726,Z1726⟩,⟨Z2634,Z6722,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z377 68),Z3970,Z7655,(R u68 Z377 68)⟩,⟨(R u32 Z1187 32),(R Z4825 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1946,(R Z5667 u106 106),Z1946,Z1946⟩,⟨(R u53 Z2822 53),Z6854,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,⟨Z1375,(R Z4972 u79 79),Z1375,Z1375⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6010,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u111 Z3257 111),Z7043,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,Z7238,(R u65 Z29 65)⟩,⟨Z914,Z4545,Z914,Z914⟩,⟨(R u32 Z1563 32),(R Z5225 u106 106),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6418,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨Z242,Z3782,Z7435,Z242⟩,⟨Z1108,(R (R Z4750 u78 78) u79 79),Z1108,Z1108⟩,⟨Z1789,(R Z5472 u106 106),Z1789,Z1789⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6746,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4001 u78 78),Z7744,(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R Z4859 u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1971,(R Z5716 u106 106),Z1971,Z1971⟩,⟨(R (R u120 Z2906 120) u128 128),Z6906,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z663,Z4194,Z663,Z663⟩,⟨(R u124 Z1435 124),(R (R Z5020 u79 79) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2162,Z6094,Z2162,Z2162⟩,⟨Z3353,Z7068,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3615,Z7294,(R u4 (R u1 Z90 1) 4)⟩,⟨Z968,(R Z4585 u106 106),Z968,Z968⟩,⟨(R Z1601 u96 96),(R Z5270 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 Z2489 111),Z6510,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z291,Z3823,Z7457,Z291⟩,⟨Z1127,(R (R Z4774 u78 78) u106 106),Z1127,Z1127⟩,⟨(R u4 Z1834 4),Z5531,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6777,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z512,(R Z4030 u78 78),Z7808,Z512⟩,⟨Z1311,(R Z4892 u78 78),Z1311,Z1311⟩,⟨Z2010,(R Z5782 u106 106),Z2010,Z2010⟩,⟨(R u121 Z2944 121),Z6926,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z708,Z4278,Z708,Z708⟩,⟨Z1485,Z5067,Z1485,Z1485⟩,⟨Z2242,Z6170,Z2242,Z2242⟩,⟨Z3417,Z7098,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3682,Z7334,(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),Z4656,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5354,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2579,Z6606,Z2579,Z2579⟩⟩,⟨⟨(R u4 Z339 4),Z3877,Z7527,(R u4 Z339 4)⟩,⟨Z1161,(R Z4797 u78 78),Z1161,Z1161⟩,⟨(R u117 Z1900 117),Z5566,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6807,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4074 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1340 u122 122),(R Z4935 u79 79),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2056 u56 56),Z5868,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z6973,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u32 Z770 32),Z4346,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1509,Z5129,Z1509,Z1509⟩,⟨(R u109 Z2328 109),Z6246,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,Z7148,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3536,Z7192,(R u1 Z16 1)⟩,⟨Z873,Z4488,Z873,Z873⟩,⟨(R Z1551 u78 78),Z5181,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u109 Z2382 109),Z6350,(R u109 Z2382 109),(R u109 Z2382 109)⟩⟩,⟨⟨(R u65 Z202 65),Z3727,Z7403,(R u65 Z202 65)⟩,⟨Z1076,Z4732,Z1076,Z1076⟩,⟨Z1744,Z5425,Z1744,Z1744⟩,⟨Z2649,Z6732,Z2649,Z2649⟩⟩,⟨⟨Z387,(R Z3978 u78 78),Z7663,Z387⟩,⟨Z1211,(R Z4842 u78 78),Z1211,Z1211⟩,⟨Z1951,Z5675,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6874,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u109 Z645 109),Z4134,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1384,(R (R Z4992 u79 79) u106 106),Z1384,Z1384⟩,⟨Z2141,Z6038,Z2141,Z2141⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7053,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,Z7248,(R u65 Z33 65)⟩,⟨Z926,Z4552,Z926,Z926⟩,⟨Z1567,Z5233,Z1567,Z1567⟩,⟨(R u64 Z2468 64),Z6442,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z250,Z3787,Z7442,Z250⟩,⟨Z1115,(R Z4757 u78 78),Z1115,Z1115⟩,⟨Z1813,Z5488,Z1813,Z1813⟩,⟨(R u124 Z2707 124),Z6755,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z459,(R Z4006 u78 78),Z7759,Z459⟩,⟨(R u121 Z1276 121),(R (R Z4866 u78 78) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1975,Z5742,Z1975,Z1975⟩,⟨(R (R u120 Z2910 120) u128 128),Z6910,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨Z667,Z4226,Z667,Z667⟩,⟨Z1450,(R Z5028 u79 79),Z1450,Z1450⟩,⟨(R Z2210 u47 47),Z6114,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3373,Z7072,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,Z7298,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),Z4594,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1605 u79 79),Z5296,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2498,Z6542,Z2498,Z2498⟩⟩,⟨⟨Z304,Z3837,Z7464,Z304⟩,⟨Z1134,(R Z4779 u78 78),Z1134,Z1134⟩,⟨(R u68 Z1848 68),Z5537,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z6783,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z529,(R Z4044 u78 78),Z7833,Z529⟩,⟨Z1316,(R Z4903 u78 78),Z1316,Z1316⟩,⟨Z2016,Z5806,Z2016,Z2016⟩,⟨(R u57 Z2953 57),Z6934,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z716,Z4294,Z716,Z716⟩,⟨(R Z1497 u125 125),Z5086,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2266 u60 60),Z6186,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3425,Z7114,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,Z7355,(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),Z4672,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5372,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2583,Z6630,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z346 4),Z3881,Z7574,(R u4 Z346 4)⟩,⟨Z1169,(R Z4806 u78 78),Z1169,Z1169⟩,⟨(R u117 Z1913 117),Z5572,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),Z6820,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4084 u79 79) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1347,(R Z4945 u79 79),Z1347,Z1347⟩,⟨(R u120 Z2064 120),Z5962,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6992,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4368,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1513 32),Z5141,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6262,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3470,Z7163,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,Z7196,(R u65 Z21 65)⟩,⟨Z888,Z4506,Z888,Z888⟩,⟨(R u32 Z1555 32),Z5207,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6370,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3758,Z7414,(R u65 Z212 65)⟩,⟨Z1093,(R (R Z4737 u78 78) u79 79),Z1093,Z1093⟩,⟨(R Z1763 u106 106),Z5445,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2665 u123 123),Z6737,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3985 u78 78),Z7689,(R u1 Z398 1)⟩,⟨(R u120 Z1221 120),(R Z4848 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1959,Z5692,Z1959,Z1959⟩,⟨(R u117 Z2848 117),Z6888,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z655,Z4162,Z655,Z655⟩,⟨(R Z1392 u123 123),(R Z5001 u79 79),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨Z3327,Z7058,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,Z7257,(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R Z4562 u106 106),Z940,Z940⟩,⟨Z1571,Z5249,Z1571,Z1571⟩,⟨(R u64 Z2473 64),Z6462,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z270,Z3794,Z7447,Z270⟩,⟨Z1119,(R Z4762 u78 78),Z1119,Z1119⟩,⟨Z1817,Z5497,Z1817,Z1817⟩,⟨(R u53 Z2722 53),Z6767,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z466,(R (R Z4012 u78 78) u106 106),Z7771,Z466⟩,⟨Z1282,(R Z4871 u78 78),Z1282,Z1282⟩,⟨(R Z1998 u47 47),(R Z5760 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2920 57),Z6917,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z671,Z4246,Z671,Z671⟩,⟨Z1472,(R Z5041 u79 79),Z1472,Z1472⟩,⟨(R u111 Z2216 111),Z6130,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3382,Z7076,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,Z7302,(R u4 Z152 4)⟩,⟨(R u4 Z986 4),Z4614,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5313,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6562,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z323,Z3854,Z7479,Z323⟩,⟨Z1151,(R Z4785 u78 78),Z1151,Z1151⟩,⟨(R u68 Z1857 68),(R Z5544 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6787,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z543,(R Z4048 u78 78),Z543,Z543⟩,⟨Z1325,(R Z4919 u79 79),Z1325,Z1325⟩,⟨(R u111 Z2023 111),Z5841,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z3010 57),Z6938,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4312,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1501 32),Z5100,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u124 Z2276 124),Z6198,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3446,Z7131,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3707,Z7364,(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),Z4685,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1689 65),(R Z5381 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z6658,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z353 4),Z3885,Z7589,(R u4 Z353 4)⟩,⟨Z1176,(R Z4814 u78 78),Z1176,Z1176⟩,⟨Z1925,Z5580,Z1925,Z1925⟩,⟨(R u117 Z2788 117),Z6827,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4100 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,(R Z4954 u79 79),Z1363,Z1363⟩,⟨(R u120 Z2072 120),Z5978,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3183,Z7004,Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4396,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1517,(R Z5151 u106 106),Z1517,Z1517⟩,⟨Z2359,Z6298,Z2359,Z2359⟩,⟨Z3493,Z7177,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z7211,(R u65 Z25 65)⟩,⟨Z905,Z4526,Z905,Z905⟩,⟨(R u32 Z1559 32),Z5220,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u111 Z2435 111),Z6402,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3775,Z7425,(R u65 Z219 65)⟩,⟨Z1103,(R (R Z4742 u78 78) u79 79),Z1103,Z1103⟩,⟨Z1773,Z5462,Z1773,Z1773⟩,⟨(R (R Z2691 u56 56) u60 60),Z6741,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3992 u78 78),Z7733,(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z4853 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1966,Z5701,Z1966,Z1966⟩,⟨(R u120 Z2897 120),Z6897,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z659,Z4182,Z659,Z659⟩,⟨(R Z1418 u60 60),(R Z5011 u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2157,Z6066,Z2157,Z2157⟩,⟨Z3339,Z7062,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3595,Z7274,(R u68 (R u65 Z63 65) 68)⟩,⟨Z961,(R Z4569 u106 106),Z961,Z961⟩,⟨Z1592,Z5261,Z1592,Z1592⟩,⟨(R u111 Z2482 111),Z6486,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3803,Z7453,(R Z280 u78 78)⟩,⟨Z1123,(R Z4769 u78 78),Z1123,Z1123⟩,⟨(R u4 Z1827 4),Z5523,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6772,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4024 u78 78),Z7783,(R Z490 u106 106)⟩,⟨Z1300,(R Z4884 u78 78),Z1300,Z1300⟩,⟨Z2004,(R Z5773 u106 106),Z2004,Z2004⟩,⟨(R u57 Z2928 57),Z6922,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z677,Z4252,Z677,Z677⟩,⟨Z1478,(R Z5049 u79 79),Z1478,Z1478⟩,⟨Z2224,Z6146,Z2224,Z2224⟩,⟨Z3390,Z7085,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3671,Z7316,(R u4 Z157 4)⟩,⟨(R u68 Z999 68),Z4650,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u32 Z1618 32),Z5333,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6582,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z332 u79 79),Z3873,Z7502,(R Z332 u79 79)⟩,⟨Z1156,(R Z4790 u78 78),Z1156,Z1156⟩,⟨(R u68 Z1863 68),Z5552,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),Z6794,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4056 u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1336 u122 122),(R Z4925 u79 79),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2034,Z5852,Z2034,Z2034⟩,⟨(R u57 Z3014 57),Z6942,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u32 Z761 32),(R Z4330 u106 106),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1505,Z5109,Z1505,Z1505⟩,⟨(R Z2290 u106 106),Z6214,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3456,Z7137,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3713,Z7379,(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z4701,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u65 Z1700 65),Z5401,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),Z6694,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3894 u78 78),Z7634,(R u68 Z367 68)⟩,⟨Z1180,(R Z4819 u78 78),Z1180,Z1180⟩,⟨Z1937,Z5661,Z1937,Z1937⟩,⟨(R u53 Z2818 53),Z6844,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4116 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1369,(R Z4967 u79 79),Z1369,Z1369⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7018,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4414,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1531,Z5159,Z1531,Z1531⟩,⟨Z2363,Z6314,Z2363,Z2363⟩,⟨Z3503,Z7181,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,Z7189,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4474 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1548 u96 96),Z5176,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2368,Z6330,Z2368,Z2368⟩⟩,⟨⟨(R u1 Z186 1),Z3722,Z7400,(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),Z4708,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1729,Z5417,Z1729,Z1729⟩,⟨Z2635,Z6724,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z3974 u78 78) u79 79),Z7656,(R u68 Z378 68)⟩,⟨(R u32 Z1190 32),(R Z4838 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1948,(R Z5670 u106 106),Z1948,Z1948⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6859,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z602,Z4126,Z602,Z602⟩,⟨Z1378,(R Z4973 u79 79),Z1378,Z1378⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6014,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7044,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,Z7239,(R u65 Z30 65)⟩,⟨Z915,Z4546,Z915,Z915⟩,⟨Z1564,Z5226,Z1564,Z1564⟩,⟨Z2454,Z6422,Z2454,Z2454⟩⟩,⟨⟨Z243,Z3783,Z7436,Z243⟩,⟨Z1110,(R Z4752 u78 78),Z1110,Z1110⟩,⟨Z1790,Z5476,Z1790,Z1790⟩,⟨(R u120 Z2698 120),Z6748,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4002 u78 78),Z7746,(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R Z4861 u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1972,Z5724,Z1972,Z1972⟩,⟨(R (R u120 Z2907 120) u128 128),Z6907,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z664,Z4198,Z664,Z664⟩,⟨(R u124 Z1436 124),(R Z5022 u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨Z3355,Z7069,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3616,Z7295,(R u4 (R u1 Z91 1) 4)⟩,⟨Z969,(R Z4586 u106 106),Z969,Z969⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5275 u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2491,Z6526,Z2491,Z2491⟩⟩,⟨⟨Z301,Z3830,Z7459,Z301⟩,⟨Z1128,(R Z4775 u78 78),Z1128,Z1128⟩,⟨(R u4 Z1836 4),(R Z5532 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z6779,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z514,(R Z4032 u78 78),Z7813,Z514⟩,⟨Z1313,(R Z4893 u78 78),Z1313,Z1313⟩,⟨(R u111 Z2012 111),(R Z5788 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z6928,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z710,Z4286,Z710,Z710⟩,⟨Z1487,Z5072,Z1487,Z1487⟩,⟨Z2243,Z6174,Z2243,Z2243⟩,⟨Z3420,Z7099,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3683,Z7339,(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),Z4666,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u32 Z1623 32),Z5356,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2580,Z6610,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z340 4),Z3878,Z7535,(R u4 Z340 4)⟩,⟨Z1163,(R Z4798 u78 78),Z1163,Z1163⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5567,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6809,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4076 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1341,(R Z4936 u79 79),Z1341,Z1341⟩,⟨Z2058,Z5927,Z2058,Z2058⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z6978,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u32 Z772 32),Z4362,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1510,Z5131,Z1510,Z1510⟩,⟨(R u109 Z2330 109),Z6250,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3464,Z7154,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3538,Z7193,(R u1 Z17 1)⟩,⟨Z877,Z4490,Z877,Z877⟩,⟨(R (R Z1552 u78 78) u96 96),Z5182,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2388,Z6358,Z2388,Z2388⟩⟩,⟨⟨(R u65 Z206 65),Z3729,Z7411,(R u65 Z206 65)⟩,⟨Z1082,(R (R Z4734 u78 78) u79 79),Z1082,Z1082⟩,⟨(R Z1760 u106 106),Z5429,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,Z6733,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),(R Z3980 u78 78),Z7669,(R u1 Z389 1)⟩,⟨(R u120 Z1212 120),(R Z4843 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1952,Z5678,Z1952,Z1952⟩,⟨(R u117 Z2843 117),Z6884,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4142,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1389 u123 123),(R Z4993 u79 79),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2145,Z6042,Z2145,Z2145⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z7055,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,Z7250,(R u65 Z34 65)⟩,⟨Z930,(R Z4553 u106 106),Z930,Z930⟩,⟨Z1568,Z5234,Z1568,Z1568⟩,⟨(R u64 Z2470 64),Z6450,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z251,Z3789,Z7444,Z251⟩,⟨Z1116,(R (R Z4758 u78 78) u106 106),Z1116,Z1116⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6760,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨Z461,(R Z4008 u78 78),Z7761,Z461⟩,⟨(R u121 Z1277 121),(R (R Z4867 u78 78) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1976,Z5752,Z1976,Z1976⟩,⟨(R (R u120 Z2911 120) u128 128),Z6911,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨Z668,Z4228,Z668,Z668⟩,⟨Z1469,(R Z5036 u79 79),Z1469,Z1469⟩,⟨(R Z2212 u47 47),Z6118,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3375,Z7073,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3633,Z7299,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),Z4596,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1608 32),Z5297,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2506 u128 128),Z6546,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z306,Z3839,Z7470,Z306⟩,⟨Z1135,(R Z4782 u78 78),Z1135,Z1135⟩,⟨(R u68 Z1851 68),Z5540,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z6784,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z535,(R Z4045 u78 78),Z535,Z535⟩,⟨Z1317,(R Z4907 u79 79),Z1317,Z1317⟩,⟨(R u111 Z2018 111),Z5809,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2954 57),Z6935,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z717,Z4306,Z717,Z717⟩,⟨(R Z1498 u125 125),Z5087,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2267 u60 60),Z6190,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3427,Z7124,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,Z7356,(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),Z4673,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u32 Z1627 32),(R Z5375 u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2584,Z6634,Z2584,Z2584⟩⟩,⟨⟨(R u4 Z347 4),Z3882,Z7579,(R u4 Z347 4)⟩,⟨Z1172,(R Z4807 u78 78),Z1172,Z1172⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5575,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2785 117),Z6821,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4094 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,(R Z4950 u79 79),Z1349,Z1349⟩,⟨(R u120 Z2066 120),Z5966,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6997,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z780,Z4374,Z780,Z780⟩,⟨(R u32 Z1514 32),Z5142,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u109 Z2339 109),Z6278,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3471,Z7173,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,Z7197,(R u65 Z22 65)⟩,⟨Z895,Z4510,Z895,Z895⟩,⟨(R u32 Z1556 32),Z5208,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6374,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3761,Z7415,(R u65 Z213 65)⟩,⟨Z1098,(R (R Z4739 u78 78) u79 79),Z1098,Z1098⟩,⟨(R Z1764 u106 106),Z5447,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,Z6738,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z415 65),(R Z3986 u78 78),Z7693,(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),(R (R Z4849 u78 78) u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1961,Z5693,Z1961,Z1961⟩,⟨(R u120 Z2891 120),Z6889,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z656,Z4166,Z656,Z656⟩,⟨(R Z1393 u123 123),(R Z5005 u79 79),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2153,Z6054,Z2153,Z2153⟩,⟨Z3331,Z7059,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,Z7259,(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R Z4564 u106 106),Z941,Z941⟩,⟨Z1572,Z5256,Z1572,Z1572⟩,⟨(R u64 Z2474 64),Z6466,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3799,Z7448,(R Z275 u78 78)⟩,⟨Z1120,(R Z4766 u78 78),Z1120,Z1120⟩,⟨Z1818,Z5498,Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z6768,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z469,(R Z4013 u78 78),Z7772,Z469⟩,⟨Z1288,(R Z4874 u78 78),Z1288,Z1288⟩,⟨(R Z2001 u47 47),(R Z5768 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2922 57),Z6919,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z672,Z4248,Z672,Z672⟩,⟨Z1474,(R Z5042 u79 79),Z1474,Z1474⟩,⟨Z2219,Z6134,Z2219,Z2219⟩,⟨Z3384,Z7077,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,Z7303,(R u4 Z153 4)⟩,⟨(R u4 Z987 4),Z4616,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5317 u106 106),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6570,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z328 u79 79),Z3861,Z7484,(R Z328 u79 79)⟩,⟨Z1153,(R Z4787 u78 78),Z1153,Z1153⟩,⟨(R u68 Z1859 68),(R Z5546 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,Z6788,Z2753,Z2753⟩⟩,⟨⟨(R Z544 u79 79),(R Z4050 u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1326,(R Z4920 u79 79),Z1326,Z1326⟩,⟨Z2026,Z5842,Z2026,Z2026⟩,⟨(R u57 Z3011 57),Z6939,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z729 u47 47),Z4322,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1502 32),Z5101,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2278 124),Z6202,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3452,Z7132,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3708,Z7365,(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),Z4686,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u65 Z1692 65),Z5389,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6666,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z361 68),Z3886,Z7597,(R u68 Z361 68)⟩,⟨Z1177,(R Z4815 u78 78),Z1177,Z1177⟩,⟨Z1929,Z5586,Z1929,Z1929⟩,⟨(R u117 Z2789 117),Z6835,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4102 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1364,(R Z4959 u79 79),Z1364,Z1364⟩,⟨(R u120 Z2073 120),Z5982,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3204,Z7005,Z3204,Z3204⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4398,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1518,(R Z5155 u106 106),Z1518,Z1518⟩,⟨Z2360,Z6302,Z2360,Z2360⟩,⟨Z3498,Z7178,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z7223,(R u65 Z26 65)⟩,⟨Z908,Z4528,Z908,Z908⟩,⟨(R u32 Z1560 32),Z5221,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6406,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩⟩,⟨⟨Z225,Z3776,Z7426,Z225⟩,⟨Z1104,(R (R Z4744 u78 78) u79 79),Z1104,Z1104⟩,⟨Z1782,Z5463,Z1782,Z1782⟩,⟨(R (R Z2692 u56 56) u60 60),Z6742,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3993 u78 78),Z7737,(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z4854 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1968,Z5707,Z1968,Z1968⟩,⟨(R u120 Z2898 120),Z6901,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z660,Z4186,Z660,Z660⟩,⟨(R u124 Z1424 124),(R (R Z5014 u79 79) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2158,Z6070,Z2158,Z2158⟩,⟨Z3341,Z7063,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3596,Z7278,(R u68 (R u65 Z64 65) 68)⟩,⟨Z964,(R Z4581 u106 106),Z964,Z964⟩,⟨Z1594,Z5262,Z1594,Z1594⟩,⟨(R u111 Z2484 111),Z6494,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨Z281,Z3806,Z7454,Z281⟩,⟨Z1124,(R Z4770 u78 78),Z1124,Z1124⟩,⟨(R u4 Z1828 4),Z5525,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),Z6773,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4026 u78 78),Z7787,(R (R Z491 u78 78) u106 106)⟩,⟨Z1302,(R Z4887 u78 78),Z1302,Z1302⟩,⟨(R u111 Z2005 111),(R Z5777 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2929 57),Z6923,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z678,Z4254,Z678,Z678⟩,⟨Z1479,(R Z5050 u79 79),Z1479,Z1479⟩,⟨(R u111 Z2228 111),Z6150,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3412,Z7086,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3674,Z7321,(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),Z4652,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5338,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2560,Z6585,Z2560,Z2560⟩⟩,⟨⟨(R Z333 u79 79),Z3874,Z7504,(R Z333 u79 79)⟩,⟨Z1157,(R Z4792 u78 78),Z1157,Z1157⟩,⟨(R u68 Z1864 68),Z5553,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z6796,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4058 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1337 u122 122),(R Z4928 u79 79),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2052,Z5855,Z2052,Z2052⟩,⟨(R u57 Z3015 57),Z6949,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z762,(R Z4332 u106 106),Z762,Z762⟩,⟨Z1506,Z5113,Z1506,Z1506⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6226,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3458,Z7140,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3716,Z7383,(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),Z4702,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u65 Z1703 65),Z5402,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6713,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z371 68),(R Z3934 u106 106),Z7639,(R u68 Z371 68)⟩,⟨Z1181,(R Z4820 u78 78),Z1181,Z1181⟩,⟨Z1939,Z5662,Z1939,Z1939⟩,⟨(R u53 Z2819 53),Z6846,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4117 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1370,(R Z4968 u79 79),Z1370,Z1370⟩,⟨(R u57 Z2086 57),Z5998,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3209 u122 122) u125 125),Z7027,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z840 65),Z4416,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1533,Z5163,Z1533,Z1533⟩,⟨Z2364,Z6318,Z2364,Z2364⟩,⟨Z3505,Z7182,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3533,Z7190,(R u1 Z13 1)⟩,⟨Z859,Z4480,Z859,Z859⟩,⟨(R (R Z1549 u78 78) u96 96),Z5177,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u109 Z2376 109),Z6334,(R u109 Z2376 109),(R u109 Z2376 109)⟩⟩,⟨⟨(R u1 Z188 1),Z3725,Z7401,(R u1 Z188 1)⟩,⟨(R u117 Z1069 117),Z4729,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1734,Z5420,Z1734,Z1734⟩,⟨Z2639,Z6725,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3976 u78 78) u79 79),Z7660,(R u68 Z379 68)⟩,⟨(R Z1205 u56 56),(R (R Z4839 u78 78) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1949,(R Z5671 u106 106),Z1949,Z1949⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6865,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z621 u45 45),Z4128,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1379,(R Z4977 u79 79),Z1379,Z1379⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6022,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7048,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z7241,(R u65 Z31 65)⟩,⟨Z916,Z4548,Z916,Z916⟩,⟨Z1565,Z5228,Z1565,Z1565⟩,⟨Z2465,Z6426,Z2465,Z2465⟩⟩,⟨⟨Z248,Z3784,Z7439,Z248⟩,⟨Z1113,(R Z4754 u78 78),Z1113,Z1113⟩,⟨Z1802,Z5479,Z1802,Z1802⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6749,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨Z436,(R Z4004 u78 78),Z7750,Z436⟩,⟨(R u121 Z1271 121),(R (R Z4862 u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1973,Z5736,Z1973,Z1973⟩,⟨(R u120 Z2908 120),Z6908,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z665,Z4206,Z665,Z665⟩,⟨(R Z1441 u96 96),(R Z5024 u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2193,Z6106,Z2193,Z2193⟩,⟨Z3357,Z7070,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3617,Z7296,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R Z4587 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5276 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2493,Z6534,Z2493,Z2493⟩⟩,⟨⟨Z302,Z3833,Z7462,Z302⟩,⟨Z1129,(R Z4777 u78 78),Z1129,Z1129⟩,⟨(R u4 Z1837 4),Z5535,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),Z6780,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z515,(R Z4042 u78 78),Z7823,Z515⟩,⟨Z1314,(R Z4896 u78 78),Z1314,Z1314⟩,⟨Z2013,Z5800,Z2013,Z2013⟩,⟨(R u57 Z2951 57),Z6932,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z711,Z4288,Z711,Z711⟩,⟨(R Z1495 u125 125),Z5074,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2246,Z6178,Z2246,Z2246⟩,⟨Z3422,Z7103,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,Z7349,(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),Z4668,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5361,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2581,Z6614,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z341 4),Z3879,Z7548,(R u4 Z341 4)⟩,⟨Z1164,(R Z4799 u78 78),Z1164,Z1164⟩,⟨(R u117 Z1909 117),Z5570,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6810,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4080 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1343,(R Z4938 u79 79),Z1343,Z1343⟩,⟨(R u120 Z2059 120),Z5954,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6982,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u32 Z774 32),Z4364,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1511 32),Z5132,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6254,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨Z3465,Z7158,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,Z7194,(R u1 Z18 1)⟩,⟨Z882,Z4493,Z882,Z882⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨(R (R Z2400 u78 78) u106 106),Z6362,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z207 65),Z3732,Z7412,(R u65 Z207 65)⟩,⟨Z1088,(R (R Z4735 u78 78) u79 79),Z1088,Z1088⟩,⟨Z1761,Z5430,Z1761,Z1761⟩,⟨(R Z2660 u123 123),Z6735,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3982 u78 78),Z7678,(R u1 Z392 1)⟩,⟨(R u120 Z1215 120),(R Z4844 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1954,Z5679,Z1954,Z1954⟩,⟨(R u117 Z2845 117),Z6885,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z653,(R Z4150 u106 106),Z653,Z653⟩,⟨(R Z1390 u123 123),(R Z4995 u79 79),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2147,Z6043,Z2147,Z2147⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z7253,Z35⟩,⟨Z935,(R Z4554 u106 106),Z935,Z935⟩,⟨Z1569,Z5247,Z1569,Z1569⟩,⟨(R u64 Z2471 64),Z6454,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z254,Z3791,Z7445,Z254⟩,⟨Z1117,(R Z4759 u78 78),Z1117,Z1117⟩,⟨Z1815,Z5493,Z1815,Z1815⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6764,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨Z462,(R (R Z4009 u78 78) u106 106),Z7764,Z462⟩,⟨(R u121 Z1279 121),(R Z4869 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1977,(R Z5754 u106 106),Z1977,Z1977⟩,⟨(R u57 Z2916 57),Z6912,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z669,Z4230,Z669,Z669⟩,⟨Z1470,(R Z5037 u79 79),Z1470,Z1470⟩,⟨(R Z2214 u47 47),Z6122,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3376,Z7074,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,Z7300,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),Z4598,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1609 32),Z5302,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2507,Z6550,Z2507,Z2507⟩⟩,⟨⟨Z310,Z3840,Z7474,Z310⟩,⟨Z1137,(R Z4783 u78 78),Z1137,Z1137⟩,⟨(R u68 Z1853 68),Z5541,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z6785,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4046 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1319,(R Z4914 u79 79),Z1319,Z1319⟩,⟨(R u111 Z2021 111),Z5810,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2955 57),Z6936,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z719,Z4308,Z719,Z719⟩,⟨(R Z1499 u125 125),Z5095,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2268 u60 60),Z6193,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3430,Z7128,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3692,Z7358,(R u68 Z167 68)⟩,⟨Z1023,Z4674,Z1023,Z1023⟩,⟨(R u1 Z1663 1),(R Z5376 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6638,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z351 4),Z3883,Z7580,(R u4 Z351 4)⟩,⟨Z1174,(R Z4811 u78 78),Z1174,Z1174⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5576,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2786 117),Z6823,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4096 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1355,(R Z4951 u79 79),Z1355,Z1355⟩,⟨(R u120 Z2068 120),Z5970,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7001,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4382 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1515 32),Z5147,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6286,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3488,Z7175,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z7198,(R u65 Z23 65)⟩,⟨Z899,Z4512,Z899,Z899⟩,⟨(R u32 Z1557 32),Z5210,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2432 111),Z6378,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3762,Z7423,(R u65 Z214 65)⟩,⟨Z1100,(R (R Z4740 u78 78) u79 79),Z1100,Z1100⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,⟨Z2669,Z6739,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),(R Z3988 u78 78),Z7695,(R u65 Z418 65)⟩,⟨(R Z1229 u96 96),(R Z4850 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1962,Z5697,Z1962,Z1962⟩,⟨(R u120 Z2892 120),Z6891,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z657,Z4170,Z657,Z657⟩,⟨Z1394,(R Z5007 u79 79),Z1394,Z1394⟩,⟨Z2154,Z6058,Z2154,Z2154⟩,⟨Z3333,Z7060,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,Z7260,(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R Z4565 u106 106),Z942,Z942⟩,⟨Z1573,Z5257,Z1573,Z1573⟩,⟨(R Z2476 u47 47),Z6470,(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨(R Z276 u78 78),Z3800,Z7449,(R Z276 u78 78)⟩,⟨Z1121,(R Z4767 u78 78),Z1121,Z1121⟩,⟨(R u4 Z1822 4),Z5508,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z6769,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4016 u78 78),Z7778,(R Z487 u78 78)⟩,⟨Z1296,(R Z4875 u78 78),Z1296,Z1296⟩,⟨(R Z2002 u47 47),(R Z5769 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2926 57),Z6920,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z675,Z4250,Z675,Z675⟩,⟨Z1475,(R Z5045 u79 79),Z1475,Z1475⟩,⟨(R u111 Z2220 111),Z6138,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3385,Z7078,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3649,Z7305,(R u4 Z154 4)⟩,⟨(R u4 Z989 4),Z4617,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5322,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6578,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z329 u79 79),Z3866,Z7490,(R Z329 u79 79)⟩,⟨Z1154,(R Z4788 u78 78),Z1154,Z1154⟩,⟨(R u68 Z1860 68),(R Z5549 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z6789,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4052 u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1328,(R Z4922 u79 79),Z1328,Z1328⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨(R u57 Z3012 57),Z6940,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z730 u47 47),Z4326,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1503 32),(R Z5105 u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u124 Z2285 124),Z6206,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3454,Z7133,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3710,Z7366,(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),Z4690,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u65 Z1694 65),Z5397,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u122 122),Z6674,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u68 Z365 68),Z3889,Z7601,(R u68 Z365 68)⟩,⟨Z1178,(R (R Z4816 u78 78) u106 106),Z1178,Z1178⟩,⟨Z1931,(R Z5653 u106 106),Z1931,Z1931⟩,⟨Z2806,Z6840,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z583 68),(R Z4113 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1367,(R Z4964 u79 79),Z1367,Z1367⟩,⟨(R u120 Z2076 120),Z5986,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7009,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4402,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1519,(R Z5156 u106 106),Z1519,Z1519⟩,⟨Z2361,Z6306,Z2361,Z2361⟩,⟨Z3500,Z7179,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,Z7229,(R u65 Z27 65)⟩,⟨Z911,Z4530,Z911,Z911⟩,⟨(R u32 Z1561 32),Z5223,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6410,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩⟩,⟨⟨Z228,Z3778,Z7430,Z228⟩,⟨Z1105,(R (R Z4745 u78 78) u79 79),Z1105,Z1105⟩,⟨Z1787,(R Z5466 u106 106),Z1787,Z1787⟩,⟨(R u120 Z2693 120),Z6743,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3994 u78 78),Z7741,(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z4857 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1969,(R Z5710 u106 106),Z1969,Z1969⟩,⟨(R u120 Z2901 120),Z6902,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z661,Z4188,Z661,Z661⟩,⟨(R u124 Z1429 124),(R (R Z5015 u79 79) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2160,Z6074,Z2160,Z2160⟩,⟨Z3351,Z7064,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,Z7288,(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R Z4582 u106 106),Z966,Z966⟩,⟨Z1597,Z5266,Z1597,Z1597⟩,⟨(R u111 Z2485 111),Z6498,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨Z289,Z3808,Z7455,Z289⟩,⟨Z1125,(R Z4772 u78 78),Z1125,Z1125⟩,⟨(R u4 Z1831 4),Z5527,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z6774,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4028 u78 78),Z7799,(R (R Z492 u78 78) u106 106)⟩,⟨Z1305,(R Z4888 u78 78),Z1305,Z1305⟩,⟨Z2007,(R Z5778 u106 106),Z2007,Z2007⟩,⟨(R u121 Z2942 121),Z6924,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z706,Z4260,Z706,Z706⟩,⟨Z1481,(R Z5056 u79 79),Z1481,Z1481⟩,⟨(R u111 Z2233 111),Z6154,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3413,Z7095,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3675,Z7323,(R u68 Z159 68)⟩,⟨(R u68 Z1004 68),Z4653,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u32 Z1620 32),Z5339,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2573,Z6594,Z2573,Z2573⟩⟩,⟨⟨Z334,Z3875,Z7508,Z334⟩,⟨Z1158,(R Z4793 u78 78),Z1158,Z1158⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z6797,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4060 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1338 u122 122),(R Z4930 u79 79),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2053 u56 56),Z5856,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u124 Z3098 124),Z6960,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u32 Z766 32),Z4342,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1507,Z5114,Z1507,Z1507⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6234,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3460,Z7141,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z175,Z3718,Z7384,Z175⟩,⟨(R u117 Z1062 117),Z4704,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1706,Z5406,Z1706,Z1706⟩,⟨Z2622,Z6715,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z372 68),Z3966,Z7648,(R u68 Z372 68)⟩,⟨Z1182,(R Z4821 u78 78),Z1182,Z1182⟩,⟨Z1942,(R Z5663 u106 106),Z1942,Z1942⟩,⟨(R u53 Z2820 53),Z6848,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4118 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1372,(R (R Z4969 u79 79) u106 106),Z1372,Z1372⟩,⟨(R u57 Z2091 57),Z6002,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3211,Z7037,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),Z4418,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1535,Z5164,Z1535,Z1535⟩,⟨Z2365,Z6319,Z2365,Z2365⟩,⟨Z3527,Z7183,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3534,Z7191,(R u1 Z15 1)⟩,⟨Z864,Z4486,Z864,Z864⟩,⟨(R (R Z1550 u78 78) u96 96),Z5178,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u109 Z2377 109),Z6342,(R u109 Z2377 109),(R u109 Z2377 109)⟩⟩,⟨⟨(R u1 Z193 1),Z3726,Z7402,(R u1 Z193 1)⟩,⟨Z1070,Z4730,Z1070,Z1070⟩,⟨Z1736,Z5424,Z1736,Z1736⟩,⟨Z2645,Z6727,Z2645,Z2645⟩⟩,⟨⟨Z384,(R Z3977 u78 78),Z7661,Z384⟩,⟨Z1209,(R Z4840 u78 78),Z1209,Z1209⟩,⟨Z1950,Z5673,Z1950,Z1950⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6870,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u109 Z644 109),Z4130,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1381,(R Z4978 u79 79),Z1381,Z1381⟩,⟨Z2138,Z6034,Z2138,Z2138⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7049,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,Z7243,(R u65 Z32 65)⟩,⟨Z917,Z4550,Z917,Z917⟩,⟨Z1566,Z5229,Z1566,Z1566⟩,⟨(R u64 Z2466 64),Z6430,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z249,Z3786,Z7440,Z249⟩,⟨Z1114,(R Z4756 u78 78),Z1114,Z1114⟩,⟨Z1803,Z5480,Z1803,Z1803⟩,⟨(R u124 Z2706 124),Z6751,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z440,(R Z4005 u78 78),Z7754,Z440⟩,⟨(R u121 Z1274 121),(R (R Z4863 u78 78) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1974,Z5737,Z1974,Z1974⟩,⟨(R (R u120 Z2909 120) u128 128),Z6909,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z666,(R Z4214 u106 106),Z666,Z666⟩,⟨Z1447,(R Z5027 u79 79),Z1447,Z1447⟩,⟨Z2198,Z6110,Z2198,Z2198⟩,⟨Z3359,Z7071,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3619,Z7297,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R Z4588 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5284,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2495,Z6538,Z2495,Z2495⟩⟩,⟨⟨Z303,Z3835,Z7463,Z303⟩,⟨Z1131,(R Z4778 u78 78),Z1131,Z1131⟩,⟨(R u4 Z1838 4),Z5536,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),Z6781,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z517,(R Z4043 u78 78),Z7828,Z517⟩,⟨Z1315,(R Z4897 u78 78),Z1315,Z1315⟩,⟨(R u111 Z2014 111),Z5802,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2952 57),Z6933,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z713,Z4290,Z713,Z713⟩,⟨(R Z1496 u125 125),Z5081,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2264,Z6182,Z2264,Z2264⟩,⟨Z3424,Z7109,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3686,Z7353,(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),Z4670,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5362,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2582,Z6622,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z345 4),Z3880,Z7570,(R u4 Z345 4)⟩,⟨Z1165,(R Z4801 u78 78),Z1165,Z1165⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5571,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6814,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4082 u79 79) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1346,(R Z4940 u79 79),Z1346,Z1346⟩,⟨(R u120 Z2062 120),Z5958,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6983,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u32 Z777 32),Z4366,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1512 32),Z5137,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6258,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3467,Z7159,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7195,(R u65 Z20 65)⟩,⟨Z885,Z4505,Z885,Z885⟩,⟨(R u32 Z1554 32),Z5192,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6366,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3756,Z7413,(R u65 Z208 65)⟩,⟨Z1090,(R (R Z4736 u78 78) u79 79),Z1090,Z1090⟩,⟨(R Z1762 u106 106),(R Z5444 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2661 u123 123),Z6736,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3984 u78 78),Z7683,(R u1 Z396 1)⟩,⟨(R u120 Z1218 120),(R Z4847 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1957,Z5691,Z1957,Z1957⟩,⟨(R u117 Z2847 117),Z6886,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z654,Z4154,Z654,Z654⟩,⟨(R Z1391 u123 123),(R Z5000 u79 79),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2149,Z6046,Z2149,Z2149⟩,⟨Z3319,Z7057,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3586,Z7255,(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R Z4556 u106 106),Z938,Z938⟩,⟨Z1570,(R Z5248 u106 106),Z1570,Z1570⟩,⟨Z2472,Z6458,Z2472,Z2472⟩⟩,⟨⟨Z264,Z3792,Z7446,Z264⟩,⟨Z1118,(R Z4761 u78 78),Z1118,Z1118⟩,⟨Z1816,Z5494,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z6766,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z464,(R (R Z4010 u78 78) u106 106),Z7769,Z464⟩,⟨(R u121 Z1280 121),(R Z4870 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1984,(R Z5759 u106 106),Z1984,Z1984⟩,⟨(R u57 Z2917 57),Z6913,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z670,Z4245,Z670,Z670⟩,⟨Z1471,(R Z5040 u79 79),Z1471,Z1471⟩,⟨(R Z2215 u47 47),Z6126,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3380,Z7075,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3641,Z7301,(R u4 Z144 4)⟩,⟨(R u4 Z984 4),Z4613,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u32 Z1611 32),Z5312,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6554,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z317,Z3841,Z7475,Z317⟩,⟨Z1146,(R Z4784 u78 78),Z1146,Z1146⟩,⟨(R u68 Z1854 68),(R Z5542 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z6786,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4047 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1320,(R Z4915 u79 79),Z1320,Z1320⟩,⟨Z2022,Z5816,Z2022,Z2022⟩,⟨(R u57 Z2956 57),Z6937,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z722,Z4310,Z722,Z722⟩,⟨Z1500,Z5096,Z1500,Z1500⟩,⟨(R u124 Z2274 124),Z6194,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3445,Z7129,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3696,Z7362,(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),Z4676,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u1 Z1677 1),(R Z5380 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2598,Z6654,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z352 4),Z3884,Z7586,(R u4 Z352 4)⟩,⟨Z1175,(R Z4812 u78 78),Z1175,Z1175⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨(R u117 Z2787 117),Z6825,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4098 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1358,(R Z4952 u79 79),Z1358,Z1358⟩,⟨(R u120 Z2070 120),Z5974,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3158,Z7003,Z3158,Z3158⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4394,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1516 32),(R Z5150 u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2348,Z6294,Z2348,Z2348⟩,⟨Z3489,Z7176,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,Z7200,(R u65 Z24 65)⟩,⟨Z903,(R Z4513 u106 106),Z903,Z903⟩,⟨(R u32 Z1558 32),Z5215,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2433 111),Z6394,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3763,Z7424,(R u65 Z218 65)⟩,⟨Z1101,(R (R (R Z4741 u78 78) u79 79) u106 106),Z1101,Z1101⟩,⟨Z1770,Z5453,Z1770,Z1770⟩,⟨Z2670,Z6740,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z421 65),(R Z3990 u78 78),Z7705,(R u65 Z421 65)⟩,⟨Z1235,(R Z4852 u78 78),Z1235,Z1235⟩,⟨Z1965,Z5700,Z1965,Z1965⟩,⟨(R u120 Z2895 120),Z6892,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z658,Z4181,Z658,Z658⟩,⟨(R u32 Z1395 32),(R Z5010 u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨Z3337,Z7061,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3594,Z7261,(R u68 (R u65 Z62 65) 68)⟩,⟨Z954,(R Z4566 u106 106),Z954,Z954⟩,⟨Z1590,(R Z5258 u106 106),Z1590,Z1590⟩,⟨(R u111 Z2481 111),Z6474,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3801,Z7451,(R Z279 u78 78)⟩,⟨Z1122,(R Z4768 u78 78),Z1122,Z1122⟩,⟨(R u4 Z1825 4),(R Z5522 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6770,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4022 u78 78),Z7782,(R (R Z488 u78 78) u106 106)⟩,⟨Z1299,(R Z4883 u78 78),Z1299,Z1299⟩,⟨(R Z2003 u47 47),(R Z5772 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2927 57),Z6921,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z676,Z4251,Z676,Z676⟩,⟨Z1476,(R Z5046 u79 79),Z1476,Z1476⟩,⟨(R u111 Z2222 111),Z6142,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3386,Z7080,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,Z7310,(R u4 Z155 4)⟩,⟨(R u4 Z990 4),Z4620,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1617 32),Z5326,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6581,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z330,Z3868,Z7492,Z330⟩,⟨Z1155,(R (R Z4789 u78 78) u106 106),Z1155,Z1155⟩,⟨(R u68 Z1862 68),(R Z5550 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),Z6791,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z546,(R Z4054 u79 79),Z546,Z546⟩,⟨Z1331,(R Z4923 u79 79),Z1331,Z1331⟩,⟨Z2032,Z5846,Z2032,Z2032⟩,⟨(R u57 Z3013 57),Z6941,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,Z4328,Z758,Z758⟩,⟨(R u32 Z1504 32),Z5108,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2287 124),Z6210,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3455,Z7135,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3712,Z7373,(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),Z4692,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u65 Z1698 65),Z5398,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),Z6682,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u68 Z366 68),Z3890,Z7633,(R u68 Z366 68)⟩,⟨Z1179,(R Z4817 u78 78),Z1179,Z1179⟩,⟨Z1935,Z5654,Z1935,Z1935⟩,⟨(R u53 Z2817 53),Z6841,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4114 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1368,(R Z4965 u79 79),Z1368,Z1368⟩,⟨Z2078,Z5990,Z2078,Z2078⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7012,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4404,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1520,Z5158,Z1520,Z1520⟩,⟨Z2362,Z6310,Z2362,Z2362⟩,⟨Z3501,Z7180,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3570,Z7234,(R u65 Z28 65)⟩,⟨Z913,Z4533,Z913,Z913⟩,⟨(R u32 Z1562 32),Z5224,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6414,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩⟩,⟨⟨Z237,Z3780,Z7434,Z237⟩,⟨Z1107,(R (R Z4749 u78 78) u79 79),Z1107,Z1107⟩,⟨Z1788,(R Z5471 u106 106),Z1788,Z1788⟩,⟨(R u124 Z2694 124),Z6744,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3996 u78 78),Z7743,(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R Z4858 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1970,(R Z5715 u106 106),Z1970,Z1970⟩,⟨(R u120 Z2904 120),Z6905,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z662,Z4190,Z662,Z662⟩,⟨(R u124 Z1430 124),(R (R Z5019 u79 79) u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2161,Z6078,Z2161,Z2161⟩,⟨Z3352,Z7066,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3614,Z7293,(R u4 (R u1 Z89 1) 4)⟩,⟨Z967,(R Z4584 u106 106),Z967,Z967⟩,⟨(R (R Z1600 u79 79) u96 96),Z5267,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u111 Z2487 111),Z6502,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z290,Z3809,Z7456,Z290⟩,⟨Z1126,(R Z4773 u78 78),Z1126,Z1126⟩,⟨(R u4 Z1833 4),Z5530,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),Z6775,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z493,(R Z4029 u78 78),Z7804,Z493⟩,⟨Z1310,(R Z4889 u78 78),Z1310,Z1310⟩,⟨(R u111 Z2008 111),(R Z5781 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2943 121),Z6925,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z707,Z4266,Z707,Z707⟩,⟨Z1484,Z5066,Z1484,Z1484⟩,⟨(R Z2239 u123 123),Z6162,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3415,Z7096,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3677,Z7328,(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),Z4654,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5353 u106 106),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2576,Z6602,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z335 4),Z3876,Z7512,(R u4 Z335 4)⟩,⟨Z1160,(R Z4794 u78 78),Z1160,Z1160⟩,⟨(R u53 Z1874 53),Z5557,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z6806,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4062 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1339 u122 122),(R Z4932 u79 79),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2055 u56 56),Z5862,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z6967,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u32 Z768 32),Z4344,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1508,(R Z5128 u106 106),Z1508,Z1508⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6242,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3462,Z7143,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3719,Z7388,(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),Z4705,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨Z2623,Z6716,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z373 68),Z3967,Z7652,(R u68 Z373 68)⟩,⟨(R u32 Z1184 32),(R Z4824 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1945,(R Z5665 u106 106),Z1945,Z1945⟩,⟨(R u53 Z2821 53),Z6852,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4120 u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1373,(R Z4970 u79 79),Z1373,Z1373⟩,⟨(R u57 Z2093 57),Z6006,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3237 u47 47),Z7038,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z845 65),Z4420,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1544,Z5172,Z1544,Z1544⟩,⟨Z2366,Z6322,Z2366,Z2366⟩,⟨Z3528,Z7184,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35843 ok35843)
