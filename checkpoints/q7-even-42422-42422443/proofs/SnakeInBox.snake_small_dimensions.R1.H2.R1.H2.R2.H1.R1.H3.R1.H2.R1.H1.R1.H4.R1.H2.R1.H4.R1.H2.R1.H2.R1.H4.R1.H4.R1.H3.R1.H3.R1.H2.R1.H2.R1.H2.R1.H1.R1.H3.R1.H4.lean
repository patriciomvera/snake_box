import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s29772 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 1135007169977630774) (lf 15503646887) (lf 15503646887)) (node (lf 14564270279) (lf 1130525562596212762) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 1153035864151556122) (lf 893027) (lf 893027))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 12819194023) (lf 131955086458956) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609772716176) (lf 1022439174357893188) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312604388730732592) (lf 7010591507102250238000) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013723795) (lf 14630838362) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 15033368672) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698504347) (lf 7010456380421731205134) (lf 14698504347) (lf 14698504347)) (lf 17114783975)) (node (node (lf 2214813719) (lf 9297996777246626889772) (lf 2214813719) (lf 2214813719)) (node (lf 12819325111) (lf 1022424876948422668) (lf 12819325111) (lf 12819325111)) (node (lf 141302345441489) (lf 5903651740395191353366) (lf 141302345441489) (lf 141302345441489)) (lf 3244301))) (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 1144014369366933558) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 1022413883442593828) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 7010591498306157215776) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 12080685108) (lf 1155085) (lf 1155085)) (node (lf 11216124826914660876304) (lf 14630469710) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 1044959923018727518) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014896) (lf 1153049059767681072) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84023517546404981246148614) (lf 16912449541) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 17046683768) (lf 1515577) (lf 1515577)) (node (lf 53332690001999) (lf 7305658328797149446158) (lf 53332690001999) (lf 53332690001999)) (lf 2072827)) (node (node (lf 4228046863) (lf 9372080991117006307372) (lf 4228046863) (lf 4228046863)) (node (lf 1597507) (lf 1022424877082640398) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 1153009475603660822) (lf 130307766132901) (lf 130307766132901)) (lf 3162395))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 1532075) (lf 131953878499386) (lf 1532075) (lf 1532075)) (node (lf 8707800064226900869260) (lf 1022435873809694758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 8191246169420499304480) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956875) (lf 102263641718842) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 1135026961187029070) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 8191048000041778364428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007267) (lf 7969930293024530235454) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 1080983766396960858) (lf 5972959257) (lf 5972959257)) (node (lf 101717040758936) (lf 1144034160576233562) (lf 101717040758936) (lf 101717040758936)) (node (lf 123710025195735) (lf 7674737325460087685134) (lf 123710025195735) (lf 123710025195735)) (lf 141304358887647)) (node (node (lf 123156108083344) (lf 117659824472116) (lf 123156108083344) (lf 123156108083344)) (node (lf 918844288368394372) (lf 1022424877485293588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 1153030366324899862) (lf 135805189808295) (lf 135805189808295)) (lf 3424565))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 1080966173204283450) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418129) (lf 140754334122032) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211023) (lf 1153025969217847332) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 1105998) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 125358687682646) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 8191020979543525720078) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131061) (lf 1153040265150922822) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111123) (lf 126452897874022) (lf 14698111123) (lf 14698111123)) (node (lf 8389091373) (lf 9298240003512342544486) (lf 8389091373) (lf 8389091373)) (node (lf 1585320401457250336) (lf 7010456383720266088468) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 1157564759124345056)) (node (node (lf 125906229436579) (lf 8855473082258443518004) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 1022431474689376278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 8560009910810986151962) (lf 66527500738633) (lf 66527500738633)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 125356540198966) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1130500274231050272) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 1153049058291286042) (lf 909411) (lf 909411))) (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (node (lf 16040386703) (lf 8855419052257054507084) (lf 16040386703) (lf 16040386703)) (node (lf 6107586579) (lf 1022435875957178438) (lf 6107586579) (lf 6107586579)) (node (lf 132507191877809) (lf 7674701315354766327856) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 15033491552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 131956697071716) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843419) (lf 1153006176531857422) (lf 1843419) (lf 1843419)) (lf 16577781943)) (node (node (lf 2214780943) (lf 8855355984270085161004) (lf 2214780943) (lf 2214780943)) (node (lf 139650796044470) (lf 1022439170599796748) (lf 139650796044470) (lf 139650796044470)) (node (lf 9445746397715736690848) (lf 7674539171474529533974) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162383))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 8855355991966666555450) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 1022425978070679588) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 8191183119025716002848) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017446539126980612) (lf 1135006071204577332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 983118) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 140754334580840) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818463007429755056) (lf 1153029269094957112) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7896026202252887867526) (lf 17046741118) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639543) (lf 981902374564741206) (lf 8120639543) (lf 8120639543)) (node (lf 6510338127) (lf 7010555459613533536270) (lf 6510338127) (lf 6510338127)) (lf 2072701)) (node (node (lf 10551960982613844508694) (lf 9297978767246163886132) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14161584323) (lf 1022439170734014478) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 8191147084731138834454) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178789))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8265105217603160948794) (lf 1417261) (lf 1417261)) (node (lf 52232238784527) (lf 1022418282294476848) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177957) (lf 1153035864554209312) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 1135009369739460666) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 1144037459110920270) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 8191075021639542636556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 8191327250706466537534) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 1035951068658057312) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 1026943868396666976) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123160269373654) (lf 8191291195521168441358) (lf 123160269373654) (lf 123160269373654)) (lf 140203773386943)) (node (node (lf 11208532131) (lf 131953475846196) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649892996) (lf 1022439171136667668) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 8191327228716233981974) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522871))) (node (node (node (lf 1646727) (lf 3449251) (lf 1646727) (lf 1646727)) (node (lf 1062946280693907620) (lf 9372080998813587701818) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901283135817486237712) (lf 1022431476971077688) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194343) (lf 1153049058962374692) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 126452897726542) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296319124) (lf 138552827412566) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123159866572952) (lf 6493929531958414721038) (lf 123159866572952) (lf 123159866572952)) (node (lf 16980549813) (lf 8191327260602071187536) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983751221386) (lf 138547525812344) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1423205655862738988) (lf 9372081028500401651824) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 15101321377) (lf 8191075026037589147668) (lf 15101321377) (lf 15101321377)) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 1135006070466347060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 1044959918186889238) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 1153018271965249562) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3277145) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 138550679928886) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 1022425977802244128) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811083) (lf 8560036935707285307424) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 1089543) (lf 11476770955) (lf 11476770955)) (node (lf 1071953479747289230) (lf 8486529206778466173004) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14698569923) (lf 140754334302278) (lf 14698569923) (lf 14698569923)) (node (lf 141303419347153) (lf 1153029268558086192) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182836929063844724740) (lf 15435874309) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 131956831289446) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072801) (lf 7010483402019495477262) (lf 2072801) (lf 2072801)) (lf 13872496543863466164312)) (node (node (lf 6375612431) (lf 123156845821996) (lf 6375612431) (lf 6375612431)) (node (lf 4228325425) (lf 1022399588314824718) (lf 4228325425) (lf 4228325425)) (node (lf 1892579) (lf 1153006177068728342) (lf 1892579) (lf 1892579)) (lf 3195157))) (node (node (node (lf 106501) (lf 3375461) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1080966172667134010) (lf 1400875) (lf 1400875)) (node (lf 14027432139) (lf 1044959919126413348) (lf 14027432139) (lf 14027432139)) (node (lf 9224444023323630321834) (lf 7674701306558673305632) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11610988683) (lf 918834388602028086) (lf 11610988683) (lf 11610988683)) (node (lf 1080961228892078224) (lf 1008923970718318670) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 7231790286609372577804) (lf 119311441649815) (lf 119311441649815)) (node (lf 958515) (lf 8560226100085774745656) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 1026938371845161046) (lf 1677910037) (lf 1677910037)) (node (lf 8120639513) (lf 9371954913417183887446) (lf 8120639513) (lf 8120639513)) (node (lf 6376087639) (lf 7305739393590442262542) (lf 6376087639) (lf 6376087639)) (lf 14093884496544902529118)) (node (node (lf 1318945) (lf 8412553066105004310580) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1022399588717477908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 8191183113528157863958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 3020251149) (lf 8855419042361449857082) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644899552838074382) (lf 1022425978875985968) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484325) (lf 1153043561135718432) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 112159246368844) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 126451891093582) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882121) (lf 8191147079233580695564) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056371) (lf 1153035866970128452) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 1144037459715145824) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998078618) (lf 8855473108646722584676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139652943790294) (lf 1153040261392826382) (lf 139652943790294) (lf 139652943790294)) (lf 9445881521099197104318)) (node (node (lf 8338730055520019054755) (lf 963869284357554228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 1022405086409916438) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1153043560464629782) (lf 66527500755045) (lf 66527500755045)) (lf 3440955))) (node (node (node (lf 1646725) (lf 3375485) (lf 1646725) (lf 1646725)) (node (lf 1062946280693858444) (lf 112158239735884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 140752723574840) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958119) (lf 1153029267886997542) (lf 1958119) (lf 1958119))) (node (node (lf 1543675923) (lf 138547525812302) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 7674521152677973508110) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8121147495) (lf 1153049061915164752) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094669) (lf 98967589650476) (lf 10403094669) (lf 10403094669)) (node (lf 8523341883) (lf 1022399588180606988) (lf 8523341883) (lf 8523341883)) (node (lf 123710025113761) (lf 7010591491709087449108) (lf 123710025113761) (lf 123710025113761)) (lf 3178761)) (node (node (lf 1368103) (lf 837769591484006454) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1022408385213284378) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388457) (lf 1153022670011826202) (lf 132506789388457) (lf 132506789388457)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 9298167919530025418806) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 1130525562998865952) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 7674638256163890004000) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 1035922481355735084) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 9298239989218691383372) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 140752723771472) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419314353) (lf 1153035865627951152) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 810731505810817156) (lf 16107233392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 16107110512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 8191075022739054264334) (lf 53332690034775) (lf 53332690034775)) (lf 1024123)) (node (node (lf 6375563287) (lf 138550008840236) (lf 6375563287) (lf 6375563287)) (node (lf 466977) (lf 1022408384407977998) (lf 466977) (lf 466977)) (node (lf 57731139018789) (lf 7674566193072293806102) (lf 57731139018789) (lf 57731139018789)) (lf 3326229))) (node (node (node (lf 1155205) (lf 3408231) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 119859250413626) (lf 11611234467) (lf 11611234467)) (node (lf 14027432133) (lf 1022421580158320678) (lf 14027432133) (lf 14027432133)) (node (lf 7584194637) (lf 7305793446681575456800) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046280383705464964) (lf 981884783385329718) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 1144031961552699470) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 8191029985643268849676) (lf 118211661586583) (lf 118211661586583)) (node (lf 679987) (lf 1153043562746331192) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 1135024762902249558) (lf 2214797333) (lf 2214797333)) (node (lf 833265998702641304) (lf 8855446081551400173658) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364418639) (lf 7969849201842958352398) (lf 69825364418639) (lf 69825364418639)) (lf 115457101795695841518534718)) (node (node (lf 6509830169) (lf 12080234548) (lf 6509830169) (lf 6509830169)) (node (lf 11953940559313576148996) (lf 1022408384810631188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 8191210135125922136086) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457321))) (node (node (node (lf 335889) (lf 3359091) (lf 335889) (lf 335889)) (node (lf 7315267629) (lf 9298167921729048674362) (lf 7315267629) (lf 7315267629)) (node (lf 53331750412361) (lf 1044959919931719728) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484269) (lf 1153018272636338212) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219409) (lf 1080976069815566412) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740181) (lf 139646433427534) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900403601495359512) (lf 1153040261258608652) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9224480056518695862450) (lf 8560226107782356140102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 125352379449351) (lf 1269787) (lf 1269787)) (node (lf 483381) (lf 9298240002412830916708) (lf 483381) (lf 483381)) (node (lf 53332689952801) (lf 5903633724897170210836) (lf 53332689952801) (lf 53332689952801)) (lf 141304358904033)) (node (node (lf 88255274414891845003001860) (lf 8486529193584326639668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 1022418280549646358) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 7010483408616565243930) (lf 66527500755017) (lf 66527500755017)) (lf 3277117))) (node (node (node (lf 1384601) (lf 3473789) (lf 1384601) (lf 1384601)) (node (lf 11879637135) (lf 119860458373196) (lf 11879637135) (lf 11879637135)) (node (lf 1008921229187940496) (lf 140752723623998) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577312605488510992464) (lf 1153035864956862502) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 14362402902) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 139652607492186) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070923) (lf 1153003977508569102) (lf 14967070923) (lf 14967070923)) (lf 8523800663)) (node (node (lf 1319061) (lf 9371756731943835041836) (lf 1319061) (lf 1319061)) (node (lf 4228341815) (lf 1022408384273760268) (lf 4228341815) (lf 4228341815)) (node (lf 15101272225) (lf 1153035863748902932) (lf 15101272225) (lf 15101272225)) (lf 3293449)) (node (node (lf 10847144912192706764806) (lf 9297996782744185028662) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7047094345) (lf 1022424877887946778) (lf 7047094345) (lf 7047094345)) (node (lf 1049465172316979368) (lf 1153025968546758682) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 117659958689846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012103) (lf 1022407286104293408) (lf 15638012103) (lf 15638012103)) (node (lf 1007725) (lf 1153040262198132762) (lf 1007725) (lf 1007725))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 11476983951) (lf 13691191372) (lf 11476983951) (lf 11476983951)) (node (lf 1728595) (lf 1044959921273897028) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 7674674293757002055728) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 15033171973) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 138553498501216) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 7674539167076483022862) (lf 122610245001371) (lf 122610245001371)) (lf 17114783959)) (node (node (lf 2214813711) (lf 9371783753541599313964) (lf 2214813711) (lf 2214813711)) (node (lf 140200551866551) (lf 1022425976460066828) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709622460577) (lf 6493947550754970746902) (lf 123709622460577) (lf 123709622460577)) (lf 3260685))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 918836583800078394) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 1022418281489170468) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 7305739403486046912544) (lf 1958115) (lf 1958115))) (node (node (lf 42334217707533) (lf 12080021511) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 15033172046) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151126) (lf 140752723886174) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8892402629997261095088) (lf 7674701319752812838968) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118209782145171) (lf 16912523388) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 139654889193596) (lf 3825655861) (lf 3825655861)) (node (lf 69825498701911) (lf 7674593210272011567118) (lf 69825498701911) (lf 69825498701911)) (lf 2089211)) (node (node (lf 6375530511) (lf 819754093462863924) (lf 6375530511) (lf 6375530511)) (node (lf 4765294659) (lf 1022425976594284558) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644037) (lf 8191102048734865047574) (lf 134705812644037) (lf 134705812644037)) (lf 3277083))) (node (node (node (lf 122887) (lf 3309929) (lf 122887) (lf 122887)) (node (lf 1400971) (lf 12483231802) (lf 1400971) (lf 1400971)) (node (lf 44535523139599) (lf 1044959919260631078) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501005) (lf 1153030366995988512) (lf 8389501005) (lf 8389501005))) (node (node (lf 79174434898054) (lf 12482723845) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282388643) (lf 1144034160575987790) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 6493974566855176880140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007251) (lf 8191291221909447508030) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 119855828107354) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 9372081016405773746266) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202833862875) (lf 8191246159524894654478) (lf 140202833862875) (lf 140202833862875)) (lf 141304358887615)) (node (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 1022425976996937748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 7969930271034297679894) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359031))) (node (node (node (lf 1187975) (lf 3375481) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 9372026955618059157562) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 1022421581366280248) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735143) (lf 1153030367264423972) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 117656804573262) (lf 10805715085) (lf 10805715085)) (node (lf 134702322458773) (lf 126458199326806) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687640) (lf 1153002877996924942) (lf 123159866687640) (lf 123159866687640)) (node (lf 8389566565) (lf 8560289158177139441734) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627467) (lf 1135033558995271782) (lf 12550627467) (lf 12550627467)) (node (lf 434221) (lf 1135033558257041510) (lf 434221) (lf 434221)) (node (lf 15101321433) (lf 6789122476433113088020) (lf 15101321433) (lf 15101321433)) (lf 141304291786976)) (node (node (lf 99517413531813) (lf 1035926878395613236) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789254) (lf 1022435872735952918) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642313) (lf 1153009475872096282) (lf 66528037642313) (lf 66528037642313)) (lf 3178821)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 126456051843126) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1022418281220735008) (lf 14564335817) (lf 14564335817)) (node (lf 1007727) (lf 6493992592248802672672) (lf 1007727) (lf 1007727))) (node (node (lf 2885902347) (lf 3539327) (lf 2885902347) (lf 2885902347)) (node (lf 16040583311) (lf 981896877006602316) (lf 16040583311) (lf 16040583311)) (node (lf 14698602707) (lf 1022439174492110918) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347177) (lf 7969849220534656024624) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 15301910628) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 15301804132) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794253) (lf 6125039686479826386958) (lf 1794253) (lf 1794253)) (lf 16577650871)) (node (node (lf 4228128791) (lf 11543363628) (lf 4228128791) (lf 4228128791)) (node (lf 516153) (lf 1044959917515800588) (lf 516153) (lf 516153)) (node (lf 827491) (lf 7969687076654419230742) (lf 827491) (lf 827491)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 918836586618650682) (lf 12416589993) (lf 12416589993)) (node (lf 12248998395249496195084) (lf 1022431475628900388) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859755) (lf 8560118000500578123808) (lf 1859755) (lf 1859755))) (node (node (lf 9887797121270128132100) (lf 1144013270325116980) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686353) (lf 16912449614) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 5903597691702104670220) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 1153030368606601272) (lf 974965) (lf 974965))) (node (node (lf 963870386017198214) (lf 17046757502) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 66524279136281) (lf 9298140915524447191126) (lf 66524279136281) (lf 66524279136281)) (node (lf 8523620447) (lf 8191147080333092323342) (lf 8523620447) (lf 8523620447)) (lf 1711436586065756268)) (node (node (lf 10551960982613844508686) (lf 9371765743541136310324) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 13624729795) (lf 1044959917650018318) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1153018271696814102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173))) (node (node (node (lf 1171591) (lf 3457387) (lf 1171591) (lf 1171591)) (node (lf 26941055131685) (lf 8486466146488078221370) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232104501263) (lf 1022421580829409328) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980517101) (lf 8191327234213792120864) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 1144016568994218042) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 1035953265466703950) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1153009474932572172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 8560289153779092930622) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 1080987064797626464) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276699) (lf 8855473106447699329120) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621479638) (lf 8560226076996030562318) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445881521099734106334)) (node (node (lf 11476967587) (lf 12080578612) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1044959918052671508) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8560262110191096102934) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178809))) (node (node (node (lf 1187973) (lf 3473785) (lf 1187973) (lf 1187973)) (node (lf 8707655931444491223180) (lf 13690847308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461164236816) (lf 1022435875017654328) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114734831) (lf 1153018272770555942) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071633) (lf 131950321729614) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 139652339056726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 6789077437138304417806) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 1153040265822011472) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805797013) (lf 1144052852743716988) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 1144052852273938552) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 1153009475469443092) (lf 123710025179345) (lf 123710025179345)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 1144013269855305780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 140752723296278) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404901) (lf 7010591495007622332442) (lf 132506789404901) (lf 132506789404901)) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3293529) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 139650191573046) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1022431475360464928) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 1153012774809681952) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 94567060324396) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176731369614) (lf 8855464088253328293964) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14698569875) (lf 1022435876628267088) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347121) (lf 1153030368069730352) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1243022086067363844) (lf 15436128358) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 105015642742935) (lf 15436021862) (lf 105015642742935) (lf 105015642742935)) (node (lf 2072781) (lf 7305631307199385174030) (lf 2072781) (lf 2072781)) (lf 13872496543863466164280)) (node (node (lf 6375858209) (lf 125355869110316) (lf 6375858209) (lf 6375858209)) (node (lf 4228325409) (lf 1022401787338113038) (lf 4228325409) (lf 4228325409)) (node (lf 1859779) (lf 6493974572352735019030) (lf 1859779) (lf 1859779)) (lf 3227925))) (node (node (node (lf 172037) (lf 3391845) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 102262635085882) (lf 3959791659) (lf 3959791659)) (node (lf 13758980293) (lf 140752723410980) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 7969849211738563002400) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 100064618463286) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 1080981565829988430) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1153002877862707212) (lf 135804250415255) (lf 135804250415255)) (node (lf 974931) (lf 1153035866164822072) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 1035945571099918422) (lf 2214797335) (lf 2214797335)) (node (lf 94300641405253634983526424) (lf 9298194958719975735382) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364451407) (lf 8191183109130111352846) (lf 69825364451407) (lf 69825364451407)) (lf 14093884496544902529086)) (node (node (lf 270353) (lf 9371783757939645825076) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 1022401787740766228) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1153022669743390742) (lf 1892455) (lf 1892455)) (lf 3162407))) (node (node (node (lf 204807) (lf 3457393) (lf 204807) (lf 204807)) (node (lf 3288703013) (lf 981886981401952314) (lf 3288703013) (lf 3288703013)) (node (lf 1712209) (lf 1022431476434206768) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 1153049058693939232) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 13691314252) (lf 5435957261) (lf 5435957261)) (node (lf 3557072917) (lf 1135039055815114830) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882073) (lf 1153018271025725452) (lf 66526426882073) (lf 66526426882073)) (node (lf 1859795) (lf 1153040265016705092) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 1035953267547095140) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998013082) (lf 1035953266674679908) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 8560289127390813863950) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 8855419039062914973748) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1022407285433204758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 1153049058022850582) (lf 57731273498697) (lf 57731273498697)) (lf 3506491))) (node (node (node (lf 1253521) (lf 3391869) (lf 1253521) (lf 1253521)) (node (lf 12819243179) (lf 1135019264605536332) (lf 12819243179) (lf 12819243179)) (node (lf 132506252353737) (lf 1022424880303865918) (lf 132506252353737) (lf 132506252353737)) (node (lf 2089199) (lf 8191246172719034187814) (lf 2089199) (lf 2089199))) (node (node (lf 1812111379) (lf 139647037456462) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 131956025983066) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696388194831515674) (lf 7969669057857863204878) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8121147479) (lf 1153043564893814872) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269909) (lf 8043591158634331406380) (lf 1269909) (lf 1269909)) (node (lf 516151) (lf 1022401787203895308) (lf 516151) (lf 516151)) (node (lf 141302345490593) (lf 1153022669609173012) (lf 141302345490593) (lf 141302345490593)) (lf 3211529)) (node (node (lf 10846928731713944436742) (lf 102266795671606) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5973286981) (lf 1022413882771505178) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461640) (lf 7674701303260138422298) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 89464347826477860678582308) (lf 8486529194683838267446) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13758980291) (lf 1044959918857977888) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 7969786161343779700768) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 1080958476085460999) (lf 11476885643) (lf 11476885643)) (node (lf 7583703085) (lf 9372026965513663807564) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721031) (lf 1022439175700070488) (lf 52232775721031) (lf 52232775721031)) (node (lf 132506789224625) (lf 8191327243009885143088) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 1089656) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 138554572243056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 8560009904213916385294) (lf 53332690034767) (lf 53332690034767)) (lf 1040507)) (node (node (lf 4228079631) (lf 139649520484396) (lf 4228079631) (lf 4228079631)) (node (lf 401441) (lf 1022413881966198798) (lf 401441) (lf 401441)) (node (lf 107598678076773038304280644) (lf 7969714098252183502870) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162391))) (node (node (node (lf 1220741) (lf 3424615) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 123157785346106) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 1022424878693253158) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194605) (lf 7674728328156437577760) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 1008906381149601846) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 1008926169741606990) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1153003977374351372) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 1153049060304551992) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 1144031962157006934) (lf 3825410069) (lf 3825410069)) (node (lf 101717040857256) (lf 9371954915616207143002) (lf 101717040857256) (lf 101717040857256)) (node (lf 6376054863) (lf 8191210130727875624974) (lf 6376054863) (lf 6376054863)) (lf 141304358953199)) (node (node (lf 6509830161) (lf 1026919677798498356) (lf 6509830161) (lf 6509830161)) (node (lf 125907571876035) (lf 1022413882368851988) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 1153025968278323222) (lf 131407277777063) (lf 131407277777063)) (lf 3309867))) (node (node (node (lf 598033) (lf 3391859) (lf 598033) (lf 598033)) (node (lf 3020201997) (lf 9371954898024021098554) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192783) (lf 140749300326448) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 7010591500505180471332) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 1135019264605519879) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 1144052852273938510) (lf 99517816152213) (lf 99517816152213)) (node (lf 103972048137830297584074776) (lf 1153043559793541132) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 1153035867104346182) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 125353386246244) (lf 6107389979) (lf 6107389979)) (node (lf 483373) (lf 9372026978707803340900) (lf 483373) (lf 483373)) (node (lf 53332287299617) (lf 6789077440436839301140) (lf 53332287299617) (lf 53332287299617)) (lf 141304224686305)) (node (node (lf 99517145063587) (lf 8855464075059188760628) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044291) (lf 1022421579084578838) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 7674566195271317061658) (lf 66527500754985) (lf 66527500754985)) (lf 3309885))) (node (node (node (lf 1646745) (lf 3506557) (lf 1646745) (lf 1646745)) (node (lf 12819243151) (lf 123158993305676) (lf 12819243151) (lf 12819243151)) (node (lf 1080978823225868432) (lf 1022425980218163268) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510992432) (lf 1153040263003439142) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 14630469637) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 125359358771296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967070875) (lf 5903651735997144842254) (lf 14967070875) (lf 14967070875)) (lf 8523800631)) (node (node (lf 1319053) (lf 100067101294636) (lf 1319053) (lf 1319053)) (node (lf 69823216705591) (lf 1022413881831981068) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248821457) (lf 1153040261795479572) (lf 17248821457) (lf 17248821457)) (lf 3326217)) (node (node (lf 15503532199) (lf 9371783759039157452854) (lf 15503532199) (lf 15503532199)) (node (lf 7047159881) (lf 1022425977399590938) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110232232) (lf 1153030366593335322) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490125))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 119858981978166) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1022408385615937568) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 8560289133987883630618) (lf 893003) (lf 893003))) (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 12819193999) (lf 138552156323916) (lf 12819193999) (lf 12819193999)) (node (lf 6107619411) (lf 140752723673156) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 8191183127821809025072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 15033475168) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 139653010145376) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956382669815962) (lf 7969687072256372719630) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17114783927)) (node (node (lf 4228128795) (lf 112161729380396) (lf 4228128795) (lf 4228128795)) (node (lf 17114325179) (lf 1022431474018287628) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441441) (lf 6789095455934860443670) (lf 141302345441441) (lf 141302345441441)) (lf 3293453))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 112162668904506) (lf 11879653541) (lf 11879653541)) (node (lf 981896882577490058) (lf 1022421580024102948) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958091) (lf 7674674284960909033504) (lf 1958091) (lf 1958091))) (node (node (lf 9887652990688889487364) (lf 1035926879402246196) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 15435874382) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038389123694614) (lf 140754334498910) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445818464107209818288) (lf 8560145035292481929272) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 819738705199775878) (lf 16912449543) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 66524279136309) (lf 8265123247394833252438) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338135) (lf 8191102044336818536462) (lf 6510338135) (lf 6510338135)) (lf 2056411)) (node (node (lf 6375858199) (lf 100067638165556) (lf 6375858199) (lf 6375858199)) (node (lf 13356277955) (lf 1022431474152505358) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644005) (lf 1153012774138593302) (lf 134705812644005) (lf 134705812644005)) (lf 3490079))) (node (node (node (lf 188423) (lf 3342697) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 138550948364346) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 140752723427366) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 8191291205416773091360) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 12483338298) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1080987063388209230) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 7010483400919983849484) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007219) (lf 8560226103384309628990) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 1144034161180262490) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 8486529217773582450784) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 8560181040999756775438) (lf 140202833862871) (lf 140202833862871)) (lf 141304358756543)) (node (node (lf 2886000675) (lf 123157382692916) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 1022431474555158548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 8191291199919214952470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408183))) (node (node (node (lf 1253511) (lf 3408249) (lf 1253511) (lf 1253511)) (node (lf 130303739076749) (lf 1135009369001230394) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 1022424879901212728) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449927759) (lf 1153035864822644772) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 119855827861582) (lf 11879456909) (lf 11879456909)) (node (lf 828761849185206420) (lf 131955757547606) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311374549144) (lf 5682272792713718054926) (lf 119311374549144) (lf 119311374549144)) (node (lf 8389566517) (lf 1153043563685855302) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111115) (lf 1144040758250029158) (lf 14698111115) (lf 14698111115)) (node (lf 1024053) (lf 1144040757646000230) (lf 1024053) (lf 1024053)) (node (lf 15101321425) (lf 7010483405318030360596) (lf 15101321425) (lf 15101321425)) (lf 141304157569248)) (node (node (lf 125906229502117) (lf 9371981916323250487348) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 1022439171270885398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 7010555466210603302938) (lf 66528037642281) (lf 66528037642281)) (lf 3195205)))) (node (node (node (node (lf 286731) (lf 3211609) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 131953610063926) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 1022421579755667488) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 1153011675298037792) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 100064618266629) (lf 9597722763) (lf 9597722763)) (node (lf 855780697633505422) (lf 9298167931624653324364) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14430134467) (lf 1044959921408114758) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 8191210149419573297200) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182836929063844724740) (lf 15301640199) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669463) (lf 138553766936676) (lf 135802102669463) (lf 135802102669463)) (node (lf 2072795) (lf 6493974567954688507918) (lf 2072795) (lf 2072795)) (lf 66528305946681)) (node (node (lf 6375612439) (lf 117659287601196) (lf 6375612439) (lf 6375612439)) (node (lf 516145) (lf 140752723214348) (lf 516145) (lf 516145)) (node (lf 843875) (lf 8191048005539336503318) (lf 843875) (lf 843875)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 12482887738) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386380) (lf 1022435873675477028) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056395) (lf 1153022670414479392) (lf 2056395) (lf 2056395))) (node (node (lf 9887797121270329483268) (lf 1144013270459334708) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 132503030833321) (lf 17046683726) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653084887) (lf 7674485122781442850828) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 7969930289725995352120) (lf 958563) (lf 958563))) (node (node (lf 963870385950048390) (lf 981902375571374166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639541) (lf 9371927891819419615318) (lf 8120639541) (lf 8120639541)) (node (lf 52232909938767) (lf 1153018271159943182) (lf 52232909938767) (lf 52232909938767)) (lf 1153060609606975724)) (node (node (lf 10551960982613844475918) (lf 102266661453876) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 14161600707) (lf 140752723230734) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 7010591492808599076886) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227941))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 8855401027962940342330) (lf 3288703019) (lf 3288703019)) (node (lf 100949364644900102929465414) (lf 1130507971886301232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177933) (lf 1153040262600785952) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957263) (lf 112155421147141) (lf 5435957263) (lf 5435957263)) (node (lf 3825639461) (lf 125352379449422) (lf 3825639461) (lf 3825639461)) (node (lf 1777753) (lf 8191093036038052151308) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 1153043563148984382) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 1080987064931844192) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 9298194964217533874272) (lf 105015911211163) (lf 105015911211163)) (node (lf 139653010940122) (lf 1153035863346249742) (lf 139653010940122) (lf 139653010940122)) (lf 9445881521099734106302)) (node (node (lf 12013838499) (lf 138550545711156) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 140752723279892) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 1153040261929697302) (lf 1908841) (lf 1908841)) (lf 3277113))) (node (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 1062946280693907596) (lf 981896874993238092) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579145) (lf 999900278990553144) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974511) (lf 1153022670817132582) (lf 1974511) (lf 1974511))) (node (node (lf 14027202705) (lf 131950455947342) (lf 14027202705) (lf 14027202705)) (node (lf 1098977826827436180) (lf 123159932829786) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696389844703002698) (lf 7010438366023221690382) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 138554908639412) (lf 8560289163674697580624) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10805797005) (lf 1144052852877934716) (lf 10805797005) (lf 10805797005)) (node (lf 4228341815) (lf 1022395190134030348) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179297) (lf 8191147083631627206676) (lf 123710025179297) (lf 123710025179297)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 9372080995515052818484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 1022405086678351898) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659657) (lf 7969822186842263846938) (lf 128108608659657) (lf 128108608659657)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 981884782378696758) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 1022435873407041568) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 6789194540624220913696) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 11543814188) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731336846) (lf 1026932873280389196) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 981902380672499858) (lf 1022439175163199568) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057660081) (lf 7969930285327948841008) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925139) (lf 15436144742) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322647) (lf 138553901154406) (lf 135802505322647) (lf 135802505322647)) (node (lf 138553499271372) (lf 7674566188674247294990) (lf 138553499271372) (lf 138553499271372)) (lf 13872496543863466033208)) (node (node (lf 1812127759) (lf 131952938975276) (lf 1812127759) (lf 1812127759)) (node (lf 4228259873) (lf 1022405085873045518) (lf 4228259873) (lf 4228259873)) (node (lf 1859747) (lf 6789122477532624715798) (lf 1859747) (lf 1859747)) (lf 3277077))) (node (node (node (lf 303109) (lf 3457381) (lf 303109) (lf 303109)) (node (lf 10994520700901422022666) (lf 1135009369000886330) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 112713566560397) (lf 1022413883576811558) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 8191210140623480274976) (lf 7584194661) (lf 7584194661))) (node (node (lf 11611021453) (lf 12214902838) (lf 11611021453) (lf 11611021453)) (node (lf 3691421747) (lf 117655797940302) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 5682272791614206427148) (lf 122609976631495) (lf 122609976631495)) (node (lf 974899) (lf 8191327247407931654200) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 1080981567373705302) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974313) (lf 1144031961552978006) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376087631) (lf 1153022669206519822) (lf 6376087631) (lf 6376087631)) (lf 14093884496544902398014)) (node (node (lf 6509830161) (lf 112162266251316) (lf 6509830161) (lf 6509830161)) (node (lf 11953832472922519257092) (lf 1022405086275698708) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 7674701301061115166742) (lf 57731273252903) (lf 57731273252903)) (lf 3211559))) (node (node (node (lf 598023) (lf 3482023) (lf 598023) (lf 598023)) (node (lf 26941055082509) (lf 9298140900131284402234) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 1022435874480783408) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 1153012775078117412) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 1008918475777507404) (lf 3288604689) (lf 3288604689)) (node (lf 93091568007182266614972436) (lf 1144046255204073550) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769417) (lf 1153022669072302092) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859763) (lf 1153049061109858372) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 1035953267681312868) (lf 14563942553) (lf 14563942553)) (node (lf 1126002723126591642) (lf 9298194966416557129828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690018385) (lf 1153043559927758862) (lf 53332690018385) (lf 53332690018385)) (lf 141304359002353)) (node (node (lf 88253503491431971867082756) (lf 981883682867068980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 1022408384944848918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 6493974574551758274586) (lf 66528037642343) (lf 66528037642343)) (lf 3522875))) (node (node (node (lf 1384593) (lf 3416479) (lf 1384593) (lf 1384593)) (node (lf 11879669903) (lf 1144026463994495052) (lf 11879669903) (lf 11879669903)) (node (lf 132506252353681) (lf 1022431477373730878) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 1153030367398641702) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 14362001413) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 14630715482) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825607806998102042) (lf 8191029986742780477454) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147447) (lf 1153049062452035672) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269901) (lf 8264952087519248678956) (lf 1269901) (lf 1269901)) (node (lf 8523341879) (lf 1022405085738827788) (lf 8523341879) (lf 8523341879)) (node (lf 15101272273) (lf 1153025968144105492) (lf 15101272273) (lf 15101272273)) (lf 3227913)) (node (node (lf 10847144904496058220550) (lf 7896044233139708969014) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028805) (lf 1022418280818081818) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461608) (lf 7969849208440028119066) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 1035927977907241014) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 140752723378208) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 8191147090228696973344) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 1144008872278605868) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 1135019264605880396) (lf 7583703081) (lf 7583703081)) (node (lf 52232775720983) (lf 1044959922616074328) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419117745) (lf 1153040263674527792) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3691175955) (lf 983047) (lf 3691175955) (lf 3691175955)) (node (lf 9076626847213796245654) (lf 139654083887216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 1153009475066789902) (lf 69825498701915) (lf 69825498701915)) (lf 1007707)) (node (node (lf 6375563279) (lf 8855419034664868462636) (lf 6375563279) (lf 6375563279)) (node (lf 3825606689) (lf 1022418280012775438) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280612) (lf 8191075027137100775446) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211543))) (node (node (node (lf 1351813) (lf 3457383) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 125356808634426) (lf 11611234443) (lf 11611234443)) (node (lf 14027432077) (lf 1022425978204897318) (lf 14027432077) (lf 14027432077)) (node (lf 8389501029) (lf 1153029267484344352) (lf 8389501029) (lf 8389501029))) (node (node (lf 5301739535) (lf 1035927978913873974) (lf 5301739535) (lf 5301739535)) (node (lf 12148170915) (lf 1080983764853276750) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 5903651734897633214476) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023669) (lf 8191237178713918963774) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 1008926172358901850) (lf 5972893717) (lf 5972893717)) (node (lf 101717040857240) (lf 9298239996915272777818) (lf 101717040857240) (lf 101717040857240)) (node (lf 8523604055) (lf 1153025967741452302) (lf 8523604055) (lf 8523604055)) (lf 141304358953183)) (node (node (lf 15100813465) (lf 1035926877187457076) (lf 15100813465) (lf 15100813465)) (node (lf 125907840311491) (lf 1022418280415428628) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 7674737329858134196246) (lf 135805324288167) (lf 135805324288167)) (lf 3211569))) (node (node (node (lf 335897) (lf 3424627) (lf 335897) (lf 335897)) (node (lf 97318390292621) (lf 8855473085556978401338) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 140752723509296) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 1153022670682914852) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 1144026464598868044) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 119861129461846) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449987383320) (lf 5534689832924518449166) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389599349) (lf 8191327255104513048646) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426299748362) (lf 1135032459483644004) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1024059) (lf 1135032458745413732) (lf 1024059) (lf 1024059)) (node (lf 1585320401457315920) (lf 7969669061156398088212) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304291885296)) (node (node (lf 99517413499043) (lf 1026919679140855860) (lf 99517413499043) (lf 99517413499043)) (node (lf 963880284776317062) (lf 1022424877619511318) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642341) (lf 7969714100451206758426) (lf 66528037642341) (lf 66528037642341)) (lf 3350935))) (node (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 16040583345) (lf 125358016593996) (lf 16040583345) (lf 16040583345)) (node (lf 1080987069898653840) (lf 1022431477776384068) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13577312605488510795824) (lf 1153043561538371622) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 14630821978) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 126458870415456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569931) (lf 6493947546356924235790) (lf 14698569931) (lf 14698569931)) (lf 7986798679)) (node (node (lf 1220749) (lf 102266124582956) (lf 1220749) (lf 1220749)) (node (lf 8523341883) (lf 1022418279878557708) (lf 8523341883) (lf 8523341883)) (node (lf 15101206689) (lf 1153043560330412052) (lf 15101206689) (lf 15101206689)) (lf 3178765)) (node (node (lf 12282290339) (lf 112162400469046) (lf 12282290339) (lf 12282290339)) (node (lf 13490512069) (lf 1022431474957811738) (lf 13490512069) (lf 13490512069)) (node (lf 1080992018976014504) (lf 7969930273233320935450) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3457359))))) (node (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 123157516910646) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1022413883174158368) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1153043560733065242) (lf 892971) (lf 892971))) (node (node (lf 5033271307) (lf 3473791) (lf 5033271307) (lf 5033271307)) (node (lf 12819161231) (lf 139651667968076) (lf 12819161231) (lf 12819161231)) (node (lf 6107586627) (lf 1022431477910601798) (lf 6107586627) (lf 6107586627)) (node (lf 141303419363537) (lf 1153022671488221232) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161240211) (lf 15033171975) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 126459138850916) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980386011) (lf 8191048001141289992206) (lf 16980386011) (lf 16980386011)) (lf 16577781975)) (node (node (lf 6375612443) (lf 8043699245025388494892) (lf 6375612443) (lf 6375612443)) (node (lf 17114325175) (lf 1022435872064864268) (lf 17114325175) (lf 17114325175)) (node (lf 141302345375905) (lf 7010456384819777716246) (lf 141302345375905) (lf 141302345375905)) (lf 3326221))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 8265060181606887161914) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 1022424878559035428) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 7969822190140798730272) (lf 1958059) (lf 1958059))) (node (node (lf 9887797105876965343236) (lf 1080962875541815348) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686381) (lf 16107044942) (lf 16174686381) (lf 16174686381)) (node (lf 122610110882003) (lf 140753059471464) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445818464106941382832) (lf 1153025970560024632) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963853893275631750) (lf 16912539772) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655833) (lf 8855419057754612645974) (lf 3825655833) (lf 3825655833)) (node (lf 69825498701903) (lf 1153012773601722382) (lf 69825498701903) (lf 69825498701903)) (lf 2056379)) (node (node (lf 6375858191) (lf 8043600170231632674868) (lf 6375858191) (lf 6375858191)) (node (lf 13624713411) (lf 1022435872199081998) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 7010555464011580047382) (lf 128108474179749) (lf 128108474179749)) (lf 3522847))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 139650460008506) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 140754334040102) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 8560226086891635212320) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 963872583899070522) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 1135030259721961550) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 7674566187574735667212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 1153035866567475262) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 1026943869403299936) (lf 10805780631) (lf 10805780631)) (node (lf 4228341787) (lf 8855464099248444571744) (lf 4228341787) (lf 4228341787)) (node (lf 140202699612375) (lf 1153030365788028942) (lf 140202699612375) (lf 140202699612375)) (lf 140204310257855)) (node (node (lf 3422871587) (lf 125356405981236) (lf 3422871587) (lf 3422871587)) (node (lf 1026932878448541828) (lf 1022435872601735188) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 1153035863883120662) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424567))) (node (node (node (lf 1384583) (lf 3424633) (lf 1384583) (lf 1384583)) (node (lf 792728653582860428) (lf 1144016568390189114) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 1022425979412856888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735119) (lf 1153040262869221412) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 123154362794062) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319140) (lf 14362280022) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008925627905540248) (lf 5903633721598635327502) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980549861) (lf 1153049061244076102) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698373275) (lf 1144046255808168048) (lf 14698373275) (lf 14698373275)) (node (lf 1024045) (lf 1135039055815180400) (lf 1024045) (lf 1024045)) (node (lf 17248821471) (lf 7969714097152671875092) (lf 17248821471) (lf 17248821471)) (lf 3293443)) (node (node (lf 6641602578041397330052) (lf 1080962874669400116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1130525562327777302) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 8191147086930162090010) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260741)))) (node (node (node (node (lf 548875) (lf 3227993) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 12214796342) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1022424878290599968) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 6789149504627947126816) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 1105925) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731369638) (lf 9371954907919625748556) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14430134419) (lf 140752723689542) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 1153025970023153712) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243006692703223812) (lf 15301927012) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015642841239) (lf 139653278580836) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843405) (lf 6789122473134578204686) (lf 1843405) (lf 1843405)) (lf 66527500640313)) (node (node (lf 4228128783) (lf 119858310889516) (lf 4228128783) (lf 4228128783)) (node (lf 516129) (lf 1022398488803180558) (lf 516129) (lf 516129)) (node (lf 1876195) (lf 8559982887014198624278) (lf 1876195) (lf 1876195)) (lf 3178773))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1008908577555464250) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082885) (lf 1022439172210409508) (lf 114912724082885) (lf 114912724082885)) (node (lf 1663147) (lf 7305766425083811184672) (lf 1663147) (lf 1663147))) (node (node (lf 9731940491) (lf 837769595309211702) (lf 9731940491) (lf 9731940491)) (node (lf 132503030833297) (lf 981902372551442510) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 1152999579327774732) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 8191291218610912624696) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 1008923973335646294) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 8855446079352376918102) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 7010591488410552565774) (lf 69825364451415) (lf 69825364451415)) (lf 2089087)) (node (node (lf 10551960982613441822734) (lf 8264979113515059462196) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14161633475) (lf 140754333843470) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 7969822184643240591382) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260709))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 963872582892437562) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929465358) (lf 1022424879364341808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177901) (lf 8560289137286418513952) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 112155421147143) (lf 2214731789) (lf 2214731789)) (node (lf 3825639445) (lf 1080990361923141710) (lf 3825639445) (lf 3825639445)) (node (lf 66526963769431) (lf 1153011673955860492) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056403) (lf 1153030369411907652) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 1135030260460388448) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078634) (lf 9298240000213807661152) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139653010940118) (lf 8191327224318187470862) (lf 139653010940118) (lf 139653010940118)) (lf 9445881521099733975230)) (node (node (lf 12013854883) (lf 139650057355316) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1022401787874983958) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 8560289131788860375062) (lf 62129454243941) (lf 62129454243941)) (lf 3391803))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 1062944631225090188) (lf 1080976068271784012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 1044959920468590648) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 1153025969352065062) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 9060679758) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 125358956118106) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12765696389844703002650) (lf 7305586271203111387150) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8523817079) (lf 1153043564356943952) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319067) (lf 6862999537914772619308) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 1022398488668962828) (lf 516155) (lf 516155)) (node (lf 141302345490641) (lf 1153018271562596372) (lf 141302345490641) (lf 141302345490641)) (lf 3383707)) (node (node (lf 8412526040113757855876) (lf 7527109351664846848054) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 1022407285701640218) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 8191183115727181119514) (lf 132506789388489) (lf 132506789388489)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 9298140897932261146678) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 1022439171941974048) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 7010555469509138186272) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 11543085063) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176328683662) (lf 1035940072535146572) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1761367) (lf 1044959922079203408) (lf 1761367) (lf 1761367)) (node (lf 141303419314385) (lf 8191291214212866113584) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147957909) (lf 16107217008) (lf 12147957909) (lf 12147957909)) (node (lf 135801968320663) (lf 139653412798566) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 7969714093854136991758) (lf 1826911) (lf 1826911)) (lf 13872496543862660726840)) (node (node (lf 4228079639) (lf 11543707692) (lf 4228079639) (lf 4228079639)) (node (lf 466993) (lf 1022407284896333838) (lf 466993) (lf 466993)) (node (lf 1876069) (lf 7010483406417541988374) (lf 1876069) (lf 1876069)) (lf 3293461))) (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (node (lf 1417387) (lf 117660227125306) (lf 1417387) (lf 1417387)) (node (lf 13758980237) (lf 1022418281623388198) (lf 13758980237) (lf 13758980237)) (node (lf 8389533805) (lf 1153025968949411872) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758734477) (lf 963870384875814966) (lf 13758734477) (lf 13758734477)) (node (lf 3959873587) (lf 1135024762163740750) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 5903633720499123699724) (lf 122609976631447) (lf 122609976631447)) (node (lf 811091) (lf 1153040264211398712) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 117656804851798) (lf 5972893719) (lf 5972893719)) (node (lf 101717107974297) (lf 9372081014206750490710) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523604059) (lf 7674701296663068655630) (lf 8523604059) (lf 8523604059)) (lf 14093884496544365527102)) (node (node (lf 794657) (lf 8855355988668131672116) (lf 794657) (lf 794657)) (node (lf 97926681079912863791333380) (lf 1022407285298987028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 7969849206241004863510) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863))) (node (node (node (lf 204817) (lf 3506545) (lf 204817) (lf 204817)) (node (lf 3288702989) (lf 8855446063959214129210) (lf 3288702989) (lf 3288702989)) (node (lf 62127843434573) (lf 1130525564072607792) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484301) (lf 8191147092427720228900) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436088337) (lf 1035940073541779532) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 138546787582030) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 1153035863212032012) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1728691) (lf 8191291226307494019142) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 1080989263955099748) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 9371981942711529554020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 1153049057485979662) (lf 53332690018337) (lf 53332690018337)) (lf 141304359002337)) (node (node (lf 88255274378863047984037892) (lf 9298167918430513791028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1022413882503069718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 6789122479731647971354) (lf 62129454243913) (lf 62129454243913)) (lf 3244349))) (node (node (node (lf 1646737) (lf 3441021) (lf 1646737) (lf 1646737)) (node (lf 12819243175) (lf 117661435084876) (lf 12819243175) (lf 12819243175)) (node (lf 1080987069898653896) (lf 1044959920871243838) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129454063665) (lf 8191291208715307974694) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 14362386518) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 138553095848026) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967070931) (lf 8559964868217642598414) (lf 14967070931) (lf 14967070931)) (node (lf 8523800679) (lf 1153049062854688862) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805747853) (lf 8855247897879028072492) (lf 10805747853) (lf 10805747853)) (node (lf 1040447) (lf 1022407284762116108) (lf 1040447) (lf 1040447)) (node (lf 17248821465) (lf 1153030366190682132) (lf 17248821465) (lf 17248821465)) (lf 3260681)) (node (node (lf 88859811120682653817520134) (lf 837769594302578742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1022421579353014298) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 8191210137324945391642) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375437)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 1135007169977974838) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 1022408385884373028) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1153018272367902752) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 1144008872412823596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 14362001486) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 140752723837016) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107210014928) (lf 1153043562209460272) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838921751) (lf 1106040) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 16912449656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338139) (lf 1153011674090078222) (lf 6510338139) (lf 6510338139)) (lf 1007675)) (node (node (lf 6375858203) (lf 9298167914032467279916) (lf 6375858203) (lf 6375858203)) (node (lf 1441185969377509408) (lf 1022421578547707918) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076771388835266596) (lf 8560009908611962896406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326231))) (node (node (node (lf 1613957) (lf 3506535) (lf 1613957) (lf 1613957)) (node (lf 1400995) (lf 126456320278586) (lf 1400995) (lf 1400995)) (node (lf 13758931085) (lf 1022431475763118118) (lf 13758931085) (lf 13758931085)) (node (lf 7315693645) (lf 7674737335355692335136) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593089371192508422) (lf 1135007170716205110) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 119854821228622) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 7010456379322219577356) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056437) (lf 1153030369009254462) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 1035947770123173978) (lf 3825475609) (lf 3825475609)) (node (lf 833265998702641304) (lf 1135026961187274842) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8523604047) (lf 1153029266276384782) (lf 8523604047) (lf 8523604047)) (lf 141304358953151)) (node (node (lf 15100813457) (lf 98964100202548) (lf 15100813457) (lf 15100813457)) (node (lf 125907840344261) (lf 1022421578950361108) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 8191246163922941165590) (lf 128108608413863) (lf 128108608413863)) (lf 3309873))) (node (node (node (lf 598057) (lf 3539315) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 9371981919621785370682) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 140749300523056) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523751535) (lf 8191210142822503530532) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 1089614) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 123159664394326) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866687688) (lf 5903624714399380570126) (lf 123159866687688) (lf 123159866687688)) (node (lf 8121131109) (lf 8560262136579375169606) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627475) (lf 1080990363466727526) (lf 12550627475) (lf 12550627475)) (node (lf 3959857197) (lf 1144039658134372452) (lf 3959857197) (lf 3959857197)) (node (lf 1585320401457315872) (lf 8191029990041315360788) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 141304291885280)) (node (node (lf 125905692565667) (lf 9371972909123995729972) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 1022425977131155478) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454227529) (lf 8191075029336124031002) (lf 62129454227529) (lf 62129454227529)) (lf 3522881))) (node (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040468623) (lf 126457528238156) (lf 16040468623) (lf 16040468623)) (node (lf 1080987069898621072) (lf 1022435875822960708) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488242360368) (lf 1153049059096592422) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403111059) (lf 14630469639) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 131956428636256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698569883) (lf 6789095451536813932558) (lf 14698569883) (lf 14698569883)) (lf 7986667575)) (node (node (lf 87971266199692) (lf 8264979109117012951084) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341879) (lf 1022421578413490188) (lf 8523341879) (lf 8523341879)) (node (lf 17248821409) (lf 1153049057888632852) (lf 17248821409) (lf 17248821409)) (lf 3195149)) (node (node (lf 15503515811) (lf 100063611830326) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 1022435873004388378) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 8191291202118238208026) (lf 909421) (lf 909421)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p29772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95c1298ccea08706dc70f50418ada138281fc0990c610436030810d0f221dca81ecea11d3a1c3c743503b87c2164c1d686d8a0731b64084809ea06f18ac12382450db240d6246848f005d027e3158629013e3dc2819c02b00461092818c3af084a008c24a502f8aca11e2816c6630b7140ae0709026a0530eac1ef50278132030a812c24107020a4a811c04b009e0a42810c05109853b5620a8455089d39c67388ed49f9b019c00f81ea9c5f38bc68884471c6120c6780883090e73f34439501f890a14bc27747fd90aa1ff280ec52f0e61406e27d81689ce339c42da8ecea03300e401e82a7046e09aa80bc2b506460bea80ac6270d493c6e78d86baa027081c6214fff9ffe0182808c27504f60d5a807c0611ffe02b2806c6690b89205e40b8881104a1572805c2c1063140260db8e50906b215441a50078cc616da3bac8610eea01827f9cff300c13fd60308ff503a940160a4807e8f3721b43cd485b90ea216c35d47778eee0182801c80d0f2321bc3c8500180c202947ffc77f0ee53ff67fe85190a36147455c4ffd9ffa2b242968b309ffb14bc2998ab0964b2aec29c8b24955f2cb42908ac28a47148c2938aae995311d403f4c9185fa22143e3c8690f8d2176434885d0d75203e430880e8f1321b43c44b2b87120a3a55bcc91156e2caa648c52f0a722b023bfc86f0efd311e6548c470b6a32427fdc0eb00fd3fe605a826c9fef01840eb8ff58f561dca3bbc777021e21343ca4f4f80c23d3c4084ff38eea21844004ff1855e01fa3d6c8610f593fbe0ab807e956f14cc55b4fed854e3fae33682929fd303ac0e0807b08fd3f9e16482c71f013e3e39186731f1d3f9639187010cde1d327f1c71f06f620b278ccf19102d3f862fa8fdf81d207027dacfb50e993f7640d84a5101321a440447ff905e1ffa7edc0ed00fd1f563f087d4907b215441e4fd98cf60a641474fd7890a14642764fd58e3e056c28f84f09fa703b42408fd180fa0ac23b7c817036e1dbc41285609f9f1c9c39686c5069d3f3643a88269f971bdc33187309ee70f442db481990323dca7e4c0df01853f1e2fa8fc584560d0a7e1c4bb063d1e8643687a09f833d3c0304fbf86763ae27dec48509453eee39383850ea13ee62df85f89f6f193434f4f9d8cbe3e727dac6cb069d3ece32f8730909719b435246179096185a7d8c66b0e953ebe336828e9f5b1c0c3a54fab87a23b927d4c7190df21cd27c1c7270dae0b1c1648f830a091da63b488729ed31c7420b86431ed13e9e12086309f4b1b5416382c91f0218c27cec71d10323e747b94fa38e4e09041c28673069e1b2c3a94fa184823e7e32d80b704d93e7640b87310ede1aac438872a9f37220440b4f738e3a13c4277860d1ee51cde38d87369f3306dc2b04f958cce1cda43fc66b0ea120b637d873490331c6443f88830ede1da443888191f291dae3b5882c9f2f0e143af4f9589e213bc30286af0e55138e07f812c89bf137c03d84e29f271c9c1c2875289931c2c18f44c389921b2426147338e361bdc33187329f231d543a64f8f870a1d327c6c3870e99211e3b788470c2d3e2e32782a704d1207e3b5881e8fbf14cc38d8f890e5621c43b7881710fe1f7a7c4c5330832199c38d86ab0d5e1cc423e84ec9f0f21d440c4f8588463e0e210802e9f03107c20d802e88fb11f440c4f7f8db23df604e83af020e00ba7bdc65904d13de631d887f0ede213c7bbc29b0cf53dd641d88849ee71acc3984f718b2616540174f6f8df214e439847f990aa1fe27b6cf01109d3dae32d8f3a9ed3220c3b4881910fe1dbc438872b0d5e13b27b3c65f1ecb1c6c3994f63853619f27b0c24105253d7e2c786551e753d567aa887e907721a441d433d867a185a7aec0b704dd3d6e0a581248e631c6c3984f598916132a7abc8171eab22044384f5381ee04627a8c671001d3d3e42687769e9b0b1436c810306353d2e1d283de85df00f410e81c903d50b9601b813d022503f617286c505dd03ee07e80fb0db13d2615d834e9e8f049438581269dfb1c2477e4f458d961b5c26044ad894e12b436c4f438076053c03f4f418b7e100c7984f3f839207a279ecf3b0c621c940b44e3b843e08741344e399c720fac1f48e3a9c7338fc1f88e389e771c9c11d86309e5f08dc7974f31809e3cc279cc04f044201fa79bc67307113cd611b865b1e6710743184f31840600b41f04f2f8ce20a42796c051080601fa729ce530cee3922795c16b05d93ca634c834100f617ea793c40d0d2e17ea3d5c86f0f55003e10e800e9e4b054c0e0400f809e07241014001801e001400083d380c20f4c3b887ed90da1fb2791c23b04de05d41aa4f218e421944373872c9e3f1c6c37d837f0e713c76206807e9e37217443487d09e131c6c15b86fb06923c243994f199102209223ec769110511de23b807708f93c5e22a841508593bfe77f85049e2b11542b04f1385760bb22d4c58f0b513c4638586d88fbf1c6c33384190e621acc276476d8eda1f7a787c15b06913c3678088249e17047c0d44f0991061f3e43a87ce9e0f10242fd4f058e36205c40c876f0ed221c4441872b0bfe1cc2781c23b06a5212630b8883067b21d4424433b867a01e419d4f01910221fa77fc491092600ba77ec5910ce208042e54efb87560f9277cc7050ea517d60398079056117ce2f9807d0be9) (ReplayFast.packedGroup 6 0x262454981e510e91d2650690e30e821d143a4497782e605bc6b247498a2a1d24453c1b715fd1d26453815906ce1d22453c3731e3e208412087a703560d941b380bb052e013c82a8f490daa0b241638977114e3e047b547498e4e245c48c89950476196c78183550e923e92872c3290e29438e2a487031f1d3c7e2788419154d1f2615b83791e3d1aee3e486baa0a71bac82950e18e563d5439a50dfa06e0d5286ec5910e0e1b6286dc6eb0b51436630884eca1af023401750d58dca2722869c15b148143460a281249e3f208440f87d5111221843078f1ea19f07942d550cd8c8a2622865c7070b8943260b98354a18f0aec1a84a6f8832105c53750c586f20adc861c15b069218547ea50c18fd61c5285fc181030a36da85ec6dd163142ee03e807909d142e636e902ca16f18bc13650b5890a2b927dec11f0dfe3ef2859c14b025521a630c862110d142c635e86c5215f1d34313834e9eff19cc12088688e871d0c39f8f7f1e7542b60aa84e9215701dc0e050a99eae13c2853c153068142960f28836a14701cc24050a185760ba284fc53f06ee3e5284ecdc90312353a849c14702493b5629586671f2a11548498ed4a1371e443b8509983ca19542d850978e6a3c342af509584760d3a849c18f0ac1424615d86d89fe709041aa446987f208647f98468a11f207c4448734a11b220c3b4872aa11718f4371872aa11308ec7a4508783ba09a2842c7010cde1d2a782cf0509da1814306872b1eaa1cc2841c3770e69420641388250ed23c0483fc72b0bfe1cc283ec5cd0796170a83dc81f09dd41e633885c2a0ef07c41e585caa0eb0e941ee500fa05a1154807887aa0e721ec3b58f90a0e319bc38085cb0b8641be11185fca0db06046dd40c184860304149506b9c92390c2238d1ca0d33e1c27650679046218a832ce4d1c86127c6d043bf8ca60efc2d4506386420b9a826c651209941863b48864a0bf03fc82ec1490249416e0ab84e8a0b308bc2fb483f8dbe1744389483984760d5219ec24d0679202e11785fa88a310642428839107e3e1c3ff880b09ea11440ca84a4a0af1dcc3db81f2a0ab09041a7505383ca0b9a787cf0f1ded414610c820b10a9413e090879b0ecd413637385a8a09702547e45049812a030a420c4171081411e3398faca08b19cc3a8502f88aa3b5a816c6430e55407e36e90118c863f5c7ab872aa01f1dac2ae5007845a01fa7ebc4851f6b105c2764f91836e157a7c6c22d0bed3dce20c84ec9ebb00ac0924f2981fe0492791c4c30982123c0924ee1845a17ea73dce7b0b6a3b82787ceb90e1e3bca784c3a507c13bfe018900e9103089c19f48758e4e3c8a437c7251dfd21b637e8f7290d31c8c7da486784563ca2430c71f1e1d217e1bd8f0890b310c481748558b1a40b2429c7231f1921363939010908b163480348438e36407a420c71d1fad20de32d8f5c90671c8c7c8482d8e3620b22cdc58b0b3516de2c685b683af00d40eb41d9806a07620eac03503a90ede01b83b6876b00dc1da43b9806e0ee2054c031015102ae01880aa814b00c405240a78062029a056c031015904860228120822300cc08840bf808602fa0fac04703e907de02381f683e7011c0f941138066044a0fcc04703f1043e019810e87ab01241ea43d780920f5a39ac71b0e6916e62c685b8905f21d4419477991021de2411c881106d1f0e44087c28fcf21343f347af909a1eba3c1c84d0f05200e42688408f1b21343c647f1909a200a3f0c84d0fe11e4e43087928f931f843e447a78fc21e9a405c82f10151fee41787fa8f4b20bc3d2461790aa185a10dc8550435205642a88528fd721a443347c190d21f023eec7dd0fd520163ee88448feb1f7440a47e58fba20123edc7dd0fe908d641182348f7f208c42147bb90461f6a3dcc8230f7d1ede41187b68f63208c3d847b390de1f923bdc86d0f651aee42f86ba8ef3216435d42358f7608d210dc7b9043501863bd80608ee71de403047718ee601823b3c77100c100563b380149f2b1c6c7ca43498e3e0d22395c7190e551ce638d873889e31c7427844f58e3a13d2276c71d09d913be38e84ee89e71c74279459d8b1616722cfc58b0b3d40a60289028a04f012c8134f5b809a3d6a7e4c04b1f9140362c8900c9e071c9c7814fed846e3fb243fc72310fd3ec63918fb09f7719cc7dd4fad8e463eb27a3c04d1e8d3d4e01d8f529e9701447a54f7b84763dea271c04d09c53dbe3338f6e9e931c9c7a44f3f843a3cfa7a0c2231e813c9e1178f268407013c10143e180a20f821f2c05107c90f7e02883de87bb01441ee43e380a20f8a77dc0511df51d3e391874e8e9b1c8c3a647518e461d423a5c7230e951d4e39187529df31c8c77c41e9807a07a21abc72706ad1416392850483a316540e843b18b260ec22e5c5910b95049e026812682530134094412d809a04b2095c04d0255030e02580c2817300e405c411980760462092c04d024916ae2c785aa8b5f163c2d745c98b2217222e3c5910b8d17162c885c48b8716442e141e7807a079a0f7c03d03dd07ae01e81ea83db00f40f643c3807e0f0a1e0c03f07810f1e01f83c6878b00fc1e243c9807e0f221a7c727069d0d46393835086a71c9c1a943558e4e0d522d6c58f0b5916c62c785b08e5b1c84396502b809640aa7e6c03d1f9940663279018999f)) (q (ReplayFast.packedGroup 6 0x458e08181010db14586338828ea2bf03c4088515d858e09141aa515b87d20e8c0879145076945662da81f4a2af0524110830b067d45463bd81f2a29b00c40698766a283033c018804501e21dda821c6490bf13f8637585b08f3f1f6c3cf4e4387460ed23eec10b05a20bac4e347b98cde1d4a3b9c7730f720a8214fcfe1053e40222efc55b1de5175e02380350386175c0fa877b0f521d9c2ef81d687a71f743c3429f9fc2411c84286750aa6410c14f81b707a6392472985551c9a45442fd43d3a08e214c7f081b7053e19d41e9807301c204ac8a643d38aa611fa14fd0431fc20a7c0db8e491ca615542078e4c853f0f9c03e807b20860a7c14e8fe108160ffc202852910a60d048a0839d1c9a390c71e9157028601241d1803707a545068a08e2ca2af393424d8e42a2ab01f45b4514da29a347277ac0ed090139ee73d8ef4a2a301e4270514d83463682821cfe1208e410c3a881b71a3a06740d18de31b42214c2715143802207ca3a8c67304f61d42821cfe120853fde0aa81c09fc33fdc84285531fc2450c429816f229a07040a391510aaa380c0cc8dcca2a338040cc8dc6a29b19d403b807501d217ec8539151229a19dc1cb8eb2a287411c2a984de9fc3411c2a98fe12157055485591429fc33fdc33a855322aa092414d8fe11d3d4556777845d02f6154c7778ef319b6116c23280ad0f021df40bc816f0f261e246be8e07224a04f40798d55022203741678f251d71454e20183e2a2a33bc42aa8ef4a29f17d40e0514d9d3e3a742aa8e98a297265c267898ca293196c873514780f607028a2c7dd0f31450e0aa84e69fef154c7f4c6751fd1175e01a85d70b9e3fda8a0c5571d6d44fe1f78774a27b0bc408f8b271b9944ee38486710402171289cc61f0c5e09a288bc13d01e2127c09040db81b6445a082c1050db144de078810e839b07340f551358b4a07aa899c11100160292898c30d06061b62897c3110db144b63d88784a257169c1e2443988720f02894c791021d449e3bd87a8a24b020c05f5123811a036c06151218daa1b1c18e511f844a07aa88ec22703d1446e0748f24a233169c1e45117811a02e2599c48b0989292e525835d166544563f58712a227121457b47798ef2218a887c20903f144361fb8c96a217053c1764c41991231042da8c9ca1ab0c1c09550d380ea01cc1a14f93890a2be27bfc3071e1b05241a04f09a06a13126b0c6f70e663dd44224b6980f60d0256ac3fd1e112b4e3f588849533070c0ea497784c207a24b7cbcb05a630c23a4c36706ba0d944b747418e82142457f87410a1a1d2428584fb136e25dc54c8ad30cce11541bb81b715371cdc4c4cf0d0ac125de86a8a4d141a0dfc37d90e106ca26223a4c7410a1614343a48b69153606dc4bb876b0ac2115456a4b3d84762cf47c94cbf8e4e0b047884b3d8d8a0d5259cc2c122192c9e0a3812a846b04443c8879c802b08d400a47498e9214343a04a5d832a34424e9c6e905761cb431083548e931d242a187418e822bca3a4c7650e9126761b98f7e8e93267427d8748933b1d0459e8b39036e274c78f8745149a2c9c5068373023e29747818367133929760b784e31b2d274e3a08b3d14ba1d0459c87031f1e1d140db8367133a3c0c84a816f0d8a1b5c4e94a6f84823d224e9c72706e60d94606909113a525de5188b1c8e930e141a883530d96189c3a647418e921d04289897721a629ba4bbc74121a61d24288910b0e8225dc1b78a4092ef20843d387490a221d04887874514820d6c1ac88a7035606a465f8dd902ea25dc8898cc4997f05e40b7817b1ac232fc889c0f10262031c0418111014a44463c18794a21f29041ad910f0e5a1ba41ac89c8a21f19644ca47418e9214443a0510d87020d423a0c741221713ac2a64a6f94de13c287cc2ed05d20724190829105320e7a857c6ef0e691d063a485110e813dfe08f86ff22093c7e1c28f7e8e8329343a090af1e3d1d063a090af82b242bc871c74514c309041a94741941a42bc3a08745114e20843b687a706e606ac05d824105263d2414c8a61073d42be27590e29f2719643964a6186460ca44f34a5d941a2936160838120a91d263a48b1a90331c047c747498e9242bc40f881914620d745314a3186ee43fa40cd0f90e9242bc40d88090f8e159c2a2881910a6283240cc37306ba29345188485023e1bfc25283cb07a22974380866f0b9607c417f832914c11d2687c910b0e920b042878b1d06ee43fc40f881902b220e47c987df154d1d2687c84eb141a1d241b986fb0e6a3da42878a80a21743e42b384eb0e5e3e943a4510981fe049a883c6b30c1a13b287cc4eb22021d9487c51058646440e15a82fca2031cbc2a650ff911221ec39b87350bfe1aac39550fd823e0bf2514ca3108aa28a287ccb1d21f22c6c87dc35d148143e62758fa50e922c6a87bc6ef21c143c6410881f0faa222487850f586fe20b2879c615069143c61be87370e6a183c35a8348a1631ba43964869a16221a439648538e0a19cc42950ef8de22172876c23704d943ae11b8292a1d31bac36c50e7846e18c2866c0cf015942be8698f1e9f4b0e0c1608705215d3e4e32190cc9ed719cc7c947498e922c726b2c1e505d926de15d8ff28e931d242a2850f216a29bc276881f10f60d944c490bd0e55262632189b7057618cc321863d0c8a) (ReplayFast.packedGroup 6 0x2eea903d1e5241a019c1138f711892319461b80ef240d483636a858f0b2a1b040f582e9241a0e6c5f9818117ad48361cd838f1efe312a905c62b240a1b4c36a858f0b221654360804f1c76080c1778f7105d20c2c08452098616080a903c0d507ea011c3bb5205807a00e41375203819e480604280a4a3ff163c2ca911ea3fb054427449e781b2032c5d249e393ce278a8fdc2f713492ede16782cd176d442e19d910b068147e6109820d183d47de01b8035184d47d61fc83f518f93fd60e18ff4a3e72b4c39951f1a3d61dc28f7c0cf01ae2e128f6c7750ee21e04899c791226547ae3c88112a3d310fc1e351e7a3962b9a8f2c033006e2f02567cacf1791478e019810ca3c30b745f251df992e156c64e47738cee1dca61acc3518b208246214c35842e083461a51b9880246e28eecc9b182a305c2aa8c129937326c64985571929326e2ad855919352ee65e3855b17892b3e2c88bcb178a2eec5dc8677178611142da8acea3b71a6c82c51d980f601f41a151758c6a45d28ebc58f0b222c64589cb0b0b9e2c4a4f3c5cf13cd47561f58770a3a7163c2c8822f0bf201ec1a14be58b1e16545f24b4ba3a62d142ee8b4aa3a717442ea8b46a3a310a45c651cf8b32303a8e6c049008a2f7a8e5c58f0b222b8c2e88ae0a3931b1c36985910b260f7c26351c7994e327c3878c70a38b103c2fc51c38e8a1d8a8e0c61509e546fe2c78595045207aa8dec2af0d4946ee2c78593078946e62c8859309560f828dbcc9f1932156c60e51b585ee2f423f0c03b0fc1455e6188bcb05a231ba897c36f1819433e2c78591161e2c747dcc5cf162d3d3e637839d18b13d36611859918c93d06177828e9e63039c23c4f0d8ef61d9a558c53f15612f9611381ea964b1cbc7fe8b24975f302c60182d11769247660e8c71073a3172486cc8b1936127c5f24891854e1a823f0c0f9011e3dc22e0c7551f6116be206869b01da11fa0b0c16502c200ba2d1c65f0dde3d921dac6eb219d0c5e2018bae801301140048cf886233d3c26b42e38c32188414940558fc22042029c6550b5100260238d270092351c1888009061634d402a84bf1aa20b8c201805285c71bac0238d270092351c5d7805280ab01246a38055097e354202acf5319c6011c6938009061634d418880471a4e228c1688d1f05de1694029c5af1aad002618880491a8e0c5c2588d51123a002469f8ad50dd6168c2e08d5680130b8c671891d0092351c18b84b11aa212ec6aa8497008e349c44880091146014c486859705de347c16891571a69014e02685570aaa34746a6814701d601fc79c821d1a6a0b4468f40099aaa125c004800700a6015416581110f2a1e643f387f5076a135c21385530aae155468e8d4d12b303ac23c42e3923a01246a383170962354418880471a4e3d4c17182e10dd6347c69a8ad51a7e25646ab8baf84463ee24acc70f0b32256256ac3a5078924760248d47062e12c46a884bb1aaa125c0238d2707b2100c1ff83fd001e355c6a68d3f1a3e15542cc890d8012014c02a84d707721f9c4084317808e349c0248d471e82355c18b8d51121a01ec03e891d0e1e0d0469a490d862e35440248d47008e349c7a08d57025a0c4401585c10dd60f1469f891d121a1c3c2cc8d3505be347a2e0c0471a4e455c69a85af8e1e247218bc0491a8e052c18b44bf829612c418bc40109c90c4625f8d1d028e011c69380491a8e2ebc5d68311062e17048b18124862f011c69380491a8e2ebc5d69093005600a40808203097201f41f04311897e34740a380471a4e01246a38baf175a0c4c18b831106163d3425c8126897f011c69380491a8e2ebc5d68ad5097216bc25f8313061634f41c98d34897f01246a38bad15aa2ebc0238d270b82458c09684b9897212fc36c4ad5808e349c56a83111e623c3469a4f31873a0e4c69682771a792b5610f82211a5a0e7469a45af808e349c0248d47175e2eb456a8d3f1e62003c7a08d1f0b5e355c2cc890c9e633cc4189831706163d340934f3180f601e41f08f31075a0c5c89751b38442080a7a3cf47225e04927a9c1451ea50b1e0f582ef04521712122c2c7048a0d3a329c653077a16c28d8c65b04dd166e36f859a8d131a5434486309f071b5c7c142478c5e0914123886ea35f121427a51ad86ea20b419490c1a18222128d5c6fb1ec945a68b48862a353192c85846a98df2121478246a78d52186435351a78c9a11bc34f486d8b1a21b28d2c147024d3d5e3958f571ee5418639590610e21175e10985d6a347151c3a951a1829204aa411c82310e1467e43c88150cf13e0e28284231f05407637c901ca33b1054226519b8bba1c428ccc15b1b21465e3aa872ca32b0dd47b25193842e034405282a10efe1ef28c8c71120ce16da7c8c51f1f21463e389918d8fd621428c5c7070b854626160834e9eef18ec7bb51878bd619a434f51858cd63eb28c1cad31ec946062a1874aa2ff10241e4517d8e461c148bdc2b90db145e632f863908ba19e28bbc22f068145d632f86ef0bba45947b25063910e221441a87eb0b3a1c4c0e99062a2e71b2c173516ba2d6221a8b8c1e50caa09a288ad115110921962ee859d105e1c4a2cdc5dd0b3520be4178864a2df03ac0e0516d857e0454174516b902a19ea852c23b214945a67808730a2cf3db439850cf8caa433a8b2cf6d0cf1))) (q (q (ReplayFast.packedGroup 6 0x10040aa84ab208149b621383c09fff02140698fff24a149ae11b8268a4d3008c061526781c2030a932c57902aa13a2133c2670c4209c2931c56309bd1e7e090879f07ad16ee2dd866d0bf544a626c9129101949862d385f8a4bf02d481345bf8b7e080a92ec1570681496e20483c4a4b30374061525782ae103c272525588060f72874c2b921d1494e1d283fd078149460698429014d493e04280a6a49b08bc03f524b82aa03740e05249a2c6049a187c30f062a1b62923c0f7024d0c2618483010db149161148f2ca4871c143a75241845e0d0a89fc049227d48fe00c801d00fd48f600b801b00fd48ee16f82d70db148e61f5844508cd44ce3bf9132a46f01cc03b84e892b3102c4ac42e1845e17e216cc11905b20b8436c40918122024c3185235895e4422919c40b029612bc27052318b4e0f0a895c40922551dde0198776a37b00cc09e83f70eed44b632791bca213052c884427f87520f1a13ac27504fe18c2055c0ab225a2a62917c0f305a20442054c255015116962d282eea45b011c82b522b8f6e07da914c0f3244f04f4801c10f2006135a912c4b70206049a911c0ff1eb5488610381c303b1487e11782270b5541d61fe90749e3b03b478e521b806e0fcc7e04439880a10e290cc49f17d1485671d82770636080a908cb850ab62e1a8f1c399073631228ebc399071e318a897cc9d0aae32825fac0951ee12f2e5ff855b17f91e163158784977f01340279120977b012c14b4bb78ab631aa583cbb718460b4c5de49db81922e923ddcf010e691e1613791ff04d9179633b8c1282472ed409e8c14800b1964360872d0c56163c2c982490a2614441e380050bca1e14607812302fa09b45ba82e518261a7423b4123800a1e142f286590d82144c3968bb50f76048c16582d3059e300c5f28c0a8f77163c2c983c7181e18ac2c8824902ea09b45ba920d18360b94609869d24211e5e2ea8b0685cb10a406980ac824700143c28bb50b1e196436085130b260f1c607872d0c5616445f6817f01e602c40918c1b0be61a5c9068c1304d2301c1f8920b0452036460285f9008e08242078c15027a478a091c78502fe02c4002858f0cb2144c2c983c70a2218ac90287290da61b54172812302123dc425fc06900ca13a2091c4df0daa16442ca86c1009a052c25f84af1ee213a46088c17024601f420583410406304c1748c05088a16d44de42e597da2ed460786d30daa163c3608249182a0b943cb87bb06d20d1c60689db1ee204245df8c0305da2f262cc89c6977f0984603839718162b3e1138f7e93b7163c2c8891f121e174448a47858cb21b04288862b0daa05ec0bc826f04da47fc0748f2505d1179600286590a2218ac12487290f021e143c987bb13b62b3c137826d044a47fc5df816f0bc92efe16586d50d822fb41b48173176a0ba4089813117a23dfc8974acf82ea05ec5f649db8f021e4c00286590e52276c0bd80b102fa2ed40798acf18162d46167813b02212b3e0ac862b240a2b3c5f2921504d12b3e5da80f30f0a1eec3c087930daa1b0412482cb05da078c1b48111068e04c46068f7f17a1276e4ed8159000a1964288862b04da2dd42f2d11b0bc9276e0ac86590a2218ac050826f04da47fc2f282dd223605fa2f2c6590c5609b413791ff0b22163c360872d241a1b54002920505d245b40bc8c0b18360e2c606858f0b220a9c13d89dd013e25544ad85d512ad001632c862b13b609bc56791ff0d821cb42898511044a001416e858f0b260f1c2f28b49873231922f2c38f04922b3c2c8858f0cb21b04396920d0c56276c137822523fe144c288800502e60b745a382a70bc906e63c081b90ee92d1e1cc8c6e8bcb00dc2c7859113ba0fd41cc8b7d17ea318c067808504ee029461b8781008e08343ba81b9168e2d142ea8b48800b0b2c2c8858f241a164c1e386d50d8209248f282e9054e2f2c0028b8107ea0e3c5bf82772432032413d8b6c800b163c2c983c723ca00142f2838f177d17963b18f7f0e8a2ec40c68bc8800b033c2c78593078e164409c80050f021dfc3c98111000e03c41c78b5113ba0fd48eb85e50ee12d466398f7f17b9001609c80cf0b1e164c1e380a501020014005808302221e541c7921b16a2487613d8ba096a3163c2c889dd07ea475c7e085e58bb617945a8521b9f922e7a5e5cb8b19062f2c067921b015a10a423b8c96a43704e43c08793022203c41c78be91efe31da90ccb6f16f204e4023820d1f821e54088838f01e22dfc7bf8b70a42f163c2c8921193ba475c583858f13ba175458449dd8b2227748eb4a978b9e2a5a4eec5dd0ba22c424edc5910b1e1964360872d159e48342898593078e18ac90286d502ea02c40be826105da484490b92150732276a4ecc58f0b2227624edc58f0b2231bc6118f4d05a627664ec89dd0baa276a90bc6c10daa0bb490a83991779485636986d504560d0c0328149242704247b85211959e09843158f8aa3f347d464183f1192d404e8fc90131861483e1698a98a41b1a642f94acf8b1e196436085130b260f1c288862b240a188c36986d50b2209b41348175016205f49058acf237e08a417485f900d201ec7b8834102120c1c1475207828204e45e34acf873230d4567920718de089c9064acf8c4604bc0a0813302722f1c5d884e909be12fc20584af0d462b3a903d2070736) (ReplayFast.packedGroup 6 0x343a302c6051b6206446754d699bae38a40cc8d9499bf35646b481a319bd4c566648cab034632da989c19119d1369e69481891b4d4c4603a807306814bde2ea867a93d34bdc4f48323143d4bde19492f696cf0e145304b61848e3e0c1aa4b5996ce2d642e88b6096c717745b1530f870a0d42432c63510c93a06740839b1c414c369458125022e0ba2985c3a70c614c261d383c6a60f08ac1a041e183c200ba510c3a7078126ae4d589eb06462882982c15102310f6e02883db005d4c0e0a58126a2c308048b05301845a0ac25abc5d516ad26ae196832913554bfe07682b096830ebc24a4b3596822b642968b34a5fb0a3c7e482969e8b3d147ad84caa5f7009c0614bbd809e2ef297cc6f10cba17542dc90670e254bde19689a89e0f16ac78385b0a5eb0d0417552f381be0ac2978c2471f060d5a977c6ef0df22b9a7d4c3770a7a3ea28d5c37523554bb61bb85370e6941a680e84850a5e41a444148479eee211c42752eb8c9e1a928b9c6bd22e5421e11c9086a5d308048d8831f063200ac973c149024d4b96972837106da284a972ca4706ea27ca971c545208d4b8633682a70c9e1a8413485cd03a64b6a96fc6ef0df6283a96ec5cd05321a9a96dc63d0dc6167296cc5dd05653e1636b82bf1f0a1412159c6f505654b5e20b90a921154b5688582e6a5a707740e852d1857620e2967d16b0dde4b361cb92c6a597193c964c23b04d14b1e2ee92c5a22a168a961c6df0dc62c7a960c22f0bf945ae32f86350b4617748b552bb846e193c31851b19dfa495489d511f8cb646c488f826ca56b18fc31a8a80a31f463c33d4fcf8cb208ec7e74ca988e632a2956c53715e51e5e2ee8796a1bf0c9437a871290931c9c86f46338e362122316c62d0c65180631b8600a25304f489440ab840e02aa16cc14f05b146b637791aca417186c90544518a6a114281bc727206d40ee028903aa53b0fb494e5141826645028d5c65f23554a9609b92ac822704ec08943c3880a0f0a7fdc04d1ff548be09d922e8153034405450e98b1e43a22ddc2230b75483e103920ea53704e40874e4387da390a930c13722bd491e10691588e83145c3a052338a5643d23e4c5370f9120fe378883ea463101c27251bd81ca4ad28c4c22924c1461e11492a49dc310347705135845244d2892c145248d43562b59232a14b102491845bf844616fa4acc58312b12a661038a988b3718d42cd47858c361e12436c66510d942663249186a11b031c8924977844a25da828c14921a92b5637b905090ab1bdc42a48458dee2112419c66b10650026021800887fb0ff456a5003880e46ea3dcc7010f713d2e37590989e7f0ffc814487587fa3d2a42fc03d1e7d21262c688490e6518ce082809d02d118160c4818d1a65180e1c191888c0342348d5442b857e4a6a1a7cf811fce057c1aa41df83be2bfc31c863714f6144c58142b386521c4a138d149086a09aa0efd2bb04e228ec15981df138a429443a42b3a57609c451d8afb0c7e29ec1538fa083bf4aec1388a3b04761c9c3198909120a163c1598b050cd618c41a78b030c8629ec41b8fe703be20e40af8f80869f1d5479042b396021b8419692bb04e228ec11d86050bfe18cc48386ef069e3d9444388851106222c3fc87eb1f0e1db438987150b9a0fec1b28b030dce144c28685ab0b5229ec57681d3076610ac1cf81410c021ae415984f302b220e2300c7c10c06180442e82d5090a1224801442b8f8208ec30286030c0218cc14c821704da02840ba842b10720364159885d05aa12248de4607854e43b2138c5ff0c66181c9608359138a4b0c58186e90e5a1d54582885f140e0ae495d92c3160618cc374872d0a2629ec31f8afb076a079434c827102fa0bb2961d2bb1212241431e864315f629ec329c6eb03ca20dc329823d047200bc15f811505d94b06960815b15d94b062858a7b0c8614345814875857618cc53d88750c7e079457d52bfa4a6170a1a7c36b06ea0d3c1608a06a57b14cc27852bb9322191458186470a2629ea95cc7090b954ade20784e89f873bf41008fc29fdf08ac7f752b5844a098415852b3881a1a6c958c22d0bf94abe20584e4a4c3102493052ad893e03d4090405580aa135a955c7070b914aa602281370ee9436e0f390db03d10f4e0e181d680bf017c02c80ad07a60eda144c243051240fa953c0e1209144662049118a54b169c0f552a381e604f408752a182861dd294fc64f0d454a7624d855509b5044e1688112887700841e043c3807e039c21d807f00420f0a941c0e725053c761168f1c8137027404d86309dc31a6c770529b857a00ba94cc02d03d110e61d28438a52f038423c52958c9a18c27fdc1471ff542463939090a52720e479d929182c6057c7b84b658b26164436986c709822cb61ff83de852b0a5455c853516590a5629d853115850a3614a86270519297e5108efd16c927ee4fd8efd14bd353e6a7849f1a85167e43c88350b3d4a3e16090549dd303748244edd9a9e3ba42238edca26f04c489b528d8976049a945c149060e0492944cfc11022136a943c77f249d4a1601583dc93a31c3c16889d0a50710ec05c52818b060702082c107020949f6041927ca4ff01e403a81c0a4fb031c053527b84be18c293cc1c303e549de200807ea4eb0c2c1a05273884e029a938c67508ed49be2da81f8a083)) (q (ReplayFast.packedGroup 6 0x217457e848526422b7a86fc8850fd6075c1d4850d0a221cbc32c90b10ec61bd438b832921ca0acc2e687c706f60adc17d81f10fb6220c3e78f8721891f6e5778aed107e133c578932115b91c5e1da85cd0d321c4c19093da87530ea40eb88830a220d643e78f87218a27121d4c3a906b2270a1d4c50d03af0d7444287c706f61bd415b81d7280d0d7e3e78f8721e5075e15b86f506f622143e387eb06520d6c17e82fb023607c40eb83290dea0bc4491892713320d7c36d86df161a07941da86531e9619542e6932924a61c5c1d484cd098e1b2c90f917283af1f6c24b81d713991f6ea0088850fd61f1c1bd86f5056e14749f9832906b60bec4cc81f10fb60d7e15985cd06bd1f6e493892311063e1c35786df1f6a1f6c586435f86520ed49ea8b0d107e2c520ebc8850fd61f1c3e0837b0dea0adc19286e106be437c17e82fb0e2a0fec106813709ae204c4068791226e075c16a53f38e5e154c3af837b068a4fcaa03c32905fa501608f8ae8a7e70bc41c493f2a8032bdca00850916052246327866d1121500e4cc938d1635500639785530ebe0dec1a282f10712154c1788329036e3a9c71b93ffa6223c929f9c2f127e54ff622e86390cf94fee2938f14a33b11548ce53f98a3a43823edc65315090f563ed83d4a1e743cc27a53558c864d529f3c6e121bd466e36f919a88fb4f9c299847ca7ef1b7c31f859c8f9314dc3e484f0a7eb196485853f386760ca475341d78386075a9f8c32905f94fbe11b866d054e0a3a9f6c66d05214fae28e8fb4a7d3175443641d78f6e1ec40fa883f03ad45d622e9174a7cf199c2998738a7cb03643b853e3846e0a429f0c61f0c4a1a829eac7070ce217122e3c6690b8d440e192910283c3192437581e0a31719c48c544f3803a4f521a4c2b70e3a056c30984f306914f7e080812ca7bb193c35053198cd24c629edc1e526d53f8633787011fc14f661ed85caa7af18dc39553d580ca04629e9c22b1e854f462d4925320f141f64428738889b105433c907d08994f3e32586e7257d4f0e8b1812ca63319249e151c1881a11e2300c65f0c013c6e11b9170869347041a446158e3e08cc20a93188c2318543088f1b10c1184e1bc82b702b6184a9e6c5d50b6d4f2e3778fb2a1b31c74398888521b2220a9e4c5910be6329a9e3c48b197d4f1642e881b09d94f0e2f586a0a783189c13653bf8c9216a20b2c165084614129dec1fd25f94eee333853f0e614ee62e88854a76f193c1364b458bba2d125a7c3c708212a365468ac708ae2d3a9dac16710710b1616182c4a5c308dc970517f8c9e0e1c11b82a71fda448c13643c9a2fe0f2420286a2a72b4e5479b8fac94b70dbc1bb8a5a83c34ddc0f053b3a622455423c53b18a8e4caa9d7c48b0a8e14129d6c03d00760bb28d1c70323454eae33186329b4f369c70b53a990f640b295fc669257d4e9e3838848a57f17ac95f85a893af056c29b90f109dd26be4eb89af06ca29629d2c22b214d4e8e13e938aa1b321747c390d89ec718ec7b147bb8f76218a421c52f211e210a9d0c16716714e7e7268dcd0302380a558c53d156111f623e8f72a73b4e7455dc53f0a6e2aea9cecb3b0a6a2b224ebc35d06b2275a4cfd39d13ae0d8c4cf539d86ca0d9c4ba539b8cda3e9a204c40923754aee33692baa7331314261848d07bd4e5e39186731f4d4e5638185470e9d3cd639186731e694e4e6a881891b994e462a48ef29f5b151c7d6538f8e0a1d329c6c2a70fa14e2e15d823b252620dc0ee834ea71310141e4521fa43e442a9c3c23b0c054e160e99383846e20da9c0c38520a91de638f82b70dea1de4872537f8572045c19b82e8a6fb19bc2e150e78cb20014873537b880e0f229bcc81510554dde01f803d0b610f060db8373073d07860f083c0a6eb0e1453753738e0613029b8cf9b104a3e429b7c38521114db622b8ea2a6d7099c0be80fca1cb1bd48725369a3b2416a819c09d206605a29b3c063005d414e15c9052a6cb059c4db50ef8b1a43ba9b1c70b206d4d860a48fc4a6bf3e149aec6290db13e1615e8f84a6b710ac36c53598b320eda9abc2bb06a943f637f90fca6ab105430b5353809e01442e552f78cba4bda9a8c7030a8a3daa9a7c41708594d360b392d0a697072418e53498cba175437885b88b5b19542d6534781e604429a2c5d50de21c4a9a1c5110eb94d062c686650c2d4cfe24586d8a67b1bac7a583b503ca3594829921f0812099c05a8f42858b0b1401745c98e12172299dc66126694ce6384820106394cde03d80790bf94cd622b86788fa308dc7cf44f38fa213cc308885ca5f317d49834fd98cba177431a883f25f221ac0f888151fb14cce0f8832106314b4e15e92d2a66319bc38085c48fab047c6d846138e3e206c410885d0faa184c1a4445187a21144436532f8ca64c2a68dce4f1a36068c6cf52d384724b4a138c2372616196c11b858f1e960794138530b8b1e19547a5930b26514cb631681050c62090c0b4532b8ce60e1c77c4fe183e217121e0cfe1078216aa874cf4b076a43a41d483c0a6533d2c1da83c188120f02993c02b02d14c960c4839e9acb1bac6b24f338c9a3cca991c14924814c86383900ca63f039405c531d82e209ba98dce1d1baa06646c953198c8e185a98bcd9b0346345a675c0ff25150e9e1d384248c0b18147148d950346) (ReplayFast.packedGroup 6 0x150610892da866328d40eb8a00835b08049f740bd9ed606b405e41af9ed243d205ec3310dd2291405e86e906b6266205ec6e9066229141be8f6b0dde243c36d80bd16364b348b540bd8dd23dac1988a4503ae28441be86ef121e02f41008921162a20ec331907c817b08dc3748f6b066229140eb8a11054e1afc36092bb0cda193c1be80bd16061bbc36d86c50d7a0a4405d902b0d4642bc2e6888511121fac3d2871306420c7408d81af02b61502490c1f104024ee458a46158cbe3de22a0c50915ed0cc63748331261e221444187c70fd63e1c2a08a4d1421150637483771ed602f458186ef121e1b6c36186bd25b246b419482b31636133441f85cd162a40340f882fb05fe1ae408d9405098a15045558f7315ed135620c8a6a817b02f47b585530dde1cbc48786eb0dd21b6c36283310ebe0ddc0db873509aa2214444888b07021fac3b5876d1422158419482b325b2114c41f83c10b9a505ca0682992735135671b816f06a10cc67b581ad8dde243c36d863d06ee43820d4c6ef27962b4c8cd40bd9ed602f40eb90f511061da43748a45217228941bf890f0dde1b6c31e93f90a1628e205ec90f261e220c3b4908b261e22243d288850fd6221c3748a4506fa1ba44908925142220f441a8f6b0dde243c2c582cb0db61b1435e8331162a17449dc883f0cc6358438881f10642050c1f6831d023606dc0d681a902b62bdc2858a85155618549fb80bd1fe90cc63748921124a28447b585530dde1cbc36d86c50b6644ec77e82010b9a1d7c3898711036e0cc4190832f09aa133c99c8ae9023612ec0d68e7d155602f4786cf0d03f15036338866d16214c3e7b590838dde420a854c35d14853dae4879425285a509c5218f6b215214dc84f8a4d21ea27fa854caf5284e4d945214f6b964250941ae8f6b146642a455f81670d8a4c3a7b5d0a928523dac335890f284a18f43608af51602290c29481b7281a115454182411e6542a6a13942f2852243ca1286c508322c04521851b261e422c0ac90a8a85f50941ae9375146550a636d8f6b284a1af4335875923023ec428b8af50e3e2b9c8089428a83b1d64a0e542b80ee451a11ac0f1026208d27b5cf6b1632197ca159427148650bc52692dea85f243c3748b1f1eca50b64418769211550ae1bb8f6aa0ef41dc25254298a1e2a0a9d1c65f0e6d3dae554942716421ba435e8f6b0aa61d947c78a429ed7243ca12863d16421ba436d86bd14862c047b593a326a2145c57a8ae7090a3d5aa13c35d28491bf63b58f9888a31bf422854258dd22c7aa11c0ed08f54e8e7c78f6b0a861d92999c5311fad243e375890f1615445643b87eb10f220f437886db0d8a1af42dc93330e25243e3759115284629343758a09121e2bbca128b0f03ae4d9451e490f8dd6243c4859115284a2c3c0eb8537147a43d41208f6914fa0d9c4c98f491f42196c9d154258dd644549ba942386ba28f2a10c403045217f2347c68f0c61507e1cb867aa83b19ac8c0541b8c9a4d6284bc52b212d506625784dea0c31bc431b85d520c1208e31b934910461caa88ac6eb0dd22c32589c6ef222a4f2a3cbc7971625505e58d8b1f0bba2c32a0ac48502b613d2a09c61309e92d762ea85cf16b9425e0db8377212d504632f853d0df21cc2a07c40107c13c560db85291e2943fe7b490ff0e6a207c35993eaa81b1b8c39588730ac13fe63278ff8a81703a41585137a22244daa04c09502d1501e2238dc6a49b103492654019aaa06246e853f3865a1b8438953c98dde1cc29d4c3770b45465637d9194a7371a8c353864b0ebd3fd61038ff4a43f101c01f804b01be3fba8c2c2c906ad0e561ca8ea6821b04f4079810ca2e314c480850c5903e4ea27c9c4850a5a3dca3fbc64d21891de6078877684e30d74138463f846e0a9c8b84617882e185a138c27103ae4612138d39b03ae487c31f939b03ae2c8c57587f70eb62c1428684cf1f261de42c58270a43f1b7c138cb23161e1c84138921ea7370d740eb8b2327b61fda9bec58f27914d66393939aa6430fd49ac51b1a76246c2799c7251e651aa628e86a8a1cf1c8487350f9847e43e23eec3210fb91d0e3938742a0c71b7c831463f83ae4df4591863f0fef075c99093f523091f0e03a85fc8c7f075c9ed875b160a46141b6832903ae0adc90f86e90c9619b449589290e421bd40028237054e4aec138826904da421c0498b0f03a6028481a863f0e2e2c5c38386d9057e4f6455681f11e2e0bec3e187f68e2f174438b883ea7b714443b1537d83ae2a1c0eb8513164520be417883ea6ef04e43bb532183ae487e1ad899aa30b0d644e742718cda0a9c13850f3881611e286fc70126f9431623786a49e6f1514381874f8e963cdc3a7485d80f62172328c65126ed3f8e039847890bb01cc23d47db8cc2116c33c471f8eb21c7a1a4c37906911c7e2a2918486f70a9c14841d78e3e14440eb8fe306f61bd47b286670a562a8a38fc35d03ae0dec37a8f650cce2aaa38bc82f27ed0ea6153929e83af075c28881d711061f3c1ad83a91f0e14344c790c513210ea60eb865911063e1c39783a90a1a42c428985110ec61c5c35786df0e3e2bec53e93eb15dd1c7e1da86991e351c5e37a88850fd60ea40eb865921621cbc28887630e2e14343e3837b056e1c7c19482b321ca0bec2e681f10fb6437c57d858b107e)))) (q (q (q (ReplayFast.packedGroup 6 0x4fe6363862b0daa186c2c8859527f1509636386d504f609e418c541f81ee027aa09c6d50d820ba4315858f0c361654a0981e9282f09b40bb91e2a8271b54360916d26fe1b1c03e8075043a0c74a0991e3a3c6302c1cb8c06a82716442c981c1024e0f7ca0986c70da615cc2c284c0a82731c41cb8c5ca80b08940f445e598361794603540398e20e6460e53f9a42a44825fac00b253527ae07f8bf493cb10348c849df93d6277c2e889e4a7ef188431386a0a04b19b481253ef881632a427453c986ce266a9dcc51f09e13c461628f10a33f190c36e85d5233e40b29c2cd4d08963b6a830c6dd20c14e0e7778ee5088e35529b6c3d10a763b929afced71cee16d42fd8eeca6bb1c0c2458ac4a6b73e1c3b48fb50d5e40b2978c06900ca1382922c6672791405e337870126a53d16032806909c9248636e86370cbe1bbc490838b071a463a490c6dd0c6e197c37785a3258a24844434b2f807a4912559c6fb06ea405a319c6330a122aca562c04d00a2132a475c8ed11d600ba559cb1d0a5614fc562494b8d963d12319ca41070a29044a581670c6525362aa8e309297252c294853b0a122cba4a5c94b0a4a2aca4a5c5090a2e252c4a692f0a69f126c24f8dd0a1a303dc868527780a249da978c16725e14cfe0b38f028c674ebc31291a287ab0f5403042338cc608cc32386329a77060c69d48558e663dd442a533d87fe0f82987c5cd10d94bd605e87250c52108c9ad52e98e4a4d7428252bd817a1c9424585470e064d7c9d752b58a6a13c2423c63b108d46462c8858f0bf144f6321934ea22b08a40f4441b8836506a847c2212215403605e82ed05d2089c85347399f363c0427884ef0c1a1acc39c4f05890a14bc37c8f049f87106495e4fb788ee4db27bcc08f005d3dae84784f09e6f1c9499f4f17817a00f401d82ea955f3ff45574ec1817a01bc01e803b00da4bd2733c5591d81243e32a933c90e71d647d847f7892e15223edcd351b66062471645b9808e3fd216fc66b1f6d02f605e82df10e645ac2dc82df10e643ec16f890f211621ec3b5887306ba28b478a8a25271a3b4a374c35d14711b6e3a28dcc8b7316e436d82df1ed6243c2ee863d10e6422c43c88150fb628b236dc2df10e645ac05ec90f05be21cc05e86bd0fee16e451c941d1482422c43b87eb10f220547b582df0dd2243c31e80bd0db61bac96c8e670a16150c9dc4e679ed60b7c43c8815121e177431e86e90cc219ec14c88770fd61b6c96c8f770fee02f4502898f070e08dc88a916115e11fde7b582df0dd2243c43980bd0db60d7433985351cce290438f8759146e407c51287f7054e3b4e1b3897c9ccf422c2ee866106ce25f411b86730c7a21e443b8835102a1fac96d86eb0cf64b640e98a25053227cc32d826b070e448c14946e990e628b42dcc35d05bf0b7c37480bd1ed6243c36d86bd0b72142c2a1941d150a4ad49958b1b14224b6443588150dd62aaa2dcc6e9017a0b7c4398f6b121e1b6c55585b9142221964298567265516e637a82f115ee1064522815b0a6a16e479b8ae92226504a2dcc3290dea1d6458d863525b20d6c432886b1332074c40a93830dd62a1216fc6e9155616e43748b0310e6291405e8f6b0d821afc35e8529265628443a78329036e1d941ad89992576181c153913902f60b7c71445b98dd22c0c4398a45017a3dac48786db0d8a1af47338af71da62aac20c8f1714220e1c4298fc30eca2c5437885d10cca3f5440e883d0b720d6c0f893ef13313c5e5818af708323f5440d8f9b0fd6209496c835b1e2a500c5424ed38a92399e7b586e9160621cc52280bd121e1b6c2a38aab09be2ba41b781b7099e399c58a8ed30e8a393489e885314213b4e37486c50d7a38cc9748a11164e50146db4e678de60f443329190848f0d341234873a6ea02f21ecd089130902f605e8873150e243c3748b2307b2399c8458879106a4e1496d4e67817a266c05e86e906ce2c8a439c0bd155a105443980bd1da621c47cd8e670b853b4e05e86e916461b6c8164873921e1b6c05e86e916462c1481688790ff218f44398f17155921ce21386e90a2a243c05e86e916460f6436d902d10f220d47b593f70d8a096ca0b899a8dd719847bc46078c9e181a1eccf6b121e177405e8b1d017a243c9fc83d910e64c3c20b908b10e23e6c3758e678a6a13c40ac815b136e291a375c0bd15590f664878f6b0ba202f458b83d9017a170e2848af887b302f43748af90ebe3dac9fc8873017a2c1437586bd0cd217342e183fd201a243c36283d915d6137c2678ed30b32399c42f9417a76a469e1ae8a4687b319a42e683d9234e193c4cd9365281b0d6c52351a78d3e1a84076847890e702f42858af90a1e243c7b580bd0b9a4fe4a0694170ba22c5c334941f0c9a469c34f8b05155a114c28d88730ac1507e374875ea82f243c7b585dd017a2c72a06c50f017a06dc58253f9817a1ba459153358a6a2d0a561c52915854c3e9878a2506ba4cd29dcd32b13f94cd63748a84a61f02f4966d375150d21ce439908aa3e74d344c248458ba2211252aca5503ae285a8c8c5d12321466e1ba91f3056541f651d81d7140d3de62ee9334817b02f47bc907d0dd22c0c9b2916b86ba28ea05ec52b017941f67bc80bd0a6e14ac5764f79817a142429b853f15413dce29b89258a7a2b72490c815283d) (ReplayFast.packedGroup 6 0x3ee41cb8c4e9f730c8436a858f0b2a1b044bb91ff17020ba41cc80d3181e321463e814d0b0e3f7a631c17b17012f6e11686990bed2e6e09c811096570e746274b17a07631ea534c25b153127b610582f703e526ce06480d51735173e2e885cf1631259e4b3818103062e423f0c6230c562ef2057c0af06e61f8450940af8fc202bc50948ab8d3222aa4d0c5910b2a087c101498382aa3f7a4b5d1b51815259e5e88195172922b601d85950b26025407c802e9157509c98042238b2216541118202913b1b542c785950d823c5c17382e912ee507a057c0af0b1e259c44e801d00ca3f344568119160d22764b3896b000a2274455897906b644844d9489d86c60d6444e9121130525ae4d0896b13da0d648908a6893430d9458b49678fc2164436080af0daa0b9c00786230c56163c2ca89a100d2019c02581e9052200141538f8d12ce1d747dc49a18daa18ac9488355234e1b54315929106aa1f842c886c1015e0b9c0078623134229a4002882f1655268694880af0daa1b0417482e706b62684002882f02f2478a4d0c0af0daa3c5c360916d1ee21f842c882e7001e0ba4315861b134202c404f826d04f643446318c3905ee2f6a8dad1b518094a4605786d51e2e1b0417480f91ee21f842c882e7001e02543f086230c564a441c48296a82f505c643540da81a3042057c0af0fc245548dd510da21a0fec1fc8c92a21b443464e5417992e16d461f540d980a16d460d5367884e0f1a5abcb57194d167e31e86e30b3e422a949c3f507f631fa902cc27244230ea8d9c5910b2a46ca614c5910b260f7a5b4cc7b0b3230a258bc8ab06ce0d7458b40afa85a02ba5abcc450b6a323a1bdc58109d102be3f0837b16d202ba1bdcb57281a01d41158c590736306ca1a8f24815f2d5ca1c80af0b221f842ca820306f618ac30d9205164644848d3437b8c4618ac025837a8673186c31592050c4601fc157929f286609a2057d439281a1f84a0b814f067200ec2ca858f03d202bc03f929312d902be01d8063224204549b380af287d505ea0685950b1e07a4a0b54398fc21b542c785950d8200140f4910aa19f291c509827116412d5e2ca858f16ae089c0f48005281a433c3ae8ca696af2d5c9ed875d16ad505e36a86c105da25bc4e751cf84564bfa5add1cf18352d5ea06858f194e3214619859916ae2d6a949c62b0c360d9c1ae941711965104949826ea82f18ac36a861b06aa05c4a1c51218c561b5489051db8b1e164420691daa81b16443f0822f0b1e2da42fc47e18fc2505c526940ca82f00144cd5405881e277a48ec6230c361a84352891d177f08bc4f249df845a4642417c58f0b2a50123f0cb23177e505ca1689df105e163c2c887e1045e474c2fc806925251f8636386230da61b5430d85910b261b04a21807d00ce08ac3f086a30d421d7c2c0856f07be4ba426082951941510e0a7862b0daa0d0c1ae9293119605c41aa5293807218ac36a87e106aa510405881151ee120be4178bbf007250b44ef86230daa163c30d85950d820d941ae8367162e0bb44bb86a10d4631643af85870736306a58bc6230c521b5430d89b3115a4a4c4bc482fa82e50b419086d50b1e164436091d305da074c5878b17105e2c825dfc5950b1e505c5268bbf066a510c0f4860713bd510e52692db288226841ad8a68a8830d741b38982a87f2e2c618825b13420d744c1543b8b1e164c28783c6a5b718ac30d826e977f505c4ef862b0c362f945df943a905f20bc96d543d96ea301c12a8c02a6cf16542c9806b26cd50e6137889f113a4a42a0bd4172872478a5e7cbcf172606245f65439a82e50b44ef943918361a6460e5439873231bc34c8c70a82f1b04a0b86d513be50e417382a7149a50eaa1cc9df0c46186ca1e86a5287215f436386230c561b5418e814703820374148543d8afe1d7aa1dc749164550e6311858f0c36164435286a1081a088c2fc5437842208546105417a85a277ca0b91ff237e188c30d9436a82f277c2c78595282e089415381e8a56b106495a54178daa1b04174942d0c56163c30d85952872505c88a543998de0e5c62c54378d421d7c7a78c1b286b188c30d86a10b0e1a8aa19c03d0c56186c13681e301ce01fa7f8c58f0b2a00f41128ff103d112c62c8859309620f8260fcc1f0b3230eaa18c4fb0a9950be20291baa85b163c5878591162e17445905121a5220d5218dc6c70daa0c6c13b9120a39f473c6014bbf854e09aa5afc2d11859297e6438c7b08522e0a4efc58f161e2c8458e8bbf0eba00145af89df0642164431a86df14be2c5c32e86f1231d277e2c785910be6277aa14cc3318e20b445e654278b1e164403b80750bed277e58e89df177f4df45afc591177d297e14d899a93bf2c744ef8a5f27b62d7a9fcc16f06a93ee62c88ca7177f3ee45abc58f0b222d5a5afc58f0b221d746538c33177e32142cc8b5796ae2d7a5dfd1bb080a01dc03e8c99056219dc62e49df94be00143ae89df27f22efc01d80f71ee2504e315861b016209ba9fcc6c70c561b5430d831b224209dc13449df8daa1b04175858f0b22329c6198c71179a0b444ef4a5f8b2a163c9fc81ed000a0bbc0f5807d05e216442c9875d07be329c6388c45191e277c19685b514bd4fe601e8bbf0daa163c2ca86c105d2504c112897703d200149fc80f7284a027c0b5875d2805)) (q (ReplayFast.packedGroup 6 0x318c074920102de2fe2074c58f0b2a092412a911d184d017600687ab00ba30ec0f9877f01d22e8417a8b8101060294124882f03ea309a17ac5950b1e25dc613800d0f220b4c0ba817b17f2303c0798b9a83f30b4c08840e980ba30ec0f982a101d207e46078139184e081c13d8c7309620bc417c8bdd02924c1a150c04b045600343bf858f0b2a00f45f281e912ee0b2c1248b81226648040988bf913d62f720fcc00d0f56017461d8c2702f62e040fac25b241d07ce63e80d301ae2e040bd8c0e81d30f9c074405da3660c14639830b17ba0174627827905e901768d98305071a31ca006c6230c5600348d9830b060a13745ee8c730526062c0cb8c0f1dd22fe2006cc3b03f22f7409883270066011c0f98771018a01740fa800d18f907d606c80d7189e4e94607400d801a2e040fc81f317ba30ec3da87ef03ea102c1ff840d18fe31ec641849f0027491c2da801307ad07d601c8c3b03f22f7409883270066011c3ce81f30ee2042c36386d30daa1b342c886c103ea31fc8e4903b18f6445c17c8c730f52313c06a80cb181e2e84025808d02da484a0facc3b03f22f7409883270066011c3ce81f30ee2055c0fa84970f9a32042b584e083eb055c078813102420be463987a9189e03549408c0e83e716442c983e701d22efc64183ef07be31ea006cc3b03f22f740988327008e00cc36386d50d9a164436081f3001a01ec0ab815318fe303c067877107da472458b41f380ee03143b880e901c203ac4f640e98b1e164419c400d987607e45ee8131064e011c019800d189e03443b883e70f7a163c2c887cb1902063460781c104ae0a8433a8c8520b2161c8fc400d83f22f7400680e9174100360fc8bdd001a1ea4639400d987607e45ee8131064e017402387b500660be40f981c3032e309c5fc803d03ea4a9c006877083f3219c0fc8c4e90cf052402e8c3b008e00cc311862b0b22164c14c82090522049401183cf10ce01dc06e80e107be303c63e8c7b02724752433c14900ba18ac3118299052249a409243cf818a030a19cc2e123f107e60a4930700bb30ec02387b500661b1c311858f0c36165417883cf009a0c1c0a4805d0ea632144338c830bc208340fc85b518f607cc0e18c27007a2f9411381e9000a1d743af83391952100463e86a318fe25dc09e8b8101a61dc2433c623190a18ac2c78591241a0a3a02ec2f10f6a163c2c8886700ba04e409e8c0f18fe410463d926f1906103c1704867860e31cc17887b50066163c2ca832710ce320c2f082cd03e6070c613803d17ca089c0f4908917b62e8406580c711552f6e02685910b2627ac5fc8347147e16d463d84bb07c9219e4338149009a0bc402387b517b649e46134bdb845e163c2ca803d00fe27941f38c7d0ee2034c06c88ab970225dc62743278412083462783271905219e0a4804d0b1e164403b8867040e08241068c27189e320c7f8905890cf031403b80470b1e16443b885e105c2320a1e7c2f11876011c3da879d00661b1c36a86cd0b221b045ee831f026203c409084970f52313c10487cd190222ac3e58077018a40ec3b88c7b079e443a3e5c8670f9627b65d08189181d22ae09880f10242125c36386d50d9a1644360807b02ae40ec63f911718f5219e3e58c0f030241245fc47cb8f9607023e6c4970b22164c24e84a118fe503c63d47cb8ada15c463f8c7d07ee4f923d4d21d01d306240d18c0f1902054c07481c10ae6321226ec22b0b2216541018277061609e46398bdd05eb06845d042cd808e08343b841f58b2a163c11381e90c4616441f382cd1906219c8ed9059225a31f459781f4859b4a4c8fa83ef01da49dc63d400d81a631f2001cc85000604bc09f8143181e31fc2c28fde80070b3400182f50416011c2c78595096220bc4bb8249170200c43b887670efe1dec0f9800d014912c60238c2723ee070c82b400380060bc417b90d117b90bd62c7859107ce32145ed83e7190647e494980ed0d3a160423f41f587d631ea001c003181e0c8419982f505ee2f745e08c2705a2070c09d91e50416011c1668329190a1ea43b380611fea1dec3fa824903ea22ac64185b518f612c41ff840118fa31fc2ad84dc896316442c983e10962125c25d8c7f1902155c94447a98b1e16441f385e117b6320a2f0c3e725260fbc2e9c4b118f5000e190833305ea0bdc5ee8bc1184e0b440e1813b23ca082c0f8804701d24c0400c801d01de051c0e087a902221e3c3ca877b0f5e07d490282cd00063f0478e85d319050cce36a86c105d247fa17acbc10276479410581f1008e309c0e182d103e61ed43bd87ab0f96481419982cd064e1d9c2f08c82800703a416682f500051ea61938c830e1e31fc2c28c84864f163c2c8920d1909000e63e820b008e0ccc3e587cd0ef607cc00181c31f82309c8fc83eb007a08947968c7a85eb03a4105804705ee0c9c9808bdd0032007407780f71782479408887951f820f9c80391f8859b082c02d80571f72309c0e18397189e46d41668c0f0ef627b40f98bdd05e20bd41949301028e31cc07b80ff1fbe2f045fc85530256125c91787990fea136c63f827b0b062e840668c7c859b1ea47dc8c2725222e840668c7d059a453a980c2f105ee424c5ee514fa36a303c0628c850b0e1a748a742cd84920b3454c529184f60e2c63951b58726032490e8c729f73) (ReplayFast.packedGroup 6 0x2ed460d83f90f6a300c1098035009600fc311862b0c361794351943d04d6226c0fc89eb17a204c42c7859326ce3bfa0fcc89b16ea2ed45f692010f021dd409e87ca81df30346018279180a070c0778bb517a20be48a8878f03f11f362c9858f23d11f2e8018c148f7b302c60d870f0f791ed660d87b518160864a178c1307f2163c2ca8593200630540a1870f0f7a25dc4178b7504920f1c1fe80d3084e30440248efe8f7b188c30d85e50d462c623dacc1b285e304c2c785950b26089c5f291e103d20b2c5da9003182a04f48f4803304920fe4315861b16ea09b40699133059a09e46024523800e148c60e479d845e3d0a291c003175a50ec29147738b22278c4ec452381ba451c8dd41458c46163c30d85910be6277c35240078006164429188750ee646ec2028007028a15a42fb80028ee7164443a8c11088e1e72291c0030b1e148c3b983fd18211de62c783fd190d148e00185230f3a05e4204942f192e0fbc1e58623017618ac3bc8c750f6a1ef414b89a1061606845f047bd8176188c31582928f6b31d463487b50722314a3dacc69178a325c36a858f0b221b041998c2b05d60b444de89bb0ba226fa3bccbc50ef209dca0b859115491de664b80430176188c30d86a318a6279c10b87b52006324c09e87790eee2f84077928a8f6b400c6348c970b1e1644649870f15a2173c566477982621de23d5c14703811e262c785910f111ea61f692a08f3b50bc60947898d363e323bec30b2365148e0018773019a163c2c983c7084e10fc5ba8083014e148c3be47738006163c2c983c70a1e17dea1591ba8ba7163c2c983c68ae71d142a645238f1202fa258c58f07f9127617b88b687bf15cc64c42238a462c920a2cc95088e322a047c90d011e126c24e8bde811f32242508be2801b013407f83de800f11242258c868007000c5e08591001a12c424b85d318fe088c0a280f7097631ec02483ed02e605e40be8bf9181e2e040a08031019e001c90181250f02203c3ba84d70ab631f4642808f18ca47841858f272025178636386d3009a014426345d389620034257822289bb07d458044b180062f04892822397ba000c5e081790446303a1f0c04b21ad0ce620591fc864f102c27342a1947e293c1e88a328447000c5e0818103122fe40858ba083eb163c2c88b4a83e703dc7b841d58d2e17ca085c04b115903a62c88593267900366408003178200340018bc102e6061c5fc400d82f2303a003c24904b6095c613882f189d000e001800d18ca042c10a8211189e0ccc613400380060034632813b000e2f7407882a1022207cc078804518fa0034632813b006616442c9878f0f2a1e6c7e083e723f20fac63d83e1092e048417882f7044630ea003c00318fa0034632813b0066013407481f50f2a0c9c0038ba100861dc43d58339184e0b44917811117f203bc00881d507be096c5c043df8b2a164c01c8f788673000c63e832701d200340038ba102161b5436082e9001a042c1998c4f0086319409d80330b1e16548df81ed190609243b9400783ea1e54026800d18ca04ec0038c27007a27ac5fc80f3059e0442003c1f50f2a0ce4627800318fa0c9c074804d001a319409d803305a248bc0888bf9000e00444f5877100721eac5c0825503a90ce6026800d18ca04ec0858333184e0b44917811117f203bc4f5806d284a0492193c00d18ca03640668c4f25222e820fac00303e6000c63e80e9001a319409d80330c46186c7e08049008e010c63d8c3b174207d4200840318fe320c13c870f189e1a8c33b8b1883eb00cc0018c7d01d20034632813b1f8201246148c7a81d30f9c1fb83eb0ba631fa001c00d18ca000c6078b2b0006303c0068c6503ea03a45d041f5872609ec63940e98006303c074818317f1000e0068c6501d60c9c0018c3b13420c6c0a381f503810c9e627800d072e319217ac08501a20292150c00d059e3192074c00d18ca0b3c006810b0daa1b040748b810542309c175878504b625c2150c0e9001a042c315858f0c36165419982a104da07b2150c00d0daa042c36082e881d303a40b68c0e81d300345a4408f8b1e16441028219042a320c627869b081a17da006c08f001a303c1cd8c4e80bb020c052400d811e313c074805d001a1dfc0b68b8104ae034417a41f58b0e3212047c0e9001a1e442c7859503ea2e0401c808f12ee309c169816d181e04e408880ef01e23dc40268bdc83eb0174006877f064e0a845d0808303ea0292150c327067201748ed8c8301d200343c8804b05420254613821307be303c09c811101de03c47b88bdd00da1784092827905e212c461d43df8daa1b040a98f2b1f890c9e02e80ed01d2031c8248ba085eb029404192a7174107d612482f481d300343bf8bf903ea2e040748327189d03a606880e924010c9e1938c0f00ba054c5fc800d0f223f7c2c192a318fd0c9e5fc81f517020174006877f240609240748c4f05eb08ac07682b10d3a32120facbf903ea0bd4627832701e600343c8811106730b2c1698be5184d0c9e0a9805d01ce00e400687ab027a04c463f8bdd08163ce47fd8c3b044e309c129920e85eb017401c80f3001a1e4411582f5022204f40988c7f17ba102c7fd42f58b2a163c4bb82d3184d07d66078bf922460bd202ec05d189e07d41cd8c0e85eb060c5d041f580ba313c00681f30efe))) (q (q (ReplayFast.packedGroup 6 0x7cc2a991b70ab630ac0f480050c0e1d920f9d1b3060a001c00181bb184a062c5e941bb8b1e16540f48607287613720dcc1b9186a2f540c4818b173209ec61c41b98efa30d43be838f187209dc6758bf1030609ec5cc41118002081408580070c56163c30d8595022207a40dc826d071e31dc7bf8be9031209ec5d541b9800e042c00081110b1e16544bb839b18b10446003901323660c141858c7703162fa2030cc9d042630b2000c10b000650bc8868007007e163c2c980011926327406b8061022247a48f091bb078e2e1c0b9807700fa109c5ff8181249e2f8c3c381f30fca504c23586750cee0ac462a411180021de4644810b0eea001c001942f1926035c64e910d0b1e164c9038bc7006644fc3b887810f220f1c213843f02222e1a030c0030b1e0ff4085832109621fdc0008b87000e000ca178c9301ae44343ba85d3084e46ec0308bff0372493a030c003285e443400084b1170e042c19087f70eea174c21380071926035c2c7859500fa05cc90387710efe02b412481e904b630b2000c007000206ec00380010216000ca17910d0ef21dd43b981410b1e164c03080330ee21dfc1e38003285e1de4003855b1936154c0a0803f0d8e1b4c213843f170a0be493e84fb174a012c4f584c70a91018600380010ab6042c001942f221a1de43ba81410642163c2c991e9078e226c3fb8b85084e4a1c3b840018006163c2c99367000650bc003858f0b261f34001942f221a042c3b9877900021dd400381410642167c25887f703ea1dc4030877f0fca493c2eb8bc302e62fea2ebd42f100247848dd889b02e601dc03e846b088e2fbc5c986750cee2fcc15882790492175c5f84801978a2ecc23584470cee2e3c8258bba83eb1dd4003814106421fdc03087e50fea20140fa459f800650bc886810b0ee61de40008775000e05042c7859300661dc4030877f0f221f943fa8805022247a40fac0070282000ca178591170a2e0c2359239088e19d433b8b8916da2e345bd856701be08ac158827909ae07d4124800516f20f442eb85e90b3e2d32088c007219a029c0058363022100063ba800702820c84001942f007e163c2c991bb078e01a421f91ef0fee1dc4030877f0fca119c6438b85249e2ff4053927d00022e9424f89eb17c11fde01980350062219c5b747758eea1df48e647cda3d247ba3b9c0030b1e0ff40038003285e325c06b8141221a163c2c98c8d009212c45c580310ee21dfc8dd83c700ee109c053927d0102030c5d544b18f9a000a085c0030b1e164c258810b0ee647a45c547a981e61dda3b9c0030962042c003942f0b1e164c1e3843f170e2e145be870f0ab6143c58044b18d8e18ac36a858f0c3616442ca82050ee6085c10c8213041a31246118c3703d607a4199804f04f212c490a4773840a163c2c8859518de0854105821118b2310c618804f040609e40f58333063612c60b9889c82171fdc0038773000650bc886810b193a325c6378007019e00c4001858f0b2646ec1e383fd00ee01f42138c8d00921ea477f88011e9e092423586750561042e001942f021631a43fb8007019e00c43b9910d0962319c024913f1002163c2c991bb078e01dc03e84271dfe11ac124829b0cea0ac4624410b8fee001c06780310ee6000c2c78593101e21d45e383c707fa109c644913f0f02042a44dcbc502e62ff243ac70f160250ec001480f8fee001c3b98003285e4434258880f0e1e50ec580480f90ea32223fbc0070ee6000ca17910d0b1e477c4078bb90fee31ac43a83fd191121d610c8007019e00c40018049227e1e0401887710f22163c2ca859323760f1c03e8427014e3bfc0058249022207a45af47f7800e000ca1791df1936154c06780310ee644342ad8c690e1e086417c84fb0ef2321c02480610fea1fdc26c47798962000a17cc007000650bc0678bcb0ef20214018858f0b2644fc3c082f8901f001c06780310ee6000ca17858f0b260f1c1fe842702e62f2c04280a70f02203c89f8c890ab6321a407c80f04322eda085c0a724fa02145d3810b17fd219e5bb91e116f9203e10c821318d2478461547ef8b1e16442ee85d512a907ce02681f28f9703540678b7a8f7b127c18847b5936e0e223bac049008e30f22e9c5d300051dce0a085f7827e31aa2f2c0d713b5148e57e85d115f507e664e9219191902ae34e8764815316444ec87730b9e17744f04007800e148c001857f0bed001e00380030b1e164c5ca925b285e306c3da8c03042600d4025803f0b22165460983f903f2400c60a80ab180e1ef406c80a90f5a4aa45e880f71ee20234a1e85e5044248222f2cc0515320b2c7a940a982162fb43c0858f0b2647a41e38b75084e021405440ab982602ac0698b75011a3f22055c7b5180609e460281c303f2400c60a810b1836304c1fc8213006a012c01f85950b2602ac5ba808d005e03dc5e88137245a0bc417b8c0b029e4c1a055cc05008e2fb460d8c1307f2300c10980350b1e164c04280ab0ee21dfc17cd273078d02ae5f68085180a400c60a813717a2174c2138f530596096c05541f99836304c1fc8bb50f9a2dd406981f905f204ec09e8c0b243e305217cc7b5180609e460281c3008e306c1098035007e163c2c987710efe0be45f69367249d0be613c8c05009627ac5e8922d04d70be413d8c0c83f3304c3e68b7501a6) (ReplayFast.packedGroup 6 0x13a4339806b01d223dc7d688fd02b607040db8de281d3214c45a891b099e03a2088c853116a01b400c92e3025223dc08f8111233223f2088d2e311ee214c45a811f00da0064094891b00de03be2a188df068214ec1948db081d301b4037834106523ada051c03b118a246c036801900de028c1c38745116a0d04092832901d203163ab80c481d301b40358905038206dc6b440a3918a246c339806f00e2028c45a80e901de1d5402d8917121617f436f85dd0c6a44ec48986f10cba3f648c7823705362252074c321065a03a445040ef818a2312074c2b91e2d028e48d806d00de0bc4194836d0682028c062c35d1245028e48d806f00e21d5402d8917121617f42ee8ea4807724a452688b500da01bc48d832906820e1401d803d14de22841b98e5b05a635c2046c70b017a0ae479b405580aa01fc28b932b125214fc46f405b8dce194202bc0bd05724eb202ac5172656015c47985172656015c02a4059809e012c3178625052d015e02b853d0a7e238a02bc051009a145c38584cb091614dc29f88e480ab014402685170a6a14ec4a2893b0e163d6201cc0471b46010c67a82871b7209e41c68da8802300440be801100aa00e402b817b001a259c5f640578b2a163c4bb800107661b0400686d502da2ed46018b9505da0b4c06689c7182606e45ad40398b2a00442c78977001a015c02c86d30daa00e4084816d04f603ba02ac6d30022003436a8055180e032c5ca803902ea042202ac17b002100e601c85950b260f82008c00d00ae0004315861b011a034408881bb03e603a40088c51180e2f5c62a849f02f22eec13680f122b6028c4c6401180aa0234063800d018a075400882f113423c945e88b9504d63012008c1d500aa0234063800d018a004413c8f25172900460ea81bb037204440f980e900aa003402b805b00b2031400081f51e4a3054602940d18220e8c24f83d70f3e1fcc008922a83eb075402a800d018a3c945e841d5837606e408881f301d20154006831b134207d40ea82131815075618d89a1037207cc07481f702f20752109c591182a306ca06870f143907de0bc833283eb0c6c4d0896b03ea3f7a0f9c6c70da607cc26341f5863626840dc807b029a472419980e903aa07dc36a858f0d822fa45d88bd317b207d43ee41f783ee310c17b8c6e83ef047c8f341d58daa1b04175858f0b22282450589a503aa455a0ddc055011a034406380d3001a031436a86c118262f845d28c5304f230fc7928c6906360bdc0e0814d178a0ccc1758c2b05a22692088c1bb011a034c0068c1302aa015408841bb818a01547fb81ba83eb00041d98599183e3d3417b8bd28377102c02a808d01a200340628c0708fe1a7460e4055811a01542ba80d3001a304c2c28c9880ab0234069800d0d8e1b4c02a84c7098a06ec1ef8c1280ab023400681f503ee084c02a857d17a1084e2be8c1480ab154c06880c7001a015c02d80010afa2e546038c11037209e41d1849f281a01541eb41f7811a031c069800d18262f845d28569192a03140cc904917f907d62c8859307c907ce1ff91c8811b02345c18b71001a2dd40f9816f16e507ce0cb819516fe2db40dd8b8501b209ec5bd408d96e20234062819903462dcc8248b6c811b02340068b75171207cc5b681f5170a03645bd827916f2084c2b481f684272dbc5b886d50d82054c1998b7d06362ddc17582d123f507de006811116e907d65c4800d16ea07cc5b6808d00ae016c0fa842716e22dbc078915b000107d62b88b7116de03c41e586c70da64a5c4ac840d170e131c5c5849f239644a20f9cb89011a2dc40068b75018a03340658b8516f615c40f981c103722e2c5b786d50d8201ec0a9815523920ccc5be82eb170e27445bb41f3819a2e145c4800d16ea15c424b849f170e05541934111818a0702046c00d02f22dd2006c0cf019200348f78b6d011a2dc4953818116e50236067800d022247bc0dc8b8b01922db413c8b7903762e0c2da81f3009627ac04641f38002163c2c8803d12a616645bb408d819e00345b9800d019e04440648b6d04f606145bf400d81ae003408885e504f60e3c63a400d8222032404681f304ee2e7c0fa800d030a2e4a0facb9f03162e420f9c0c9011a07cc0dd8ba3000204440dc8bab0b2a163c4bb8b970b322e642da81f5045616542c789770c4618ac36a86c1175a1a748e7910b000a0a5c1c3875c83eb2e9c5d5858f0b222e743878b5283e7032404681bb1746000408881b9175616542c78977172e166401c80c50b22102c0fa8b9103e62e642da89551fde0c6c5ce82f7143507d62058001019202340dd8ba3074604440dc8bab0b2a163c4bb8b970b3200e402d80c50d8e1644026814b1fde01fc5ce821f173216d456581f50fd24c842138f3108f6435443987f3175202bc29c83d683eb070c02d80590f6e1ec43df81f724420c942f441f3809e26847f7831a83ab00041d98b690b6a307a046c08d1f9204420ddc5910b262cb20dcc40d0f1104464d991230f95042e2c7859103a901863bf879117ea029a003c3eb1f81000e1f78fc08003000c80180030812000ca1780070362163c2ca8001040a042c64e8061042e07a462a800512ee06ec30385530eca46da085c0030b1e164c8f480010222083408580070372001c00081110426042c1028003285e06c42c785950efa)) (q (ReplayFast.packedGroup 6 0x18c4281932c96f345141dc491b8582246a538cb1908ba116c538432b86560bf409b871496e7361c6ec81891a012dc65b8819b030a065c6734b718076060c0c08cec80df01b40378181030e33d2036cb7100de01b25b8ccfb1b02068c6ef4b6da26e02925b4cd2d1bd206546d54b619a5a111c7494b5fa70611242228d46955f338c2238d768423084410a8e588377333c0dd48178a36133c40b8f92818b2abc06243c7817a1644384917a82a7054c07583c696a708dc5a8c58f0caa18c2135c6d504d519c633890e6969b1d549fa4b4b806647b25a4c5a7253242921eec0dd25f60f72009c77b0fda004a59dd16323492cce825829680df060c03741cf839e080a52bc55b1c0128a606f807e944f38b475b855b1d6501c6038825304b63342038c0711999177e2ef8eee9447096c2cc899283ef07dc5148a5683ef07dc513845b14452cae6f48e010cee3822592c5590aae3baa58bc6210c322ef217dc6fb05f52ae6294852515712ac62958ab095a315d487942239ffa088a566cd8d0312341a44acebd1d96166472f42238446225459d4acb850a40ac3184aaf91121dac9fd4aa58dde4fca54cc52b2745297615e81e8904f209c78a4a2f9b8e2c9c7244a1d9ba2414475c496b884225aa42dc16f1c3d1d6e3ad91a88b6f0dcc15a871d090a047c42d87c522091266379883b0fd643bc2db84990e21286e31c845d0d01282e03d90a293db217c2f5800e93d7332c71e84291c91279e114822f05d517ae2f593be93c708ac113826693c3192c33587550d3d276e0788b508e6300c40688fc08c1b1bbc28e87308b5b105c32f906888d3035c38a87110b5a11a2304c60d0c124f12430c60f0a3a41ea416c51d0c1e1cd439b881f220d150610c85408fa70ae417346b5844a0b9a307c51d111242bc3e9882d1f2a276c39b860f0e6a1ad443049db946629344ff4091812202e24ecc40d09012746968823b0576359432a81e52639271e2de800e8c2f1c7430b43bf81da16bc1df847e937b39a473185b51ca926ee331901c90db21b47ba8f6e9367483c16987af0f2a201200bc0172241268600b93ee9313005c95e496b802e4bd24a9c01724ed252e00b8f10848f005c1234945802e4f62494c01716c10b1600b82c49247005c9d3491b802e4d8a48bc01727150f6e00b83da9227005c997490d802e3e12485c01719510d3e00b834e8ca7005c329442b802e10aa0b0c01702c1241600b8f829093005c42448fd802e3c2247bc01720691d0e00b874291bf005c81b48c5802e40e204fc017013d22d600b8f7c915b005c7c048ab802e3dc2437c01710dd00be00b802e80ff005c03f47bd826e1ef204ec09d08492136120872725fa0a5c147809501321a4c42686d504e9228636986c90d9e1b0c9e1489d802e102c7ed40078092001a21fc153087d0186067806091371b5c4a545b9806a16e2375c6350dd522562a98aae90eb147487f48678dea4fc2228c66508a120c62988fbc90471b7441146518dbe1942407c0bd1e552016098915e900303cc5a847f7840e49e2077c54701dd106e2c9841a8fe702f49bf47e9817a42823f2c0bd21211f7605e916c8f9b02f48be42e7817a0b9a176c0bd05d90ba605e82e88ddb02f43764039808a00e23e5c54726b91efe05e91348d7f1afc36086c30d7a0b623dbc0bd21f11e7e05e90628f1302f498647878e324d523bcd3b127291dd632492be8ee71b7c96746d18dde4b12328c6ef258d18b636f92d88c0318a431645fda44a3d1a2d2c0bd0b490c2e185905c800f035c00345e98bd238dc72881a71a3917a62f48ecd031e35522f4c193032234f218cc3870ce643aa081c31f0632040c97345e58e0e4d4a2cdd3cb1062166a2ebc18f034236622e9c0f10262456a2d8c3d11b7d16b60a0813f0e29167e6df84471b8912c60328063038111ee0db844d80a2012c7228d19088e3902175c0bd05d510fe86981c0881302f47a943fd81ba3c921f0c149244a44c4092812b097a458a17ac25705e90f7e81580c308fe11e404b866d25290f1e00b924c87730e8c1f483b8872b3cfc34443918a5606dc4c493a286db1b7457a43278dba1b944e542f98cc220543fe845708990b463f587c70dea0c949f382fb0b9a3f820d6c387035909ae00b86d11fce3e9a109c2131c6e0e447164213873a0e520fbc45d08ae28ba0e5c65904ce09b40e581ea83eb005c026900483e7063c0d08d9283ab1c141c1900a8377334c12d8e588253105c7ea40e9817a3c4a02dcfb31eaa4f5a02bc65f0cf500fe32f8f76802f015c1b38016807b0dd430040179236015c00b803d007e225480c8917124217342ee85ad1215015e491805700b6005c96f891b121622d436f81d7118a03a4450832506ea4b1c48b901906c6225202bca4d00ae23141ac88a08223011482740e985763b02062c5272489028e32485b080e3095c72b406f833a06546ce406d9a320664673406b836e38b201dcdd914ba365a00cc1b706de38ba00bc9290076028c07488c5002e4cac0628905116a237c48d806d00d601bc038832906820064491875500b6245c23f890b0bfa116c2ee8eb080331ca41b087652032225200bc4fb0032005c0b440ef8e062cca074c8530ce601b400c801700de01c448d88b5024a05a47d684e511ee047c07480ef1209028e01d80a3118a0444482806d00e2) (q (ReplayFast.packedGroup 6 0x41f4582421384262f8255acdbf1b9e16d46d14a919ba2381c0ca8d548ea32a443a8452f966a2f04299852f15692f0655f853916512ec67b38f6d00ad2e0e30c8621051d0a8e15282a300fd035e06b80c91a912dee0b3854a9697089454b4b2ba2ce19f254bca5d03dd2a5665e8cb703323322505ca0b1bc636840cc8e509417333c0c081871ba11d4654b8a9480a731ec9318053170605cc892875124c631ec02981511706421433a8c55255e05cc8928b2a80a731ec5e18053141605d45a58c7b24c61d463a88cd096bf06440c68cf894172d2c0298675141631ec93190850cea05d462a8b2a941710f45054b4b82f6014a3a7cb5f270a4e0a029cc9b00a5101e5d88d1a853b368472881a31a39014e63d8bc3053a2e0c63d9263210a1c8c33a84010ea2313c63e8c5505623eec42990450ce609cc13b82490e9e497435e805326f6101c30283991695101e205942280a7101c029467796f6320214ec675141631ec5e18c7b24c6421433a8c5518f62e0c14e8c7d20922caa14ecb8318f6498c8428675080219dc0a59109216648c4921830718c60c4c6328c5518fe32ac09c829d193919de63d9263210a19d462a8c7b0cee2e0e2bc90aa970303440698e989417102c2ba8a0a88c7118c73a468197de1a025a5c60517062fd45e08e39262a337c5c082cf16952fbe5f793131b513346036806f199f36440c68e06987f30fc98d4ccd88560bb264dc50f09bd2ede6d5818b1d1d19de63f8bb7185219dc5f44c8d8192033c657446385ee37021eac45b08c60f525f4cbe91c912e6e20e8548853b323414e839d19aa3aa45cd8df0991b326c7354bcf8d821b5436988c492cf259c5e74bd3991a33340c18bd2999b340c0c08cf09917322c6c48d03034237ca645cccd191633c2666c19b032a36d2663c361147d2fee6a68e01032a371a5edcbdb17f52cae63f8b2b03022f7461386771ba532c63a38cad995a378c6d081971c6d32b66568df903163642656c18520d932ae6558d6e9417282c2734cab9afe19dc6bc4c9594f229ac53b845114fd2fce5f98c951a1206246c84ca98ce6439a64ecc7f1656060c6a64c9b808e318c6698e911d0e37a41058b9a992b060c0c08cf8991b366468a81951bb5309e6138de89917065c69b4c7f9ca6387a5d8cbb118fe33da644c4fb0a29321e0be8b96990b003c0e782ea94bb0ba452e80fc82131b543698108990710ac1744c819b3e393c0cc8de096a30d744d64407880e2d425e0c0451781101e2038a2098ff06346a94c4f80fa313a63ec07700e6139263dc57709bd315620785fb189f01e42724c3f987e06340c08de696e3313c5b8426396c6315210fc21f039d097612e82630c6131de296901e98eb186c315826c98e7434c3e6931098d7187c85b4be58c324f02548c5dd0baa2a425c1cbe51705100620083e293ff0c8c4ff4c69a47e48f40b44b858ce60a4250ccc971856288c5c24a019432116c500426584ca49ea538ca711601319e9bc867c96c70e641c78ea296bb391468a844b1c7d2d565ae8b6316a91ea609c87a898cb012402380431a4100a6012802898c700cc01b803119612d160db8b4498b3062c0c48d36978301245e04b839706356409a8d6298ab38c41c58e2498a7009c9934c2186961b625bdcb7b0302061c6e74b7b9b1e06347024b7396b650f44c948ab8002099c5bd8c591446308201dcb73007500a60148168821304244554c5183223392627c39907363a0a5b8ce19072e38922ebccf10bae36d201dc03b16e233ec0d08d80987f360c0c38da8987b06040c5818d1bed0c06180833a987736c40c38d8497cb04e45f24c39808e3bfa61ac04f043e01fa618c0dd0f5530a670f8d2d031236aa613ce1f030236aa612c45d08b62342592c5590ab63a6a2efcb250bbd307e1c78ec49823034c0638d4c981f00cc8f84c019b16062c6fa4b45968a2c025f1c0d717c52e0e09d8139026236525c0cb8317012ffe6308c5d0db1017666b805d1a990b9617280a5010634fa5b6cd1d1996020c5b64a29809628a25fed23d01712dce5b88b73031e062c6724bfb9c3e0e6474343f987f23bc41f78eda87f30fe41f58ee697f3089411580fc97eb2fd45fd8bf897e32fc468a4bfb81a603346554bf9998e031c68a4bf5819e035c0648cac80270fbc0094bf39bc634740ca8da097e3175c7184bef831206346954be99a9a06246e34bad99be2eb466e818d19c12f9609f81331ab52f8e0648d4c968b17545a240e7880a039a340cd0d1b26068c70e467f837a06fc03f45ff8d0217fc33f4be19d0e387c1c98e8e974b066474f4b6d999635ac5b68da081cf039c5d24bdf9b6637c40ca8d3497bb380472481811b8d2f6e1cd83971c592ea609c8ba897b3090c81f829097af17ec80b807e97a706246c44bc78e0e003a5e2c25701592f0e42990b29783010c6774bbd804602e25ddc0f102411ef602287bc976f374c0c48d569767095c02e4bb1832206246e74bad832206246af4ba9827a04c46cd4ba7826605046ae4ba5a47a4a0a001c04900052e8e3ee8124974306046004b9f8296139a5cec49f12652b0e28f8ac297370fc47ff4b998e8a1d7a5cbc61b0c5211025cace29072e387216dc0bd05b61b625c9c261263d2e4602380431a152e1e73682091d0d2e0e10682191c1d2e06708820b1c552dfe25c88a096fb) (ReplayFast.packedGroup 6 0x302a059c0b302ea042273ec0170e9139a68f0817d1cbf4b6c619c0010b1e329c5c68a231865396e5e682d31865317662e8c1c96ef094c12b8b7682c316542c9851502c205fa5c5c4291715305613d91d6821b30545da8bed1146043272bc8ab0736300a616c22b0d3a4bfa615ca231855300e96d80010b1e300a615cc2d0ab630aa72ac1750b1e394e1cd88aa98bb0e6c62e4e4f96ca088a721cc8902ea2e5a720d21116e938fe7cf85149c7300041d9861b0b2a089c86d40d9801a304c06c8c069c5f18ac36a83550e9138ae61985b91889385636a82ed0c56186c13487498e92342a624cc49286e083c61145f79c2a17dc60a4c9380020fc41f98c9292cf0c1c4b34123a40e048a70dc22905cd300e6018b751446306a70ac1430282302a624d43718912f56023804517a9384603480630901148e2918b009293192c8cb49479602251c2e88948973f188c30d8b9e9c13188c30d8e090d41383e0348067232138265df86a4975319ac69b441d883a2ea2702d261228a390a700c4171ed51a3e1bb8d2a8d0b1a143474cbd8c9a32f4318485f8c92217a6d3cda714892e7e2578b9e9b333c0c3a28b3c970f36645c34df797ca099c6358f5f03d52e7e59f8b9e94af295c7014d5f887a3cc269bc6a720861a924bac9751abe34dc7134df58cd615326f3c70b0639254e4a984c49bb71bbc8c18714800708340014dbf9e42072a6b3d37d285202a26b1cc8d018e332a66bccd719b1356691b85de993b188480a4ba999d247049f04435886a0e9a35ec4c50d7a1b5c4244ba7a37e09924ffcba7175123f6261805111f91af635e86c3098926fe6df8ddb1395268e4df89a313fd2d7664e8b5c97532ea46b381371ab125e68758f51051925d60a08d6292e725e44ba851d12e532461ba86fb192246526f0ca0706ea2c1255ec005157934c611c88f6808701240218d309bbb0fdc18844db87ee136a6edc32913492af611d865917ca31ac31849bf934626fa544ca8908aa2af26dfc323065a283a633c29b0c76319c2b0481788b6205a4eac519134d016e37786dd00b5269e6df89a7065227526dfc32d1b7d374e15389849b9f2bd40eb8a049b7f27541918a149b73419c9a24db585720baa5accb5516b136be36e87109b531b745214da7963e075c508433186622b5a6d1c6e3147912661d5809c85a30ad416842f3a68a0bcc24c4d9f8baa0aca17cc63905f136161ad89909b0310c46704d5d8cda0a9c9754b959b0a2e52425c61f0c4a1a7a171c2e3109503966ae80e51c6906966008dd9034a36026b3cba71752359a6cdc033213620026ccc20b042a39aa063cc8d018e34726cbc0bd1a764f0a5cbc00107662e5a54bca97247607ba6cacaa9099e2a7a6c9c6d5105e0bb26c8cae9099e2c7a6c7c25d14ed362e52184cf146d34e64e084cf13952cc65988ddd1c66065c6cd4c838fd2314c6414d059a0a362c6db81951a71362e0cb819b19e535de4f182671a2f0b741a145df8bbe345a52bca571bc5335e665855b19ad2d4e5a982371e81177e2ef8d769a2f177c72642f585ea380a3d0c0f3010a20043c787950f421e0c0ae835b240117c62f885ef00fd2b265648d171c65326e64d8e50944310145104d17959237740cd8d169a0b34146fa81a11b1509d6815869504e90bd674e8eb719b235ec400911105e936360758f249abb03946ae4d8985720ba26c2c39b07323a12072c0e5187a36340c98d869b0703b434d89d89aff2f9494f4d798c42189c3514d779ca215547244c018332067c6cb425d899e2a0a072c185030236e2048c0e504ba0242598d0bf18012b265648df5030634e2564c185031e3412558cab1166214ec5644d718bba1e7a372c6e50079358e09b81431b29357e09f81331b5d35766ef81971b39356e0789376877f0efc23b47c380ee1f0a69dc0bd22f534de09a8d9a996f191465b4d2b8dba43da690c6210521346e37791690e25345636f87129a270e5c70d4d1195d6133c59047bb87320e3c3dd87149a1726641ad8a449a0f1d7c5f9446d88e211b403f4d0380f63f8a67bc35d144933b6676838d07163852676ce81072e385a354cf890d5133863438ce099d3187c31286a499cf13749be41458c46186c0a2869e87bf03841ef4ce582ae3f12670c6910c61337e6e08dd30b6a369266ecee51dee16d473e4b3f881e102c3514a55967e29545a14cd588164a5a668c40f08161a9a667c6ef0dc248cc19290c093470ca419689a299931b844e64233882e08ca65ec4310d4932de31e899299574ebc28a40df81be409c13a4c7f9956063c63f4cab9a7637da628c6750bea48dc7e884e8951f3144547845b14e9327622484451a25326e0c28ecc990318dc7ce4c7f830a341a63dc27304fa18c2632c19d1a21314622e8a8e96bf06940d38cf8959b2b345af8197033633e25afcd0903423642566cd3d1b7606546fc406d80de01b4566818d18a10a7614e8b5f2801315628f8bf58a522a821c8c3770721040e36b810280df05640374ab98a562ae25ddc13117752e9e09c8ba6969308a45a443d3840e0f4a5f7c1471fbd26263e5898897c316cc9af47b7857a1eda3a1c34b0e850436019810c978719748cf49458e0e251248bc65b122d0d3e317834e951f2b2422b8a8e83e73a3c6f4819f1d3d062e6d381f319d2062c6864bc1a73a14ac5614b359602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6e461941ed83da020c04f8011280618a634e80ab000a144c7e941ed8106027c0dc80110ae602ac73481ec8ae7186c360878483db020c04f81b9002202ac2b981ed1b26181c5c741eda3fe07b22b9c0110106027c05580170daa163c2ca897702ea2eaa04fc09f02f605e4041801102de446c19992db002e1b1c3668bef24fe502c5e7827b118a20cc08ac50d0a99027e314809f0c361b04396850d002215cc605409f8c521434002808300221b1c115880d02fa05cc0a78fc5022a027c13d92f310661532406c61b0d8218a43968083000a14340088d931f8e1d542a646298c52005c0418011101a228c5cc8c0a918b1b5417392db0e91203600083b30b1e1644a02920d236e20340be8c8714f6474464c480d8daa0ccc1748b07138918a60088083002e203400083b30c52228c3af88c502fa05cc6438a291956137a462c58f0b2a23144bb8e4302fd231640688a30eca18ac36a82ed1f161d22451c6230b1e186c2c8869f183a329c5ac84dd236e31e41ae91b904ee2d5c51f480d8b1e1644a02920d236e45ac5814785800a30b439641ed8f0a30ca041c08302fa05e452581ed0d821434008858f0b2217cc4a4854c83db020c0bc81ec8ea3103c8fe41eda3c60044041817d002e07b42c791e11cad07b6315861b02fa09b436a858f0b2a44540f68bbf0a5f0b9c3a441ed8c36163c2c885f30c461a9406ccb990a5e30341c68c068107004404190ad01b2001404180110daa163c2ca90bb03d20bb49b491e281b3020c00886c70da61b5436686c101b2005c0b7817b03da2e7c92588c489b704ec6cd41ed8c56186c0bd826d0daa163c2c885f302120bb43a441098daa163c2ca8e8503d903668f180d9002e020c0088e151c7231d405881752832042206cc0830b1e164420782e123c5020e008862b0daa163c30d85950106005c06c817b04da136c09182e903da2c1c2c988ab072e17de000858f18de2f2461145938b1e164493f942b0bf1048e36a8123087e38e417644db8c56186c13686d51d62188c30d8765175e363435140d9a3c60364008812309b61b540028e3905da144c2c7833b21a6476424092970b2605d472b45938c56259c7f5452f871e0e6c62544db81b2001404181230a26004430d86230d4638e4315880d2386036c1494123800a2eba06cd1e301b218ac30d812302ea09b471c8e551805048e041801102fe18ac5cc8765021b448c7f540d98246020c00886d50216324c06c8e430a5e0ba48df8b07189204344e284db179603cc45187768a5f020c008858f0b220b842f9875f175e45fc8aa40838c46186c069861b0022188c2c785910be61a944f2807500f2070404144db97722ed2069c6a1171d020e2c8858f123a17ca008c0830022136c07681b90c4615ec36385650e9615d42be80d308e64f4c5b291c70a1214ba069c61b0d821cb4000858f0b22307464f8ca7001a0fcc0a0940318f22d648f0827706ca0d9c7154083802215ec30d86c10e5a136c0698593002e020a2c9c0110af6186c360872d09b605d4752452f8a5e328a26dc0110af615f448e80d38af62e3a008c4db172e188c00885770002163c30d859101a6501434f8ca719322e344ee84290ea1136e0be80110aee188c30d80d30b1e16544bb86d505da501434f8ce51acd034e00885770af23172008c6230daa186c28880110afe05e40bd8017171e1a7c5b784da8023164c008817319421444649800116e628a42fb8bd504921e1408a809f04f230dc5e88c1316ea3014069842918712f462888ca1002205cc2c98b7314522f445eac6d5105e0b9c7174bd18f0a045460a809e945300041d986c70daa47840a7822b1f8a4c1c96d8c03022a027c13c827b14520c7c208928d1446061c0c98bf696e7163c2c8920d2806277c03d85910b1e48348ec9307022a027c429827b015e31e41bb8c0c8b270044650862b0c3609b40b985111c5e164c525c80d23c2478a406c61b0c5609b400083b30b1e22ac1cd8b728b2718ac30d826d0d8e188c36986d50b1e16442ca85f3222a1a94173856705c2100c2609125187e0e6c60b8bed03322f42008c5111942005c36a801109b70ba43c2874880231444650801702fe3aa42a98b6f192e159c00880838c0e364c3a440118246324c00080370d8e188c36985910b261d743a98ceb04f609dc00884c517aa0f940478a4b282e310426d80831b263f1a041c2490f0a0b2c04144db901a1dc426d85db080d325e311861b0d3e2e3a5c5cb8b192d2e3e90b937c96df163c2c885f30c0e2eba041d1eb1d7a2dbc0418b8e9d7b1dfc8f580a516dd31e61c78c789d5318ac30d826d0daa3aa4758c2e90e913aa6315861b04da2ebc71c8e14975f1b542c78595222a0bae17691d2821b1b541758baf02193286288817d02ea3284752c6d50b1e16544bb82ed002e1d2436a858f0b2a25dc1768017016204249b08b0716a22732650c51102fa05d400b86d50b1e16546508e150e924454742ce3905d13286315861b016209a4084920b23c6188c31582271efe0a3a5d5c2ed0e921b542c7859512ee0bb4058810926c2500a549cc1b194206445d547518ea22a4a617c5e100a201342b48b89811e23e2511c0010b1e32845c48a23185d310e5cb8514986f310c10c820d186d310e637820b18853a0e19986d505d618ac00b88370e91302e8eb8c0d0716) (ReplayFast.packedGroup 6 0x43f2410580020412305c00124750c26000830885b3000416c460980021a2225cc001097117de00091628bc300047a345db800245222e0c0010f9916de0008cbe8b3300043a140fb800203ea256c001095916560008f3a8b27000479e4591800218c22c7c0010db1113e05d844e8ae72bcc57a8d9f15e115ae7c392b515550f5e1d183d68a5f4f5c4388f012796504459445238dba2c82276c365139d13761e88fdc89831884313869e88cb04b4095802300e6030a21ec0010e461cfc61043a98cda0ea221ac63900ad1086013802d084221ba217d0f109e10f5655b83d487eb1bc419785db0e250f5659b853116850ece8aa880a86371b749eb88770fd621e440a863720c2208c5e192f7268a011c104846106350ce63798329023e41dc17f433386e6219a195c2f1023e138c6ce42339b7208ca179c6dd27ae21dc3f587190cba1754179882284671bc4119431b82863772175c5371901037e00080de859b0dcc78542338cba4f320fcc605080e1c3c0f6c1ed262e06440c68cf283db427472541b9a27628fa0d3c31327c506965f9827b1959040e0728103034a30f46c3416183260692091c123028a067c0c981a719f505160918c7f1bbe066c68c4123824605146328dd8828b061c0c88d00824731fc71a410b80020c3c1c441098a2e2d72081c1871801031e05080c681b31b240814093812610d2069c6dd199102ce2b58cd4815f10bc51040ab9ed23ecc35584170d66431427640a988ca0f5204fc6f50655023e336884c802f005c86c40838dfe16da00bc60b0c1100461f687bc801b051c8b740058b322552000c00d00d200049328001000a12c40064005800230bc0064001801a0194034801109d2003470780670b2a163c00b800503d20044028804d00ca018c03485e1011e144c48488f917fa07e460180011c221a7472940018002163c6158e40802f0034008806500d213a40088017011e02ac0068011011e0364041408f801a17847078051009e01342c88c9f17d62d5c5ce8c8e802f0034008801701062e643f040839c1e0144027804d0d8e1b4c2c78591158a4bc40478937125e24c449985d1225e503200bce0f00a201342c785910bc246dc497894703f100460068051009a1b1c3698011158a3d145c44011801a383c028804d00d2163c2b385630aca05142f0801111f207e43f789dd12b500462f08e0f00a201342c78591126a255c4af85cf03f1003636386d30daa163c30d85910d820044041800d013e05f40b98179002e4ba405980050e5a144c417920d180618a40028a2300021b1c2c780d30b82042405785910151034e000858f01a604262ac8a1881a7000426e8b8b14f502ce36a86c10da6020c363800d02e64ba40bc817d013e00440698339015606e436386230e9602cc0dc91e125b6393c51140d3801a05f406940b3a38e02cc580409f801a05e4006809f02fa292a04fc09f000a003404180110d8e163c30d85910d8217cc2e080af0ea2144c28680170e5a042c8ee80a994b628ec53d8aed132208cc57e409f801a05e4054800d013e292a054c09f01a6042c05440d38daa1b0436980830d8e00340b992e90022310a054c09f0c56186c13685950b1e44542c885f3002e1b54704852e813f05f4006c011001a02a404f8005105e446c583861b0d821cb42c8858f241a364c7ef81470bee0c6c4df409f81520034008809f002e446c19988c48153003400886d50b1e02a4002817b01a6042445582ed16ee048c58389708247001409140d38022164c00640a98c561b5430d809f04da034c08480a881a718ac30d809f04da1b542c78595222a02a61768e7c813f05ec006c0830022027c05480d3001a00144178d9302c22c1c4e2882f036e300a0b0c0051b2620bc2c785910ae633948ee852312de2712006c0110106027c054800d01562e5c0b0400d81a607b40698001006e328c60e8bcd194e2e34006813907ea397c8ff882f0596092489982cd031a31143be8bea83db0ccc72f40d380020ecc36386d30b2250140dc89df23ba2e5c2018afd14f6130452f8adf07a22a8a059cca3183a155c64f40a9813e163c2ca897701662c1c008808302ea07b405486d50d821b4c36392e9002e034c176800107660bac2e089c5036e305c5ad897306b626c2175c0110106027c0ba80b30daa1b0436986c725d23a0c28a40b38daa1b0436980830d8e05d4974809f002202cc21e85730a2902ce0088083013e07b42c7859512ee034c36a82ed0b224d847e280b302ae036c8ee8523152502a62c7859512ee034c36a82ed05d62c1c0548b4718350bae2c7859512ee1b541768fc683db1b5436086d301061b1c0ba92e90022027c2c7859512ee18ac00288370a29034e36a82ed0b1e1644a02920d0372477472d89c4813f18ac2c7861b01a6027c13681091cad027e8f180d30106004436386d30c561b54360817525d2027c0f68108813f186c31180d3013e1a8c36a82ed002247646af409f813e1b54176808300221d8c995833a81a70bac2ca858f0c56186c136911501a50bae04180110d8e1b4c31586d50b1e1654360817525d2034c88a81ed800a38fa069d1e30daa0baa04fc0830022188c30d809f01a61b0436386d30daa2efc5ff839718e1027e311861b0d4a339c6518c990ab23072041c0110106027c0f6817902f618a488d833325b6)) (q (ReplayFast.packedGroup 6 0xa43a482b905da1fcc2b581e88d1f01b48929303177a05fa322cd5d18fa036c82480c302fe008c8929305057201b43368c4f01ca09ec3538cd11a6e495c99c45f19936381a008c0110ac61424627925d2166282c14e816102e6025464189be82c33ae4716818d1b65040e6688ba881cb03940b08102852b0a5449285370529137611d883907eb05d49db434986ca2d420d7c03d0a12143c28881af0e3e1d6419380bd00220fd438087751e3e2ba4522911315ee284458686ff25860d221fac011007a06bc3ac871f0a1214441fa856508e60f8c57b8ae915562c542968faa87eb004401e81af0eb21c7c28485110b12145c57b8a1115d22aac58a811f0dfe444c26e8f92802300f40d787590e3e142428780110be24212055c0bd25a9004601e81af0eb21c7c284850f0aa61a3c2b2847310fe0f8c35d80ab0d62191457388f514ee2b8c36e8329205a3bcc7288ee5143a21dc0d980110fd60fd2322c0ab1e3e191235dcaf115ba4db4550468f807a06bc3ac871f0a12143c2c485f18a2e17c478f868e8d6327f4507901f14051a3e322835d146d19161ae8da9202228922f8c35d1e3e28e22e1c7850d4915ce32785948ad719242f8869e864f00f40d787590e3e142428883270ad642142b2909915ee284457489cd163e2c3438e86ff22260ad44ce80d30b161aea2b5c71f0a12144457b871d14222ba44e68b15163e1bfc24282b5133a163406986ba864f00f40d7856b0eb21c7c19380ab137e3efa193c71f0a1e145c1b28327138240444da456b8a120ce61b289c2835f14440d78b23035e1424287851115ee2a1450884170df60dd43e48537067226dc0ac8f6a867306bc288850915ee143c54284170f9200f44e681cf06c62662179c6bb133906be01e8509035e433c0e793c8835f0ddc1798339007a142428781af0ad614dc6958645039e26122b5c6430a6e34aa0d7ca0f150614dc0d744ed8c92208a179c3770a1e142401e833906da13b417981cf84761c9c15386230c0e4b2c0ba89b71072024e3628607054e19b4327912301264f8c1778e3b0bd6073a179c50906da1bbc28782f30e5621c47808f650cce2a82276ca8b142a40b437d837510e23c047b28667157d0ce628785090dd209c485486430a6e1a3a18dcd5d05f3188c8158fec85e71914321898685b34b444c242d185b205fa01ec5090a220b4457b803d10ca0b442848af305a200f428482f30ace28141b693d710ee1fac2b9835d0f720e1451c42f385a200f4284850f0b860db453c8af5140a2b7417993d715e221e4380866f210a145c17c8aa085a300f416888650a222c6c391850f0a222a145088b1f06362ba42a293510ce629141ad8999046e0ce496180d326162c3219cc2b702b61c0c37a83730692120c262811b10ce15ac3e2431b86520dcc2428531023e3ed440d87c710121fac19986b1268a2c54380866f06710b4601e88190ace4cac01e881909da0b441ae935114810b4601e881909da143c168835d26a22892168c03d103213b424b87230aa61b941ae8da9118627cc52193d706360dcc43b8a3f06ce1fac33782d112fa18b44d68237122628f2372c03d10324d44276c5670a1e4cac437855309da2a0c4fe8a770dba0dcc242853105e64f5c53f88770e0219bc3e38809067113b63728ae7114614c427646e58dba4f5c43b88710fd63e6c9998a030dca0dcc159862d05a20d9c2e68ae113820ed44c648a395ce14c480886e3064e2c2c1b389d1132d206601e92e31032143c437d0bd15ca45c454048198a1e214c2e18553103233dc27685170a62421437244ed86ba13b240cc63710322a0c53b86dd090a14c442ecf5714d520662a988190a62217240cc8190dc921768089375064d1b9647a8ae706362b8a2e1c5450e0642142c4885d1e460ffc5968f5d273113b6521901f146d02ae2988535153d00f6288850901562bdc055850915e613b405585090dd214241b693d710e23c0401e8a4d27522852276c0ab0b8510be1be853713ae056c20b86b31ed502ae9a180aa85d71bd488140ab8a1e144427686e501562a1420b842e815702ac1758a80885f29140ad8537085d1f265228a1102b61f22175ca2502b60baa055c6430a6e02ac520837d1a562c62372c5111646469c276ca4d09da143c288886f150a1b9454089b702b20baa437c4ed0a6e13b4288886f082e2c7c96f8b1b14224f2c1948377110a220c7b587c71f0e05647da89b70d720cec19981811c5921be0558f6921ea2832276c5110a1e2a1c59184ed0a6a2ab2276c4ed136e05640b992d701d22c3c0f293c88dcb2a144da8a810dca27f2426cdcf147109c65128a8304e227f2419d0310b2120be37387090ee9208e1188590901b09043044685a54e0a72145c28b0da9000600086849017000465e47ef80023602048c00101211f960008a96861f00041874275800209d216dc00105b51f860008d968f9b000467047bd800234ea3c2c00118f51df600092488ea300046394265800209923a1c00116fd1c3e0008b7c8db300045ec46d580022b2a369c001167517f600085fc87c300041f0439580020e52366c00128350f7e00083de811b000404646c78002252a360c0011e6d1aae000932c8d1300049ac463180024f1a04dc001013518ae00093968c53000479a462780023cca311c00125750a2600082888c37) (ReplayFast.packedGroup 6 0x3245dd84970092387c03b8dab012a37a45b480dd010e492c0e08e9d00f64a941ee8e928193021c0248e1f00ee02545b48dab1bd2065c74783fd1d0e0bdc07040958092216a03bc07702de37a203bc147010e30c43d5807722de3a640678d2d01c6334c84681791ade0324043927f1efe3a1c09d878b0f260252067cd2d08922d8474f928d09764a12064c087186234b4747816f033637a2053c26717ca31ac5a94087810e36ac28780491c3e15f42b4857902de05ec0bc8e991d3e3a746f48cd31ade2e04042813d03e602543ca87990f061fd4900925103763a4456792531d26493c09f903d253902569a3880105a63a1c5678e58810f021c04a8de90ad22e9204acee91a5a15a40d18e9e810f387c024c1b10092309c0b98d6f009236ac0c68e9f036230a46138095079e4a9c74c80c9008a356c0248dab1ade03c40db80cf19a606c4614818d1d3e309c9538e99019202541e78bb718be316c07b8ea125361e54043813f1cb2081c07040878f061fc4056846708d6029c1288661010e211a09fc4270852446474840f7841a03861438e6a819f01240d89123185103261fb83eb07e23a747498e91095641d2024c0491d3e061c0c98de91d1e03fc94582e4809306dc0a08e9d01ee125c25b84bd09763a4c2208d6f006603241f68049027e038418840c9819e032466991231a59038607b84b7097a06d46f4844101c23184102830b1d0e2e1c10c82111d4216942f0858f00f616ec109834b05021c3c30f85a10fca4cdc13293b6842706c4109430b81c231840a483e1061602f4735820d24823a82220cc61095106d60a080f709763a4c25e84b7092e03846308183030a34b4747928b088206d46b784a9a1a21ef47a941b59d3a0fb402484a9036a1ea2254ce9d07da48a2220c287170d101620283de81ef0384093814905c9038607f8de9030634b407b8d6f0046050474e80c300e6038474c855b07ee110424b9228888304ac429854f0a1215420a0c14105cb06c45ed414182823a3c8288ceb095e37a40c38e9e828306140c98de9246a3a7a09fcc61028204fc09981391d3a3a1c6d58d6f21a203dc892830d06061afc254858e81b740ac31180da80bb304402e8c1105c910ce7878b00869f167c67a427d869e009411d915d077a196c13e85930a1e17641228fa10dca10cc2188fc9106e0724220872b836e005237fc55b1d6915662ac85571d5911067d08bef016e144c1de928b084e09247cb8b911ad6332c71e8e131c9238b41f8820b02761102372c50b1f420d3c122915d004a3f24287851302de4e341c2854d0ec20a7235bc1b117d2156c9c945d982e64572220cc111dfd09f61a78fa104fa09121dfc27d1f410d3e1a783bd8592057c41c434f869e3e8432d8727077a1e1478143bd816e08ec88f850f069e3e8432d872702c600bc9c68785077a415422086c5077d13be32586888947192c250c7552161114649b8451128510ee034843a85e71bfc179449b88a222f2243c4a10936372a205cd2705ee33e217ec2fd0e1a128a1e6c5f71eb50dee77a840d03bf0ffc86f41cf879a17646b041c588160dea045c04d2041005e2fb812c802b13bc51d87bb1606143452686e5138a0d8c4c881cf0f762c0c37289c506c613bc51d8a4d140e0c8c15a872b160a1434576853715fe197c8d58c91110e2214441811d0f8e3e1c55987c90e562c142778a3b0f762c0c5268a0706fe1bec37289c5056a1434576853703be240c4838513002e29ec35b8487082e185c7b581c5011600523e4c6af0a263ed453d472b89de28ec1c286e5138a1cac503832306e61eec58188690eaa0cec57f851314f63edc55147bb8dca0d944e2472b89de293451d46e58e562c0c372836713211cae2778a3b26ea2c145268a070df60aec120835502b237849b2851315da2aec39546e589de28ec5268a0705764e0458286fb25a2056484a836b12124d3457685370dca1cae7008a7a8dcb0aec84a87d104fa245a277c4ef0dca0d1459a46e589de281c3728aff06b22714484872316021cac1ad89910eca144c53d8673046e244c57d862d10d620543758aa289df13bc37287630e570d644e2835d16064fd46c244ef90a60d644e2932b1602145c2e084830e0a0ae43728aff0e8a13dc576815b09de1fcc40e9225107a0c7c0f8934904022bf2253c4a700a51b961ae8b0306b2271405e86e512922c12372cb010dde0dc42898a7b0a1a2bb455d815b1c011aee14d89848d6329dc2888a7b0a1a2a0c53c881714d51a3e52689fc8c8b4f6c79045b18a1a152a12eca770df2144453d825d212d15ae53b8a79090a275a297c985092b4f6c9fa436d8a7616c20a2ca8908ba116c53640118022214c0a243079b5228ac8088a4e828b00440a2803d0ac6142414a8a4d234e0c1c24a815919020db429744959ca2381c64d818107322872183ce51099a2c6485e86ef0f75051628485510cda15ac2848589052a00440a2864f0c0e0a9c11b817522460a4487583130c890516008856b149a14242c484750a1e1ca40a281730e920ae417487f3066a242a0a2c2950e521254892817f01b605141838d890e91125633682950e520394036864504f6030c30e8649004e008c376849506122f6a322c0e500da1b545f38ba1183115ae0088a4d0a12143c2ba856300221ca46ae866d189e31f4322868f02e6))) (q (q (ReplayFast.packedGroup 6 0x3e1c38a871109ea173424492ab072624540e78261019239ca037c2bf11c20144025804d0a5a0d3c495853308320144025804d1ede12144418f8709ea01bc0ca85851a9d0afe0328069057e022c480850909d10afe15f80150a12240215fc8e10aa60194028804b009a01a4495890111f21384293850b1dba0d3c469849f205d0a060328069047b13a404542198a22012c0278219047a1d544a882810d061a6481193e30482227c1ad88ca850301444798529009e171c4b2825104c23b5c22a851311b90986027804b0b6a34942238e7684a301440258ee31aa6111c776423d80a20194031804d00ce01a411e88f311ce23b480b8bd711d223bc2ea8251097e130c47184cf090e3b7a128c05111da405c474806700d2013c5f08513184908f63b1801504a2405c0338069002a08f4028804f12be2f8422a851311b1094611e806700d2405c028804f08b62f8448a423d80ca018c033806917ae148428d823d04c2094449b87cb1285098649a87cb1281094622d85d5046908f680b89330f9624fa11ac05100963b642258d4a843314444708015042b0144026806500d213a4261804b0a4e3b7448f84cf11f1084e3a28bf28423014402786692571081629f933483e738dc6fc81871d9907be6b48c3b031a06046f741dfa2960d6c6c541d9890227640ef41c38676133c75b89d51de506ee05e842b0b1d06d632d8591047a34c20cbc6330a3229420bbc577064d0506028842107c904fe31c93f3231a4cea09ec349027a0d644e6413d8692291209dd02d10f221c443d87fd1e021dac76a410d846e0a9c08686068273448c089c64f054e4f8c0e482688223116c3308c66821f20ac78a40f797e231642eb40f59c5a37c40c38eb881cf269c19d8e2c80bb017471440e3842a086433d40e19c621d1472440cf88ba0e42063c0e30381029670b8d290306379204acdeb1b5a06546974061a1262c9c38185f680bf0f3425990b280bb0cec180830301c900d62a38052801703fc849400989721322003c2bf05d1000e0018d1d02f6000c68e8179195e018469a80511a8e013c693804d19f2019400f8ce30016347c00380091f9a461c7908d570b6a22042e488a506ca258a004c02100d20f14671804d19f20b2c40287951006013c693800b1a3e018469a82d70262000c68e80511a8e019c00485971aca169c6ab820d0b6a0fbc39885e7009200ce33a940a800f013467c804f1a4e32bc0058d1f000634740288d4700c6007c0338d3f07d20e8c00382cb017a201401987950492095c3f381e90092165c1db82b1085217ac9df8ee11a99001e0268cf9009e349c0058d1f000e3f32019c0511a8e34fc1f4804d19f204c46578061100a1e3c3ca87990fda1e0c3f387f500ba00cc6a8849f1c0a13641eb8717077100ce0288d47009a33e409880f122b6109c4ac400b84b626ca003cd3f009a33e409880f100a2351c2cb8b79021d000e0288d47009e349c0268cf9003e019c0d881330006001c68f81e71f9a09242cb8033195e32342798ce3006a34fc1d18095041a082402f8d570092109c2148d4d0016360c2ba8d50812b01446a38d3f07d201348a08cf8806b01446a3804f1a4e00242d38d57041a0fbc77f8427087500ce00180071a3e019c00f81e704c20e6c02440078006013467c813300a2351c0278d2700ca019c01a8207006634fc05284f319c626cc04a82490f2a039c0038d4c814b013c6938003009a33e4657825b13660292019c04f1a4e081c01a804d19f204cc0288d4700120fa40198caf191a096c3b889b30efe338c90181731a1100ce0198ce3000613ca019c04f1a4e013467c80511a8e0194031806700d226cc1248bfd084e174a001c0511a8e013c693804d19f20194031806700d2031c6718003191a03545f18049019e347c4d9824901ce00cc5fe40cf80a2351c0268cf900ca006c03382611726039c019c4270ba634fa001c2cb009a33e40638ce3100a1e543f387830f2200cc09980511a8e013c69380210012000c6ab80f51a3e03843b8912b1a7e033c0278d270412012400f806703d225dc1248caf25660172070c0511a8e00841f480e081eb0b2c0268cf9018e338c40287950f5e00cc09980511a8e013c693806500ce002410381c314d207640038fc1195e165c6a683e9078634fa063c2cb009a33e409980611a6a01446a3804f1a4e008403482dd1a3e03d40638caf04b629a42dc87ad07d21e0469f926d0159031e02681b1018d03d60d8804d191a031e0b88bf280c3013c0268cf90816031c07b80f500c2338a07ac113022232bc063804f009a102c693820b19f204d4032800902d634240cc80f51aaa04843cd839700923f7c2b8856d1a9a35441fb914c822705dc088c3991a3903de07b82cf19c503de16584f281c344ac69f40c7809a33e40288d47093e354424b8f44814b13cc6714061846a2eea005c40d040a0fb400582091a6a012407681f519f2127c20680ed03ea33e407892270aa616ba005c3ed041600240638d1d027200c43b887b30efe3f043ca81130eee303c0308d1f00160b2c2138229014a09245a481ef1a7e033e2cb83b88193082c17b8110812b0b4c402408785d236243659079190901de204817e8093025404380491c3e032403b8b6901ba05340e040c99ade021c0248e1f00ee02545b48dab07fa3a1c4ed878f0f36) (ReplayFast.packedGroup 6 0x23041b888f281ef000403780510096013400180f70342501c6e040f79d8e111c75f408f84820852002cf2100ce01a480b85f913c10006037800100a2012c28b874f11c10006037806700d2023c0008005202e03dc47889e11e4217e207bc08f00020014037804b00a21d3c3a38f8f019100164b6800511e50326025800300ca018c028804d00ce01a409081c10a8631a45fd84471b8206546fd4001811e00040378d5d06ce227a000c06f00021f2c0338069202e2ea407b88e311de0194028804b009a03244598705283a3f7c27388e70d6e419207bc06500a2012c3a785431fbe0482000c06700de01a480b8ba900ca000438f8fdf01ee0486025805120d6000c0268be90312111c6e040f780ca3f7c037804b0006013447381b7034a2fa40ba8173019a0d9c5b6400180de03dc00088ef0192214c45940c980ca013403382f10652047c1a08db2800301bc07b800105be173480b80c908a22582064d0170b9a0324429849b11710326025800300ca014403382f10682032207bc04b000601940288067126e238c4298341116e032619480c88003019c034901717521c8c38c804b00060144027801b0042013421280f7126e238c53b892d12661b7420a8643205a21e443893411f3608c42788001032a337a07bd01700a2013407b88d111ae0f446e0811f10a622c207bc01b0042109480b8051009a03dc472893f07a2370408f8853117103de33590170e46407c8088fd711de258435686e3103a19943c384ed12b5023e04788e1000b01bc32590b11e423f340348021078a007403281190096000c028804f0082013400280cd088e2abc6e08e751d9e398c09880f107e2035e1038776800b035c0108069078a3f3476880051cc9035e025800300ca01440338069042219a42f2833f09ca032411a8eea800b014476d804b0006013c03380690bf23bc41288004811f01bc025800306d6013c026806700d2023c7ca8887110a20f43f580d70242247c07b895d026a111c6e38e7905ee22fc10885f9047a258a09ac051009e01342318845117e08444b140f78dde20d4037804b00060dac028804f009a019c03480f7043217342fc8daf042219a42f28235088e0fdc73a84630416223409a423580a2013c0268edb1b8e39e424f849c84330144027804d07f2171c48889550a8204d46e38e7905ee22f49708381043104d6025800300a2013c020804d019a111c6e08e7508c604d478640f7907a1c6c037804b00060144027806700d216cc2fc823d046a094476d844301ee0144027801f00ce32dc0f489932682093c4de4251888e16d473c4235846a358211ec5d1108a08d62238ef082430dac7ca888b0eda220c3b488850fd6199c025800300ca014403380c9024208d44b08211068108d6025800306d60144027804d00ce01a42d985f90d4e337c14c93248243012c001836b00a2013c02686ef02421b7468d85cd0d4e171c14c839f046a062466f4235a1162552090c051009e257468a883f0b9a171c4b140d786d63e54443883d00de04844b4823501ae08f211ac06f2132258c324804f009a0c84194832d117e22a415c8de7046a4c3c49c412180de426409089610dba08f4190832906ce0cb445e889920a6229211ec6490cce346c2e6866d0d3d048648f864906d63e5444287eb110e20f403786dd0242199c68d85cd046904860378ad506d61bdc32490990b2e012c001804d046a17344368d611b5e215422381431b8e4fcc17b823d1cca462476881210fc60ee2090c79b0ef6450c090423da442449c3fb423580a2013c3538c4710961e1207bc06f1ab9032675984471d55023e47883671aba224a037c0c901ee1ca43af80c900de023c03280630382012c3a2804d09f600ea047c06f01ee03243a2806500c607043948765009e007400d804b009a00ec04781688433331c44c4115803a006c80d40f7819201bc07b875f0eca04543a2804f011d0456464875f0e8a253c032806300a2012c0e0801911e103de064806f022a03da10ac04f009619b414b41158eaa04520e7c6ef212d03de064806f0a26073c48c8745002a309407b41cf81921d8a099c15910c103de0328063009601340e080f68213186469040d78dba249a064c56700df01bc80b89150096014403780c911c2019403180670eb201a45eb80d7021209441308d43031215fc226410980ca018c033806f01921d640348bd711c2035c0d188e10a76012c028806f01922384032806300ce1d640348bd7026611146a280d7039e022c2c2818d0211073e49a85d5126d04ce028804f009608d469185b51a81035e028804f0096013455a80d70896111467840d780a2012c0268dbd089233ba064c06f019212c406b8fa31181035e026804b00da239c032801d003601a41a281690f96238c292932b1166047c1958dc50ab6139c0f640c980de032406b852900ca018c0e0847a81af0144025804d127a1f2c497853b069e047c99588ba819314d4028804b019212fc76e40c98192014402684cd098623e2064c01500a2012c25f8edd099e247a037c21911c20afc493806f019224ac3548014819301bc0328069019208f449d40c980de23840648215125d0326140806f84320afc49388e108320144027804b009a01bc47c808b099a1614495888f123e14cc36e86ef248a0d3c22688851106035c09981810fd6)) (q (ReplayFast.packedGroup 6 0x2a0c0d9827d150e1d6428a427d883214c437993bb11063e1c8d7815902b60d9c16c8a248367031453b8a830dba06cc7828a868367214c7f284190a62121454186f30dba27f41c28a2502b6184c8d7403f868a1cbc138827d007e1734140827d007e2a0c2e885d514fa06cc540403f95061bbc1b887eb27e626d41518a830dde1cbc5408f671242221c5428815007e14ba151ca830dde1cbc1a282710fd64fcc4da81b314fa3454190835b1b122614146c17d0c0d0a0689d8a7e84fb2a0c3778371110a3d943338a6a84d70d644da41b38366075e1ae8a8483671cbc1a281d714fe0dc439988830a2206cc00a41d7a79e1c2413841b38f9e3e1c28680c513ae1ae41be90c281cf25ec0eb8996818b2bd40628015036628e41ae826a818b06cc51c80c506b6263a062c0c515f2154c0db872304fa181c311843702f614543aa8b4d10a6039a13ec0c515f206dc3398723036628e457982a317ea158441588290ffa20543f5835d15ee439c209827d140a0a042ff8aa105321984227831884fb06cc51c862d15de0d644e180cd846e0332062c1b314720d7457b8511018a00520a9cc9d02a64fda0d9caf503662bdc13e8015051a2be4062c51301890a3657a827d002a06dc5268a0506520dcc1c2937516ce0cec0b78e2084fb06cc135c51115ed0836288801483670ce45268a0506e60ca412081b315ba4d5c9ba8af904fa2bbc3288af3051a071e33682bb017a293412087270c9e15cc15386072592421c02c91230b1e2f1c14841b38dba23ec47f84970de60ac457c826b140a213419483751ee60ce47d4811f235a0aec442888909a2134c7f987c710121fac3d2815905fe0ccc15982cd041a071c35c81b30ece12943bd915885631ba41b3898f070a422419c42338c6e1b749f483d1107608cc428839725ed031653c81b7018a2a82151c45b15410a062e685d522762bc2135c72904d6293451c427d86ee1ca419c82a314720a0413e42a386722744146c367131d0a061b08af684fb263c1da8f4b01164ca42e683bb14f2190c31f8f1b15e60a641188bb10fe61bec502426b86ba2bda130c5f70bc106ee2bf85770079000600081ba836b00040da4177800205da128c00104f900f6000803c835f00040d7401180020042127c0010841054e0008152848f000435e423d8002320a11ac00108d908c600082a2843300046664215800219fa109c00104d50846000889c841700043ce4207800226820fcc00112d5078600086c6834b0004123413580020782098c0011251048600082c4822b000449140f78002246a078c001122d035e000890e819b000448940c980022432047c0011215022e000865280ff0004215406f80022412034c0011091019e00088f680cb00042cc40638002237a02cc0011169015600088ac805f00040174051800201fa027d0bb24b901361cd804b964a3a52020c5590dfe3aba010c0211d92156c76140218aae399a00fcdcd1b42156c6e3401d842600ea002c66b0b21000e32f8b2a8003000c47c801f000a0004025804d004200740258001003e0014028804d0986160c03640218b0215bc0454003803e0014000804b009a0084002804b009a01b400188e10a72007c00085830b0e01440268ef3269e3b92010c56f0039007e0028065000245bc025804d00da000c00f850d2201007e00280030e5e012c02684b11a0d001600284fb000a000c39780010aca1532002c159000605bc00f8377009a012c001800108a6014402084c300421be429e8005053a1cd42bd88890dfa24f2020c003000215d402085370a5624f2020c4cd0006000422980410aba20947808739215e250a020c0010aea0052010c0030002114c49685370e7220940108f99125d0086000804b009a15ec14e401f8002018c03485090037142c23c40058df2210a001c92b202e00140008065009601340338069003e000c2b785870b0217ec995801a8007000c00fc75900021a5c34e806500c6013c025804d00ce007c0e0828d0e8a0e1c00dc3410035007e03281c4803707e448f4005803624ac002802110a6405c028804d25c60d7451f88af118e047c6e083d111c100762b88bf28037007449540038002018c034847e80030194031806f00060104000801f11e50006470806f00060104000804b00a215343a740018a16000448c801b0082235461283908037010403780011232016400d86390cbe01940318051009e019c03488e708ba39e476d808f053219f44278f01235622cc02a8efd1f9623a2047c65f009e012c797828d11d20dac39985b522c9006e037804100350166020806f0002246403180670562012414d801b112501060008003123200844958509120218dc3ef88e080431444493401f83820482001c00100de000c00ec00500ca018c025804d03820a7408a8bf2803712c409040038006010400280c88007007400d801f004223ac00192e300a5000e80b88e90042007c00d801d11d623bc2ea806700d217ec028804f009601340018cdf00b2068c471854519b90166028804f009a3b9c73d849f19bd0106028804b0e9d00161c28059162e18aa000c00101ee0014047835d1181001607b800100de0194028804f00820074025804d000623c432590b11e4204647e680051b763b1c7378ebf1aea398406683eb01e204c406b400591e2001432580590d12) (q (ReplayFast.packedGroup 6 0x1efc18b83c922720ec2090c0670e161c8409081e1063a1b9c18b8efd2389072e02e81b3012608cc0e54247857202f4892877d061a0ba2119c6990cb20ae484387f30a1a02f434b87550e42075c11982ed0c0e13742a980b5016205ec13282470612120c033854b044601346888d8b13ae0312123d0271fd908ce0be8d7683af0a346c441cb80ba024c0d987550d2e1a640eb8247039507f60ba86068397154c52681cb0466154c286854b04d5072e385825d00fa17bc20181cb098e02c436b806703fa0c7212ec50d0a9a1c2c26184c50a261b5c18e825d062d091e34c86970eaa154c32c8721087e4764869820b0a1a091c0bf851301621534526826b0e16130c26288fd075a08e4212859084d7154c111804d1a720d646c5425d905e1c2c9cc4247846e0fd2026c04d1c95075e991850d00ba06cc34c80930aa6075c61881a721d5075e0d9805d0d321a5c3aa85530a9a012e020824703ae0e7402542479a260e5c70e85551c31075e2ad8557072e3a5a020c0411c4e38942aa8e28836701740d9840d1ab906ce2a982a70366144c23c92ea83674fd403a82af016a36fa049c1d70e5e017412381b30a1a0a9c33690e7227208dc04984dc848f181c153866d0712448c87541d78a1a01740eb8755169a0cec153860702f62f6a0ebc55303ae433c4e8833b135615345e081b71c5208ce0bd860683af433c0d9866d054e181c96582ef22464f8a0d9c2bb054e13720d6c70b0f79017628680c5035a290411d851f0aa61c843a0805d02de05ec9688355157a272436582c122362fbc4c18a0d048e0c8c3ea8ae480bb06b452087410a3e154c453823b03664b441aa89c905822834191805c8367144c01f84170a3e05642788f9b104a3c5455341ad954e144c01f812902733c6478a41338a2600fe09c88850fd604cc4fe803f150a04540318675150618b43228a7c8273018c08a8a870cbe46544fe8133826604d608a81b2807f06b408a8a87007e28943478115150e00fc512806323561bec15d8637150635c41b381d6822b045409c89b4822b04d41198757022904e609a82330eae2a1409c813504661d5c542835d06ce0f64512423381c204d403186750d621d9209ac23304ba04d4429833b27ea04e4542423384ba018c54180e100a608cc00a8d8f1d6e0cb419489b513fa4fd47d28cf7150908ce541885313fa0ca403180e114ee014c33a89fd023e36cc593803c826b2a0c0708a7700c63f9453f8a6b026a08cc542425d80c62a0c33a89850d76012442989fd25f20ca41ad8a25070a0dcc75340e181c2005412e8a850eae4b8a12eccf701c24d4400a41d794fa27444c240e180c6154c33a81b714d611dc22d852903ae09741358e4501c20dbc1b9868f144909ae031867508ee19cc13593b1070e29340628a2506de056c6f9903321ce0d6c4c2426ba4fe2a0c031867513fa429c1b983291d46470c757425d9506154c4298e4913fa49fc19490a71d65075e2a98a850a2a19cc8d18139870a33da09aca8300c629fc2ea80530cea29ac64a8507002a11dc22d8d8f1dd5018e09a81d7150a09f409a8a7704ba0314242871d03ae2a1409c89b500c629fc2c68a8104d627f454182b50dc20bca12ec1d7150a04e44da81351502097454385070eaa09ac00a89fd06460cec15f425d83ae2a1409a825c83af04e40d6c365136904e60d68a2503ae143409c426b8eaa214a0d6d365027304e49668139026a29dc062806314fe097454289bb110a1fac52689fd035a2a0a09cc135144a04e42b58a86827302f4540835d12922a1209ac139150204d4512803f150e128c0eb413580c629fc541813915024dd45438663026a1d6c5428a4d13fa465456981ad8dba0ca48cd8367107e17344c283b514f904d65418a8102724dd4543806314fe198c12082bb0de2005409a870b13fa0dd41949195110a1fac41f8a7d0c921a24209835502b214042958f6b018904d600a8a8302724dd4543806314fe198c15d80bd0c361b04247848d018a183444287eb0482018c53f8a8126ae29340b189fd026a0ca441f8a7c82732a044da8139150e1c0c1358a2505463e3a09cc9b5150219b40318a7f027227f41b28a850c9606b42778a830dc2466c2e685d114fa413405786a306c6374a0d6c72f04e104e601f8133949a2892031ca8100c606b4543803f144a09040998707136a19a41b28a85279e13bc14082a71ef631ac09c82c6835b26d408a894906b21b149c08a24826726d40998a870e0206b453e93cf022906b60998a870e0206b44da8a8313fa0c942c58a770dc20a8c19d82b1002a0afe26f8d8f1d6d0ac6a0e8083018906b61408133035a2a1a151c75502290a064c28363136904ce4da825d022b0d9454240639502018c5428115026609f612e8a868267018c2518a84822b018c542864b022a128454341158e0e018c54280bd007e0ddc51282bb0c361d6c3608483022a005409980c4836700fc543406399ee02f40d987070eea29f431e8a830dba0aec30d86c1090603140318a870e3e005428f885c80c71c1c05e82bb0d82031430d848300c61bbc29b93571e9205641b5873511063e1c26a84f4836706cc13e8a87007e28941b391f284fb02f438081b3283a00546c784df0e4a29dc292827d0b8212448d8427d94ee27f400b811f06e636dc36d8dc8836729ac53b80c50e52) (ReplayFast.packedGroup 6 0x13c3ac80b5148628f44f98a410c5a21ac40a86eb145902d602787570ce61c8c522836712fa03341a440878ad2158c0d7407f802a3c54516404f9486013c03f80b5010e214c088850913f20ca424b8a5924fe42ac26790a71d6d04464fc811f092e044452c8543035e42148598a3f146a10041b64111892e133c0db8e4d2166368205ac07f092e14342888549148601fc24b88530a22137c00a84cf053e070c77991a9032d013e027807f0e52021c05a8a3310a627dc24b86732302150c380811f0a760a846e88ee509c6050205ac04f00fe28cc42989f7092e109c5808455023e06dc5178d0322de04ac6d0404f8e5228b4043807f009e02d400a849710a619cc8c085430e0228fc1e88ee507c610048a991551e1d02d629d807e809f1b74267804e810f021c529807f14ca14c424b8427060d021e52280c500fe1b748b8407f946e411c28b808700fe02d45228043235200544be8a2d1482043e0db8110816b01fc52280b1808625f41b189ac80ff01fc043d2e3146d01fe03f8b01149e1de48238a531466145c9ad882680ff214c339807f0e06411c3a6851706d6005485c887d0eda21ec3b588770fd61b742138f15036e27c42b083290566114c0fb92dd073d01fe36e885313ea292485c88770fd6362c872405da6e22102027c521201d010e02186590a22017433a803b0ec642c201dc043009e1b2c01d81e322e60bb40be89e28077010c32c803b009e1c1405a8511002a017428987030d62117426f90b10e761cfc3658675015607942f9823721ce0a3c98482a51df6021c1749155214e12043cb807e810f045c11884770821013e339803b00ba19d439080430a26196402780b521d217cc288850d0f7a08dc2c883af21d209fc3f9867508ee021c21280b104da4cac11884a7096a104205ac00f046e09a471d821f0155021e3de8237106501fe60f8e46809f010c39080b50f7a1fcc15c803b00ba19d432c804f010e17cc289851108ee01fc858810f022604bc7228b451dd904be3a29225063d044e286851118aa0052087c7f31fbe43b205ac65900ba19d4021803b009e144c288847700fe005405e850d26de42c46548c6b016a470c13d8601021e2fbc7ef90ad00f64e640898dff1b8a06546a441138a5236546e181991bf9043e33a847702fe43445e940b598d60a94312862f204e0a5a043c0bd076a0794783822d04cd01fe28880150a26051402e404f80ba19d4027825f237a448c5c2404f808605f405880b5014200ec28880150a26017433a82ed043203f436b82b922aa013c1d983b500fe0a645fc81f50ce6439c20983ab098e1ac431c845d085a1fec42b87970bfd01fe32c926a8077010c289805d0cea1c04337803b2662172c92984031e964b04958942126d500ee03f866f0e0219640218511002a1434289805d0cea1c8411b80cd0ce208040ff810f06f609e4089826f010e04bc011809b00762fbc645814588ba00fa01dc7b90e0205fc16d8b41096e00ea097c0bd005e1f7488d80fa810f19d4288851306f60a640fd87b90a2e1c0405e872100560ebc1d582db0c16021c83885cd081e4cdc09785fd098d04be28880150d62117450d88570ed62d8c2b04113816205f48de821901fa0eac8aa9070821f19c411b807f0cb243b4134925f12f101fe33787010cb2010c28880bd0a1a4dbc858851300ba19d439091c3046e033433883870d56043c0ff8277050e43b405a80b102f6076408990df075601fc000874300d9044e28880150a2619d42df906f081e4cdc8aa8f230d6211745b8410f8cde1c0499881cb0b9502a618287d280871964087811303d619bc2ca85b3270e0cec288801504a208ec1de850d00ba19d439081fd0a2e36640ac816302de05d40b98abd04de0a641bd822503a60e1484a8245039a00bc7e4854909320e9c82683a1128a318c2e685ed054a07c461a812f0466010c054881d03c2051413140a9902a086c2ff80a9036e388a119c33b1346116c13141fd821e3e8c08941eb821e044c11d865903fa07ac13741fd821e044c9c0810f02264e1c007823b0cb21c8436286d70e5a07f421e8175157a19cc59941fd82262d9c08741eb82ea2d9a0f0c4f1082e00fa089c5110225075e34083970c09044e02e86750ec6017408781130cbe09443908b3d1f9e00540ba836b157a0a6454c8887102a4ff401f413f8ede13c2089c1d70226043c128805d139e2a1c5098b0f16421bd42ee813f1559075e526810f821e06ce28680c4821f017432c820d0a2600fc20b845d03ae19840d9810e83af28b4094c45d0a3e3e6478c812881f703ec082817e83971f0c99b8b2f080608c413441b3902a1fe431c842d0cfa028414c90ec8227017433a864480bb144402e4093a16a13d202ec01500ba19b404940a39a0645ba049c0a300ba2244051805d0aa61d549c6809300fa01d415684792735024e02e809301461d542a987210366044c15382f92735044e9c687550cb21c8411b90e7054e09a49cd80db015e044c9f1904d03d60c140eb41b38c0e0172090d11b1b1a4e6a051c09300ba154c32c81b30eaa1a640e584df215a4adc0a581510e161fcc0ab8121014607f40bf412184720b0c9a58268814702c405b84df0e1642ec3908067024200ac0f086c50a1a08cc92983db075647145d380a28467153426541e18cb21c842c7831d0dce))))) (q (q (q (ReplayFast.packedGroup 6 0x4a9c33686a127ba217c148400f807201c45ed800f0d1a019c04782dd013902a60fd81ae813b2f6c15d82cb00920e6c1c68d6b1a3a38dc8288da1100a1e543c1809d199605d47f9409d81962eca047c68d00ce00e40388bdb081a4dd400782bb05da449410584750a9e0a72038c039057601c4239821503fa053c1aa93f702a6386a038c0eb22de3c941044039a6ea003c01c856f0b621d7a01cc08f0d221a7400780390fd244940eb8067a0561a2201cc09d08ea11cc0fd846f011e1a4434b869d0d0e4dd400782bb017a3fcc82f92a726ca0a5401c82ed259616ac055908f02e24e24038834d052100e6047809d057611d423981fb26ea3fcc82f92a7040e4d9400782950d2e1a7416582dd0072019c340839b0196346204ed3750ebe144c52693b2811f1a5c34393750576161c0bc812105d1019e4ff8bad080e1a040f6821707f6303a016c01110e5003e15d9381001e0aec12081c706a9003e15d824106aa3d2408b8207017a1c9c007847508e200b43e685010a9a126404e84c3091a0c3c794402d8482003c23a847123520aec1aa81670a29003e08b82bb005a019c007808f05ce02ac983822f27c1023e0168067001e0aec1208355022e4a9c33691a905760d5405e80af13da0a440fe8167011d019e8d482bb04820d5408b80bd0e4e06b431880a9011e076c033408f846a023c28a40a98e4e06b415d83551e9202a40e8806782c6019a007c7270482182415d83550cda164495381090422003c055402d8e4e0904348869d0d0e0aec1aa8f49022e1b54016808f04220a42016c6870d22026c3e686970fde140423c809d074e01f40b9802d21b60bb2038cb95044e01c44c98895071a062a0a7c16b101e089c174411784820aec1aa814f00f2081c3938a4d0156003c08b81c90cda01cc03d82e902924a9c1488609072a216426141c98cda4f54953869b0521003e52682bb06aa3d2413b81c9001e4c640e381e8829f01cc03d82bb017a1c9c343869d0d2208240a781fb05da09041aa809b01860a440e4800f00ce4372104c1170fd1081e15d820905d2055c1768227040d08260a88207057608440a882090cda090414892a71fe50846110821d05cd082610881fd84561ad20fdc335066e01420fbce71122107d610b82091cfd07ae43b888520fd079612186d905120a4a0f0c4fb1bea202a0ecc2451bed029e11b826d0c3a029a0cccdb3033237c20e6c0fd05da0ae492e40058e460012010c0211c66253471a41cb87ca2d3a0d5c0110b11033633580cc80d31c2c034403d8eb206ea008c08710ca00440d58511164500460d58567010e15a42b1803d00220d745268a4680231c7c00841c38a1203120d5c509018a144428780870a2e06ac0dac1b50dde2c7a0dad2ed11063e1c0f0815b149a29120d5c50f0a2e06a61bb8a31103e00fc7da86430d5e1acc87041978b9649542e240e781ce25f20c4c0bd061236220bec6930f09044e392811282ef1b3c0da40618e4601820a1c57f02ed03c607882508283053c6bb413f991205fa099c2c9212504be36b86cb12a6226a003d0d1000e424a08dc3ff07bd045689290d1035a3d4a087c30f21a103a611485a7253244aa071c675007903369c0864d042502ee30d87bd071102d632e918e812732ec65781891995020e249802e80ff1b3420d8241167219b41c0841f02be4ef401740578a625052027c057018a013c041875b002a147c03f4083818a015c027875b002a02f44a480830a3e06dc59088211f361e9c3b688251f2215846888453149a26dc509815906520dcc1e081ab053202ec12080bd129226dc3ad864b0e4219b4148809b02e64e6c07487e90f6e271c033860a8107015c027875b002a0314041881f06ee183a041c0c500ae14dc03fc51303c205644db404f809e015c03f9375163901fe0278b1900ae0aec062872f255a1bbc8418645092a220c58489951f0e19043cf85cf1622144c01f841704824d5c0ac84f50126120c383861a80af013c02b807f0086020c4cd8363139d020e52680c50a22005428e89bf067613bc209804300fe1c742a68c6d010626e44b889a50cce427c441888b0eda0f0412c833c810714740218363132e25ec4c586e1056a0dd40418ccf0cce3244307898d099a046c3ff84c30a260f2c8ce803e80ff013c02b87551e3d015e4e4804306c62652027c043009e01fc02b8014809f013c06286750c8a264c587813316161bbc14d863b041a147422e8002809f013c106407f8eae3c7a027c04f0aa6165c33a805713361d8c1b1829b0092273c2fa82bb149a274c983817316960b9a02bc0c500ae105c22e8fa316ce145c0ac813e80af19cc08a865704264e02027c0c5009e197c02b860d0bba221c40a91790265013e06280570dbe013c0994057932e04cc29b829b0c6a293496f800308ae2aa2027c5370b5a177431a858b0cbe4f2c0d4859b1626221c1f98143106a205430b84d70b3a19e402b80e3102211841258897243500ee03f8a45007603342948a2c8077013c3aa80b5084e11dc0fb803b2656033452189f3036e0ca472293ff1d5d00ee03f8a45009e1d54520803b0a2e03344be810f145900ee33a80b5009e00ec3b2407f948642e443d876b016a01fa089c48b02ca0002088d0732171033600a80b5809e1d5c05a932b0a8615145218a45146e031463b8a2c816b) (ReplayFast.packedGroup 6 0x4d941b2836712e200240b3813109f2142c284872706ca188c01f8015019e2722004c10d0012095400a80b51586043400a852b016b043400a80b501c20d241ae81b9027621d401f8a43011605dc69541b986ba0954523413b80120312086c0b5001209541ae850f007e081452186431a56291a05ac35d1b520e2c1c6836b01c209541a492e5046e1fcc09d80b51e363e7c0249161007e065451f8f8b03a61c5c1bb8b0e816b0dcc97282a70462043431b81dd016a24840dc840313f504ee1bb8a66821b0ddc531400986ba04ec6d4838b071a0dac39280e104aa0d2405e835d25ca002451f810d06ee08545318637016904ee85480e104aa0d241ae8a470276142400a413b8dde1b74516813b0a4e00fc870808b02ef18f451e40af8e4a1fcc0574055891e01540bb425586ba09f4070938d21f609541ae827f007e143c00a845b145909561a4835d04fe00fc070808b1b460d7413f803f0c6e4f5c43c88150fa20a6451686610cf9067e12a819e821f449420484b7021d0a3e6a8855b1a990a3620b93b883b300f442980872089066e82f918520b9054e84489e303b1029605281531baa02940a9819b1a190a26140803d1f1d0a06365938084ff0d7401d427d807600fa078c3bf01e106660cc8eb884f30b041a8422b881e055c02840838e4a020c00041e19b0a25fc1b3822a8087010c0f0413f808604fa09ec043027909de021833084eb010c6d3427180860f52137c04314a909b60218d9084d7010c5464269808626ba069c04301a5099e0218b5484cb010c500426380862e6212fc043133d097602189e884b3010c889424d80861d7a125c04311b5091602189f88473010c50b423580862a72119c04315ad08b60218b228457010c52c42298086287a10fc04316d508760218ac68437010c56d4213808626a2108c0430a2908360218a728417010c4c0420780862c7a100c043142107ce0218b0c83b7010c58d41c980862c520dac043139906ce0218998835b010c522418780861bb2065ca95035a061c06541ad99720604660419f81a240020c9c1f30be2064c0cf8de2832b010c0ed4135a056499c23b813504861c943e64135a056499c23b854d04861a440024129807a4b8a08bc043042502ae055826681cf1c8c036812311421cfc3f040e180860722058c0430e91018e0218ae880bb010c555404f8bee4c0a021c04f0162018c02189950402128c4b8404f8a26083402e806300861434062804f025225f202ec05d01c202c202ec06300ba010c4c640b180ba010c031898d0a22005408b8345036602c403180430e420dc4307881f032a144c09a80e727d6120c0d6419580c6086a08bc063008606d44be40b18422018e03180b106b6143410540b180ba02c4286804f06b628da058c50d009e0d6c289803b01c1018e031835b0a1a013c0584063841a1434062851d009e045c02e87210a26018c20b8647040e0d6c51b8a4306ee183c416881f110a222c7da87c70fd61db433684830d5e1ae40d689f306520acc17d85cd03e2432c51f93ab049a0f0208bc511002a144c067803e80d30aec05e817902de01a408b405d841a0654289805d092e010c01f821d06b6452a10ec50d04161434027803a80bb06cc02e803e832b0834021850d032a013c4cb835b1485065637c84cf212d06160ca81848437010c100897080070e6c001421995722ac210bc36f06e600ec4f7421586ee0dbc533406fa76a059c27c806e80cb02f4844806525a1084e33a81da8423010c4cd420b809e291a103c35b036a290205ac6f1016908061ac81b506c6010c4be419d8e3a06720ffc66d0b8502a613a80a924cd02d62ea80b4815707f405541dd8b9a17540dc41bba7aa462c0ff83da836b1434027400985720f1c77e8201001203620d4c1a90ace01220d4c1bb03ba081c0e181a90aee01220d4c0490a121444287857f035e06a459183d5036906a6284850f0cea018c0d486dd205a21c478086dd22e22bac7b9908283532c847b981a8841314dc0d44207892e144428781dd0aa601242bf857b0aee06bc385820718ae3a5c74d83f7038608245568a871646148c3218f57090612240d684c5244e3d4c6b64209835206d2103c509040b03140f2c5350a6e2ab20f0c205158214dc56d41bb837601220eec03d0091076e3ae803d0ec9002e0059223035d07462e685dd076a28220e4cd0b06ba3b4a0e3c2bd25a6077417382210155067615b8379090a184402b84850c250656190839919d906460b58116831f19cc7b0418da656138a0c2cced071e3a020a9c18f030a33f20a7c12119fe37bc0c88dd68243048468781871a6504860c1819d1c51045e15d900c81d737bc69981951b61004e00987668197063465a40af811a091a054c66d03c9027620e8504811f1a0c345859080cf023c15d800f00ce32741aa8c9d23521c9c0d580150bbe0784644408f80ce0aec0078c9d06aa1a9c0b982e913ce023a033c06705760904864407184f629ba033c2bb27020aec7f98a6f001e01c40d594310576019c174407185760ba40388727017a09ec2568ceb053901c615d82e903fa01c4047ca4d24b901c615d82e9001e06ac5bd806799d609ec14e400f85761c9c1038039235201c400780ed048220341aa817305d2019c23980a880cf14042188514801f00e415d800f27ee0d540b982ed27ee)) (q (ReplayFast.packedGroup 6 0x5940bf82970171014631081db09be151c245862f0a0a05cc8d181a50e0642ec91b80ad04de0654028905b0296132c21c848b0e061c8c09e80bd01fa16a415087e4815b137c0ed8273234502ae0ed8fad09bd029e30f80df00b1024e382820a80bf1b14160805e80cb09345054059a05609e2007c1fd0065000e00192d10476003c0c2860303a606440e3806500cd003e055800f016e00fa007c23b00063d241de809325160b2c1248345001e045c0bb87d90f061f5c3c980ab25a2029c13d8059149a0642053c1410092029c65988051975024e00182cb04920d14007811702ee1f643c180ab25a2058c15d934d04763d241de823d02d605c4526878900b209ec5ed40599ac602b4049400f80064b440b1934d001e08f40b8823e801f000c00789d104763d249688727149a06a4110823f052e071c8aa805905c202ec89185bd023102ae213800325a20aec9a68a4d0322033c11f80ab03c608440b980e324ba1fa2067c00302ea4b42001c23b0006033c0e9806f01aa409c00240d5800601bc0d4816880df01bc050c009040d01be050809f0dde034c001825104761c9c0d481dd047e29344df837700de14dc39a8885040206d43e387eb15661c4c0f885cd0522036c14b406f800601bc06240a1813e1bbc001806f0556034c81688770fd621e43fc823f149a02844df87130b9a0a5c229913d0189027e004822c80070ab41b28a4d040e07240018509055a1b844df80d5137e072400182ad0386178c2ee86ef0dc2154c1248537279622143e087c70fd61c5410082b506fe43f417d809f05d6135c08e8813244e1ec41e982d481ab0354368837f047107260c2822c800709441088185276a059c99f81310d8a1b2c160836b0a2e00540e4821f046a08a432f863908ba1bec0018a9a839308b401f85a3110e20548ba917903e617342ea865527a20722156c00903690aae128803e81ab197c29b8d1a81a3034406a8cca808f011c0228da485530e241898118854f10341ef4261a44a0982152c6150e6d01be0e9806f045d0a8e08b885285431c8c1104119a7da04620c2c6750309019e0338118819f033c08c402d805a0462034c069023101fe03f8118852f0ea408c400f801e0462047c08f023100160028118813b027408c40cd819a046214ac4c1023105f60be811881b7036c08c4293863604620ffc1ff0231040e0818118851f357408c427f993a046213ec2e3023109e6674811884ef1f3408c426b8cea09aa137cb3f023109a6668811884b719d453842558d9a0462129d0250231091e9df8118847f181c08c423790e60462118c71f023108be344811884574e3408c42278cea4be2111c627023108863118118842b3fb408c420f90fe0462105cfb1023108261558118840b1a6408c41f78d2e04620f2c69502310786349811883bf1a2c08c41dd8cda04620edc66b0231074e3278118838b193408c41b98c9204620dbc6750be906a61538118834f1a7408c41a1855204620cfc6a5023106563518118831f1a7c08c418b8d4e04620c2c1951e3d05de0048368827708fc09d41358ade04d20b4c385031d054e117822a8293069c1c4412f824a04ba09dc0252779046600481da821b077c00a41058c0a0b3c5d640fb85760b9a07bc20f033d00de01b81f681e30a3c68e40ed850e2982057c45d08b60832054c0ed1ab1029e0688bc4814b3b346aa81a11ba101de12989b2807301dc01c80a5071a01240ca860706e600244bd835b048902960c2807714de0cea03bca4d030a01dc19b80a7016101de0528039030a01dc13c80af02fe02a41c680f1198502be0528039030a05fc0a08009071a082c1a38dd480ef01dc0528039251e0e3402480f700720e34057804881ef302412480b1017a06a412687050b82062c08284ff281102be0ca860700120dbc1054077814a00e40c28149071a01246048077015e0cec1a189e3149a02c2057c195030a052405e80af001e3d246bc917701ee091a057c18501f6065407f81491e5202bc0b482431f5d03ee0a4822124e901de01c838d014a37541a38c09198600240c28077218e05fc0a082dd041603c612d8e0a80ef052419d807702fe0c3407d81188153089c68b40a5871e00e6078839b035203c401c8185036e097c0a98268807303c40c2810d009200e40ca86971d1206a40528e8b0ab60052052c22f246e08aa01cc10d01e2012401c81951afe35e47a481a9036e078201cc10d0092002462680bd032a00e409d8e8b015211cc0528156815304340248195007204ec7458009030a02a40d4815784da0052054c195189a02f405281d908ea15bc284822d03f63a34137853304ed02960ca86870d22093438191a301521aac052413b830a055c0e2410d873603c670b8e37032a181c6628257016b06cc004c0b500120312034c067032226da004c10d01e201a400483670512266a078c0f1016a0312078c0f1021b01a4287820881e301a400480b506ca03c406289cf0a1e4b444e88a87161e05640f292d681e301a4144800880d302d41088009021a03c4004810d26ea043400a824d016a00241b3813b00ce01a485682230a96452c779413b816a031400a813b06ce266c28e805b132904ee1b38996821b00241b2836704a225c2078c0f12111033e1578ff8816b033c05a8365139e00240b38b66819f4d9400440b58012) (ReplayFast.packedGroup 6 0xae00481c880431424138401d804249c4010801d00d600ac0298157022e3baa00ec01d018900860e1801d80d600fc01d801d00c60084103406b807e01ac284801b007501ae0358547042101ae08b904680ab01340588a4d067626fc02a806d04be0934035406d80aa02c452689bf067601b40af81af0286021c7ad816080db29347f982c900b706bc0438f5b03dd01560588a4d137e0cec02a8ee91fe60b24849857f010e066202ac0dd016229344df833b009a0934618927f038236cc0a6816f1ae645740768a6103ce39b413d804900ee3972028cbdf04c603aa026c0b1030a001400080cd0421012e0dc8a5c80831c8c33985da807b02bc1354019a15a142c00a801908aa00fa01ac24d031d0066015850b0a2e0054266803d003229d40888ad880332aa42669419007a00ac00a850b0a2e00d427d86dd0dde42040f5855f0fd601043218d2b06d600646564041919a233c234403d8056005411981cf043500d612d845d08b62a3c02d820c8057142c00081450029009e0ee81a902920852012c0a516be34f40d18dba804717341da8266803b00240118509000a061401e8853003a0912011c027018a002400a802b004e008c10085c1003a076c0ad805d004a00fc1c3932b027615241ad8055036500ae0158022805b0d640da402b868a04f2013c00100321cac00a829f006a151c004826d1c9a3fa477582a304c9008e00481ad070a008c5268a6f0425009609c828c8047000c1b181b2804314c40ad84850de60adc0ce811f06f20d7c3e2880705f90076050801b06ba031400e803d03b2017420c836b00c61bcc02b881b0f8e20244298201056e43f40ce870d106100761ae801b002a0314031851902ae014c08b9390803704a4062801b002a116c28f815b0ede4ad200dc00900b90066126811700010016144800502f2001401e8569005a15f404986cb201a0a3c0584017831202c2002c011046200f40008093035e42cc002801701f2502414e4017807a024c0d78005046242cc0ec806d02a209ec13484e4800b08c401e8093035e42cc84281d9000a01b413d8c4f0aea040a002c231007a024c0d790b3046e1b2c6278c7d24ba0ba44df90490c090006284800109f6000400290e31e3e0016000854700a2006c3a28015000a005c8918039166244940bf4005803600043a2854700321c8c93f801d01ba496481382210382009404b807b029a023c00283dd037207845c190df03d2080c6da813c803b000400d80150e8a1cf42a380510e4600e468286d3017a04f200dc1db0e46006c3a6938f0d9600740bc8293201a02c200ec01503b64e3c0008547002e1194656401b8a160024000854702ae005400c805109d63adc701801d014605e40bd801b1dd60bd46bd8cd9046a0834125827b1822116419784da803b0054000854700a2005c9cf885308c9006e051817902f63bac6bd8cd908be1e8200cc01910a6000400a801b002e3c9427b87508037000400c87450036142c09a87050a8e01440ed8723167204ec00e80c3204e009c002808f236206e40e581fb027900760ed820901821d4486984910105006e2a380970506030c06c8750803300042a391a10e4600549888f25002e030c891802309ee0b4439e8cb0802f000400e80190002151c02880410002151c39187470e8a0c4c00b804d0041006600085470e460064015849100f2012c093812d061e01ec039801b004101e600e80008033000400e800100961d142a381db00f20f9400c804d8002151c429850b1a0604aa025c0010a8e014402040198002151c028804b05021d1c00c404b8002151c02887230096005c1f081d5003213dc18740199592365400c8d8a809700042a38051004201065648039801209b2010c187037200042a3912503b61c8c3a2819f09f2142c048817e80034cac0ed80210002012c00a80510e4601344c493af137e0cec30f803900820a2c090404d83b60084000804b0a160054028804d00da41440958d030bbe010407389be809b0084000801500a2013203cc701032d013623281db0096448c065827b187e0a14391804d0d921d2c27e808f0cee01e498880c30102095c8c94079872e07ba026c1db009609ec282902700b240ac3a8873f008207e44df404ba3463be40728465024500e66f68dd70aae37ba000c0210262000436b8179027a4cac80640018042093c3918505084605e401c8001027900e63658705201a04f2010c1db00963be41078753050205bc00a80510a1605d410b8039034e0082025c16f00a2012c03c81db02ce1c8c055874b0a020054110817d016e0a1413b810d0172149402640b98012018a05bc10d03d902ae02880790e7e005434285de80f30634025c05101de012c039932b1e51012e025805101de03fc0ed91a309164dcc1c3812500f601e421181bb205101e602880ef01fe076c8d18387024a01e47d1804b19d6122c391811526e61c0c110813d017a044c52e83a5048d012e0ed91a300a203bc6758fad0f56005410281f70095014605584df246e01440a992b7029605542a380b7275e409c03640b7840a077c245854703b6468c38180b7000a0a140eb40b783f202b60b3813c80a302b4280872309be1c0c02880ad091642ec002816702e606e40e987e5039a04f2056d0ad03b6014411184df0916151c91b8989275e2b44813806d1ea6))) (q (q (ReplayFast.packedGroup 5 0x9c5f9401b802e0034392800f02ce140c11080b0800b0034056843f001a005c28580a30a2e003c09e800300aa293453089bf06d6006c0024017801a005c0b78023004a04c409e402582f20324046900c8047000400b90ad049a005410c8024802f00040068725049a003c00b85e9053a008c0b384ff004e042c05e80b0804700041268017053a003400a850b0046340c0a585de80470004006824d002a00a4054850b002e0a742f4800f0046141430f86250056177c23c807d1efe03d40178315070207e401380b0805f00043da89be8057000495b90f3006900a6000824d002e0a740078029029609a4274402980020034285824d002e0a742f4800f002a177c68180230a0a0274317807505523dfc03380f504a626fa011c7250d861b24245877c802f00040068725049a003c00a802304f6016400b80650a0a1b0c364848b0432013c012c0391de5005e00b8014804700540c98017a0924a9c6ac400d804600042a6824d001e00ac00b8025001a2fbc13e4017800209342a68bc1005600a466d8d5524fe32940078211084e071493e87810f2600bc31280331522374400b816b00fe35f485389db1d7100ce007800d17de067a017c001001e07141268ca504aa07fc00b800d152100ae0008bc1049a1534652800f24b2025c0ee8099042207142c8402980020934063816d028e2a42011c001049a2f042a690090029005e0008389001e07740e28c530052026c017810701f2003c1158016800b014404a40018046003c000800504560842011c0e126ea013200ec22b007d006e00d8bef0a9a098c13f93f9274204ca00dcbef07061d14030827f0d8a4fe2007c00900360074397800f00de04f200ec20700360ddc007801d0ee6168c4438815004608040f982b90116035c01f82990869008e00d800f003a17340e8913b0045007600182f104e9003e00481b3003a00cc14d800901c2006c1bb865f0e5e045c02481b718a20084526873721664c1c445876d0056003c02a825d0fb5003e019811701c22934859829b0092314407082bb0a12006c397803305360124038800f0aa20a72019c29b06c60074266800901c21c9c08b8049149a06dc1138033017a0aec5d18071095a003c14e403380360ddc32f89cb04ba034c6ed401d85360024070801b06ee197c397801d0e6e0a94443888b0b9a20543b68f6308a6045c0248a4d044e00ac0d5803d0a1615342ef8432805706c4019839f044a03ec12e401d8012006c397853f0a56010c284821c8037027c0c2801b0012143c00e401b80560d6c05a809f002a045c14f818500120074020862900362e6a015c02b001206b201dc72b1c6d) (ReplayFast.packedGroup 4 0x24003801b035a10bc00b80e0803700240038537040e420c4418f8705763fcc0ac8fc300b90066275825900c5005e007801c8003000401040158002010a009c00125c900360008388800f000411640058002093400680170a9e00149b2808d0712004c93f90a7002a13ec0038acc802b000493f854f26ca02341c48725001e496405381dd0526090c0bc804b0b21004e00080170a9e00340029365011a4b941c4824d00750016006801709f200040118345001a006c285803f000a005c2a7848b0e4a13ac126800f00262fcc25784bb097a045400a8d03045e06e40f28109030e098200ac01514ae03c40c1808920d639246b5845f01e605743d1878d017d004e000801b001a142c0028017049a009c009801901662f72009c001004e0934891800500460904012827b0092034400d800d0006142c01f80170a9e125c392800f003e0a9c1ef840502362934143918b006e07d41f391d9137e39b402389751d56004c75d401fa73e012400a818b003e295c66b8bdd008a060409b8031010a0fdc4f580f701d23832013c02304820094891800d0a16001400b8725021e04fa012c0010046003400d850b000a1c94126801506ae32b416082c900be066c4df81251a06289a011c001003600140068725049a003c0588023014e0882011c001001e)) (q (ReplayFast.packedGroup 3 0x1a2001c0050a12000c5268016800700140078023059626fc19d80150286062c14a800302de002c1a980131d4d002e002800f02de06fc0de8011001a09ec9fc81a117be0b2409793de8007001400782cb067626fc00880150046050c0c582950006002c14b80b08017001402d814f03de040413d8356800700141658011067605cc01280030016015408240258596008c00a80b1001e0a5a011c0050afa15d40d740158012081c2e68009000e2a944318f0106ee00140038509002a42ba010c03f003f143c002401786ca005a00ec017149a007200bc1ad002e00b200ec143002f005c062401b800e11f43778206802f) (q (ReplayFast.packedGroup 1 0x17405e801b085e120c0d685b700d100060628003000a003c004800725de007400f803f082e006400092ed110606d40318f8700ae13d40d681591672) (ReplayFast.packedGroup 0 0xa14240048021018a000c002800f000e0ddc000801d036a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29772 : (runProg 6 (evenMask 217) (s29772,get4 s29772 0) p29772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h64 h78 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29772 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z961 87),(R Z5462 u103 103),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u68 Z1853 68),Z6284,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),(R Z7387 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z175,Z3881,Z175,Z175⟩,⟨(R u87 Z1166 87),(R (R Z5668 u42 42) u106 106),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2082,Z6618,Z2082,Z2082⟩,⟨(R Z2885 u64 64),Z7634,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4560 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,(R (R (R Z5771 u42 42) u106 106) u124 124),Z1368,Z1368⟩,⟨(R u110 Z2330 110),Z6923,(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u15 Z706 15),Z5113,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u87 Z1590 87),Z5998,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2497,Z7173,Z2497,Z2497⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R Z5507 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),Z6354,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z7435,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R (R Z4274 u42 42) u106 106),Z228,Z228⟩,⟨(R Z1205 u23 23),(R (R (R Z5709 u42 42) u103 103) u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2207,Z6702,Z2207,Z2207⟩,⟨Z2907,(R Z7687 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z517,(R (R Z4581 u42 42) u106 106),Z517,Z517⟩,⟨Z1394,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1394,Z1394⟩,⟨Z2406,Z6964,Z2406,Z2406⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z722 15),Z5192,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1659,Z6070,Z1659,Z1659⟩,⟨Z2599,(R Z7201 u64 64),Z2599,Z2599⟩,Z3441⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5547 u42 42) u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1973,Z6430,Z1973,Z1973⟩,⟨(R u53 Z2760 53),Z7471,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u87 Z310 87),(R Z4380 u103 103),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u121 Z1274 121),(R Z5730 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,Z6776,Z2236,Z2236⟩,⟨(R u121 Z2932 121),Z7782,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4636,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5836 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2428,Z7016,Z2428,Z2428⟩,Z3245⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5373 u42 42) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1760 u106 106),Z6138,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,(R Z7277 u64 64),Z2659,Z2659⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,(R Z5581 u124 124),Z1114,Z1114⟩,⟨Z2046,(R Z6492 u64 64),Z2046,Z2046⟩,⟨(R u53 Z2809 53),(R Z7538 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R (R Z5755 u42 42) u106 106),Z1330,Z1330⟩,⟨(R Z2290 u106 106),Z6898,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2950 57),(R Z7826 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4700 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u30 Z1509 30),Z5864,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7059,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z3314 u96 96)⟩,⟨⟨Z899,Z5408,Z899,Z899⟩,⟨Z1815,Z6210,Z1815,Z1815⟩,⟨Z2680,Z7305,Z2680,Z2680⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R (R Z5467 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6304,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R Z7397 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3885,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1174 87),Z5683,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u57 Z2102 57),Z6634,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2895,Z7654,Z2895,Z2895⟩⟩,⟨⟨Z436,(R (R Z4564 u42 42) u106 106),Z436,Z436⟩,⟨Z1374,(R (R Z5775 u42 42) u106 106),Z1374,Z1374⟩,⟨(R u110 (R u78 Z2378 78) 110),(R Z6931 u64 64),(R u110 (R u78 Z2378 78) 110),(R u110 (R u78 Z2378 78) 110)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u15 Z710 15),Z5134,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6018,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2505,Z7182,Z2505,Z2505⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5528,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z6374,Z1937,Z1937⟩,⟨(R u117 Z2747 117),Z7441,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z251,Z4308,Z251,Z251⟩,⟨(R u87 Z1215 87),(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2219,(R Z6712 u64 64),Z2219,Z2219⟩,⟨Z2911,(R Z7711 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z543,(R (R Z4586 u42 42) u106 106),Z543,Z543⟩,⟨(R u32 Z1401 32),(R Z5793 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u15 Z2410 15),Z6973,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3158⟩,⟨⟨(R u15 Z728 15),Z5325,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u65 Z1694 65),Z6090,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z7235,Z2607,Z2607⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z5552,Z1076,Z1076⟩,⟨Z1986,Z6450,Z1986,Z1986⟩,⟨(R u117 Z2780 117),(R Z7478 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4416,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z5737 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z6790,Z2240,Z2240⟩,⟨(R u121 Z2937 121),Z7788,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4656,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,(R Z5840 u124 124),Z1473,Z1473⟩,⟨(R (R Z2449 u79 79) u103 103),Z7024,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3257⟩,⟨⟨(R u65 Z840 65),(R (R Z5378 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),Z6158,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,Z7284,Z2663,Z2663⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1124 u94 94),Z5586,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2053,Z6510,Z2053,Z2053⟩,⟨(R u117 Z2833 117),(R Z7566 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4536 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1337 u94 94),(R (R Z5759 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6905,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2979 121),Z7834,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4724 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u30 (R Z1525 u14 14) 30),Z5871,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨(R u110 Z2484 110),Z7079,(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3331⟩,⟨⟨Z913,(R Z5415 u124 124),Z913,Z913⟩,⟨(R u4 Z1822 4),Z6226,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,(R Z7342 u64 64),Z2690,Z2690⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z5471 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,Z6322,Z1865,Z1865⟩,⟨(R u53 Z2731 53),Z7421,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3935 u42 42) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1178 87),Z5693,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2126 121),(R Z6652 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2899,(R Z7666 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4569 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1381,(R (R Z5779 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u110 (R u78 Z2390 78) 110),Z6937,(R u110 (R u78 Z2390 78) 110),(R u110 (R u78 Z2390 78) 110)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u15 Z714 15),(R (R Z5150 u42 42) u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u32 Z1611 32),Z6034,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z5538 u103 103),Z1023,Z1023⟩,⟨(R u110 Z1952 110),Z6394,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2752 117),Z7455,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4324,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1234 u96 96),(R Z5718 u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2224,Z6740,Z2224,Z2224⟩,⟨(R u57 Z2918 57),Z7721,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4600,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1413 32),Z5801,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u15 Z2414 15),Z6985,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R Z3232 u64 64)⟩,⟨⟨Z758,Z5334,Z758,Z758⟩,⟨Z1706,Z6102,Z1706,Z1706⟩,⟨Z2611,Z7245,Z2611,Z2611⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3828,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1084 30),Z5562,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2003,Z6466,Z2003,Z2003⟩,⟨(R u117 Z2784 117),(R Z7487 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4472 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R (R Z5744 u103 103) u124 124),Z1302,Z1302⟩,⟨Z2250,Z6826,Z2250,Z2250⟩,⟨(R u121 Z2941 121),(R Z7807 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4672,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1496 u94 94),Z5853,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7030 u64 64),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3261⟩,⟨⟨Z859,(R Z5387 u124 124),Z859,Z859⟩,⟨Z1782,Z6174,Z1782,Z1782⟩,⟨Z2668,(R Z7291 u64 64),Z2668,Z2668⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1128 u94 94),(R (R Z5660 u103 103) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,(R Z6530 u64 64),Z2072,Z2072⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7611 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4548 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R (R Z5763 u42 42) u106 106),Z1341,Z1341⟩,⟨(R Z2319 u46 46),Z6911,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 Z3001 57),(R Z7842 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5078 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1557 32),Z5962,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2489,Z7119,Z2489,Z2489⟩,Z3351⟩,⟨⟨Z917,(R Z5420 u103 103),Z917,Z917⟩,⟨(R u4 Z1831 4),Z6242,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2705,(R Z7352 u64 64),Z2705,Z2705⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z5492,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z6340,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z7428,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4172,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,Z5703,Z1182,Z1182⟩,⟨Z2191,(R Z6670 u64 64),Z2191,Z2191⟩,⟨Z2903,(R Z7677 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4576 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1389,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1389,Z1389⟩,⟨Z2402,Z6943,Z2402,Z2402⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z718 15),(R (R Z5155 u42 42) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6050,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2576,Z7196,Z2576,Z2576⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3786,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5543 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u110 Z1961 110),Z6414,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2756 53),Z7461,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z277,Z4340,Z277,Z277⟩,⟨(R u121 Z1265 121),(R Z5724 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,Z6761,Z2230,Z2230⟩,⟨(R u57 Z2928 57),(R Z7731 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4616,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1441 u96 96),Z5819,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2418,Z7004,Z2418,Z2418⟩,Z3237⟩,⟨⟨(R u32 Z777 32),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1736 u42 42),Z6118,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,Z7262,Z2635,Z2635⟩,Z3512⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3833,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u30 Z1091 30),Z5570,(R u30 Z1091 30),(R u30 Z1091 30)⟩,⟨Z2035,Z6486,Z2035,Z2035⟩,⟨(R u117 Z2788 117),(R Z7511 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4500,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1317,(R (R Z5751 u103 103) u124 124),Z1317,Z1317⟩,⟨(R Z2266 u42 42),(R Z6877 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2945 121),Z7821,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z599,(R Z4683 u124 124),Z599,Z599⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5858,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2463,Z7038,Z2463,Z2463⟩,Z3298⟩,⟨⟨Z888,Z5403,Z888,Z888⟩,⟨Z1799,Z6190,Z1799,Z1799⟩,⟨Z2674,Z7298,Z2674,Z2674⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1161 87),(R (R Z5664 u42 42) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2078 u103 103),(R Z6598 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2880 u64 64),(R Z7622 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4556 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R (R Z5767 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u110 Z2323 110),(R Z6916 u64 64),(R u110 Z2323 110),(R u110 Z2323 110)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z5087,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u15 Z1565 15),Z5978,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u110 Z2493 110),(R Z7162 u64 64),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3357⟩,⟨⟨(R Z942 u23 23),Z5429,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1837 4),Z6262,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2716 u124 124),(R Z7369 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,(R (R Z5464 u42 42) u106 106),Z967,Z967⟩,⟨(R u68 Z1854 68),Z6294,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2723 53),(R Z7391 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1167 87),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2083,Z6622,Z2083,Z2083⟩,⟨Z2890,Z7637,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4561 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,(R (R Z5772 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2336,Z6926,Z2336,Z2336⟩,(R u121 Z3037 121)⟩,⟨⟨(R u15 Z707 15),Z5114,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1592,Z6002,Z1592,Z1592⟩,⟨Z2498,Z7176,Z2498,Z2498⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5521 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z6358,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),Z7437,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z244,(R (R Z4275 u42 42) u106 106),Z244,Z244⟩,⟨(R u87 Z1209 87),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2212,(R Z6706 u64 64),Z2212,Z2212⟩,⟨Z2908,Z7699,Z2908,Z2908⟩⟩,⟨⟨Z535,(R (R Z4582 u42 42) u106 106),Z535,Z535⟩,⟨(R u32 Z1395 32),(R (R Z5788 u42 42) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2407,Z6965,Z2407,Z2407⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z723 15),(R Z5316 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u1 Z1663 1),Z6074,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2600,Z7224,Z2600,Z2600⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1981,Z6442,Z1981,Z1981⟩,⟨(R u53 Z2761 53),(R Z7473 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4381 u42 42) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1276 121),(R Z5731 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,Z6781,Z2237,Z2237⟩,⟨(R u121 Z2933 121),Z7784,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4640 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5837,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2430,Z7019,Z2430,Z2430⟩,Z3246⟩,⟨⟨(R u1 Z814 1),(R (R Z5374 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z6142,Z1761,Z1761⟩,⟨Z2660,Z7278,Z2660,Z2660⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3858,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,Z5583,Z1118,Z1118⟩,⟨Z2047,Z6498,Z2047,Z2047⟩,⟨(R u53 Z2817 53),(R Z7551 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4520 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1334,(R (R Z5756 u42 42) u106 106),Z1334,Z1334⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6900 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z2951 57),Z7830,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4704,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5866 u124 124),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u110 Z2481 110),Z7071,(R u110 Z2481 110),(R u110 Z2481 110)⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z901,(R Z5409 u124 124),Z901,Z901⟩,⟨(R Z1816 u103 103),Z6214,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2683,(R Z7306 u64 64),Z2683,Z2683⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z5468 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6306,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2727 53),Z7399,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3886,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1175 87),(R Z5684 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u121 Z2121 121),Z6642,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2896,Z7655,Z2896,Z2896⟩⟩,⟨⟨Z440,(R (R Z4566 u42 42) u106 106),Z440,Z440⟩,⟨Z1375,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1375,Z1375⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6933,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5138 u42 42) u103 103) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z6022,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7183,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z5529 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1946 u46 46),Z6378,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2748 117),Z7442,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4310,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1218 87),(R (R (R Z5715 u42 42) u103 103) u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2220,Z6716,Z2220,Z2220⟩,⟨(R u57 Z2914 57),(R Z7717 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4588 u42 42) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1404,Z5794,Z1404,Z1404⟩,⟨(R u15 Z2411 15),Z6979,(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u15 Z729 15),Z5326,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u65 Z1698 65),Z6094,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z7237 u64 64),Z2608,Z2608⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,Z5554,Z1077,Z1077⟩,⟨Z1995,Z6458,Z1995,Z1995⟩,⟨(R u117 Z2781 117),Z7480,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4420,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R Z5738 u103 103),Z1288,Z1288⟩,⟨Z2241,(R Z6792 u64 64),Z2241,Z2241⟩,⟨(R u121 Z2938 121),Z7794,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4658,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1485,Z5843,Z1485,Z1485⟩,⟨(R Z2450 u79 79),Z7025,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3258⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6162,Z1765,Z1765⟩,⟨Z2665,Z7285,Z2665,Z2665⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3862,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1125,(R (R (R Z5653 u42 42) u103 103) u106 106),Z1125,Z1125⟩,⟨Z2056,Z6514,Z2056,Z2056⟩,⟨(R u117 Z2834 117),(R Z7577 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4538 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,(R (R Z5760 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2295,Z6906,Z2295,Z2295⟩,⟨(R u121 Z2981 121),(R Z7836 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4730,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1553,(R Z5872 u124 124),Z1553,Z1553⟩,⟨Z2485,(R Z7081 u64 64),Z2485,Z2485⟩,Z3337⟩,⟨⟨Z914,(R Z5416 u124 124),Z914,Z914⟩,⟨(R u4 Z1825 4),(R Z6230 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2693,Z7344,Z2693,Z2693⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3730,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R (R Z5472 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6326,Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R Z7422 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4148 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1179 87),Z5694,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u121 Z2128 121),Z6654,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2900,(R Z7672 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4570 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1384,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1384,Z1384⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6939,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u15 Z715 15),(R (R Z5151 u42 42) u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u32 Z1612 32),Z6038,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7190,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5539 u103 103) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u110 Z1955 110),(R Z6398 u64 64),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2753,Z7456,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z263 78),(R Z4328 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1235,(R Z5721 u103 103),Z1235,Z1235⟩,⟨Z2225,(R Z6747 u64 64),Z2225,Z2225⟩,⟨(R u57 Z2921 57),(R Z7722 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4604,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1418,Z5809,Z1418,Z1418⟩,⟨Z2415,Z6989,Z2415,Z2415⟩,(R Z3233 u64 64)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5339,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1712,Z6106,Z1712,Z1712⟩,⟨Z2613,(R Z7247 u64 64),Z2613,Z2613⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3829,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u30 Z1087 30),(R Z5563 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨(R u117 Z2785 117),(R Z7488 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4476 u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u30 Z1305 30),(R Z5748 u103 103),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2252,(R Z6828 u64 64),Z2252,Z2252⟩,⟨(R u121 Z2942 121),(R Z7811 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4674,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1497 u94 94),(R Z5854 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z7034,Z2454,Z2454⟩,Z3263⟩,⟨⟨Z864,Z5393,Z864,Z864⟩,⟨Z1787,Z6178,Z1787,Z1787⟩,⟨Z2669,(R Z7292 u64 64),Z2669,Z2669⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1157 87),(R Z5661 u103 103),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2073,Z6570,Z2073,Z2073⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7615,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4552 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1343,(R (R Z5764 u42 42) u106 106),Z1343,Z1343⟩,⟨(R Z2320 u46 46),Z6912,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3002 57),(R Z7847 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z5080,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5966,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2490,(R Z7127 u64 64),Z2490,Z2490⟩,Z3352⟩,⟨⟨(R Z938 u23 23),(R (R Z5421 u42 42) u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1833 4),Z6246,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2713 u124 124),Z7364,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z5494,Z992,Z992⟩,⟨(R u117 Z1903 117),Z6342,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z7429,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4175,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1197 32),Z5704,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2194,Z6678,Z2194,Z2194⟩,⟨Z2904,Z7679,Z2904,Z2904⟩⟩,⟨⟨Z493,(R (R (R Z4578 u42 42) u106 106) u124 124),Z493,Z493⟩,⟨Z1390,(R (R Z5784 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2403,Z6944,Z2403,Z2403⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z719 15),(R (R Z5156 u42 42) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6054,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2581,Z7197,Z2581,Z2581⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3787,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5544 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z6418,Z1963,Z1963⟩,⟨(R u53 Z2757 53),Z7462,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,Z4344,Z281,Z281⟩,⟨(R u121 Z1268 121),(R Z5725 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,(R Z6763 u64 64),Z2233,Z2233⟩,⟨(R u57 Z2929 57),(R Z7732 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4620,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5822,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u15 Z2419 15),Z7006,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3242⟩,⟨⟨(R u32 Z778 32),(R Z5367 u103 103),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1741,Z6122,Z1741,Z1741⟩,⟨Z2646,(R Z7264 u64 64),Z2646,Z2646⟩,Z3524⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3835,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u30 Z1093 30),Z5571,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2038,(R Z6489 u64 64),Z2038,Z2038⟩,⟨(R u117 Z2789 117),Z7513,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4507,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,(R Z5752 u103 103),Z1322,Z1322⟩,⟨Z2267,(R Z6882 u64 64),Z2267,Z2267⟩,⟨Z2946,(R Z7822 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z615 15),(R Z4684 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5859,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2472,Z7042,Z2472,Z2472⟩,Z3304⟩,⟨⟨Z892,Z5404,Z892,Z892⟩,⟨Z1805,Z6198,Z1805,Z1805⟩,⟨Z2675,Z7301,Z2675,Z2675⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1163 87),(R (R Z5665 u42 42) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2079 u103 103),Z6602,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2881 u64 64),(R Z7626 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4557 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,(R (R Z5768 u42 42) u106 106),Z1363,Z1363⟩,⟨(R u110 Z2325 110),Z6917,(R u110 Z2325 110),(R u110 Z2325 110)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5092 u42 42) u106 106),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1566,Z5982,Z1566,Z1566⟩,⟨(R u110 Z2494 110),(R Z7166 u64 64),(R u110 Z2494 110),(R u110 Z2494 110)⟩,Z3359⟩,⟨⟨(R u87 Z950 87),Z5430,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1838 4),Z6266,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2717 u124 124),(R Z7382 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R (R Z5465 u42 42) u106 106),Z970,Z970⟩,⟨(R u68 Z1857 68),Z6298,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z7395,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3883,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1169 87),(R (R Z5670 u42 42) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u57 Z2095 57),(R Z6626 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2892,Z7640,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4562 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5773 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2347,Z6927,Z2347,Z2347⟩,(R u121 Z3038 121)⟩,⟨⟨(R u15 Z708 15),(R (R Z5128 u42 42) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u87 Z1594 87),Z6006,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2499,Z7177,Z2499,Z2499⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z5522 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1919 u103 103),Z6366,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2744 117),Z7438,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4296,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1211 87),(R (R (R Z5712 u42 42) u103 103) u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2215,(R Z6708 u64 64),Z2215,Z2215⟩,⟨Z2909,Z7703,Z2909,Z2909⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4583 u42 42) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1398,Z5789,Z1398,Z1398⟩,⟨(R u15 Z2408 15),Z6968,(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z724 15),(R (R Z5317 u42 42) u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1689 65),Z6078,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2601,(R Z7226 u64 64),Z2601,Z2601⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3800,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5549 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,(R Z6446 u64 64),Z1982,Z1982⟩,⟨(R u53 Z2762 53),Z7476,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,(R (R Z4382 u42 42) u106 106),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5734 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,Z6784,Z2238,Z2238⟩,⟨(R u121 Z2934 121),Z7785,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4648,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,Z5838,Z1447,Z1447⟩,⟨Z2433,Z7020,Z2433,Z2433⟩,Z3247⟩,⟨⟨(R u1 Z823 1),(R (R Z5375 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u106 106),Z6146,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,Z7280,Z2661,Z2661⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3859,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1121,(R Z5584 u124 124),Z1121,Z1121⟩,⟨Z2050,Z6502,Z2050,Z2050⟩,⟨(R u53 Z2818 53),(R Z7556 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4524 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1335 u94 94),(R (R Z5757 u42 42) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6901,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z2953 57),(R Z7831 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4708,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5867 u124 124),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u110 Z2482 110),Z7073,(R u110 Z2482 110),(R u110 Z2482 110)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z908,Z5411,Z908,Z908⟩,⟨(R Z1817 u103 103),Z6222,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2684,Z7334,Z2684,Z2684⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R Z5469 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z6314,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),(R Z7410 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3914,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1176 87),Z5691,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2123 121),Z6646,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,Z7657,Z2897,Z2897⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4567 u42 42) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1377,(R (R Z5777 u42 42) u106 106),Z1377,Z1377⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6934,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3068⟩,⟨⟨(R u15 Z712 15),(R (R Z5148 u42 42) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z6026 u64 64),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7185,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1948 u46 46),Z6382,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2749 117),(R Z7443 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4312,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1221,(R (R (R Z5716 u42 42) u103 103) u106 106),Z1221,Z1221⟩,⟨Z2221,Z6725,Z2221,Z2221⟩,⟨(R u57 Z2916 57),Z7718,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4592,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1407 32),Z5795,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2412,(R Z6981 u64 64),Z2412,Z2412⟩,(R Z3206 u94 94)⟩,⟨⟨(R u15 Z730 15),(R (R Z5330 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u65 Z1700 65),(R Z6098 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z7239,Z2609,Z2609⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u30 Z1078 30),Z5555,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1998,Z6460,Z1998,Z1998⟩,⟨(R u117 Z2782 117),(R Z7482 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4469 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u30 Z1299 30),(R (R Z5740 u103 103) u124 124),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2242,Z6803,Z2242,Z2242⟩,⟨(R u121 Z2939 121),(R Z7795 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4660,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1487,Z5845,Z1487,Z1487⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7026 u64 64),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3259⟩,⟨⟨(R u65 Z845 65),(R (R Z5380 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R Z6166 u64 64),Z1771,Z1771⟩,⟨Z2666,(R Z7286 u64 64),Z2666,Z2666⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),(R Z5655 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2068,Z6521,Z2068,Z2068⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7587 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4540 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1339 u94 94),(R (R Z5761 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2316 u46 46),Z6908,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7840,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4732,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1554 32),Z5954,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2487,Z7115,Z2487,Z2487⟩,Z3339⟩,⟨⟨Z915,Z5417,Z915,Z915⟩,⟨(R u4 Z1827 4),Z6234,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2695,Z7348,Z2695,Z2695⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z5485 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z6330,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),Z7423,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4150 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1180 87),(R Z5695 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2131 u106 106),Z6662,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2901,Z7673,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4572 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1386,(R (R Z5781 u42 42) u106 106),Z1386,Z1386⟩,⟨(R u110 (R Z2395 u106 106) 110),Z6940,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u15 Z716 15),(R (R Z5153 u42 42) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1614 32),Z6042,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7191,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1044 u23 23),(R Z5540 u103 103),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1957,Z6402,Z1957,Z1957⟩,⟨(R u53 Z2754 53),Z7458,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4330 u42 42) u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1239 57),(R (R Z5722 u103 103) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,Z6748,Z2226,Z2226⟩,⟨(R u57 Z2922 57),Z7724,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4608,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1422,(R Z5815 u124 124),Z1422,Z1422⟩,⟨(R u15 Z2416 15),(R Z6991 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u15 Z767 15),(R (R Z5353 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1734 u42 42),Z6110,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,Z7259,Z2623,Z2623⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3830,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1088,Z5564,Z1088,Z1088⟩,⟨Z2032,Z6474,Z2032,Z2032⟩,⟨(R u117 Z2786 117),(R Z7500 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4488,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1312,(R Z5749 u103 103),Z1312,Z1312⟩,⟨Z2259,(R Z6838 u64 64),Z2259,Z2259⟩,⟨(R u121 Z2943 121),(R Z7817 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4676,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1498 u94 94),Z5855,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2459,(R Z7035 u64 64),Z2459,Z2459⟩,Z3292⟩,⟨⟨Z885,(R Z5394 u124 124),Z885,Z885⟩,⟨Z1788,Z6182,Z1788,Z1788⟩,⟨Z2671,Z7295,Z2671,Z2671⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1158 87),(R Z5662 u103 103),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2076,Z6578,Z2076,Z2076⟩,⟨Z2859,(R Z7617 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4553 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1346,Z1346⟩,⟨Z2321,Z6914,Z2321,Z2321⟩,⟨(R u57 Z3003 57),(R Z7848 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z5081,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u32 Z1560 32),Z5970,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u110 Z2491 110),(R Z7144 u64 64),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3353⟩,⟨⟨(R Z940 u23 23),Z5422,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1834 4),Z6250,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2714 u124 124),Z7365,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5500 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),(R Z6346 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),Z7431,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4186,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1200 32),(R Z5705 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2196,Z6682,Z2196,Z2196⟩,⟨Z2905,(R Z7681 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u15 Z505 15),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1391,(R (R Z5785 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2404,(R Z6945 u64 64),Z2404,Z2404⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z720 15),Z5168,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1623 32),Z6058,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2582,Z7199,Z2582,Z2582⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3789,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5545 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u110 Z1965 110),Z6422,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2758 53),(R Z7467 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4352,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1270 121),(R Z5728 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z6764,Z2234,Z2234⟩,⟨(R u121 Z2930 121),Z7773,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4624,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5833,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u15 Z2420 15),(R Z7008 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3243⟩,⟨⟨(R u78 Z797 78),(R Z5368 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1744,Z6126,Z1744,Z1744⟩,⟨Z2648,Z7272,Z2648,Z2648⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3837,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1105,Z5577,Z1105,Z1105⟩,⟨Z2044,(R Z6490 u64 64),Z2044,Z2044⟩,⟨(R u53 Z2807 53),(R Z7521 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4512,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,(R (R Z5753 u42 42) u106 106),Z1328,Z1328⟩,⟨(R Z2268 u42 42),Z6884,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2947 57),Z7824,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4688,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5860 u124 124),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7048,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z895,(R Z5405 u124 124),Z895,Z895⟩,⟨(R Z1813 u103 103),Z6202,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2677,Z7302,Z2677,Z2677⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1164 87),(R (R Z5666 u42 42) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2080 u103 103),Z6606,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2883 u64 64),(R Z7631 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4558 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,(R (R Z5769 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u110 Z2326 110),Z6920,(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5105 u42 42) u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u15 Z1569 15),Z5986,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u110 Z2495 110),(R Z7171 u64 64),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3372⟩,⟨⟨(R u87 Z954 87),(R (R Z5444 u42 42) u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1848 68),Z6270,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2718 u124 124),Z7383,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R (R Z5466 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6302,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z7396 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3884,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1172 87),(R (R Z5671 u42 42) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u57 Z2100 57),Z6630,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2893,(R Z7642 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4563 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R (R Z5774 u42 42) u106 106),Z1373,Z1373⟩,⟨(R u110 Z2377 110),Z6929,(R u110 Z2377 110),(R u110 Z2377 110)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z709 15),Z5130,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u87 Z1597 87),Z6010,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2500,Z7179,Z2500,Z2500⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z5525,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z7439,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4298,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1212 87),(R (R (R Z5713 u42 42) u103 103) u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2216,(R Z6710 u64 64),Z2216,Z2216⟩,⟨Z2910,(R Z7704 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4584 u42 42) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1400 32),Z5792,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2409,(R Z6970 u64 64),Z2409,Z2409⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z725 15),Z5319,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1692 65),Z6082,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z7229,Z2602,Z2602⟩,Z3467⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5550 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,(R Z6448 u64 64),Z1984,Z1984⟩,⟨(R u53 Z2763 53),Z7477,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4388,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5736 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6787,Z2239,Z2239⟩,⟨(R u121 Z2936 121),(R Z7786 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4652,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u30 Z1450 30),Z5839,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2439,(R Z7021 u64 64),Z2439,Z2439⟩,Z3256⟩,⟨⟨(R u1 Z825 1),(R (R Z5376 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1763 u106 106),Z6150,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,(R Z7282 u64 64),Z2662,Z2662⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3860,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1123 u94 94),(R Z5585 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2052,Z6506,Z2052,Z2052⟩,⟨(R u53 Z2820 53),(R Z7560 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4528 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1336 u94 94),(R (R (R Z5758 u42 42) u106 106) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2293 u124 124),Z6902,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2977 121),(R Z7832 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4720,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5869 u124 124),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u110 Z2483 110),Z7077,(R u110 Z2483 110),(R u110 Z2483 110)⟩,Z3325⟩,⟨⟨Z911,(R Z5412 u124 124),Z911,Z911⟩,⟨Z1818,Z6224,Z1818,Z1818⟩,⟨Z2689,Z7340,Z2689,Z2689⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R (R Z5470 u42 42) u106 106) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z6318,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z7412,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3934 u42 42) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1177 87),Z5692,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2125 121),(R Z6650 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,(R Z7659 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4568 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1379,(R (R Z5778 u42 42) u106 106),Z1379,Z1379⟩,⟨(R u110 (R u78 Z2389 78) 110),Z6935,(R u110 (R u78 Z2389 78) 110),(R u110 (R u78 Z2389 78) 110)⟩,Z3072⟩,⟨⟨(R u15 Z713 15),(R (R Z5149 u42 42) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6030,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7186,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z5535 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1951,Z6390,Z1951,Z1951⟩,⟨(R u117 Z2751 117),Z7454,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4316,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1224,(R Z5717 u103 103),Z1224,Z1224⟩,⟨Z2222,(R Z6730 u64 64),Z2222,Z2222⟩,⟨(R u57 Z2917 57),Z7720,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,Z4596,Z546,Z546⟩,⟨(R u32 Z1412 32),Z5798,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2413,Z6983,Z2413,Z2413⟩,Z3211⟩,⟨⟨(R u15 Z731 15),Z5333,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u65 Z1703 65),(R Z6100 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,Z7243,Z2610,Z2610⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1081 30),(R Z5556 u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2001,Z6462,Z2001,Z2001⟩,⟨(R u117 Z2783 117),Z7486,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4471 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u30 Z1300 30),(R Z5743 u103 103),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2248,(R Z6805 u64 64),Z2248,Z2248⟩,⟨(R u121 Z2940 121),(R Z7802 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4668,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u94 94),Z5848,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7028,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3260⟩,⟨⟨(R u65 Z851 65),(R (R Z5381 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z6170,Z1773,Z1773⟩,⟨Z2667,Z7290,Z2667,Z2667⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1127 u94 94),(R Z5659 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,Z6526,Z2070,Z2070⟩,⟨(R u117 Z2843 117),(R Z7604 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,(R (R Z4544 u103 103) u124 124),Z387,Z387⟩,⟨(R Z1340 u94 94),(R (R Z5762 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2318 u46 46),Z6910,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 Z3000 57),(R Z7841 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z5074,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5958,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2488,(R Z7117 u64 64),Z2488,Z2488⟩,Z3341⟩,⟨⟨Z916,Z5419,Z916,Z916⟩,⟨(R u4 Z1828 4),Z6238,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2704,Z7350,Z2704,Z2704⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z5486,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z6338,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),Z7425,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4151 u42 42) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1181 87),(R Z5699 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2189,Z6666,Z2189,Z2189⟩,⟨Z2902,Z7675,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4574 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1387,(R (R Z5782 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2401,Z6941,Z2401,Z2401⟩,(R Z3077 u64 64)⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6046,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2560,Z7193,Z2560,Z2560⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5542 u42 42) u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u110 Z1959 110),Z6406,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2755 53),(R Z7460 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4336,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1248 57),(R Z5723 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,Z6749,Z2228,Z2228⟩,⟨(R u57 Z2926 57),(R Z7726 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4612 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1423,Z5816,Z1423,Z1423⟩,⟨(R u15 Z2417 15),Z7003,(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5359,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1735,Z6114,Z1735,Z1735⟩,⟨Z2634,Z7260,Z2634,Z2634⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3831,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u30 Z1090 30),Z5568,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2033,Z6484,Z2033,Z2033⟩,⟨(R u117 Z2787 117),Z7509,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4496,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1316,(R (R Z5750 u103 103) u124 124),Z1316,Z1316⟩,⟨(R Z2264 u42 42),(R Z6873 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2944 121),Z7820,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4680,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,Z5856,Z1499,Z1499⟩,⟨Z2461,(R Z7036 u64 64),Z2461,Z2461⟩,Z3293⟩,⟨⟨Z887,Z5401,Z887,Z887⟩,⟨Z1789,Z6186,Z1789,Z1789⟩,⟨Z2672,Z7296,Z2672,Z2672⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1160 87),(R (R Z5663 u42 42) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2077 u103 103),Z6594,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2878,Z7620,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4554 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,(R (R Z5766 u42 42) u106 106),Z1349,Z1349⟩,⟨(R u110 Z2322 110),Z6915,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R u57 Z3010 57),(R Z7852 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z689 78),Z5084,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5974,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u110 Z2492 110),(R Z7157 u64 64),(R u110 Z2492 110),(R u110 Z2492 110)⟩,Z3355⟩,⟨⟨Z941,(R Z5428 u124 124),Z941,Z941⟩,⟨(R u4 Z1836 4),Z6258,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z7367,Z2715,Z2715⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z5506 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z6350,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),(R Z7433 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z4188,Z225,Z225⟩,⟨(R u32 Z1202 32),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,(R Z6686 u64 64),Z2198,Z2198⟩,⟨Z2906,(R Z7686 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1393,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1393,Z1393⟩,⟨(R u15 Z2405 15),(R Z6958 u64 64),(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z721 15),Z5176,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6066,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2585,Z7200,Z2585,Z2585⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3791,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5546 u42 42) u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u110 Z1968 110),Z6426,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2759 53),Z7468,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z304 u23 23),Z4364,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u121 Z1271 121),(R (R Z5729 u103 103) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z6770,Z2235,Z2235⟩,⟨(R u121 Z2931 121),(R Z7781 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4632,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1444 u124 124),(R Z5835 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u15 Z2421 15),(R Z7015 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3244⟩,⟨⟨(R u78 Z799 78),(R (R Z5370 u103 103) u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1750,Z6134,Z1750,Z1750⟩,⟨Z2649,Z7275,Z2649,Z2649⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3841,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,Z5580,Z1108,Z1108⟩,⟨Z2045,(R Z6491 u64 64),Z2045,Z2045⟩,⟨(R u53 Z2808 53),Z7536,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,(R (R Z5754 u42 42) u106 106),Z1329,Z1329⟩,⟨(R (R Z2289 u106 106) u124 124),Z6886,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2948 57),Z7825,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4696,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u30 Z1505 30),(R Z5861 u124 124),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7050,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z897,Z5407,Z897,Z897⟩,⟨(R Z1814 u103 103),Z6206,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2678,Z7304,Z2678,Z2678⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1165 87),(R (R Z5667 u42 42) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2081 u103 103),Z6610,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2884 u64 64),(R Z7632 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4559 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1366,(R (R Z5770 u42 42) u106 106),Z1366,Z1366⟩,⟨(R u110 Z2328 110),Z6921,(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5108,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u15 Z1572 15),Z5994,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u110 Z2496 110),(R Z7172 u64 64),(R u110 Z2496 110),(R u110 Z2496 110)⟩,Z3373⟩,⟨⟨(R u87 Z956 87),(R (R Z5461 u103 103) u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1851 68),Z6274,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z7385,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29772 ok29772)
