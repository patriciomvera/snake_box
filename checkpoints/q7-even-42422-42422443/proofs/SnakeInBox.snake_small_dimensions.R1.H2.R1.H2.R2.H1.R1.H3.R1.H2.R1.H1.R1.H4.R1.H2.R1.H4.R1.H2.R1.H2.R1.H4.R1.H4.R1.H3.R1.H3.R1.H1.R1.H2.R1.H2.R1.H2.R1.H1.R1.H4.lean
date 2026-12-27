import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s29616 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244381) (lf 90117) (lf 90117)) (node (lf 3959791659) (lf 117661435084876) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 7674512144379207122956) (lf 7047159881) (lf 7047159881)) (lf 16712016041)) (node (node (lf 1138699) (lf 11678031918) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 1008900880974118956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 91269397528596) (lf 131405666967695) (lf 131405666967695)) (lf 111830139851395718072385586)) (node (node (lf 12013707411) (lf 95666437783598) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9371873829932193398836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 103364428267546) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 14020088513050675347548)) (node (node (lf 1288063580436119574) (lf 1135043454465704056) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 12819325103) (lf 1008918474234003532) (lf 12819325103) (lf 12819325103)) (node (lf 1761487) (lf 103366441533496) (lf 1761487) (lf 1761487)) (lf 3359023))) (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 15033172052) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 127552744914956) (lf 13758980235) (lf 13758980235)) (lf 1958059)) (node (node (lf 9887797105876965343236) (lf 13825064965) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879686313) (lf 9150395804158429397038) (lf 11879686313) (lf 11879686313)) (node (lf 62128917192781) (lf 120956211920916) (lf 62128917192781) (lf 62128917192781)) (lf 16980582645)) (node (node (lf 98966248267908) (lf 112155286749189) (lf 98966248267908) (lf 98966248267908)) (node (lf 16711622825) (lf 1135009369000722486) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882133) (lf 101165807632416) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884832075838)) (node (node (lf 12013854883) (lf 98967723868206) (lf 12013854883) (lf 12013854883)) (node (lf 104466222612656) (lf 1144037459110920276) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101304993) (lf 127555966140476) (lf 15101304993) (lf 15101304993)) (lf 3211577))) (node (node (node (lf 1613957) (lf 3539315) (lf 1613957) (lf 1613957)) (node (lf 6936768500368374268044) (lf 139653010145376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 8117288046444081840142) (lf 121509793849541) (lf 121509793849541)) (lf 7584211047)) (node (node (lf 927820697673220230) (lf 917509) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638579221) (lf 918829987132964910) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229322190992) (lf 7010555464011580047382) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7986667575)) (node (node (lf 2214797333) (lf 927843786745823290) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 1135043453861691446) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043033) (lf 101166076067876) (lf 136903762043033) (lf 136903762043033)) (lf 3178765)) (node (node (lf 88859811084653856798556166) (lf 113261777895476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953832472922519257092) (lf 1135030259722092640) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 134156258181316) (lf 127556637229126) (lf 134156258181316) (lf 134156258181316)) (lf 3260741))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 7527082324569524437036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 108861181181966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1144045712428351662)) (node (node (lf 10805715087) (lf 783720902088310828) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 963869282075590708) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133264076821) (lf 7969930271034297679894) (lf 51133264076821) (lf 51133264076821)) (lf 136905775456441)) (node (node (lf 7969822190145161576596) (lf 117656670355540) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139100906021045) (lf 9298122885732774887482) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 108862791794726) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 7046766629) (lf 917558) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 936839988602601510) (lf 127008023109831) (lf 127008023109831)) (lf 1108016365787996326) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 12550774955) (lf 136353133035596) (lf 12550774955) (lf 12550774955)) (node (lf 15638012103) (lf 87970325725196) (lf 15638012103) (lf 15638012103)) (lf 893003)) (node (node (lf 5033271307) (lf 12080685108) (lf 5033271307) (lf 5033271307)) (node (lf 1450033) (lf 8486466138791496826924) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 7969822183543728963604) (lf 16040714439) (lf 16040714439)) (lf 2023635)) (node (node (lf 14161207443) (lf 1116988374025961518) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 8265105214304626065460) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384967) (lf 114359544709146) (lf 14564384967) (lf 14564384967)) (lf 114852565098911132447113276)) (node (node (lf 1318945) (lf 11543167020) (lf 1318945) (lf 1318945)) (node (lf 139650796044462) (lf 1144026463994773580) (lf 139650796044462) (lf 139650796044462)) (node (lf 139653010866382) (lf 118759604551736) (lf 139653010866382) (lf 139653010866382)) (lf 3506479))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 16912449620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 7305586271203111387150) (lf 1679437) (lf 1679437)) (lf 8389533805)) (node (node (lf 112711552835723) (lf 688133) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 1116988373153005614) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 8117261029244364079126) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16980549813)) (node (node (lf 5838921751) (lf 117656670355510) (lf 5838921751) (lf 5838921751)) (node (lf 34638710399003) (lf 112157702848566) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287348761) (lf 7969849211738563002400) (lf 53332287348761) (lf 53332287348761)) (lf 17114718399)) (node (node (lf 10773096719422698307588) (lf 113261375242286) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 103366442483872) (lf 138546787516500) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961617) (lf 8117504245614475083838) (lf 123709890961617) (lf 123709890961617)) (lf 3359035))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 139653412798566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 7305658328797149446158) (lf 114912724033677) (lf 114912724033677)) (lf 8523735143)) (node (node (lf 1187857) (lf 16643981317) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 963865983540953134) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 101165136543766) (lf 5839167571) (lf 5839167571)) (lf 17114783975)) (node (node (lf 5972959257) (lf 1035930177802911802) (lf 5972959257) (lf 5972959257)) (node (lf 846779546229620890) (lf 8265060181606887161914) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008925627905540248) (lf 7674728330355460833316) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293453)) (node (node (lf 783718705347707014) (lf 126455917625396) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758931139) (lf 855762001170251790) (lf 13758931139) (lf 13758931139)) (node (lf 134156257886372) (lf 127557308317776) (lf 134156257886372) (lf 134156257886372)) (lf 3211591))) (node (node (node (lf 1646727) (lf 3441023) (lf 1646727) (lf 1646727)) (node (lf 105015240155303) (lf 8486313016404165951532) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758551622) (lf 127552879132686) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 111225344864161882050265136)) (node (node (lf 11879456909) (lf 1008900880973791237) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 1144013269854765108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 120956346138646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641107641)) (node (node (lf 102264984453258) (lf 136348368306260) (lf 102264984453258) (lf 102264984453258)) (node (lf 1135011022429913260) (lf 9371954898024021098554) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718556749) (lf 127554489745446) (lf 68725718556749) (lf 68725718556749)) (lf 3522847)) (node (node (lf 11342766245) (lf 112162668904506) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 882806688678707256) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1908841) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 11745452171) (lf 117661569302606) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 101164465455116) (lf 14564335817) (lf 14564335817)) (lf 811083)) (node (node (lf 13624254603) (lf 1089590) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672361) (lf 8486511174787770613804) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412365) (lf 7674701299961603538964) (lf 53331750412365) (lf 53331750412365)) (lf 2007157)) (node (node (lf 10182836929063844724740) (lf 98964972421172) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511025036863824265240) (lf 1035926877858742324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430134423) (lf 90170691190816) (lf 14430134423) (lf 14430134423)) (lf 139104597409980)) (node (node (lf 15100813465) (lf 11543412780) (lf 15100813465) (lf 15100813465)) (node (lf 12819308721) (lf 963883577471844430) (lf 12819308721) (lf 12819308721)) (node (lf 53332555735073) (lf 104466221613116) (lf 53332555735073) (lf 53332555735073)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 14362214486) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 82472901722126) (lf 44535388872717) (lf 44535388872717)) (lf 8389500973)) (node (node (lf 7527046280383705464964) (lf 14362001413) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 837765193840148526) (lf 3959840803) (lf 3959840803)) (node (lf 114912858316945) (lf 7674566193072293806102) (lf 114912858316945) (lf 114912858316945)) (lf 8121147495)) (node (node (lf 963853893275631750) (lf 7516635141) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 123151745450038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865737) (lf 108862389141536) (lf 66526426865737) (lf 66526426865737)) (lf 3547567)) (node (node (lf 11611218085) (lf 126455514972206) (lf 11611218085) (lf 11611218085)) (node (lf 13356277955) (lf 1008923971792142422) (lf 13356277955) (lf 13356277955)) (node (lf 16443613417) (lf 120959030493246) (lf 16443613417) (lf 16443613417)) (lf 3522875))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 26941189349391) (lf 138555109113976) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629957) (lf 101164599672846) (lf 130306960629957) (lf 130306960629957)) (lf 8523735087)) (node (node (lf 5435957263) (lf 16912449541) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 8486511175887282241582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 7674701301061115166742) (lf 14430134467) (lf 14430134467)) (lf 2039929)) (node (node (lf 12416393367) (lf 1116994971095728186) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 8265069188806141919290) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867454455960) (lf 96768163708966) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3178773)) (node (node (lf 1035923583015338118) (lf 139650057355316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834058006599) (lf 9530466318) (lf 47834058006599) (lf 47834058006599)) (lf 108203214782563847118798886) (lf 3375437))) (node (node (node (lf 1646725) (lf 9060139013) (lf 1646725) (lf 1646725)) (node (lf 131404458762415) (lf 1135001672419295276) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920480632667160590) (lf 7969669061156398088212) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 974965)) (node (node (lf 14027202705) (lf 810743593928343557) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930803) (lf 8264979113515059462196) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400518164) (lf 8117288053041151606810) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1121531563521802424)) (node (node (lf 2214780943) (lf 1117010364258517078) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705591) (lf 927853679062138956) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 104465416306736) (lf 16980353229) (lf 16980353229)) (lf 3277089)) (node (node (lf 11879653541) (lf 123157785346106) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 990906273875329104) (lf 5436416071) (lf 5436416071)) (lf 66528037642281) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 136353267253326) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 108861046964236) (lf 5302231115) (lf 5302231115)) (lf 1958125)) (node (node (lf 11476885643) (lf 12483338298) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 9298194935630231552044) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192783) (lf 107762072190996) (lf 62128917192783) (lf 62128917192783)) (lf 8389566549)) (node (node (lf 810731505810817156) (lf 98964972896308) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 9372080995515052818484) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 91270202834976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087)) (node (node (lf 2617548835) (lf 11543642156) (lf 2617548835) (lf 2617548835)) (node (lf 12685090977) (lf 1135020364117442638) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401323032608) (lf 114361826410556) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3424567))) (node (node (node (lf 565253) (lf 3391859) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 126458870415456) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 84671925010446) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16980484301)) (node (node (lf 3154239499) (lf 15033171975) (lf 3154239499) (lf 3154239499)) (node (lf 12550824099) (lf 9150422825756193669166) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556881) (lf 90170020102166) (lf 123709085556881) (lf 123709085556881)) (lf 8523800663)) (node (node (lf 1677910037) (lf 138546787041285) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 1117010363385823286) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297584074776) (lf 127554087092256) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3227913)) (node (node (lf 30239724216359) (lf 139649654702126) (lf 30239724216359) (lf 30239724216359)) (node (lf 14161600707) (lf 9298276023513268551766) (lf 14161600707) (lf 14161600707)) (node (lf 16443580581) (lf 120959433146436) (lf 16443580581) (lf 16443580581)) (lf 3547567))) (node (node (node (lf 598021) (lf 3416479) (lf 598021) (lf 598021)) (node (lf 34637770711055) (lf 7895990184446622285868) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 7969849201842958352398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040911023)) (node (node (lf 3288604689) (lf 17046683653) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995749) (lf 1135002771931398190) (lf 103915996995749) (lf 103915996995749)) (node (lf 51133264076883) (lf 104463671476246) (lf 51133264076883) (lf 51133264076883)) (lf 13872496543863466164280)) (node (node (lf 14563877013) (lf 1035940073407561804) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 1008908577555513402) (lf 12685107381) (lf 12685107381)) (node (lf 1728715) (lf 103365233573926) (lf 1728715) (lf 1728715)) (lf 3293461)) (node (node (lf 3825541159) (lf 688182) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 10067140630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108608413863) (lf 3408207))) (node (node (node (lf 1384601) (lf 11543814188) (lf 1384601) (lf 1384601)) (node (lf 105015105872015) (lf 9371783753541599313964) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 7969714097152671875092) (lf 131405666967751) (lf 131405666967751)) (lf 974899)) (node (node (lf 1812111379) (lf 837765197262700590) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 918833285667848244) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 7010555466210603302938) (lf 47834326425623) (lf 47834326425623)) (lf 1024123)) (node (node (lf 4228079639) (lf 126452763590758) (lf 4228079639) (lf 4228079639)) (node (lf 4228309039) (lf 9371873843126332932172) (lf 4228309039) (lf 4228309039)) (node (lf 2089185) (lf 118759067680816) (lf 2089185) (lf 2089185)) (lf 3309861)) (node (node (lf 15637815465) (lf 138550948364346) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 14764761180) (lf 5973286981) (lf 5973286981)) (lf 15638257833) (lf 3211609))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (node (lf 3959808043) (lf 123158993305676) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 81373255860236) (lf 13490512069) (lf 13490512069)) (lf 1117020816129196200)) (node (node (lf 1006739467) (lf 11677319175) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 94565516869676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893198023) (lf 6936768486617095995412) (lf 13893198023) (lf 13893198023)) (lf 2023669)) (node (node (lf 14161191059) (lf 95666572001326) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 98963563380788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713690646) (lf 7969849208440028119066) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 14020088513050675347516)) (node (node (lf 1288063580436119566) (lf 1144050653720461432) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 17114325179) (lf 9298167931624653324364) (lf 17114325179) (lf 17114325179)) (node (lf 2089175) (lf 104465953177656) (lf 2089175) (lf 2089175)) (lf 3408175))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 15435874388) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 5903624714399380570126) (lf 1695947) (lf 1695947)) (lf 1663147)) (node (node (lf 81000834017446539126980612) (lf 13825515598) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 837765192095285294) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 127553281785876) (lf 62128917192777) (lf 62128917192777)) (lf 2040053)) (node (node (lf 1237015) (lf 113258623778870) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 1144016568389681206) (lf 16711622809) (lf 16711622809)) (node (lf 48934106603545) (lf 8117414157129253093408) (lf 48934106603545) (lf 48934106603545)) (lf 14093884496544902529086)) (node (node (lf 801734203301724323) (lf 11677384750) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 104466222612640) (lf 126451354222676) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101272273) (lf 7969885257028256448574) (lf 15101272273) (lf 15101272273)) (lf 3227961))) (node (node (node (lf 122887) (lf 3195253) (lf 122887) (lf 122887)) (node (lf 8707709976289488486564) (lf 15435956326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 87970459942926) (lf 112713566560397) (lf 112713566560397)) (lf 8523751535)) (node (node (lf 7600842263877932630150) (lf 1089648) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 8265060175009817395246) (lf 33538661834773) (lf 33538661834773)) (node (lf 1008921229322158224) (lf 96767089967126) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114800375)) (node (node (lf 3825410069) (lf 102263507550266) (lf 3825410069) (lf 3825410069)) (node (lf 855787295844221098) (lf 1144050653250650166) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136904298930377) (lf 7010609514903689986084) (lf 136904298930377) (lf 136904298930377)) (lf 3195149)) (node (node (lf 88859811120682653817520134) (lf 12080283700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953868501719538221060) (lf 9372063005305799114848) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134156258181284) (lf 8117540284307098763344) (lf 134156258181284) (lf 134156258181284)) (lf 3293509))) (node (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 97318524510375) (lf 810742496564248620) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 114358739402766) (lf 1695823) (lf 1695823)) (lf 62129454063665)) (node (node (lf 11879456911) (lf 810742499852582956) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025301) (lf 1008905279020384308) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 114359276273686) (lf 48933972254741) (lf 48933972254741)) (lf 136905775325369)) (node (node (lf 1269787) (lf 123154228576340) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 8486511182484352008250) (lf 12685058221) (lf 12685058221)) (node (lf 53332555767885) (lf 114360350015526) (lf 53332555767885) (lf 53332555767885)) (lf 3293463)) (node (node (lf 3825606697) (lf 16643981366) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 855780692867924016) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1071984270166769830) (lf 3244369)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 11611234443) (lf 138552156323916) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 7674584201973245181964) (lf 14027399365) (lf 14027399365)) (lf 892971)) (node (node (lf 9597722763) (lf 12080021511) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 963864885774172204) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893165199) (lf 101165002326036) (lf 13893165199) (lf 13893165199)) (lf 2023603)) (node (node (lf 12013756563) (lf 1116988374160179246) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 963869283820683316) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577667287) (lf 118757591285786) (lf 16577667287) (lf 16577667287)) (lf 139104664395965)) (node (node (lf 6509830169) (lf 102266124582956) (lf 6509830169) (lf 6509830169)) (node (lf 12819341497) (lf 9298276018015710412876) (lf 12819341497) (lf 12819341497)) (node (lf 1843297) (lf 120958627840056) (lf 1843297) (lf 1843297)) (lf 3522863))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 17046683732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921869) (lf 7674521152677973508110) (lf 44535388921869) (lf 44535388921869)) (lf 7584194637)) (node (node (lf 112711552868493) (lf 1089620) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 1135002771930923054) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 8559982887014198624278) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2007221)) (node (node (lf 84023517546404981246148614) (lf 123154362794038) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064487963) (lf 1135019264605519926) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332287332425) (lf 8117423164328507850784) (lf 53332287332425) (lf 53332287332425)) (lf 140204243271870)) (node (node (lf 10773132750418941878276) (lf 11677630510) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1597507) (lf 139646433362004) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 114361960628286) (lf 123709890961569) (lf 123709890961569)) (lf 3391803))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488437388) (lf 16643981424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 7674593210272011567118) (lf 130306960662733) (lf 130306960662733)) (lf 7449927759)) (node (node (lf 1140973581) (lf 16644087928) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864341) (lf 8265105211006091182126) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933443) (lf 7010609507207108591638) (lf 5704933443) (lf 5704933443)) (lf 17114783959)) (node (node (lf 5973155865) (lf 102262098051077) (lf 5973155865) (lf 5973155865)) (node (lf 855786745484361882) (lf 918836586081779770) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454570648) (lf 114360215797796) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326221)) (node (node (lf 8486285992611741450374) (lf 12080513076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758963909) (lf 936826794463068174) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 120960775323736) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 1187973) (lf 3473791) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 810742498443296812) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364581849158054887438) (lf 5903633724897170210836) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 13577312605488510795824)) (node (node (lf 14026940557) (lf 1008900880973791239) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 7527109350565335220276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 127553416003606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136904835801273)) (node (node (lf 2214813719) (lf 136347495596039) (lf 2214813719) (lf 2214813719)) (node (lf 1564735) (lf 1135009369001164858) (lf 1564735) (lf 1564735)) (node (lf 1567305453124878412) (lf 101166881374256) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3178785)) (node (node (lf 11879653543) (lf 113262180548666) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 972878681226281016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66528037642343) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 123159127523406) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 103363488743436) (lf 15638077641) (lf 15638077641)) (lf 811051)) (node (node (lf 10403045515) (lf 442375) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672337) (lf 1008900882047959084) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 7969849205141493235732) (lf 62127843434573) (lf 62127843434573)) (lf 8389599349)) (node (node (lf 10182981044251920580612) (lf 98961684070405) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308765289750364184) (lf 9298194940028278063156) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16577650887) (lf 6789149504627947126816) (lf 16577650887) (lf 16577650887)) (lf 139104597278908)) (node (node (lf 15100813457) (lf 117659287601196) (lf 15100813457) (lf 15100813457)) (node (lf 12819308705) (lf 9298122896727891165262) (lf 12819308705) (lf 12819308705)) (node (lf 53332287299617) (lf 107764756545596) (lf 53332287299617) (lf 53332287299617)) (lf 3424565))) (node (node (node (lf 106501) (lf 3506545) (lf 106501) (lf 106501)) (node (lf 103915728511141) (lf 136353804124246) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140365) (lf 7674539167076483022862) (lf 51132727140365) (lf 51132727140365)) (lf 2072813)) (node (node (lf 918828891648401540) (lf 14362402902) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550840499) (lf 7896044228741662457902) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573321) (lf 7969714098252183502870) (lf 123709085573321) (lf 123709085573321)) (lf 8121147479)) (node (node (lf 117657945956486) (lf 8926396470) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178115550791936065562) (lf 136347495596086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769417) (lf 114359947362336) (lf 66526963769417) (lf 66526963769417)) (lf 3383707)) (node (node (lf 12148121765) (lf 11677859886) (lf 12148121765) (lf 12148121765)) (node (lf 13624713411) (lf 9298167937122211463254) (lf 13624713411) (lf 13624713411)) (node (lf 15906709701) (lf 127556100358206) (lf 15906709701) (lf 15906709701)) (lf 3244349))) (node (node (node (lf 335879) (lf 3219847) (lf 335879) (lf 335879)) (node (lf 34637904994343) (lf 139654620758136) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793800333) (lf 8117414147233648443406) (lf 121509793800333) (lf 121509793800333)) (lf 7449731119)) (node (node (lf 2214731789) (lf 16912523388) (lf 2214731789) (lf 2214731789)) (node (lf 93091568007182266614972436) (lf 1008901981559586862) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 7969849206241004863510) (lf 14430134419) (lf 14430134419)) (lf 66528306077785)) (node (node (lf 14563877015) (lf 1135009369605242938) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860077) (lf 927843785336537146) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810643) (lf 6936804525309719674918) (lf 1810643) (lf 1810643)) (lf 3195157)) (node (node (lf 1384489) (lf 12482723894) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 9932922900) (lf 56630687899719) (lf 56630687899719)) (lf 108203214782563297027211302) (lf 3391821))) (node (node (node (lf 1253521) (lf 8925921287) (lf 1253521) (lf 1253521)) (node (lf 131403519221903) (lf 7600896322462261133356) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300615) (lf 82473304375316) (lf 114912858300615) (lf 114912858300615)) (lf 958547)) (node (node (lf 7674638256168252850316) (lf 810743599364210734) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772796967) (lf 837768494254080052) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 87971265249306) (lf 1761367) (lf 1761367)) (lf 9187586568371679461560)) (node (node (lf 4228128791) (lf 1135024762768031830) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 8265069198701746569292) (lf 4228341807) (lf 4228341807)) (node (lf 138553499295948) (lf 107763951239216) (lf 138553499295948) (lf 138553499295948)) (lf 3178789)) (node (node (lf 12416524453) (lf 126456320278586) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 13959454800) (lf 5973286983) (lf 5973286983)) (lf 13282196222757367775272) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 138552290541646) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 114358605185036) (lf 13893214411) (lf 13893214411)) (lf 1941707)) (node (node (lf 13624369291) (lf 12483354682) (lf 13624369291) (lf 13624369291)) (node (lf 11879702701) (lf 9372080991117006307372) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412305) (lf 108861583835156) (lf 53331750412305) (lf 53331750412305)) (lf 8389566517)) (node (node (lf 83572884127876) (lf 1116991671687872519) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416622761) (lf 918836583665713206) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 96767761055776) (lf 1777753) (lf 1777753)) (lf 1720444884832141422)) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 12685025441) (lf 1135024762163740756) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401054597152) (lf 8117540273311982485564) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473719))) (node (node (node (lf 1155205) (lf 3424627) (lf 1155205) (lf 1155205)) (node (lf 130304812916909) (lf 15033303136) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 6125039686479826386958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980484269)) (node (node (lf 5301985295) (lf 15033491552) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 9297996778346138517550) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322191048) (lf 6936723451720333836310) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523800631)) (node (node (lf 2214797335) (lf 138547391594550) (lf 2214797335) (lf 2214797335)) (node (lf 103916399648923) (lf 1135024762163740726) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048137830297449857048) (lf 91270471270436) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3260681)) (node (node (lf 56628003282983) (lf 12080037940) (lf 56628003282983) (lf 56628003282983)) (node (lf 945866985711370435) (lf 9372062999808240975958) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15637979301) (lf 114362497499206) (lf 15637979301) (lf 15637979301)) (lf 3178821))) (node (node (node (lf 598033) (lf 3441021) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 8264925065921484406828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 8117423154432903200782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718415)) (node (node (lf 5436088337) (lf 17046741118) (lf 5436088337) (lf 5436088337)) (node (lf 99517816152213) (lf 9372062977818008420398) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 107762206408726) (lf 48933972369429) (lf 48933972369429)) (lf 13872496543863466033208)) (node (node (lf 12416458905) (lf 112159112429644) (lf 12416458905) (lf 12416458905)) (node (lf 12685107373) (lf 8265105217603160948794) (lf 12685107373) (lf 12685107373)) (node (lf 1728667) (lf 8117423167627042734118) (lf 1728667) (lf 1728667)) (lf 3326229)) (node (node (lf 7046766631) (lf 14362001462) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821735768226848774) (lf 10738229280) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407143297191) (lf 3440975))) (node (node (node (lf 1646745) (lf 11543085063) (lf 1646745) (lf 1646745)) (node (lf 131404458745999) (lf 8265060173910305767468) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 87970862596116) (lf 114912858267791) (lf 114912858267791)) (lf 811091)) (node (node (lf 1812127763) (lf 918829990421299246) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 8265060178308352278580) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 96767358402586) (lf 65426780905495) (lf 65426780905495)) (lf 1040507)) (node (node (lf 4228079631) (lf 1117019160351539302) (lf 4228079631) (lf 4228079631)) (node (lf 69823216672815) (lf 112157702914124) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101255887) (lf 120958090969136) (lf 15101255887) (lf 15101255887)) (lf 3162407)) (node (node (lf 15637881001) (lf 139650460008506) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 78074720927756) (lf 7047028805) (lf 7047028805)) (lf 136904835915977) (lf 3227993))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 126457528238156) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 82472767504396) (lf 14027399367) (lf 14027399367)) (lf 909421)) (node (node (lf 1812045835) (lf 11678048302) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 1135001672419541036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 96766955749396) (lf 113813078204559) (lf 113813078204559)) (lf 2007251)) (node (node (lf 10403111059) (lf 1008901982968873006) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 1116991671688134708) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104419007622332438) (lf 8560145018799807512602) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 14020088513050675216444)) (node (node (lf 1288063580436086798) (lf 95669054717996) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 17114325167) (lf 9371954907919625748556) (lf 17114325167) (lf 17114325167)) (node (lf 2089167) (lf 108863999754296) (lf 2089167) (lf 2089167)) (lf 3440943))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 917588) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 7010429358823966933006) (lf 1663171) (lf 1663171)) (lf 130857723052202)) (node (node (lf 9887797121270128132100) (lf 13825064967) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 797232803100295312) (lf 963865983540707374) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192721) (lf 6493947550754970746902) (lf 62128917192721) (lf 62128917192721)) (lf 16712114357)) (node (node (lf 3691192343) (lf 5637586949) (lf 3691192343) (lf 3691192343)) (node (lf 1116994424494424216) (lf 927853678659469366) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287348809) (lf 103364830920736) (lf 53332287348809) (lf 53332287348809)) (lf 17114783983)) (node (node (lf 1351717) (lf 102266258800686) (lf 1351717) (lf 1351717)) (node (lf 104466222547104) (lf 1135033558256894036) (lf 104466222547104) (lf 104466222547104)) (node (lf 15101272225) (lf 108864402407486) (lf 15101272225) (lf 15101272225)) (lf 3277113))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 136354877866086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 90169483231246) (lf 121510062301381) (lf 121510062301381)) (lf 7584211023)) (node (node (lf 927837190414786694) (lf 917511) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538930286629) (lf 927837188266770478) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229187940496) (lf 6936804516513626652694) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16712130791)) (node (node (lf 5972893717) (lf 963872583764852794) (lf 5972893717) (lf 5972893717)) (node (lf 855787295844221082) (lf 7600977394952135344186) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904298930329) (lf 103365099356196) (lf 136904298930329) (lf 136904298930329)) (lf 3244301)) (node (node (lf 88859811120685952419553286) (lf 117659824472116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 11953868503918762827780) (lf 9298276032309361573990) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 129757942939812) (lf 118761215164496) (lf 129757942939812) (lf 129757942939812)) (lf 3342661))) (node (node (node (lf 1253511) (lf 3383707) (lf 1253511) (lf 1253511)) (node (lf 105015240155307) (lf 7896017206044386557996) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 118756785979406) (lf 44535523106831) (lf 44535523106831)) (lf 13577312605488510992464)) (node (node (lf 14026940559) (lf 94566925910060) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 1116991671687888948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995510293) (lf 8117540252421261557782) (lf 51132995510293) (lf 51132995510293)) (lf 136905641238745)) (node (node (lf 12550627475) (lf 126452897726548) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 1008908578629353530) (lf 16980091061) (lf 16980091061)) (node (lf 68725987057749) (lf 118758396592166) (lf 68725987057749) (lf 68725987057749)) (lf 3408159)) (node (node (lf 7046832169) (lf 16912449590) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 11811971120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1108013067185733798) (lf 3260753)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 139651667968076) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 90169349013516) (lf 14564270277) (lf 14564270277)) (lf 909411)) (node (node (lf 10403029131) (lf 12080701492) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688745) (lf 9150548925446248644652) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714383) (lf 7010609506107596963860) (lf 16040714383) (lf 16040714383)) (lf 1728691)) (node (node (lf 14161240211) (lf 1135002772535476270) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 9298122882434240004148) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564384919) (lf 120956614574106) (lf 14564384919) (lf 14564384919)) (lf 139104127525053)) (node (node (lf 6509830161) (lf 112161729380396) (lf 6509830161) (lf 6509830161)) (node (lf 12819341489) (lf 113257214541902) (lf 12819341489) (lf 12819341489)) (node (lf 53332555800657) (lf 127555697705016) (lf 53332555800657) (lf 53332555800657)) (lf 3211569))) (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 123159664394326) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 7969669057857863204878) (lf 42336231399437) (lf 42336231399437)) (lf 7584194605)) (node (node (lf 774698310208405636) (lf 688135) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 1144009971319881774) (lf 3959873587) (lf 3959873587)) (node (lf 114912858317001) (lf 84672461881366) (lf 114912858317001) (lf 114912858317001)) (lf 2023543)) (node (node (lf 83573018345606) (lf 126452763508790) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124558541550665770) (lf 1008919572671742006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769429) (lf 104464342564896) (lf 66526963769429) (lf 66526963769429)) (lf 3416479)) (node (node (lf 11611185315) (lf 117659421818926) (lf 11611185315) (lf 11611185315)) (node (lf 4765294659) (lf 1135043453861691476) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 8117540274411494113342) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 16912449648) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 91268994875406) (lf 121510062301325) (lf 121510062301325)) (lf 7449927727)) (node (node (lf 2214731791) (lf 16643981319) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 963865985285799982) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933395) (lf 8117414151631694954518) (lf 5704933395) (lf 5704933395)) (lf 16577781975)) (node (node (lf 10268893333) (lf 102263507779642) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 9298077849736501100602) (lf 1548349) (lf 1548349)) (node (lf 1117012018962432152) (lf 118758262374436) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3162383)) (node (node (lf 1035920284480454790) (lf 136351522422836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 918844288368394372) (lf 972855591482097678) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 127557845188696) (lf 57731273252903) (lf 57731273252903)) (lf 3260743))) (node (node (node (lf 1253509) (lf 3506559) (lf 1253509) (lf 1253509)) (node (lf 131403519221927) (lf 9371756731943835041836) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920481182758551566) (lf 6789077440436839301140) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 13577312605488242360368)) (node (node (lf 11879587985) (lf 1008900883591462956) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 7600896326860307644468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 7674566195271317061658) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1121531563521933528)) (node (node (lf 2214813711) (lf 138547391594580) (lf 2214813711) (lf 2214813711)) (node (lf 34638576148527) (lf 1144016568390123578) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 7231970450385677025328) (lf 15101305037) (lf 15101305037)) (lf 3211553)) (node (node (lf 12416524455) (lf 12482936890) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 972881979761164350) (lf 1646665) (lf 1646665)) (lf 66527500754985) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 126457662455886) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 104463000387596) (lf 15638143177) (lf 15638143177)) (lf 614443)) (node (node (lf 11476787339) (lf 1105974) (lf 11476787339) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 9298167914032467279916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535523155985) (lf 104463537258516) (lf 44535523155985) (lf 44535523155985)) (lf 8121131093)) (node (node (lf 83418980840614172431630340) (lf 98964972666932) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94300641405253634983526424) (lf 9371981916323250487348) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14430036119) (lf 7305658338692754096160) (lf 14430036119) (lf 14430036119)) (lf 139104060407996)) (node (node (lf 123156108083344) (lf 123156845821996) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819243169) (lf 1008919573745631310) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401323098192) (lf 8117459208518689669180) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522869))) (node (node (node (lf 172037) (lf 3539313) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 138552827412566) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 7969687072256372719630) (lf 51132458639373) (lf 51132458639373)) (lf 1941709)) (node (node (lf 1171471) (lf 15033171973) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 8264979110216524578862) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573265) (lf 8117288050842128351254) (lf 123709085573265) (lf 123709085573265)) (lf 8121147447)) (node (node (lf 117657878806662) (lf 9060614198) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124557991190806554) (lf 1035945568885194806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103971162662587912732344344) (lf 118757993938976) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178761)) (node (node (lf 6641602578041397330052) (lf 136351119769646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 1035945569556414550) (lf 14161584323) (lf 14161584323)) (node (lf 15906709669) (lf 114362363281476) (lf 15906709669) (lf 15906709669)) (lf 3309885))) (node (node (node (lf 204805) (lf 3375485) (lf 204805) (lf 204805)) (node (lf 26941189316623) (lf 139654889193596) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 103363622961166) (lf 130305886822541) (lf 130305886822541)) (lf 17114718439)) (node (node (lf 3288473613) (lf 16912449543) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 9298167915131978907694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728707) (lf 8117423158830949711894) (lf 1728707) (lf 1728707)) (lf 66527500640313)) (node (node (lf 10805780629) (lf 1144016568860000314) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 9150512904345811009594) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810635) (lf 101166210285606) (lf 1810635) (lf 1810635)) (lf 3227925)) (node (node (lf 2751782949) (lf 13690830902) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 972859989528608790) (lf 56630687948871) (lf 56630687948871)) (lf 131407277777095) (lf 3457357))) (node (node (node (lf 1384593) (lf 9060384773) (lf 1384593) (lf 1384593)) (node (lf 105015105904807) (lf 8264979109117012951084) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 84672327663636) (lf 114912858300559) (lf 114912858300559)) (lf 958515)) (node (node (lf 1204243) (lf 95666437537838) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 9297996781644673400884) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587207) (lf 90170288537626) (lf 48934106587207) (lf 48934106587207)) (lf 1121531562716496056)) (node (node (lf 4228128783) (lf 123154228707424) (lf 4228128783) (lf 4228128783)) (node (lf 69823216705583) (lf 8486430127586663841868) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843415) (lf 108863462883376) (lf 1843415) (lf 1843415)) (lf 3227941)) (node (node (lf 15637749925) (lf 12483166266) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 990910671921840216) (lf 7047028807) (lf 7047028807)) (lf 13282196226605859799080) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 139651802185806) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 118756651761676) (lf 13758980291) (lf 13758980291)) (lf 1941675)) (node (node (lf 7453250302387237781643) (lf 13690830853) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 810743594062610478) (lf 11879702697) (lf 11879702697)) (node (lf 62127843434513) (lf 114359142055956) (lf 62127843434513) (lf 62127843434513)) (lf 7852433461)) (node (node (lf 810731505810817156) (lf 102263507337270) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 1008908577555300406) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 7969822190140798730272) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902529086)) (node (node (lf 12013838499) (lf 138550008840236) (lf 12013838499) (lf 12013838499)) (node (lf 12416589985) (lf 1144031961552699476) (lf 12416589985) (lf 12416589985)) (node (lf 15101305049) (lf 118759872987196) (lf 15101305049) (lf 15101305049)) (lf 3522871))) (node (node (node (lf 1220741) (lf 3473779) (lf 1220741) (lf 1220741)) (node (lf 130304007577741) (lf 136354475212896) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 7674566188674247294990) (lf 114912724082885) (lf 114912724082885)) (lf 15906480301)) (node (node (lf 81605370723237347941498886) (lf 15435874309) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 837768498751226002) (lf 9371783754641110941742) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8265082710607389065360) (lf 7305658333195195957270) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7986798679)) (node (node (lf 3825410071) (lf 139646903238710) (lf 3825410071) (lf 3825410071)) (node (lf 103916399583387) (lf 1135030259721961526) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930391) (lf 96768029491236) (lf 136904298930391) (lf 136904298930391)) (lf 3293449)) (node (node (lf 56628540203047) (lf 102266661453876) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1035951067114553440) (lf 1613893) (lf 1613893)) (node (lf 15906414757) (lf 118760544075846) (lf 15906414757) (lf 15906414757)) (lf 3195205))) (node (node (node (lf 598041) (lf 3473789) (lf 598041) (lf 598041)) (node (lf 91277957943850287122169870) (lf 810742494550982700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 104463134605326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114718383)) (node (node (lf 5436219409) (lf 17046683655) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 837768490630168628) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995624981) (lf 7969885235038023893014) (lf 51132995624981) (lf 51132995624981)) (lf 113643491687329514818043960)) (node (node (lf 14563942553) (lf 1117005966212005966) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 963872582355566650) (lf 16980091067) (lf 16980091067)) (node (lf 1663131) (lf 104464745218086) (lf 1663131) (lf 1663131)) (lf 3162391)) (node (node (lf 3288670245) (lf 15033172022) (lf 3288670245) (lf 3288670245)) (node (lf 127007486189767) (lf 10738425888) (lf 127007486189767) (lf 127007486189767)) (lf 135805189808295) (lf 3457359))) (node (node (node (lf 1646761) (lf 11543830572) (lf 1646761) (lf 1646761)) (node (lf 7010555477762724118670) (lf 918828889500385324) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730831) (lf 7010501419716539875348) (lf 16040730831) (lf 16040730831)) (lf 811059)) (node (node (lf 10134659219) (lf 927837189676056622) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8265069185507607035956) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788998) (lf 101165404979226) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1007675)) (node (node (lf 4228046863) (lf 1117019160485757030) (lf 4228046863) (lf 4228046863)) (node (lf 8523341879) (lf 1144026463994544204) (lf 8523341879) (lf 8523341879)) (node (lf 17114603735) (lf 127555160834096) (lf 17114603735) (lf 17114603735)) (lf 3309863)) (node (node (lf 1400875) (lf 113263388508236) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 5903624713299868942348) (lf 5973352521) (lf 5973352521)) (lf 136904835915945) (lf 3277145))))) (node (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (node (lf 11611234467) (lf 13691125836) (lf 11611234467) (lf 11611234467)) (node (lf 14564270279) (lf 84671790792716) (lf 14564270279) (lf 14564270279)) (lf 893027)) (node (node (lf 2885787659) (lf 12080021509) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 8265105209906579554348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893197967) (lf 7010591491709087449108) (lf 13893197967) (lf 13893197967)) (lf 2007219)) (node (node (lf 12013723795) (lf 95666438012974) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1135006070466052148) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 104463939911706) (lf 14564384979) (lf 14564384979)) (lf 14020088513050138345532)) (node (node (lf 1288063580033433614) (lf 98967589650476) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 140200551866543) (lf 1135019264605814860) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114521807) (lf 114361557975096) (lf 17114521807) (lf 17114521807)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 16643981396) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663115) (lf 81373390077966) (lf 1663115) (lf 1663115)) (lf 1941613)) (node (node (lf 9887797121270329483268) (lf 13825531982) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 1008901980485500974) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 7674539171474529533974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2072821)) (node (node (lf 3691175955) (lf 8926167094) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 1008918473160097846) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 7674701306558673305632) (lf 66526963769431) (lf 66526963769431)) (lf 17114783935)) (node (node (lf 88253503491431971867082756) (lf 112161863598126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 104465954111648) (lf 136347495825492) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101206689) (lf 7969930293024530235454) (lf 15101206689) (lf 15101206689)) (lf 3309881))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 138553901154406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 7010510423617259749390) (lf 130306155323589) (lf 130306155323589)) (lf 7584210991)) (node (node (lf 927837190347636870) (lf 1106032) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286613) (lf 9371873826633658515502) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 7969822184643240591382) (lf 1728595) (lf 1728595)) (lf 16712130775)) (node (node (lf 3825475609) (lf 1008908577555300357) (lf 3825475609) (lf 3825475609)) (node (lf 855787295844155546) (lf 7896125300132025040954) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1117015867454570696) (lf 104464611000356) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3260685)) (node (node (lf 127005338443943) (lf 123157382692916) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342723) (lf 1144052852273938544) (lf 112713432342723) (lf 112713432342723)) (node (lf 134155989450916) (lf 120960238452816) (lf 134155989450916) (lf 134155989450916)) (lf 3162439))) (node (node (node (lf 1384583) (lf 3408255) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 8264952087519248678956) (lf 97318524510351) (lf 97318524510351)) (node (lf 43435743043599) (lf 120955809267726) (lf 43435743043599) (lf 43435743043599)) (lf 13577312605488510992432)) (node (node (lf 10805715085) (lf 837764097616855084) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 1135006070465806388) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045589) (lf 118757322850326) (lf 64327672045589) (lf 64327672045589)) (lf 136905641238713)) (node (node (lf 12550627467) (lf 8926396500) (lf 12550627467) (lf 12550627467)) (node (lf 16980091053) (lf 9298167921729048674362) (lf 16980091053) (lf 16980091053)) (node (lf 68725987057741) (lf 120957419880486) (lf 68725987057741) (lf 68725987057741)) (lf 3490079)) (node (node (lf 7046897705) (lf 17046683702) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 11812167728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1108016365720617126) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 13825114190) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 96766418878476) (lf 15638012101) (lf 15638012101)) (lf 909355)) (node (node (lf 11476770955) (lf 442373) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 9298122878036193493036) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 103364025614356) (lf 1712209) (lf 1712209)) (lf 135256306499762)) (node (node (lf 1220629) (lf 1135002772669693998) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 9298167918430513791028) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415255) (lf 127553684439066) (lf 135804250415255) (lf 135804250415255)) (lf 139104597410012)) (node (node (lf 1297089471455625232) (lf 113261241024556) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819341473) (lf 1135020364117213262) (lf 12819341473) (lf 12819341473)) (node (lf 53332555800609) (lf 7969849227131725791292) (lf 53332555800609) (lf 53332555800609)) (lf 3309873))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 126458199326806) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140421) (lf 8117243010447808053262) (lf 51132727140421) (lf 51132727140421)) (lf 8389501005)) (node (node (lf 918813498284261508) (lf 1106004) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691405347) (lf 7527109347266800336942) (lf 3691405347) (lf 3691405347)) (node (lf 123709085573325) (lf 6789122477532624715798) (lf 123709085573325) (lf 123709085573325)) (lf 8523817079)) (node (node (lf 963853893275631750) (lf 126452897726518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665754) (lf 1135020364117164086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287332377) (lf 107762877497376) (lf 53332287332377) (lf 53332287332377)) (lf 3514795)) (node (node (lf 12148056227) (lf 123156980039726) (lf 12148056227) (lf 12148056227)) (node (lf 5033730115) (lf 1144050653250650196) (lf 5033730115) (lf 5033730115)) (node (lf 843875) (lf 118760007204926) (lf 843875) (lf 843875)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 26941189349415) (lf 17046683760) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 96766553096206) (lf 130306155323533) (lf 130306155323533)) (lf 8523735119)) (node (node (lf 3288473615) (lf 16644104312) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 9298122879135705120814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761491) (lf 103364159832086) (lf 1761491) (lf 1761491)) (lf 1144050661371723990)) (node (node (lf 10805780631) (lf 102262098051079) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 9371864826031473524794) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150593986187843141784) (lf 127554355527716) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3244303)) (node (node (lf 1035923583082487942) (lf 138550545711156) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630279) (lf 9530269710) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 127558113624156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663))) (node (node (node (lf 1384581) (lf 3539327) (lf 1384581) (lf 1384581)) (node (lf 105015240155279) (lf 837764092583657516) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920481182758518798) (lf 7010438369321756573716) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 13577312604388730732592)) (node (node (lf 14027071633) (lf 1116987274514333740) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 7896044232040197341236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 7969714100451206758426) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1121531563521933496)) (node (node (lf 4228128795) (lf 139646903238740) (lf 4228128795) (lf 4228128795)) (node (lf 4228341815) (lf 9372080998813587701818) (lf 4228341815) (lf 4228341815)) (node (lf 16980386013) (lf 103365904662576) (lf 16980386013) (lf 16980386013)) (lf 3244321)) (node (node (lf 15637749927) (lf 117660227125306) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 12751495230) (lf 4899528773) (lf 4899528773)) (lf 66528037642313) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 13825343566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 107761535320076) (lf 1663051) (lf 1663051)) (lf 109412288176133264657432618)) (node (node (lf 13624270987) (lf 12482723845) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 9371954890327439704108) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434569) (lf 7674728321559367811092) (lf 62127843434569) (lf 62127843434569)) (lf 8121131061)) (node (node (lf 10182981059645284720644) (lf 98963563118597) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511308765289750265880) (lf 1144013269855240244) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16577650839) (lf 8560036935707285307424) (lf 16577650839) (lf 16577650839)) (lf 1139544861982818492)) (node (node (lf 1335331) (lf 126455380754476) (lf 1335331) (lf 1335331)) (node (lf 12685090993) (lf 9298167932724164952142) (lf 12685090993) (lf 12685090993)) (node (lf 1585320401323098144) (lf 108864268189756) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3408183))) (node (node (node (lf 303109) (lf 3359091) (lf 303109) (lf 303109)) (node (lf 130304007577765) (lf 139652339056726) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 8117261024846317568014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1941677)) (node (node (lf 5301739535) (lf 15033475168) (lf 5301739535) (lf 5301739535)) (node (lf 12148170899) (lf 837765195719196718) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 87970996813846) (lf 123709085556937) (lf 123709085556937)) (lf 8523800679)) (node (node (lf 1253401) (lf 136348368306230) (lf 1253401) (lf 1253401)) (node (lf 105016045559987) (lf 117655261069366) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048106303450790821912) (lf 120957017227296) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3211529)) (node (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 1135024762163953750) (lf 13624729795) (lf 13624729795)) (node (lf 16443580613) (lf 118760409858116) (lf 16443580613) (lf 16443580613)) (lf 3350935))) (node (node (node (lf 335877) (lf 3391869) (lf 335877) (lf 335877)) (node (lf 34637904994319) (lf 6641611587432091074604) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132676) (lf 7674701296663068655630) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911055)) (node (node (lf 5435957261) (lf 16912539772) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 1035923579323858990) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 8560145016600784257046) (lf 1728659) (lf 1728659)) (lf 13872496543863466164312)) (node (node (lf 12416393365) (lf 112155823800325) (lf 12416393365) (lf 12416393365)) (node (lf 1423171021246464044) (lf 9298086856935755857978) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1810587) (lf 7010609516003201613862) (lf 1810587) (lf 1810587)) (lf 3277077)) (node (node (lf 3288670247) (lf 13825065014) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 972859991139221526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407277777063) (lf 3359055))) (node (node (node (lf 1646737) (lf 11543085061) (lf 1646737) (lf 1646737)) (node (lf 105015105904783) (lf 837764096207568940) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448519) (lf 6789122476433113088020) (lf 14027448519) (lf 14027448519)) (lf 974947)) (node (node (lf 1543675923) (lf 837765197128482862) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 9371783757939645825076) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 91269800181786) (lf 48934106488855) (lf 48934106488855)) (lf 1121530463204868280)) (node (node (lf 1812127759) (lf 1135030260460388448) (lf 1812127759) (lf 1812127759)) (node (lf 8523341883) (lf 927853680941187148) (lf 8523341883) (lf 8523341883)) (node (lf 1843407) (lf 114361021104176) (lf 1843407) (lf 1843407)) (lf 3260709)) (node (node (lf 12416589993) (lf 136351925076026) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 14496325720) (lf 5436416069) (lf 5436416069)) (lf 16712016103) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 33538124898317) (lf 14362001492) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679563) (lf 120955675049996) (lf 1679563) (lf 1679563)) (lf 1958091)) (node (node (lf 9887652990688889487364) (lf 13691297868) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702673) (lf 8264952088618760306734) (lf 11879702673) (lf 11879702673)) (node (lf 62127843418185) (lf 118757188632596) (lf 62127843418185) (lf 62127843418185)) (lf 13724936103172250435636)) (node (node (lf 98966046916740) (lf 102263641554998) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711622837) (lf 1116994970222805046) (lf 16711622837) (lf 16711622837)) (node (lf 48934106603593) (lf 8560118000500578123808) (lf 48934106603593) (lf 48934106603593)) (lf 1720444884832141374)) (node (node (lf 11476983971) (lf 139649520484396) (lf 11476983971) (lf 11476983971)) (node (lf 855787295642878112) (lf 1135030259721961556) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101305041) (lf 120958896275516) (lf 15101305041) (lf 15101305041)) (lf 3178809))) (node (node (node (lf 1351813) (lf 3506547) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 138553498501216) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 7969714093854136991758) (lf 114912724082829) (lf 114912724082829)) (lf 1957999)) (node (node (lf 783705509597364358) (lf 15436144742) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 7600977388355065577518) (lf 1482805) (lf 1482805)) (node (lf 941365585509941392) (lf 91269531746326) (lf 941365585509941392) (lf 941365585509941392)) (lf 7986798647)) (node (node (lf 5972893719) (lf 918836587491065914) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 138546787516470) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043081) (lf 7010591500505180471332) (lf 136903762043081) (lf 136903762043081)) (lf 3326217)) (node (node (lf 88858040197222780681601030) (lf 112162266251316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 9298194964217533874272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443285669) (lf 120959567364166) (lf 16443285669) (lf 16443285669)) (lf 3227973))) (node (node (node (lf 598057) (lf 3506557) (lf 598057) (lf 598057)) (node (lf 91277957943850287122137102) (lf 6862999537914772619308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 107761669537806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040714415)) (node (node (lf 9731956877) (lf 17046757502) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 927840484519755828) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076869) (lf 108861718052886) (lf 51133264076869) (lf 51133264076869)) (lf 136905775456473)) (node (node (lf 14564139161) (lf 1135020364721520718) (lf 14564139161) (lf 14564139161)) (node (lf 103916399665325) (lf 9150548933142830039098) (lf 103916399665325) (lf 103916399665325)) (node (lf 120960373571738) (lf 7969885243834116915238) (lf 120960373571738) (lf 120960373571738)) (lf 3227927)) (node (node (lf 3825541157) (lf 15435874358) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 792724802137096230) (lf 127008023044291) (lf 127008023044291)) (lf 1108016365787996358) (lf 3490127))) (node (node (node (lf 7379454317793767374980) (lf 11677319173) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 9298077842039919706156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448463) (lf 90169885884436) (lf 14027448463) (lf 14027448463)) (lf 679987)) (node (node (lf 10403094675) (lf 95663149137925) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 927840486801653812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788950) (lf 8117414153830718210074) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2072701)) (node (node (lf 1288047087359016974) (lf 1135033558995271782) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 8523341871) (lf 8265105227498765598796) (lf 8523341871) (lf 8523341871)) (node (lf 17114603727) (lf 7010609525898806263864) (lf 17114603727) (lf 17114603727)) (lf 3457325)) (node (node (lf 3154485291) (lf 13690896460) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 7231790286609372577804) (lf 7047094345) (lf 7047094345)) (lf 16712016073) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p29616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec70e8e6704c13c9e20c849108d937d662e82551ab91bde3518df50b811bd637a86830ded3c962d685458a861512791c15302a21bc2790c5410a3133c66788cb502ee310278fc31f05c91cce37c87328f53215443287a910c53c762d7864d0d7e3c7a771c3751e39215e77188569e3f06f42e84f1d8ca21c7637c871c9e3724fc2b489428e071be4381477f90621dfa78cc2ff0f32216a382c6f90e0937961018de4845f08bc3124e698512096a38ec7031cd21c723eec8310fb91cce39987a89e1b138c7864f13807a00fc7894f178dfa080c1b6832c9d071e1c3d74e179c2e1a0212fc64d0d7e06f4741825e8f0321943c04f0b9e16018278ac6c70a7a1bb240ac815109a1f6a789c31f05d53c4632485ce8e73211439c80609e0b3c1429c475d90a21d722a2c54500fd20e642c88390d013c3678681131e1f1fe43a9c8530ea529d61a88a7494f329b41a88a789e1b0fe429d4f0b8e861cda3fdc7fb108a3c263b7818e8f3321343cc483b909a20ec3404f07908a1fea3a6c8510e993c163fd88450edd3c0e40b87ae9e031f843a1c8530e853bfe0ae80ed00fd238e1a9835111c51cee030873b0ff93bf63fd88450fc51dd642287749df7039403f4ef982be01fa77bc20106a60cc277ac13d029613fa779c55f0c4a135c26a820b040e00ba778c2bb05723a9a756c65d1d593bbe36486550e553b7637e837110193b463608edc90473b4439547f1909a1fc230bc6450926185c41184689ddb203c3ef4eeb81e201fa3d8c7b90f613ba614d827e9dcf1e6c40bc831102d39d637e83711ce9218e37e82ad06de0cb238ec8630f521bec38e867906593b9670688549c070d747014ee390b220223ebc8650fad39ee2d78e7a9dc31adc324871a9dbf038c0604edd82520c1276dc3d50b9d3b661be8db09daf103c03f4ea9817606f41304dd59ba60d246ea82b91d51380e38987150d0e380a76ac73b00c1374e3118213042a374a769c76f0f4721143d14823904621643ec47a7900a1e9a768c68b06853b3e321871a904b209430b4ecd825202ec0c24b058d322c12396c72d10ad3b2e249866a8e671ccc42a87029d93083c1c083469d8f083c3124eb79d6e1fc2390c6fb0e413b1610a816706913b0e03b8ec180f6065275fc64f0e41203635d871e8e5f1cbc4064e5f80c2397c18c4ebd820a04d275dc6431c39152e28e84fe8a8f151c03d854a9d73194437d86bb06f61c7275bc84d10d13ad637d87010f163ace37d86b70c921c722e9c5af0ba53ac632b83e11d5f1b342f34ead870e1caa755c1ef03d2170a410c7331042185a6edc6871bb638bc0f785c29d530aec2138425005d3a9e210841d005d3a9674088689d471ae438d4ea190ba1f5641887d49d3f199c74ec85710b220aa74dcdd910513a663168e7d0cce3a5e3c0886510513a5631e8e4c9d27190c748c6fb0e393a3e31a86249d1b1a9c31985c29d1706840e84e89841e0a0a743c6371c993a16145866a8f1739a443147318e621e2a741c5d10f0a3a0642688149cff080c12d4e7d83fe0a2c12d4e7b87aa174a73cc81710621fca73bc7231cce096a73ac2ad065939ce30586150cd609442364e7184060ab419a4e6f82a604b2736c4c909f939ae30c8e6a8e371bec38d4e6b8d4e170a3e8c86310ca1f42734c86510a91e1e41887869ccf1e1c418886a825f031c062802300e604ba732c1c90cb20732731c04f039219647174e61862e018472fc7a50e77209c39d42ef87620f92136c04f0bae09b40e542e585ca1a1c1774e5d809e07ac13481c89cb7040c080868e9cb30acc1a14e57807a1a940904e55880a11e425f4e538a0e142c3474e3d8bb2102471e43b780a20edc20d83e29ca3120c1db83e29c9f100c20284569c9b08243124e4b8cae392620d86248003003400084e5077d38f60278e3c823303fc08c4e4783c60c42722c1690682390e2ae86249c8303fc0ab81189c7f081431e841f0c4938f60e6802d07cd38ee2028477098538e6028840900fd38de69c86631a6538d61c88d1a9c6708fc05642df81fe0b7c08c4e31815a02bc31e8242815b00ec0564e2b809e38aa717c1e9009e066c0e64e2d84d238a2715c1cd003201fa714c04f03d6073a3e3c8510f8d389e3618e248f5712dc03f4765866a061c3d588590ec9389632e83850e55388e3198e218d4e1c4270fc321064601fa70ec6fb0d760df43914e1b882601fa70cce190e12215439987a9106e0cb430986809c33181c3058681065a385e41d884d0f59385607e811e9c2701cc2a44e118992147427e4e0f884a0f92706c8650f51382e37d82ad0d760cd46f5871c898337cc2ca44bb897601dc2604e018c763802704c20906b60d1a703c189060e0e7a702c6fb06ea194410187211bd60cc2701c61d068538061b387109bff0acc1764dfd8a3a16526fdc41f0abd37e6342855e9bef0c7c1744df5881a1bb26f9cdd9100d37c609481809bdf0f240174ded8d3618c41aa87029bcf1bec6f64de18df6379c39988551bc21eac39688671bdb1c7c39086710c0a1c0a6f0c32f0cea37826f5c8671bd321643d54de78df61ea4431832f0cf21c7a6f2c2ab0659378e24885949bc30cc430587029bbf103c3014ddd8d2618bc3814ddb857207326ecc86510c5375e397886c9bab157c34683489ba7157c26a84d7005d374620c83d508d1) (ReplayFast.packedGroup 6 0x8041a98862a0171fac36d50098176194c12e5007826a3af40838344974f1a4c34c8ba6a00b01f403c8550a00706f46ae4f278176194c7934fa79f4e13fa800c1290d82152e264854a9fff1a4c7a84ffd85522bca6fbc6a51bed3fee31182469ff30ab41974ff782a604ca7fac1ed039d3fce03a80790329208e30c861d10453fc634186870e5618841a14fef8cba083c4114fed868218927f5c07309893fa615982e89fcf053c0964f9589923e527eec64f1d7e12447ee8f269fcb1d4c39b4fe383663f8631b85c89fbf08241a14fdd82ea16627edc2b30d1d3f66433872d0e013f5e04a80c69fab08247e84fd382b601fa7dfc6c51f7d3f461ac8e58876b0ed41e64fcf87023dea7e6c31f0ddd3ade75b84fe9f972024403872d1bb23f263808fc78c0a1c6a7e2c5e91f870f3c2ef4fc18aa61a3a7dfc5f71d553ef66c284f719913ed605d8c5c9d57177c2f286190cb23aac7da81c89f771e2c3814fb9833a06d27dbc6c50bee1bb4377851b064213f41e785df0bca18647328fb58336170a7d9c5471b893ec61d883e29f5f159c7a884911e7b3cf442f4fad82d613fa7d5c7031dca0cba7d4c0bb18a13e9e3fa883c9f4b150c2fd86ec9f4705ac66c4fa1825a14627cfc3851ddd3e760f781c89f3706840e44f998d323d427cbc3bf0f6e01827cac52109f93e4e31986a70e1d3e4642686d71f1f203c4234f8d9a6a34c427b8cb69f1714742b28699099213f4380872d0fdd1bde2ff86f69f1318d41e585c09ecb18cc7b24f87812602fa788c6a11e2210543784f858e5a21227c1c1051f0305440964f7f8326387a3c7c78f0e793df60ab811c9ef7083c1a14f7985560cba7bbc2bd004a05a27bac093018d3dce69c8d350daa348214bc73d0f1e0a5a7b8c1b305cd3dbe66c84f71b5d3db631887089ed718cc2e04f6982563d9e3ae87349ecb1a9c2e04f638d8e15047b0c6a30de13d7e35386330ade1c3a7aec0931dbd3d6e04980c09eaf1af44358f5710d13d6614f829d00fd3d5e40b87f1108213f42f48f558a361bd27a9c2ab06693d462b38f4f8c5e1c027a6c6390ae21c3a7a5c6cb1c49211624888449e930d341974f4786ba388a7a2c0e501893d0e31c87109e8303bc0ca4f3f8a12153a79ec72f0b293cee2b28dfc9e6b310c0b98c309e5306241d34f2183c63982788c6a10ddd3bde15182a100fd3b6e082812c9d3318c475a4e7d8d2a14b436b42998e7a1e3c14c4e778a4e1b5a739c203066939c60fc86029c6b038c0624e319aca17346de4e1987620f9a705c5210dad185e20c86169bcb194c7394ddb8df639da3b2c6fd0ec9374637c8e1890cb012c79a485985163a62429c03b1c6121461bc8f2884bf16bc12f484d8d7a3b6a425c3711c1521163258dd08fbf16bc3ef48438dfa3792420c5af1e2120fe3638f2090631bf477b482f809e376a413c6471cf904be026812e903b0db4738480d8df6203216fc15705bd20461c98e3486631bf41984111806a04422e7c5af0b9d06a601b81a8834f00dc0d343c180720f021dfc039077d0f0e01c83c2814700cc05140a58066029204fc033013d028601980a0814f00cc053412b808a04aa08ac035022902f602180bc8383011c0e041c3808e070a0dfc047037d045e01a8116878b00e41e241ab806e06aa0e2c0470389044e01a811287b301241ec43d780920f5a1edc04907b51c7e37d871e8ba316bc2e847d390b21f4a39fc8650e7d203e43288108fdb21943f647c1904e1f023bbc8270eed1d1e41387468fcb209c40e47cd904e1f923e5c8270f991efe42287be8ebf21143af4755908a1d523dcc8450f951e763dc879c8f2b1ee43ca47698f721da23fac80f0fe91d9e4078766904b20c4412481f906220ba3f5c84d10951e4e42687928f8b21343f547b78f6e1f123ffc7b70ffd1f9e3db87e68f9f1edc3e74805900a207a3dac8050f691e3e402878e8efb20143be4779900a1de234fc8530d3d1ef642987bc8ef721443bd469f90861a7a340c8410d0120f641f8680906f20f4340473f906e1a02030c73f00c11cf639e80608e6f1cdc03047358e6a018275fc6fb1d7d0cb637e832c866b1bf419a432f8dfa0cba199c6fd06651c0637c87008e131be438447078df21c1a6eec6f91bb9383e0288e0e9e57012c7954e6f809a39ba789c6a51e253b7e0258ede9d17013c745426d83d609b2731c1e91cc539960278e6485df01441774ebd809a3af2751c64f1d4539460288e509c8300f47204e3d83de38f208cc03d0231072602781c88397013c0e541cd809e07320e8c04f03a10f9e02883e687d701441f543e580a20f921f1c05107c50fa602883e8839f013c0e740af807602ba08fc03d023d046e01e811a8187012c06140c78096031a70ac03d1c2904c60268130826b013409a4133809a04ca062c04b018902fe02580be8183012c06040b1807602c2059c03b0165047601e811c825b01340964121807a04820dac03f03690f3602083cc9bdb1be46f64f2d80963cb2110c2250442303279cc52718c93cde21186249e6b02fc04a8f33812e189267bccf71a3205b46264f3198d205b46874f2f8a4e339a269c21504261a3c268c4d109a600ba786cd251b32164c6ce4dd7828a00e478647df8c921742391c6fb0c9e11b43918dd70fbd3cb607284751e55383e2398e0e9e57025c0604f298ca2)) (q (ReplayFast.packedGroup 6 0x26e28a4c65b228f0e0c395514590d21fac36b51438f6221bc74851419ebe26da89fc745013d1e3606a8295013e1d0c3c6513d856e396c176513b9d22183c19651398f261fac41d82d1226f136c36d51358fd620b236ed09f0db944ce84a8e90a26317dc379512f87aa3a8c43587dd08d144ae1b28712a25344ac89489a0a25744ac4db8633225641644db512d84020cb2895c699135544a634e89aaa24f18e482c51258486092415180ae9be30df46f851238d160b9a88fc2b3223d3b1620f8ec508be115c07580aca243059488fcdff05ce055c08d511d836618dc12150a3a14621a2550c6930d362a8288dc6650b1a1b5a88ccdd91d21445e35d89a2a21f18a488751158d360d4438151139be61c6a888ce9b0e35443e88489aaa21b133c347501f8c6e407a885ce9b0cc944262b291078d321c023cecf1d037a20643ce83049f3717f47cd85e6a20b39bc08381090dbf1b9436f868ea207396c87951018592069a87fc13121fb0424083868ea1f7022c06f80ad015e42ac05f841b0cbe4142230c0f702291166230861b08b143e615c8213069143de088831121eb1e9c3ac50f382aa046a878c5cd038143be0a881ed064939261e686351c913abe2a3855100f23abc30150ed8e6e43ae3a98112a1d31aac2e450e7877e1edc3a550e580f2153a871c0f1098938c67188dcca1c303ac26141bfa1a21312007c00f037d437e20483e8a1bb186430f845ca0a318f482850db8f6e1d6a86cc1051cdd3a7e3148e9ea1af0fd439c50d58252424467350d38d521c5a868c43f089e1892867c1df006e011409e8ed4a19b11240758027015d20de40b8836a197042c34750c981ee044a863c5b91cb501760f481c880b7017402d805f034e1de43ac8749218b0444004809ea18703fc08d50c18dd60c9285fc7790e9142f68408112a17703e408950b988ee14541f150b7811a02ba3b9c77b0ee542d63bc8758a16717dc70c50b187620f32857c6cb0e5542b604180bca157022c06f80c08cef19dc33e90a99d22429e6f5832c9d3f3a7c38050a58d3215943824ed780823b5a851c7eb0db142863028e90a13f1cfc42346798cf20cb284ec4e10225426e31886990e0542667c28704a12f080c12e4e198806386284ac7eb10d141b60cc81a6a0d717047c48e18a087010401d845aa06f0df4819c6bb208940862648a309d9b0df44f042999e8e0a625c8c15902412e360ae854900ee0652391c68706910a662ab90210532162c2ce85a10ada15dc2ba8722958b1e2c38348c58d324112460c4650a091c8e5278a4d0df61584391834d06b20d6c81b8a7d0e1221546ec88c10702083c1a589e1054e1aec8168e1d17222e3430684c90e7d23066ec906a8e473b244f08ecd158a21a43f887990d760df446088c5142e28c44d98a07144a04a405d84190992141427f872320520fcc0a480db1496063c819876f13961ce415481b91da13b364f08ac510da1d9c1be8a1714623b344d942998532425451d89e10d76419c43487f1146204a42a58a248533425414c856106b20d3452690370e0a126e42a8dd920d90a662c090950aae3b244f0849b14762b14433872d10d61f743c386bb06fa15840c6818b149a23044628a17136602ec51286990e02182c304863120122144821872303ae0fc414c449b947642542ab89e10b023b24562886d0e5e1d9c43587870d760df42b08a4d1182231450b89b30176165c2cc818507fa126c0928a250d324114305863110a240240dc8298a12b4084527509381ce02ca848c14f0265423e07080c4a11b037c059508b8ca23a42810c823204142261549018a043160c2c285570ac2278452683831c123bbc841899906b2272c80d885b0fe2408283ac51d20ea152a843c6930e09421626490289edb1a647b65021944a28c42649020a1070d141a3868b0c421caa840c7470ead41fe107834aa0f73b5483d507d8d5e1c7a7f7c3871fdd41ee3fe8536a0f318bc3835077820a04c283ac5970fda201a839c2a9060141c60ff900896a72d4c2488b4aa0df1abc822506da0ce27826edc6511bb541ae56289e0a087285c4d9864f208541a632b86cd07c2177a833c37d10194196154883aa0c70dfc38f505f86fe417a830c3511085417e3288720a0bb0d6c7ef47118d521c42411c38306ba3fc44118710a0b71ac441d50598d520d94388505786a2272a82ac205048d414e1028282a0a308143124a7d8c5e29f2827c1b305d9134e15984d31cb141361838302a09719542f3504986761a3a823c1bd1da13dc63558f70a08b1c043c5871ea08702ec238502f8a7a40ba820c6cd0d1d40fe31a86ab0b813efe3518fbea0371a6c318901aa07b17a478e503b8c621c0281cc649203221a470e4fb78d463eda81bc69b0d322c0a56bc65115ad40d636286a4a0230e0480850338d4a0c7c1ac86c50dea0e8c52185e9070219244d9901d1c3940c61c0829b074940be36386a4958b38748168651158940b63278e1ca0571b0c35250298252409e29084fe9ffb0ab47fe50258a4213a2810d0211462285c8118a428d4b1a9418f86f09fa318847e8502382520f5428250218d7e1b045da501f8366170a53ec63114f940767528f1c9dcf1afc0de8f1d1dce0bfa80dc3550e1140662d786bf1075405e1b78b6ca02b08541a3501388a21892808c20f1fa1403e0948cd2a01b) (ReplayFast.packedGroup 6 0x287c09490d50a4e289c361902b0de2270c34283510abe3af46674ce193b2160c50f8129115e22ac2c28a0f144a3b0424c8ce10abe135c2a9813513da0dbc6684ce193b23af450f8129171a283c5128ec10932338475f8527144d3afe5078e2713563dd48fc4c91a0ce37c4093c76710d904965158ebf144a15842b389ff083e190c31489d920ce0df4435886d103e1cbc3b3812523da287a092cff9115a062426785810abe283c7608163093206040c1859b0cca19ac6488127024a02dc20081e521d947b64ec906710da1d9c1be818909e604a46f881630abe135c09a8cd89d7f28ac2b0856713fe107c0c4836b1d7e2e3450f86b90e3e2894435886d0c52190c40f876713b243546f8858d0a4e058c3328a270abe17a48f64ff982aa046c86181030abd3afe1ca838f06d6107c2b08189099e16042af8a0f02c6193c75f886710da37a43b38183017626ac1c089ed13b2212c7fc883103fa0d444c889c30c7a06cc1215201804e00ac26a81690abd47fe24c91f8a3fb039c8fdc08d015947e605d8c629d8303bc76084c2a3ef1af42908f90a3eb1a4c7c5409d8152082c04e51f3944215a450151f18406212a8f7c63d015a11628f6c6890d0a1bb2864c139219147ae28a8130a3533b543fe8538a1970f8c8d483e6821b043486551e98866479e04180cb0141479686880aea3c700e41fb8ed4a3c3101c03f51df8cb218928eec40508f60f8a8edc48b21551f3e3e78060a3b311fc07280c0a3af1d14050842907993c2e04280d71e164712125c15d0aa10906120861d049547562eb8602a3a7172c0e651d18bba14d2860c15f218139960e68e650bbd473e2ec81cca39b246c0da4f059e0a063a8e5c0e7015d472607380aca38f0ec420183cca38b035c21880a0a387021405051c187e20f5a8dfc1fb00fd1d8e3d38762a37b1db40c751bb8116037c05751b981fe465286bc04921ad46de00b801f00fd46d600a801d00fd395e72b811a85c3396c08d42d785c20b5c34750c58e86431287ad0f5022d46ce21a80a0a36301cc03b8550a35f20e440985d2a35b00240504e579cae396a8d5c3b11c320f8c8d4c6570bc1023e04780910c49457e0f4915ea1db00d487651a7806a05141fe90eca34b037c05644818076039c03f447588ea120431250bf8d261c0a133c26704e61892052c0a5217e41b28d1c0f9059204428d0c07900f61764301519f8b4206523bec73d0f4e0c420e1c04707ea173439e877d0385467607c814509c23c3e0898f0f0a69466e2888109026146662438f2aa32f0fa41f58077004e030a8cac1590235464e24583e29c2701dc70947cb89163d6a001c7cb1daa000c1eb5191812a099c061518f8806122c7d84e1b81e2386a8c6c26b03960094061518b80720fe476a42e385c61e3a189c1470625462616381430221461e06f808b017d461676a86d50f4a0c628c1c085013d46060a680fd023545f68be8736a2ff1ce439b8745218b1d4c862517d8ea6045a8bdc08b0185375e07c8dd6a2f303fc08f5177804602ba8bac47f21552226444888d00fd45ce440888500fd1e3e0ab8120852b1e3c14a51718ef61cd28b7c41322db03c4261516b8d4e1c5a8b4c6430d5e3a4280fc6ab203d16fe02285bf18611cee39d85349c8f1cf43d38e46a2cb186430e8282a1df0b2471ec11d184d25ae0d082bc923718dc2e045bf8092318428a85be8bbb1f043fe45bfa2ca31940248c61008e313471e8c69026a177407e8c270d461aac2ee8047189a43bc62886d512d6246c27182c918be16fc6225165809231842ee8153080e1a8c2a645dd8bba012428a8c608bbb011c626804918c245942ee9167a1fa04d28b2c047189a01246308e191c5e38f42e3516381fa053409851618bb21774376515f833606d28aec2b904260d0a8adc5e71f3a177a8acc5c903ea17028abc635079217228aac63d0491454e0b39014a28f1b0c8a351138a5a1abc8898596a29703847c3487f90fe26ca805d00b10d1443e35d8e909f8715944d5471186c21c427c5cfbb0e3521362d7884c8aa71a342a9487f9f161a3443f89b9110222141c185538aa6156c6e9834a9f371c047c286d69f173e2c88789a30d8226b27c5d10f22a645547c586290c5626dc8ab89a69f17443c8a98f8b22aa26bc43f89b90b0a26a424c8645135a3e6c33285e91f86456c42f872f13563cec8ac4fc390fe26e436189af135212643229129134e10648a589b71ea221743ee884508d23f0c4d8514b90fe452a7cdc6c3225220ac414872d0fae456c4d38419108a3d4423489b1136e0f3c35085df1f361a3a8adc9ab221245664db91578d423d328aac9af10fe26e42c289a9135a44a44da85271f2245544d85135a26a19928aac87f13720e0c7774f8b90fe26e488791530b0a26bc4d48655104626dc31489ad13620f547c589aa9f2319142d785eb1f21454e43f8579137145460a88132a22f203c42a510f90fe160c4dc488390ba207c332487fa21e26bc2bb89a90c8621fc88b871a90ff26ac88789af1ebe26dc31486432252220c440887f110a21ac434886710da207c3f8872d0ece1c043818561069a37542ba8163135a1ae426489a306fa04a46f8818709fe1414066814908ca147c332866b03ca3c2639c8f08a29f0a241d4514d8c6e091a887d1170c861c6c433872d221e3d1c4db514b9046))) (q (q (ReplayFast.packedGroup 6 0x1afc0de9220a533023c05740b381d202ca94bc6190c3e115a94ac6470ccd4a4e2fb92918d8a1782947cc531a4605c46664def8c6a17046f785c2a51b456493483cc87670ecc1e6528b87fa01843f384a6a5131a8c2fb8fbf250f170c2e38403076218d41e652858d66148436d528382b204721efc05107be00ba940c1ed039549fe07591faa4fb123c22c480f901e20a293dc27f04fa197c7ad5279848e46ec13e5277848e46ec82952758d1a0cec2af52738c4a108c20f8427084a49c41e6915f0b9149c613f8edf050d39ae353863324d239c42ee8e6aa4df009c060526d8c06170a935d15f23aa39aa934d15900fa103c0da85c29f1f1ac432085eb0ba23e3c36c422b8c5a08aa8fbc69523ed37be0d78deea2b317248ac81b4a4cf205c2e95265904220a2931c203055a06f417f825b24c31e1c3cd525f9a8e089c60a51238d06448a92ec5e90ccd496e1078e58a4b331448a88c30a4af3dd40638095069149560b68c54a4a74544099814d05d1494620f8e94a49f00bc02892308f5700b41dc9230897312e43d5524d8f521c0a925c353132149261048242a48f428c8b452458d861caa921cfbb244f21543079226a48310241f141278ca202ec0938e90a47f1864341872a9f773eec748523da22a3b94830512d85560d3c896523b86121ad436c51af8b5e46ba0dfc0eb037d3abe20a8eae9fb318a47ec522f8c5248ba0eac68720b902960ea80a48387076c0e140038092000a87bc14321ed3e4635e8f90a0531b0481450398df640e230bc62b0c2d450e35d9142a45b1aac916523980e6430a29bc3f30a6d48660a59218a3eb1abc8fa512f8c9e44ba3cec6bf0f3941ae31a906a8cef183433b50858d82421242cc64710b148ce1569232a4631954918510f8c86443a90dc13f2435483e0fc920ea347050c8d151d583de47528d5c403235548062129200a31b038c8c650f183b643c2880c1df22013e963628fa4a0630d6c818523788fe3d1223cc40908f148d62098e70813b108404e50c183f643028e7c1ef239d41b60ea906c909b192c42650b9880a42e2856c0cb215929f63148a7c8fbf1adc3ef48418d6e210240ec6fd10390b7e01e82de934b21fc4d251a5811646928c8c155218545ee07191908b7f010c2df40df81be45ea7f1c6ab1fc53ec62018fb09c1f10147074e638336398a177c40305dd450e1b891431ce948ce1008371065948c6364915a9fb33f6488751d1856e4742917cfbb221d48b60d98fe308a64552915d05108860912733ce6720113c3e0a28f0ea4531ec44308704a44f383419652258c0a182c8545223882a154277cc1f71df117760f881b48a6f04fc1d684f70786177429b522190721e5c17f42e382ae0b8a8b5c58d22d5487e07580b2a43b101423b83e885c70b8c170521b89ee03ec09552198daa0c5a90bc6cd0bc94856022813f0e71484e0ed81990351484635185c2a41f08dc152474188ca03443a287410f721d341eb800d01794836072847f1eb5427607c81452139482e0a58738800f00e43df8739000e0efa904c0e923f5481e0718f86a40b1d0c8f3444d81d6113485b52038c3218841214e1b83f2386a04dc09b013218928f7c0f103f20a9223cc5d508f20f928e8c2b5005d01760cd805ca2d70fdc26f842f23a20efa8b2c0e310c937c620c8436850b1a1434486f084fb0a14310827c9927191c12e417f8c6645aa092c12502fe2882612c86f0e4120f62af84cf0b111da61bf80bb1849139e2738df08a270acc1ac8df689cf1da44378e1c830347bc22b417f824a20f42738561117628fc8f9817f030228f4289856123e6056c649855f02c645948f6c6c31ec145965168189148232444ee4c9391761a14344851302b61bc2289cec31fe6065424080ef03050606092817f145a20f4273852121aa27720bfc125147e47cc2b0883d1ff2139c7618ff3099e160c2af8a4102c61604509864f192628f4357871b10da1d9c289817f0a321b3451c8a3d1476180c2f58dcd09c2328a0bfc8bb1d863fcc0c48123029e06040bf819509020dac1bf80b501de03b422e9165135d144e2c18a41099e16042af8ec30a263b0445d88b70306039c04680ad0c7a115c17783b123da05947268209005e176c15c81ad034547b60b189f102d20ddc6f0810d06a21aac4e34ebf86a627c2649c5811d821b1c267855f1926060c670c08d02d21a8c0864c938d8e133c2af88bb116e05940b38c930a32338422b84590c7a4722670c6a307621a3c15c802e9927133c2af81651fcd20f651f841f23e5139e0ae819501ce03bc2b08a3f23e6060e31a845c824b20f409285650ac2158c505841f0b023fe40c1858d09c23b0464e4183824a159441e84e70b02324a093c1270305324e50d8a550312293424c87f70d7627925ebc14f1db520f6092856509ce295451a86b9107a152c3f888691d9e293241ec1250aca28d409489e48fef3b3c6f9859a89cf158409285650ac6282c20f8ff90312160c5c687f709cd1fd60708f5a89cf159451a851d0992279436081290a961fbc3fa883d13f242446698c7117aa2f5c1bc84e7136e20e480882a9139d20f637e836f055a2fb464984e710791fde2c18a3506d60e144f289b70d8204a42a587f70ed2061405d8585143504962b08a290ace27fc20f81250b062e34670838f07260e0c4f689d90b06) (ReplayFast.packedGroup 6 0x2ef61bd908a8dbb1b3497742f185e22772265c29b22390bc617889f1099618cc82c85831dde0ab435a86fd0d2a28ec5168a39138e132429085af0bd60c2436e44cb8996290253dc5c1238e3aaa475d34122d123a626790408997132c4ee45c386ee45a2265c9f106e21abc178869509960c24309834d069e1a9c3198f43147626548b49247048621a42f485eb0fd617042e18a3924f2471c02e92171459184e1848371055a1abc37e86770c264b12265c9c705e21a9c368836502fe3d0c2b0904f09963f8c952901f0366377c013807503f24c52265c9f106e22ef443487eb10d6207c40b82ad0d5e1bf434a8bed15222a4c47588e914f616bc32492bb203217ac9a1909f061a0c2c26585cf0cce1b5c332853101ba124c3e7c7cf2381413e17883650d4e3d0c31993551fc64a940d98243224a471c015802d0c42456c3459123209e0c7408d535585e20d940bf85610d4e3d0c4ca8bed93e20dc415686af0dfa1b449aa8547147645a44348bed14594d5610083711476190c8b49343228621ac3ea881f140616045098ecb0832124c112843a977b45a47598bbc84870a6c1214fc586e20ab42af816326aa1c7a5b4c20122852d8e0de87ad0f320bfa10bc21716b700a40b444d9883219947e2846885e31364178836f13b92c769ad85af14710bc626c8b6716d22c7435a86f90d2a1b442c1854716b613242908b6516c61b2409490290fde1fb4423927906120bc4578883917aa1aac8b35267a4ce1fca5b4cb1d09b20df45b444d989b2160c36885471b5e148451644d993ba27c451f8bef055a1c4435a86fd0d2a290451d910f1d6a21a43f584d910754d6e5168a3b147217ac84f53358bd63c0e40e8f031e39136634a84d924861b6c183933496c716145b1535986aa3eea75ac6431fb12a5e37e86950e222a4c54b8a91221e18a443493291d692fb634a8beca23b081488e53578c1a3a4299dc6d11766151c99d471184020d4c84d8ee506590d861b08e590c3a1c425f6c4c90a422fb441d53559bd60cd29a9c1bd257d4d461848d82a69f1be441c883b10ce216c850534d8bd6173a9a5c6af1d9d427e34a84c9213d4b7e26492dea39702348e542d585560b52278c7eb0f8a1a5427892cf0dad4d261bb912ca68f148426486950f8a1fac9a384eca1530dd4328820321514d1e9678e0aa68b026c0b453438c5a18ac53d534190ce37a489648218ca610644104f6d86a620c47b65243a486271a99fc621048d4cf632891f4a1434284380533b8a4236ba1efc3df07920eea99cc7010c62265299bc8670e5a37b299ac125132a0d8c1d153338c9e1c6a998ca1320d228e22e9c6490ba53b8e1a982010c623b8a921c37706a20aac912924322294cbe1ba908a9c8f078c723532d8e0218a451d532b8d66148426487f10fd613f47e28e0aa6531fac34a86b10bd6416c26c86d6a1370d4c84d522986a248a2936c1b524d249b28c6c1eb23194c9e1b9923ca64b0384060532383d60a92990c5691e9d4c560578240970721a44064b7f8da2151c2b98b7f262a2e0a98fcd9d1b421b546c0531d8d961a3a98ad1f3262920c67728830a6371f1442d8f4e85b30b643475319a3e628fa98bc03f007a0bb298ac5211b954c4e6508dcb09c636e2988c7eb25754c3e0d99202a61b18fc312530b837a174a89dc6fb22754bce37e8de925e50836106855ea61337648b453078f1e327a982cd3519ce05ac68553038c8618a47dd5119a232215233bc7ad0ced44ee309868110761ec433bc8692275184e3098676a603190c8fa5229a452210a97fcd9d1b26138c64752fd8106032c05152fb8cba3b1a5b1cb5b16a247dc5b152f98cba38fa97bcc6502e2339a97ac33d0c494bce33e883889ab14846c7420d89aa135c1068624a01f148480752f198b633540b88d2aa5df0f7c8ad52eda556117a975c3871ef54ba632a85dea13f1acc84f8e0aa5cf010401f85c8a5cb0f548d744eb899213aa813c4c9204d4b8e20f845ca5c315a4506505b8b5e416a96fc5211c164b7696784e8a5b71d543f14dd1855a1a646e852d9a3a21a3a96bc6990df24b5626492b28cfb184c33e832c9ba313246e852d38d464562460c1290d8223040c352d187fe1ce2967c5e9077a1702966c6c50bbd4b2e343868b0de54b2626c86da9ba31b046e852c7809e01442f3529d8c824a72962c6b5055244e2961c1bd104d3c0678084a6a583066c0e552bf8c8217ac35885d0a2e318dc2e243038ad22752157c56913d107061808303055e011c8b881c0a57b03e408844ef806a00e427752bb8bd61ac436c52b98c8a199a959c5af2565084672d811e841b0844106802ea56f124c6f852b58d62173a942c02d07924562705c6951c1549e634a9284a04b132481252778c8a49da79bc65f1e6d382e3598e0aa4ef124c332512583664a9401391248487081493c92771cc6090a959c6bd10754ac632a86c90bc113ae29084eaa55f3a0c80451398d2a44e2956c40d07994aae30d8623049148ae31e82051fc606cc91552a9807e00ec120442b885619aa953c027005605a2813c6b3204d4a967f1901f081e0f32827c6ab209d419635a9064816303a405852a384120acc1af8348a543293452885eb148d3b2e3228ecaa53f06f47c7529d8bd6199a94dc20f068d37be3558dee88ab110c22a8624a0ff0e1c83f52218b5e)) (q (ReplayFast.packedGroup 6 0x4894381882f108513565d88e9909aa15d42fc84d1138917e6735819103261a5435a8371055a1c447dd86fb1db2359c2b09169240221a47d49329083e18f42d3904309a2115c51788b3203e0f2c2fc807e9cd70ab41b887110d2a1ad46b386291cd617a480f8fbb89a2264a7d4c569254a263276cceb52042183274cce991db13d0e2688b0c9db3134451a4ec58c86450a5dbc07500e60c925bfc371055a1bec35a8695176e132484287ef0fe22dfa754c22d046e189274cc57517613a3e1d48e5d074520de2d788371e3939ae8b4886b103e190c9238667060e453a54bc65123e113461be8a9687bf134475383df005d396614590709bdf08248a64d67952e28c26adc6350d562fae34a92de976307544ee4a93861241ca42cc12919c9210e9128fba905f21543078e0d1ce913ae2f581bd10b107562758f4709d618cc0ea8a93070a4164711834d0716160c36885470d6a07541b5869513e226bc4e38a2d0dfa0ab44218309099214843d68beb107513ae27581d51ab6075454983850b061b442a386b50d2a28fc4f889af145a1be415684c90a4204a42c28a1301762ec44174d5b87062902549ca4109d713ac3198a9297db06cc7f1845304812a4e2758b950d4e3e4c2b08a92972b1a9c7a64ad38d9a29ea549c1d506d628ec501864322d218ac43588690faa207c3f8882f15a619942498a9295a718ac2f485eb2662170424983bd1be12a4e2c08a1289d707542758381147e1ad40ea836b0d2a2a4c43488670fe21cb4417932115a62e0498c8eb495a707541b58695172a2b4a5ead2a303660d863558360972b1ad40ea836b172a21a43f5886b102e133c37d86950ac221fc2c08dfb14764d4c509833f1eea28e405d88e9179e1aac4e3830925924192275ca3f03aa0dac34a84eb26322b4e75a8a3a9527443c5de8ad289d713ac0ea836b101a2a4c43444eb8e3207541c486b506d61a542678b9510ce1cb4996856113e213ac921829b24560d8c9874b959d2216045ca4bcd870221fa5e0c4c910752efe156833497670c247d446dd803e1b725d8c7ef10722f340978bd49707041c09a47098e120cb25bfc86926ae20e258ec353201a1c2677287088c1b4d3c303860d22321c0256ac63b0e292b464348bf710752a5e84287f11705296e321922e89d7107c35a81d506d60ab454b8fc50cb207f474744d586a2184a0eac1d513b90bc634a84ea83ab0bc40ea8823147e0bc426a835b03aa160c2c28ad114b62a4c3c2887f132a284c51c81ff06f2194c7544ad183aa160c17884d5069a083c756868b0696157497d86270d2a1c0c42d8a938fe220ba52dceef03a925de31487008dbb019408e44d585e207544118a3f05e2075441184d520ba0a9c70485830aba296c4bb90070aae457474386550db9296e37c93191d2a195458e49778cba3a1a417d0851459135617881d521060bc40ea882314b62a4c41789770da2151c178887f132a28b44e3835506f21352549c58303a9296e1788fef03a925de1788e590c420acc1a2901103aa208c857882f05e20acc1a28e590c42075441189770ae642bc75e93192022457434a8a7d0e02216c52d86dd83a21b7252dc6c9265628b2417c82f15a925de17882b3068a075472c8621215e1874808915d0aae16147628fb1246228b451c8a1323ee28ea417c2f103aa208c1bc8a5a8dbb36c467482fd1acd07560ea8a40879301cc1524361856644820eac2f107920d741b0863b1c1207542ab871686c31b4417883c906c20d7437d915d0d4e18cc9349159105e25dc1a383450c420854153868b0d1a0aec36e91c722b649b403c812d0aa2146458e46dda5ce4a1436e497785e20f241ae855702fd23b63538f42905f1a9c1ae915d0c6649a41078ec924e61964735926b24da01d493d436185e20d841e443c7878e115a36ecb7f258e00ba1e4c2f1148220bc5d983c9069a20bc4768a410df61ad41be8bef138e0c249628869177a45a456943c98c6a107c41788ed14821bec35a82f10d2a1b7408f83c904124c341be8e9117de271c64a886906121fac89b906487930bc436e915322ba18d41e4868725ce4a145f646dd857605941a243c986fa0bc48a9915d0d6a1a541e489770dba4cea4bbc2f122a6457435a869507921b744bb9338879318d42b083c900823b12417ca4115a20bc410788ed14821b4420f86350c4a4c3432c882f069a0d6c35a869515262c3c5df8bc106120df42f5924695271ad434a837d245e3eec3188a92905f107c10786350c4a19648ae91531d923f3c0b28687105e2dfc14d903104fa038493d4b7f8c6a4b9c936928500ce00ba476c2f106b2396430e901111da2904368854705e20d64159834502ca396430e86ab25ce454c8ae8fd520221a541be8977267636bc990852116fe2ec41e48eb497674c642b9887f06f636c25cac6430c9e2e52568d3190ae63b62548c15b0329296e36885471d7a403c5d949778d6a216c42a87f11bb22ef48428aca8dbb454c8ae83430c421b745de88670e5a4ce451f46dd920a1b7452d48ed94820bc41ac86ab05660d140b2915d11d207448a98fd50d6a1a5447693190ae6296c1bd8d5b037a28e2476c6ab25ce0acc1e48a5b177a21ac43388170e5a23b481d897715a22efa476c8ed15222b4681e8dee94b72b5452d8ad106fa3a621e4c5611d8a0f245f6c8bb005d) (ReplayFast.packedGroup 6 0x1a540d486b5055a1bf45698d5b0cee216c3e287eb107613bc58e852124f2382c274830d06160fec5fc8bf70b5216ac5f98bdb01b623747844d5b83523d7c52a4ba58d5244aa569c69503521ad415686fd0ada2e945698bbd8e0218a45274ba58ada2fe458e869503521ad415686fd10721cfc42487e924f20c245d28d5b16312e962b68f92963b1c440d48a36866b0ab41b7816b06692b4e42d8bf910751c462c1871094ff18cc973487b8c622c72417c4df193120261b290d28e231a540d486b5055a15d40ea852d149e0dbc4048a550c5215943c687112212274453f899e90130dbc0d486b5055a20242b08f92901314b44048a0d0c5612844178a490d4e18cc56985e91cfa1fac43d4809899e15c46fd858102c6287424c8595101205fc6f48f48971301cc25f482f8c8217ac4174b078c8a12643324a858c66416253fd01f10b617a43f58e7c94c711bc475ceed0f1121ee405859490ef0ef42f48f64905f44d473e478d8d6a0c241a890990db519ee1568f168cef1c047a786291711184e39f88490fd24b7473e460d84060cb2266c62b1d95105e2938b9a8353133433b86b5082e06a45de89b68353133433b88690fe228a40d48a1b0b02359a0d4c4170cee06a4266899d10d61e1c4db83711cb2293226ac4990cd510e6250862b0cd5105e76e88690fd6133426a86770d6a21ec4338de9049a06a4266867706e20ab452685eb082e107c306833503fa080421c460d849a105c20f8677099a293436884d50b1621b43978163145214b430988d311ae4a8451a86350cb216041068a1b0ac23b1220bc677099a06a44178677099a06a44338de9149a17c42f586430bd221ac26a858b06e21ad415686fd066a39d42b9899d0c5a19ec50584170c191b4e3218664887318d48ef8a98882f190c2b082ad06e2219c6f4833502c639d443487f110d6207c0d484cd09aa19dc35a84a10c56158c3358a85174a1b4c4758b070d5619ec20b8689099e3aac5cd83cf0a4e13f220bc62b0c86207c3ea84170abe186c21c467b8dfa131c33d8417104918463158a7e8c1b17c4321886b103e1f54250862b0cd61b4c21d86110c191b4e04282250f191836436872f10d220ec369859489e3196471f41a98352183443487eb099a135433b86b509e221dc80f85e910f739f45144877899a19dc4e7460d899a19dc1b886b522d22ef456c44f18d2e0c2426684d50cee1ad43068868835306a426584cd0cee273c31b82051e6e133426a867706e21ad4184869709e218363f586db0a5a28a2278c8691d22193c50d44178c2a105a266c4d51c0e3a64531887b10ee0d444c3869306e21ad41568ed90c1a3d0c82286270c0a492c748852d099a21a443686ab09e21b5c36d872f061a0c2c08891130b2a1d5c0c683ff1da93b6653185652495381e34983710d6a381c7dd85611db2281c31790449db33eec2b08e070d2606a41b886b50da20ab431e8fc5203e1aac0d98fe317da48b49739157081e39c410588c7144a3b648e888e89f8b381c82b8a629f771a4c26a83710d6a3eec317856720893eee34984d506e21ad47e28fbb13fe14b42b28f430dae3f2e2f4901e9f77107c703869309aa162c1b886b5144a184c2b28a31099e3eea7e2ca6306a21a4c26a83710d6a0ab44df841f1386159430684c71f773f1430590449f533f2c2ca4f439092211c3968dd92141381e53183510d2613541b886b50c8645a43148eb510d621a42b2881f0fd6446c2f4901f1385135626a81d5144110e633292cf087113567dd83711f5245a4433872d0cee06a435a832709aa3d0c31491151386381c26589aa9c0f21b43b388690f3221ac3c383710e320ab4193824d04060e242ba8577143e283c09480bb20120c040c282891c0d3eee7d4867703520c9c26a837114521a4c9258a5a9f5319dc0d4832709aa289220bc4171f893d0e33b8a289d330d4c5314b038dfa1944101882495a31aa4389467d8d2e48ea33bc1a91c45184e5d8852d0d2a1ad436882ad0dfa13cc264854715a23b720d4cb0303520d34531867d133a0d8c4e741a9869a0dc415686b50cee1fac3cc87930c260c2434b923b05a20b3c18082ff03b606a43ac90c8835306640d44b998a4e1652581c34d15ff48cc3d8886f1db92a3e2b085ac94c71ad434985f88ef317ac42641a98ef206a233ec34d0c260d9c1b2867d0d2e298c10091430c862c0a33ec6130cfa0d341b882ad0d6a19dc3f58793061248ec16785e9034a3a3233ec3651385184e1a6867d0c260d8c57f8581151d2c2e7598a42951f19f41a686951d322a3a57fc6951d321ad41b88aff22d23a443278b988c2719f434a834d0c263a644e74aff90ce37a4919899c8cfb19f40ea86b50d2a14b41a68371055a19dc3f586d70bd244ec264861306ce0d9457f8b0b10ce37a4919858114c92c2e8b48eb3161641a45214aff8c260dc435a8aff10ce37a491989869d8b12642ca4affa2d23a443278afe9cd70804762467d869a1a5474c867d1cd53a6635a85f88cfb0d341b385770aea1a541b886b5055a1bf474c92331cea19f43078e9110d220ec26489929d331ec44378e99205a284274cc7ad0fe24212735c575151d2dfe3278e90951f1a541a683710d6a2dfc8b486131e86219c1b18a8e9acf421451a4a8f86e20ab46f492f324661324547482f840226722fcc2ad06e2)))) (q (q (q (ReplayFast.packedGroup 6 0x498a9a7ca2b14aa1594520534389ee46a29a0c99f13f60d4c52a533ba36a02b253cca7906aa0d4c57b533984aa06125bec5650ace2df2998c6d51cc14cb61558351059d4ca68d893218822130a98bd3211479134e355931709a54c865d88ba0a62b14641e7930e9df7104477d530f9dc23a942e9530d976228f2983cd371b96164c6e34d4b9aee352c1118c1aa5f71ba472952ef86aa2222976c6370bee4842974c5910b1e371296fd1bf0db54b7603280690a9144be20c912e9d97193c76552c78caa1b249634f319e6234e296cc02b07c51aa635186a8a59f4a4c31b85f700ba4842354c5f70d5139561338864824f0dfc0934473880a395425f84730c49478602891e0a0830df41bf8aa88e2f0acc820463b8c761c5a930ced124c209823b2c2ad0ec94b260a89076a58b3c1c29d4e838c9a3a0a952c35304020dd4951c6510e394a860fb82a4a50f18c49ac4dd186e2374280ac0bf1f0e4052942d091074d2f06360869d178149ce35c8e90a4db19d4381464b8d7a192a8efc6ab084e4b6289dc4c90d7244ea84cc63121312a6e35f8a9a8e6737ac58644cd85161332199c73306653b4e769818ea14f477c42a471d8e3a49b433a90a6a4db3a44338871ca21f0dc4887526b8c521c0a741c36d0cf606f4741825aa4d318a491e4bd5840a2f52913c1fb0649447e355805d039207b417342138572084c1a54ee98d56447a73dcccf02e23152325c64b1cf52f5632e8ee897870d7c5ea4ad586ce2b52421d2251086489c3814bbba37e2f0c28e8bbaa4cf1aac01f803d05d51aa636486550e221aa42f052599dca1832926cc3f02fa32ca925cc51199205c4690524383aa27825b0cb3b03aa2d8291dc63d25d948b605d812924b139de3598e76a457062c0c6877ca243107c890521983920c6c7474f958d663e528fbd0270252279a8f8c37f06ee2aea8efcdd91d712cc65ac81a9166147062b18a0aa37f14b45d85159828e063c7698310a2af06a44f2514f86a626628a6c35313d944de808887ea26b06a44f6512b86ee19e2892c78b0e4144862b684568bf30d4c2fc511b86ea1c8288cc5a10abd41ce8398a26a22f26d475c89e28cf31c8438f860f0cf1444e435905ea2171ddc3d250d3a4ce141270bc6fb055a385c73a50c98ae6371a857c37d1d69428e28e8bb8a143190c390509f83fe324e1458c929f4f132428e8fa6a13308041a9924c9e77126488488571e753e9e37e82ad02521b047d3476582521d92841c0f1097d41ce2b48a08a0e31aec2fc4a638c8e02ec72c849914c54196314910910aa376476750598c524422418c8312135413e2d08dd4a087012402385d2a0830d641a2503f9f0a2b4a81ec65d0e5540a62b68dfaa0431e2c852500f8c524afc88b8700a01b1abc851934a958f19143238ac69f8b4d2c7ddc4a109813dae0ba8c669e931b1c3794f438c86442c7674f17882646fa76ec6b91d9d3b6624c86290b2a215c3804ecb8d5e1c6a755c2a90d3a20e274cc78b15a5098e0f5819f04c60722238c7dd08e108e611c92089c7f04cc09686c721f9381e6bc8c8509c635ca6b3cd2f1a6a138c63d4d5b82aa04625fbc2bb06952fd63ab8114977b207c3d74b8981ee43b25bfce8d22be17821e0c3fb07812d8e31a92848e830fc43a04b1d83ce4862265c36309952c3635c8b7e8ba71adc2e94ad38d324c822d4c31b0b512a6e1568b630cf521262b48dd09013080c95790608e231b24974461384064abc33d45a983ea0b92186ca350ad228020eac7110d2a1ad436882ad0dfa16a40ea85470a5a2fdc40485a903aa14b436887110a8e2fdc18686130d2a1ad415686fd138a0c2436d8d89109220e426e93068cef0d3c54d461383520c343098677161a15945694b0d83520c3430986770ac22e94505856315a715e45d846778ac24b845d28a548c270c343098565176216a62bc8711035216a451b4613861a158433b87110d2a1ad436882ad0dfa184c0ea85470a5a2fdc51a8809899220e43f790288c2715e40d4912714a916a629084c90e221a5435a82ad0dfa04a484287ef10722fdc7fb8bd8861b184c2d484c9061a1c4434a880903aa14b42c28ad310be1cbc2ca8a3109322842569c7010c5228c23c6c07b17111aa602e92868c2716a42648711146a1b4438888090a8e07542968dcb0b520c342b884c90a5a1b442a38a31140212846e285850975181e1b78da68b531c4434a86b50da20ab42d48607101207542a3852d0f1a2fdc34a86fd1076216c38086291395181e34a86b5055a16a437f87110da220240ea85470a5a184c3038bf50e0215cc42d87c50fd613a473e83bd0bd240fa309c6950dfa20ec42d87010c4e184a2d4c7110da216a440481d50a8e14b45fb45a98e221a5435a86d1055a1bf441c873f0fde21243f4880903aa151c2968e7d09d21aa481483bd0bd23d942d446a9855a1a5437e86b51012075441c87110fde40a434a86fd0e7e1fa429684e9077a20e44248e7d0bd228d43548f6a901315e418645a98d6a0ab437e8b0d06121b6c4248bf710710c3638881a90b520c3233bc63910110c3634a81a90d6a0ab437e830d107619dc42d8bbc861b0c340ea852d0da21c442a38bf68cef06a433b8a548c271aac3094677861a075435a86fd055a1a9c31986138a5a1a5441c8612861b1c440d4830d0b53132451b430d8b16) (ReplayFast.packedGroup 6 0xa241a6824111ce06a41fd88ee90e71a4443948ab913e230c31486430076010475c837b10d63ad440f856124fa19aa216c89f115600c41e08879085a23cc1aa893e885b230c44f88ab078221e431486431712249c48a86bb06f610b25c4c8c3113e22ac43c828b171201ac018806f054a190c01e803f00821a645f48c831ada18d42e284e50bd23a7a5f4c89f11560f04644887897130f041a6893f80622e2448089150d3624fa5c4c03100da01ac03780710d3245cc49fc8c324d621546ec8eb9112122ae01d803f04120d6c8aa489f91560dfc44f48ab9186190c01888fb12021a642b488ab1fb223d2455c03106fa23d244fc89f1156230c32186990ad23f6444848b786ea22da49ec5670942371a488c5f911e9238e35c8f8a916f080c95147c386a61c72216c69b26b10fee01e803f069a3c7c47143c1807a00fc35583591bfd0ebe76783878f1625da018c969006222ac01d8041070e15842b4856509ca138445b889f08b2168c6db43879156230c1c389690d3242bc4484031915625a434c838700620ebc2fc8890875f00c443c88c312d24aa41a688ab0d320e1c93588551bb2443c4484031806224f444c40318062230a168c6a310e50876036806b00de01c4444403192220e1c4b486430c6222ac34c82d10da21bec01e803b006201046018c9917a6089c111821d191e49ac642885d072e0e6c40b881f104a322c63d86d9075e10b40ef814701a60fec1e087c30f7a201439b90430be524667068dd92255244601e803f18fd2396435881f0da5232e3558fcc8bf31aec2fc4873807e010431a85c88db3190c33343e7807e01041f343e1808a2e22168c3e119ba21546ec8387119621cc36c8cdd10b61fac1c3896911961a4c35782d10db60c2444842d192d223941aa806f00da0f841928cdd10b60e1c46586930d5e1bec02088910f260c24154913905a2138c5f44873a696259a36cc91112320df48b443e199ba216c3f5885d103e25a44728631070e232c34986af007e01040378071057e1aac80890e90b8e18d42f486030db21b5c183851b24ce1a2c34688731286253449f85210c8619944a2849307c22502439c14b006206a44938873126614c432186670526391a66ec96911ca18c44658693007e0104380870306a6337480890e90c6a3c6a66ec96911961a4c47286310e063226036806b00de01c497748e591ca24f649e887891cb00ec01f88e51912239a472c387119600ec01f81a911ca3226102829b0c6e09124bdc6430c523e2a4b8c6bb1c2d25a653f88d292c701147b443e180da005c1f08fa092c3378c4aecdf31d9525261a69078927b0d6c954492d8c521c1a1c3c3871c4e236a494c6291e750f9e3518fe0870f0e1c1f3893c9247051c64443e7870e0f9c4a1857912c601b40388551124e0dbc4918f4b12c1248e0368017025a249c4b4852702520e1466943e787ce248c2bc8a3c924722640ea889087cf01b400d80710b1615441f38585125213cc1f1894903aa248c4ae8f9f12592576296895c929301c400d84f307c614b44a083851dde25244aec3d51b7924a64948f4b128924a60ea858312510f9e49b806d00d6005c00d806f00e20e147128eef0d9638ac4bd83e7026225c428e858512ba0f546af8cdd05fa368a4c1c3d51cd9254e49d81d512a525be35885eb1cf90e1e46d806f0cba0e1c107801912de0a1c77781cc92df01ac00a89558b0a030249ec93d12de260c0ea89548e1318c4384538f807e010431a92e70b8a1a8c301503fa07e382a954c29b255129fe3538a7e9e03479c2328f00a647038c991538d81ca101423d84be852f198c1ff8296a7172e4435582e0a61b4c345104fc793ea4e5c4fd86a313ee1aac4de86911f8e27cc2f5938a9f8f3f1c4f7938f13d641a42f4939713f61a8c4fb86ab137a1a449c5d38d20193f1e9c589f11f8e14744f64fc7a72e27ec35c938f13d61a444fa8edd10d21fac35189f70dae17ac4f98657271627c49cb89fb0d721a0c35389f913da4cac42d88691f8e44229c7d38b13e21a449c7939d13ee1a844fc89ed273227d29ced38f272e27ec35589bd0d221abc76588690fd64e3436d538fa73a4e3a9cfc6bb13a54e769c591bf13d94e6e83489f2a72f27b42c289eb27164e5c4fb91bf13ea27c434893990d4e27e29ccc5651db14e5e4fa938b13e21a844fc89ed0b0a18a44f58f3b272b160c4f75393a10a27b241bc6bf106d4e2e9c593918af227ea9c5d38b271f1a8c4fb538ba71627b29c6c30913a54e2e2ba89ef09a2274a755ceab13a54e2633e89d2a70f05540ca538582aa467a9c1c26f017d0f5e1d683d6a10342048e1538187e23b528dec3f51da9045e08b875323794d7e071935ea6ff03e4876537d943e288c1ea8a0e9dfb0ff42538efd0a694dee02483f31e114de60f190f6a6ef276c0d489eea6eb26ec0d489bca6e7226c46781a911294dc63a3809e971304e45c4520b87e6482a83bc14f20ed4dbe2d1936d81de4dae0ae8194a6d3039c0ca53678822153a5afc9f316be0f545aa5365804643ca9b1c0e103294d8629a91bf0a714d7e1378f86802743c42e6801307b14d7605f802302594d6e02381db0e6d442e18a910b034d4d5e2f486eea6ab199c74e926a8e1308043844b6f83de073258cc9d114f329541a889fa8cef29e45b786771631498e35f864d06da)) (q (ReplayFast.packedGroup 6 0x2f8600a91d097ab005477c4bcb802a386a2a9c0150aa52ece00a8f58971300547bf4b31802a3bda582c0151e49151600a8544958f00546e94aa1802a3bca54dc0151ba929fe00a8ea69303005471c402f802a00ba03fc01500fd25e60de89788447304c1118d4492f3192c7528b0c92eb073c7fa81ef0de925ce344868522cd25b6892926a8e9f00542088eea89533cd40be8175196d02f609f84f708ca3bf2051c08301961d143a787e3014602f414584a88ecb0dbc3b248db81fe236a457c049115d25a61bc9046878705741e149678092482a269c2b309a5257e5d88b3080df124c037495b8d364cb24acc14f0329254e0a7919e92a31a5481249458aca47024a1c693201d25061b68a9a800f04e4003493f81f24622168c0e505a10f5e1f783d6807f0acc01f493b81c64e0a49bc26b264524ce1c28bd4923b190c563490d8d563fa2484c6ab1fb50b9e35582e685db1aac17642e98d560ba20abc15702b21bd2483c09b1c89241635c8fac92031aac92948fd89e6435247dc69b245123de357924691eb1aac89e48e18c564ada00dc015082a07e477f400781ee0442002c431000e1d140508005001a006a46dc155023240440b448d3846a4822457c0db270122ae1aa89d091471cb46f482ab222a182c196489fa14e3d3a44cc7dd0fe5224682c88ae90f333a463381711a6d20860b68c2e902b05d40be8cb0892b014402684cf0d8e146205bc419092a02dc23647cf86ee3db23d4d0590f163b72306c48d090e1892175c6ab05d517162868ff689b3054409681330a2e43f223dce35091a4592235ceed10650fee00a8e1e87cf005478b40a781a6029a1e1cec30a9d0f061d683ef07850d7e01980cb0e690b4623d80c084a3034c06d8c1a849f487c057823d011d0916024852f0a3a1f3a114c07700ea180a10ec6b30c8a0f542f585cf102a11a20fdc0150d121bb414281fb1fa5072e349869b1609030e01a803317f902ce0ac938a80e3191440f87dd09261362037c4190c8a11a2036c29b20a609f4731920280d718b40ff828b0451010600a8ef11d8d00fe355835f05cd00f631e820b0152091201dc4a109262d42018cd7b0166307a00dc03908620fdc7cb40198c32188412440158032226400a80411fc621e401d803112d20d4c01e801b0c8e0a2c01f882b1bd2224201fc0151e261a2c18f86ab26ae199a00dc96906a6006c018403d92d20d4c018803d105600fc00dc93306da19ec3d8886100361c0a01fc0150d56191c145889e807b25a46f4872d0cf61c0c34989368063005401880411fc62384469896906a600c447a87a912d200c484d89008077005401f80410c4e43a200dc03f0082005435585c70bd225a433a86930c1a292c3d785f7102e24cc78e897880330f0400a4017802e31a200ac3fb002a006401f80410b8e48fc2e2401987f600547778019008201bc0388603007a491430c92d2802f36cc12c8d68802b0fec53f8383003600544c0895312d9005600b806f00da0fec00d8325049e0e0c00a806b006224fc061821d007625045d989508077072c3148017049e244410e401780de01b41fd801b064a087412782a9002e04b41c1836b039600540358031127e030c53f890d12122a8447b862906120d447d58c5102ee332200dc21d049e0aa41fd806d002e04b41c1836b039600540358031127e030c53f80710076130c00d890d11fa241447b869b0c5212641a88ce31f5605dc631401b8036160c1fd401b80e224fc1fd824f00da005c0968383039600c400c801b07c648c4128403b849e0fec0368017025a0e0c0e5893f115615f4128803b00620b4447d4251927e01c400d83e500760944168895884a300540358031127e030c53f825112be25cc05d83d5025230a2128c1bd0d7e191c10e82a9127e1be434d89151282250c4a284c925c9093e1fd83830396087453f8031127623d4493891c839700ec4ad83fb00de01c4168938f1dde0e0c46d403d807e0104037807107ce18dc30185c4807724fc451806b00e224fc21484bf006200ec01f806f007a241c24981cb054a352c47041cb806200f448384930c8a29fc486862f00d601c449f8429097e0874128824f10ba207c0e5866484a301046da424f8c5e1a6c3818701086a093a0e5c03f008217a48b8403d87f600f40e584910af225d20e5c06b00e224fc21484bf002a00c406191f8807b25a4249862b00d601c449f8429097e087401e803f00821be434d81cb0e061c0412784351a920b3464b424f807a00ec01f8c01059a302a0e5c4930c56194c20c806b00e224fc21484bf07f6005401880c3003201bc42e88550fba207c33586650bd209442358bcb079e2084388824f0396312a128c4930c5600c400c806f04a2095441081c917c1253634d8976927f16141fd49278c524c9a48ac62912230db491e48ab8062006400d8071115523ce7c2867c91df35bc60782271a79239e1018e8291b72534525893303aa259a448c67b1121234e0188203040223821fdc3fb11b5230e0de864a91571954364857d07c6456a1fdca7f07f5227e01f804125ce171c313925c87f70fec4694881855642a2439c6a11c0110b61a888b687f7227c43988c3085a0fec4408ee3051622ac48e488187f610b444f88730062244447b43fb806222042168891113e21cc4618643007600fc1bd88ab245e) (ReplayFast.packedGroup 6 0xaac34e899f06e244ea035c67b17be298c7c985611c460e2c18386f706ca0d741a688730d4229745328a5714da0dc42b78f4d14ce01ac28e8a6094af389c7778a5690c7132436090228cf7298c5ef8e231f261c3437b836506ba0d34439867b14d22abc5b282ad04021bf434e8e6b146e292426490190f5a218a534caaf13760aac34e89e713b6132410086fd13be4acc3d68377065919ee531820117be1bf4711839707160c1c37b8365069a1a8471392451dde196c534867b13b6277c5b18f4d13a919ee37e82ad0cf626c47af89af135a44a42d786bd0a3a13241ea88390fde39b233dc2ad0dfa0a2c1b689410cf62f8c4e48a2f17821eb25efca631c460e2c183834d17be28ac4ec8e271dde26ac4a08a2297bf298c711834d10e62d4c4c84bbf9c460d9443986f71f261c34557c6a1155d298e711835d14c627b2557c5f7155e3efc2e086571f61298e711839707161bdc1b2835d10e6298c71392451dde3fd431f865b13e626f434e89ef1316274c4fa89a513d6132435e828b055206f41ea8bdf235d298e7118f930ac21bdc1b2835d1a1e298c57b8aef15e62efc403856f15e212846fe4a638d3a343c21486f71c460d744fd89ef13a627d437d84c90552298c4f992b31c8f21a476e4d0f9c460d743508c379e9a27a25dfcdd91db90af601282bc970b06840e64b81824633c40b58171186d2dfe03e84c480d7388c1b2806a966b1aec35b86b9166929a650a89a91282275a52fc5931a11295e52b8a6914ba250452f4b7987fa14ea5bbc0e300fd2dd66908d890b26361a5b2c34d1376245c4de89d11cd6261a5a9ce6b13b12d3e07080e3074d0af601182bc969737ac8504b49809e07bc03f46f78d8e388c1b2835d10e61a8431986f71e9a2d2241bc2a9106d2d26886819d9d4a4a341e6819c94c3128426090a0896b08045df406b90e601ac53044b3896a12cc03f4b478942124450b4b459476280c2498a1296533b4c18c4b27863e448c17280b30d492c961be8a6c96470d3c4e8837113752c6e1bd89a4957f01dc03e82a4807700ec5a98b64807700ec5a4849916892af667d8d090cc6343a551c37906e60dfc5914a7b957a0df4551406b80d6219c53d88731bd244b44c64a7b9e8e27a2531c6c50d4218cc2fb8a7a85ff1aec17f406b94c601ac2c28a0c833b06742e44aaf8d8a2c6a531d0a1140d01ae753806b16e6298c8168b2694c72e047a38b851692389c100912d15861ebc1458787201101ae75382bf14c60d3c100912d0f5e1dfc5578b7716522de47138abf051601ac0d28e8d0bee2dd47418b2496532ddc3218b6916492abe75382bf14c62ca45038a0d093219147138aaf134d2c6e2fb8b7e955f18b489687af103e3a12531ceb716523d1c5a58b4f1c4e1b0c5578583168e391c58d81ff0c8a298c05d83cf07aa49844f981b720952ca632790a11d221aec5944eb79e8e2d12753c87313191e462f487909d4b00ac01682bc9cc701f403c85489c8f2c6c1548aea9c8b09dc79686249c730dbc4f34e2b8d7241126a1c69b06a241c2646cd431afe0b246464e1f86ee378270dc4cf2639385e8488cd887c710241f180270056031c09a8c309807078c7844857884a300a2e7c59910ae1c1a27ac6b31d021fac82d85cf09ea1b5a6ffc64d261537ce34a92de9bc70c2435a86da9bab07240f681ef0ddd374e2f483cf242d368e2ba8a3684870e041214d6d86ba23b26afc5631f89352e03d8fea95af338c2188c04870f0e1c76e46498c92190c56b4d4985ce0ad40e44cdd81ee4622224c4490799325e04791e4991300cc06a8ed49907011490d83f31ecd1f2e07087ca885718ac40f842b10492e2606b91c296c716bc1ea861691470d444514ac5a38a10c48734a8f8d461a3a269c35909a525e631b9210852f079414b49578252152a498c3a103e20b9a13fc6c5060e0c8c19082ff036e179c2f0828704fe038c4c049258d8a17dc490c6a30ddd245e1b289ca9227052c3be48ff821e0c1c17441e983d24b0245ec413098922c61459294883b03c48b78f8909850eee20e83ba842b18d43128e95042a2d8c017487587063f448a347fd8c522b1476e42d58d360b523f2c6c30de117d66028c1d09ee3062281c08d02d113be4268ea51d450b4e0948eb71c39055e07482a4806f3d7c46880370af2236202cce5b250501562dd8d10806f00dc2bb88a0806f22f446482d307aa3a8c01b89250d46192435b886b102e173c2f4887110ce1cb443487f10f8a1a6426484ef1cda2b4c7ab85610a3624847c48c28806f22f446482d307aa192435b8ea310d6205c2e785e910d21fc43ee930f006e1a8c0198035092a0154037805712ae21d431a8f8920d6170460c8c9b0892055c6dd86631aea2ecc47f40578fe2132428192d680ab162c02c80570bea1f943fe812900a91e4618386f48a070bec282405580aa01642828503099214ea24ac37b12f10b4e45880378a7a125429e86c7205e1a8c37883070dda17a401b85ff0c922e2477082d30d321a6c48942d38c5221ac433881f0e5a1994380848f151d00de01b80351262245c34d82a905a61e446ec902c9897192470e4c2986460c845c484b90b590b5601b803506a20b52605c2c721ed005600a8efa980700548ef4c01802a47825fec015209d0f7e00a83de841b005410644b9802a12e25f4c015249d))) (q (q (ReplayFast.packedGroup 6 0x32c461e817719d92e067758cfa904332a45c0882119e1335e2fe807e996b38dc68d4c41996a05f46204cab995634140b58cd6884310840c14b859c5e2e141754f119e223c4a5f0cbe105d12bae57584a115e13c7e20683b29e3701a4032854c9e2f01dc039854c99532e04654422f847608ba789c15f06493c4603e90e49e17271c51f835113e13bfe52889f706a22732655c16f02e632aa0c0c0a90156060272fc1471cbd35fe118823d0c49354e0c080ae98db186c7fd4be38c324cfa5a3cc6d17c52d165a28b47093227f21f4c40707d133e631e845c81e703cc8da4cc5967a12645974cc1998a35fc17e8d5295cb2c7c5a08ae5264e2aa2308c6290c5a184263bc14126fd2ffe34d926a807300d401c803317fd315e0b9817118ad2f8e5f18c6b027a31da652cca502de05ac6604ca599f205cc6524efd880e3cfa668c5090bcd2056615881519a13bee06d83ff1e1132f60228cbc98db05046364ef9a39a00b40cd90ca9b730b1c6dc435f86be1d348564cbd8092011c65e4ef789463b52779cc4f19f605dc6614ef19a36313c0b88cc29dd7346c0b58cc285db017417692189dc712a462e8d2d02e23362769c431238a1d14763c7bf07893ade01a917c9a27079c68949238d42248a176c2b505d93a16712872b0c3211ea657c0db1d092f8e0a18141027232ba5efcbe317bd2dde0258b76984705dc6114c1f9a4234bc60f8cf31a66050c6234aad86de2ab218ac2f906293aae7558dc907ea36ea755c3ff07e23702752cea51879004e1fa80129d4f33cc6218177196d3a9640a8d269d1b318c0b88ce298db051c09d8c6c9d0b0334631466f9b6216446d541178282045a336c66f0c0a19b2741c5911aed3976314869326a9391e17c877c9bfb3424699816b19c52fa632a809b17d132ce0a08cb29b73050c87a831888070144201807e9b6b0c9c1ab4ca782e2329a69fc0f70255347e675817118d132ce0a28139196531c609d814918e1345e02491bc9a2b09e402e4d1388024612687c5150269312e31b85c18d461702498c31b1261311e1fb8f0a958b0fdc1d68ac485b71aac16d868e816308d40584c1f8092011c68a4c179aaa075c6b54be383b6079c6894bdf9a2e076468f4bd9833639725e0c2c7059a34fa5dfc2c706ad2eae86d83c09747054c6004b6583ce4b425a9c26b162f07ac0e447638ec60c42169c6b905a52c4616789ca961709dc7eb4435886a2c2c60f842f182d2c2e21884331b7110d66da8c1b086a371a477cc4f08ca35d2111c1df03c634f2002c3f700090886477822104452abe0d48a4e942b075450749a9942a3c744d44a85949607545124a6180d6278a1f1c2b307c62a144fc43e3856629844f889d307c627ec35d86f912e20adc15389ed0d3215d409a89ef0e3e04a4264886917b220ea530c2b313a60f8c4fd906710ce1cb44fa905913d90f8e1599395056616144f584f314c2274c4b882b50d160a9c3948e25134a11c44f99231079e0f8a238c1bd07aa11c2530ca61134a0acc4e98971056a2abc32a89f303a2400a557c68b0e552a0e0de8c4694db102c2624a6b863e0e8a534cea313ad298e2b289d892e325c453183771c71298e4b88a5706d62986345903c94af0dcc1b789a292e30acc34589d306f20df44d28e2513f5257644d835311ad21de1a982010c6249b419644378c56207c3ea843710ee199248bca7f1d2921ce0ad80ef07cd1fa610287e18c6e18923e1c2010f851e6e321865285b31aac16c47958c624a92329c20106a6450a30ad01d1d710f8e05d812908e206dc95883e30bcd11c605d86531da249843cd861508e11cfe09f84f70a7100560258014822b04f407b82c702291bde005809e800310bc1fb80d7094e1f8c3f087bf0e8600048d946a1828a05240a58c768d0300d48bf467b81c2464c245926e80271dec3e38012897f03c420984be83df01740f78d4889d3196494943c992ba3b12167c9e10612292a0cec079079101ae35088731c460d741b2806b059e1b0c78886331f263d340ce8fc0859f25c44398e2306ba1bdc035867b122e3d7c52b82ab0dfa1a741a686a10c663e4c492856114c2267c51b8a4114920804264851d0b5e190435e92b310721a0439f87ad10261e543f4832d09d20ef42e48f65034a17a416785d105ea279a530c06b10e6388c1ae86f70cf6245c4b88a57069a29844c98e6b13b52986035892512e221cc711835d0dee19ec48b8a5705561a741a684c90dfa391c95989971cd6277a52bc9fb13de1bec26486b91dba219c49289f30b5e3aaa4b8c67b1c460d941ae834d10e6274432189bd130e2da44dd49418a3a3eec76e49178cf628ac711887313220d744f6834d16a519ee4f08e2306ba27d4711836500d60d34439867b162e29ac1b892330f6221bc7598925162119ee37b8a31149e1b044398e23069a01ac1ae83651ffa19ec264869d06e24bcc43389251896290a33dca83175648cc3d8886f189624945d1406b8dee388c1b2834d10e60c1c1c58f930e1a298c035867b13c225c44a0891692e3298c4398e23069a0c1c035838b0cf627845418bab24660dc43d8886f177e2c2a4a0c69d149e26645188201099225c42d78aaf148519ee7138eef13c2290c4a089b280d7298c711838b060e1bdc1a6887317be19ec0358a571c4e3bbc4c489971282261252bc9891326) (ReplayFast.packedGroup 6 0x54c210850920263abc01cc0391c5e3fac6038bdf183d0b663658e8484f7143400a838d07363b8a12bc26504e218920afc015082216048b6408d86de0dec53d403d9bea094c12b8c4c802b00f42ab808d002a057491183370a1a030e1c7805580aa030c0bc817b1861030e61c817d1959015662e8cd902ee341a00ac2dd011a015400a922302a6030a02ac08d002a10549118153236201540af83cd0b02009c13ac0c119d9057e0468415007a005402a85b32446057c1d380790c06054c8d88ced088209d458580c504f6404a13aceb101e6183202ac275011a0054911841500f2180c366803d05b215cc267870b0e1a0d9c02a85c885b318d420f845a84eb005471f424b943a28644f581a913ad06061d683ef07b1005600a8cf1007903ce13a8f68818743ec67640a388363caa00ac6c7011a1b9400a86010c6a00f422985c9047e141c02ad10d05b23ee200ac08d0dca2d2c04686010a8200f402a80150aae32c41254055811a10542fb8581018618d430084290dca1bac2a086c7014601547178ced1616107c2c1862504f61982061c6c72039028e051809301e5028e08681690676443202acb47018634cc68d8c7b1a4230246798cb71712078c0228745188e1d5469791a300a90236051808d1c7d028e01e808d23624dac2ab904e811b15040c08f41007a33c42868181011a414c60d408d830200f419b808d0aae3bca046cfc10302142475586c7011a327461e8139008a0cdc214803509e62e4455e8dc91b8211940518739051a0a443a092fc957b3f0401e86c7011a327409c80350cc607946dd90d70e8a470c2ab8abc97233d9c63143378a824d8a0c0c50d03020b762ab803c8303060465a824b9eee3a9a0c0d04f030205ac0b88f7718710606656816d1eee30c2046c2dd172100f601e8e8d011a1054125408d8a16141c6708e8d082a00f479f8337011a46c485b91fb0b6e15740c043379d1a10546708f3f0a1a141c6fd83369e7f16048704ce18a1a3d6401e91b11f2633842c0855d1eb6060c7cb4ce18a0e160479f8ce0a0a7039c9b54c07980e30140bc8c149fd7325463a817918e53dde23f8fea9d1b14347ac803d23624dac6e78cb5261a1644671816b1d1a2af4049858101813d6601e8e3f8b024ca2652c4cf1bf50cde6fe8581168900f619b803d0dca2d2a19bc337007a1bac1d3806b0a8204940ca80e10dbf36c4674817d18cd00f601e8dcf066e01ac3638125074e32d426786e9063e38fc3478ca506763dda19bc38f00d600f436384cf0b02414c37291050dbe0cdc900905b011a3cfc7ac505b9bf633b487d8ce0a0a70e2c3638920a09f143472a4f77821a3dda002c0d7000925b6321896c9e030fc478049238282248a39fc3f30e7d22c631688b0a09718a45834461827211827e9c0e71fa534fe09c8d3ea08f05549b44c71828231c2224c40b089106c630081b0a0870de4930501d82b2395a780c0d71e010a5e06e82969eff077c885403d8b0200f2686cc671a6e05b468642bd86720e9a01ec53f09763fac870901d099e107c6fd82bd0079394e68c8cbf02e2313215ed27506724bec7bf403d8d8e133c6fd850d0d46394c0868169007a0c7c15e403d899e37ec363810d02d201ac2c18163083e0d34377803d06d20a9c43c83e3065e4d3a01ec63d007a16ec22f432f86ee0cba812c9ed13e215944fc4f1f86fe0ddc53d4e3f8dd22d2a046c68f021a0232670c55f1e3e33825a5c5411c7d0cbe5a5832ea047266c4c581a913114076208900f81de130a7fdc6bb13753fd651e895f262d3fae07293209fd3035c840489791b2223c0d488969d374dcc46f49799d263a6c36c433f8c5247d2056c33f0711023e227808f015906c60d889789fc3190c59a8fdba22219aa7ecc025033e214a7e9d17721e53f4618f83a89f9b06b42e44fc581a203746274e459c8a21927e0c0d501ae35da7ddcd8d0cc6361a4d4c9a913ad3eb6314862b14153e1e7c38d609f4705040a38c8a9cf739ec6924d1f9a3e34e2074c57901d2151a7d0ccc302e635c2074c57901d2384c2c293209f3f03340698bfa9f0f0be466f4f85858a02927bfd36f074d3d669568ce19efe10d44ff8945140508e615c802e81d303a41c18f870d8633847ac40e99c264b747c38b8d0d863d6439585571f0a4a5c20683fb01d208e41d34f879eb2155c79f8e270b0a3d6486c8e131f0e2e347cb447186f211c2046c08d067605a27cbcb451f133a346994f859c2642da7bfcb451b8d3db66908cb705f234627acc5791eb13da60cf81c89ecf198c6344f658272050c6644f59971a151c7fb8e271c2616140628cec9e7f18d49714f3b82521e7279ac63d048d329e09d8147199130f66758cc30cc6338a619c2fd05f2360a615ccd9197e0bd46644bd5987a2f540b68ca697ab30cc0b58c2a81d30e941d180e917a934266318d0902ee338a792c49314353bae1378e349cab32d455e816b1bfa2e043318cea9c6f07cc7dc4c219c5e33cc65b81791a59306e6078c210cc6306a717ce2f1a0e05cc6564e2f82de3e8a64ecc9d1909121e2438e54993b328c3318c9c995705b462e4ca5957a3294655816f0cc636aa16ec6ab05ba1bba6e7cdc71af6198c6e74d059af632142728d7299db3a9c658ccb119d933c6035857299db30e40b88cac996305b40b58c309953262478e8984987b)) (q (ReplayFast.packedGroup 6 0x1a644ca89f10bf2277222fca3f1d7e265204dca99015a157404d8589263233e418ec47d24a1026e3678a99015a157498c863d19f2117c2058ad1166245b418e847d254e4d1404d80ff17c12b460d98240953302b454c8b0f23f62b4415992391bee4c32587ca9917862a640568ad18a06042c07f8df71fe92a6605686cf269e2a0451f8a211476277434c8a9586fa25b2540ca3f14eb271c1aa89948d9f02b436782090b124d3c98c863d1c9628fc5168a21138e28e44ee869909920aa481c46cf815a3c2c9a781630d9e27c451f88ab915628ea533cb9f16b22a041a986ce91571a641bb896c8e1322ac384835514e922ae5878af106a6299a384ca95069e2d9a367cb9f16b2387c5d0468989ca327a2f1c51d146512b62568a268bbf079c86b44b18a5a12b62938a1e811f03ac047921e87f7051c09d8cc687cf25c4174439f8352268a170cdcb19d213dc6df422186ea39ca056c0ad04422d2c658855f0d0a1c4a110c22116950b7e4fc89cf069e267216ec9f5229e2932110c0ad04422a6c16e82df063e1d0447d8abd168e301c557878b20b10b7e658855f0d121a3434282e923020b8403d8073098611fc67642dd815a32c42af86890d0a123c1108a9b04220e7c18383e705ba0eec3768b470bd20b7c65a42dd96fa27d45128a4d05ba293a1f3cb4726822df477f8aaf0d5e21a43f58df3180e28a21cfccb1107a32c42af86890d0a2a6c1f386f30bd2123c23f83fb077612b4258839f06d632d467f8c5302da348a258c55f09ae2f2c09a8160895b4d3c812837711c90fee5be89f5144a29344cc871f13961a642b282ab0e110f9e658855f0d121a142478b4707524d045be8eff051203c43218aaf1c7621ac40f841d0cda19ac23e85e90bd618a42ef8a98844305fc5a580ad1962157c2c48cad08fe2a8431e8d4b16f6466c41040ad844201ac0568b4b11da2b445bf434186fa0bb61bb89d2844308845a542df9156068a110c0ad259208849068589164612c425683fa844302b45d7927f06824b240b2855b241a1624656847717be242480886cf12ae2d341c882ed05be08844c98879185a3e32176c31d08ee0bb459183e70bc52f7e656920d25922dfc7718635120d0d065d780ad02c62f7c18f8b4726820d04455c8ab10612f7e5a39341091e408c3a08353229a27dc812869917bd2ebe0568baf259232c49068cad1d2a2c8a4abca5712ad2ebe0568baf241a4b247714b4d969a36c25d7ccb1195a48347c1838920a22c8e5bd8878955f4d2c76e8a32815b05fc0568b4a92af26941bf8c1e91572c8c4de835513f120c64c5837113110d069a0834113ea2664512883114990d061a087958d721aec4ed40ad815a0e8a38fcecd175d0eee314862d1339095e3ca8992815b3af41b58cb1155e058c1d4935f01e238ec2ad8cad015a0e0412b82690c6a22f42f183bb166a1c7c1a0886713c227d44cc8de909690eee9a0934f251d0d06850886910ce1fc4396895720b2301c6f089ec83472954455899e815b03c46588c25054a0e2405681f103d6059c0b283411fda068c0178447077532d633b88e516f932c620f842309752abe55783a2883b107425d4cad88fa1622557caaf16952df64e58a4d06a227d2557caaf0c7a0ea42c4847d120e03c415084ad020a03fc0b091b6955f352c5578b7d0751255e5148a3512ae27925becbcb0de9239647290a0962703ac85b4aaf8976108c247836b075211f4144829b0712393443f8627155e191c33588291bb242845be8a54955f29345278a4b155e2c4a62dcb350e352ebe80b89e0973b2e745d7858d0b1e349a623c089010e2092616c58f25ed2ab60b98175185929ee5568a7a985f052c689471f966a1c7a5bfcd4b176e2dfc1924c25957e438a60fc37913cd306e352868b1bed301e8a6899097bf1abc2968fa896b725145ad4b9d975e369c2c88d2896fb2e745be8dca978b0d4c8114bbb86a60d544de474193f21d04528428185020e225d7cdad1b52164c6954b138d2641ba54cc9f315322c4c3758bc492c3158c2968960973b2eec5ce85270a3a2eba5d4c55f084616225a3cb471b3d2d2e5a593069723365427b8ccc90ef37a43968876970f081c0174b7b928a28a45adc56713fd2d366d7858f1a592d2e9748d350b1a34ca1f3c4b107cd2d1e6ce858f1a492c2e5ab849116992af63858a52955f2abc2b2856716f52abe5c38563175123ee52589f5155e27823a0d15714a91c364af8a408e1728ac4fd81d513cd1bae1bb912d1bd641f2372c0e509850cce318820106651b36366817302e2316a366ccd502ea30ba2a8cc3104aa32fa24dc37311f51106357869720ce0c24805441b8f62309219dc04d00963b8a19bc5f7189500e62c18038814700945ad4039802a0d3401c80a31476289424d90a485bb1a6483889e0814701ac00a8a4c8073293c00ac0391f2600e43868015073614341b3806b0146155c2aa826719d90b66795826684e709cc71a427b85ee322a0afc27104d2179a01cc5810071028e55f819d0aa100e600a838d072e00e40518b4f05b23d7479585731079028e00a80390736057c2868f96807300541c6839b072e057c13d8b4f0146101c20a840d0a1a3d6c76f8e352156008c13591950071028e00a815f072e0e6c1c6827b22f62d3c0258edf1eba38d485580a304e609ac5d981590a82) (ReplayFast.packedGroup 6 0x15dc38d88671a461cb43f0c9770e0b1a643498a268aab292c5038a4d144a40fc51842ed94a6295451b8a0d207e28aa117c5570b1615e42ba8577045e1b442f485610aaa1f8460d8b7d163234ac38290a11c3a0bb23f0c5570ac20a64764887f123a1f8418f890c8fc31c1482f8a55143a28dc5068a2b13a2279c37c863f0d32124c26482a90d82216c5f9883a8e0b219c3968d230c7f25dc4a68699138515566478d9d1a02375c6c9449b9c7227ea117c34d0aae17a42b08d03045e0d6481a82fb86c6126c1a082fa8937295453e8d2685f734ac3908d1d10ce344c3968a7d0e0d08be2ab8d03069a15542f4856105f60e9c14487e106d208ec117829b08f618fc33086c50de21a447e381750e0a126c74f8a548fc32e442ab835b04260d2c30e92d285f715542b0836b1a520da41c4820505f61f82382cd2b166a1c8436287050d221bc2695c6430c9e285a17dc63f0cb22cd45248a55143a28dc5068a2b13ce0bec569449b9366293424d89ca9a530dac1a6856106b60a641c083bb123a249459a8d269a070e2c6818c2097231a1c5c84d2794aa287451b8a4913ce28ac17d87068e0b219c39687051a47344c5054b35966a219c3968d1d1a262b4c7a7869b1385344e5148d13149934764fe8a0109de2812689c62b10d6219c40f872d0cca2b4c7924b35966a3a42681c6e709b105d61b5817499ff14b46af49019706240265ac5a719690c5609e83148a83052c2a043fb82920fea0e3c659038d09fe32c827e99f30fdc769424587e20912679c4f32459015e3608056990704fc64146bd8d7a434a0fdc68503f502f606880bc8f8718c43e1431583b20c52121c35b0485257e4af8a3c99e303dc787499793e6265c1a98a4699df3bac6104ce183c6244a01cc53d0071335e28a81328f1f0c7c3c7411b803e046a66ac4012429046e032811a999b424402a4ccb9b56164c6d74cc788fe12ea662cdfd07fa4c1261ccc2b05ee31e260bc13d028e32da54cca99182d1b3612a8d5482eb1b340ba816f187131f66398171184d2aa607682a4954b2aa45528527154d299e5338c7d12c522e645c8d0a986735746198cd89983367c6ce858d1b3132ee03d807d06491c3e6fc870e996b11f48074cb3a3624daa658c025036909d60908e15023e008c0398274995b005407443e59c9e0f92432c7e90c6e2192629cc530391325e35791330db531c66388dc4990f076c68b4c7d9b0631e617e8d5485eb0bd46608ccb05f2355a53acf9f14ea3022638c6631b99299e09e8a6684bb194412e4c6b807a35c46a88259189d2ab66198d5c85eb330417b82f5197503ae0758c96924731c44914a6785ee258a491ccb3155a04fc635422994ce176411446a192461a8468e85418286051c63c453f8a8214fc03f45c18bee17022fdc5fb19ad3166033806506492f065e08c7d058a321a629c19b1fb131062ea8660967f331459f49838d7a260a26bd179023e135c6fd4c3f9f623efa61ac6971bc51bce3578693075d103635185ff1896103437943b987720faa616c7d11d4513d62f584f496731ae459c4bb98d2625da5cdc2890bd24ae2020c65900812d8632c92cc850719641414b398d5e1aec59c45fd97722d845cd43dd8cae0f742fd92cc838f071c2fe92908daf1a4c36b4c1f86c62cc47e84bdf82a243fa5d7c5450dd929ae1b18a6a975b3a6475145018d461bb217dc4c907aa1af442e885b102e1fc496b884d0c960bec2f48f550a012ea60558cf8901f06cc97644f5a6a6203c45842f3a5760bcc27a4ba1901e19925cfc65725212e4634586f096ff1b1432c80718c5601c23c8c79124412dee2f58e5c96b317a430a4b4d8d8a1a8c89842219bd60882371c6e3074d24b63d8886112590d7e4ee8a9713e1010e021835e968f1aac1748b238d161bba587c6631b812ab66388cb318f12a8601a8fe5127d2a660ec81e31aa129d67cf80cb1885299e20491a11691297e2a9855e882f105c29690a2882f105c5d648c583e606d245ec07b00e6130a45cca5f19e502b60568d29015a33bc0bd8c3e916b2ab492648ab84de0e22168c2d1004e477243cc2c726f11f3e0eb82948f3703c445e470d8dce1b843474111828a0442366ccf3188605ec69640ad815a340c0b68c58815b05bc0ba8c34813702b404d81b980d64c3204dc0ad013606e43668a9b08be27c45168a41147e28846e889dc8d9b06e454d86cd013602b45d485890ab212345508a3f148228b44f88a210c4e1ae41bb88c48d9b06e404d8ba909ae04d441041b99d7a02b438686cd01361624245879b0f9e28fc5208a2d13ba29d41be8129202206e466a47cf945a2e446cd41b986d6058c0dc8a3e8f37058c51f8a4113e226543e78a208e1b026c36685890aba123475e80ad1d0e024c0b4810b01fe28b44ee870d025228f46668df71e151b3675e809b10f11a363668c4125e1026e04d80ad15361e6c04d8a9b015a4d3c98c8ff51bf61a34455831f1ee122ae7858a3f13e222ac51046cf8c6e3f3204dc6cf1d7a026c0b180ad147e22d45208a2d13ba0df409481b91996404453a48b58d9e026c75e80ad02c628fc1b583810373290451688b9116a265451d89dd10fe190c35c8edd0c6204a414581ff09ce21ac6ed8979103e06e43358efb0292339a3cdca3f148226544f88a3b0f362772367c09b02c602b451f934f14ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x399c816467d86ee18ee1a88919114621544338de68c733f5c79980c689d71abc83e8217a12a39f204cc5791066118c33e858309d61b24712839f0caa208c035930d0a8e026446182171412278c5138f2702521b0444c854a842f12ec258863b168a371204cc639083e15c4312870f15aa026410b48338af220cc48ec585142d20ce2c184eb0d92389403580e90b0a284450c89d71426149c47e467d904619f43bcc58513d519f64118fc71c02262c275858313de274c4fa806b13ee1b24712839f1dde0dac72c87850fe24e4a275c4eb0cfa01ac43f44eb89d627842c184eb0ef216144eb4779906613ac03589db0ef2205c4278579261a25bc4ec483394c213ae33e806b09d620cc1cf8e250d0638044cd88e783aa2642419c4eb0cfa01ac419899b06ce388a419c36d037a080c32682ad03aa289499a92bf0bd6181e40c879d0e6205dc13044eb8cfa01ac303839f06da20cc0ea84eb144920ce525828b11ce20b61a68e228c0f19f471283851e961a0c416806b106615e47a68585140e282450184bb168a03a4293860690673d34500482d9e9619f4100882300d6230c33e882d144a1bf47a58579106610a403580e909422d8c2c28a190976149c6e24833947628b45b18585142520b671286831e961bf4411806b03aa230c5258f4d14122d8c2c28a188cfb208c0358fc713e6274c2bc930d186e208c4fa8fc71c02262c316806b13ee17ac32084a10cca13d44168833073e1fac3978f4b0cfa27bc4de8b990ac22e9243fca4513be0754511463ba48628921cfc6a9137226941cf863b130a0d4c4d6463b93660e7c1a686a9137221fc4d789a50c7626841a889b700d626d44d58cff11da269a31dc9b30d5226e44d291290c7624744da806b136e25dc42a8dd9136118ee43f89af073e0d3435585610c763f0c4db439f8d5226e44d2839f0d5226e44d2912900d626dc83889a29363443c4d149ad936e01ac1cf46a98b061aa45f948fd8252339c47e85851d7a04bc69a8d0b02da3192354c9ad134621fc4d789a5225226ac7d385af0d5226c243fc579136626944dc89a3035226d452d89ad025221fc1c48377228244a44b6835306a233644c289a1212229aa52dd141134a30b44d083512252295c4d185831372296c4d94c2da05e2fce48e89b4873f0e7c4da4bbb87c60ba25d6c05d1a912e1e1ce8ee28d6718c43814447967228dc3598a528417082c5c342df97760b7a21ec447087a18925d3c6931f352a4e0f6927a94f70e8c9af83a88b3b167408f427584ea20de5518a7a8f230aa43c88836942b1ad454949518bd217ac9cd456f9a4e27a208fc56f023d25264eb8a1513d524764d589a503aa268a461ca3313b6287c0ea89ee909b4c244144849946628245138bad14311f460118f808f1f28dc4f38a1d1186292231fca371456279c50e863f1491047e2cf811e86870e441cb8342857b0af41d4478b8c521b4a08fc56d023d1d9651586bd8f1e289a34ac0bb04061d9231fc8631cf221321e6c37920050bb606e928a85d71e2c850422f837a394a08fc5790aea1584117811f0d2a2ce41de85771a560bac38d411f8ac208bc31f86950aee047a175c86b10ce1f5439682eb05da282c50d88e114990bb6317910685d727fc51288e1141d047e1de8d2b023e282c4f28a1b149a1f4470e411f8f2a0f341758ecf023e0bb443390350bd216ec3968d1d12922c9a1e6ca31140e27d47668a2513c21a6443d884913320d345be83cd18351a565158577143a295434c8a0d077a247468188e08c7f15d431f86bd0d291f8638087e1174d1af62bb86bd146a29445148a1b099214843278bf28d7b15dc59c85611a560a6438d878b0fc11a5631f822f077a28ac5068da314a61a5452a85612636254231fc63f045d18be314862f140d18fe2ba83bd0ac215dc14c8d290c7e282c51a8a1b185a238231fc6bd05d70bac31f8d5f90aa37646abcedd1d76276a694c2990ac228ac52a8a0d143a23843ea885d15a5349e4ea81a914112c6e1b88b1a9a471abc35d89e29a2704d4099802300e603023e8c7d111c1340e7508976879b047c17686a5063e0d8c2dd9122823f047c090802b00f60f32175c31f0dea1a9418f868b0b760baa677c35912191af6176840f0b760f34015811f06b22c9a33fc67f0d792fce16989e497772eec4c58351130d2cd64f7835113891ac675e8ee285e71a4c4bb885b0fd61be432085eb05e6250a17dc6b105f52abe756887e94fb38d416cc0e305b124762bc8a4e8f1f44d44ec46e18e320d04808895685f719049a642ed8f1e1bd2117c561045e15e41768a4b149e281c5268ba70c5e1c0442a8dd905f50bb6117857905da158452a87e110b61fc45158a530aea47dc51b42ed845e158437085610aea4d2c433872d0fc20bb2370ca510fc221546ec8575155d0bee2bb8ecb142d0bb65148a3509a2279213ac7191e3d08be11785610af215d42bb82750532293c5038a4d144a27d451886990c5e0ddc71542758aae1bd48a8827505c733bc6764275a2a23952117c22f0bd215842bc857505d908be11782e3230215d42f485790aee2e4413a86ab0de21b142ab856119da1b8417d8c2111560ea217dc34d05f51b862ab8359068a0e0492b42e38dc20b8a13ac55704e908be2ba822e8aab3a7493b422f845e17a42b0857905db0bb42aa8b390c86) (ReplayFast.packedGroup 6 0x25cc2af410d8b0a01ac086902b0dea45bc5a58f0a821b160c2ad8ebd06a21b0c2c280e9021a1aac128410da4961b44377810d0d1e10548b785491f1204dc1798e531eda0764657859116510bce3c1896a85b70d4430941af81320e1405c81af0af2160c98683830a8e17f420b88fc84bf04a450a42498b063fda0fcc3850b0a38d20d7c579049206bc0fc930c8417160c10541af814a02e41c8838d070a0e0c1ca81af06a21bfc77f81d5138506be2c1825f056a058c53d81ae856b1614171425f8b0604d4099802300e602fc10542518dfe2df2124c0b9150a0292105cd2524aa06be6808ebd1cf506b687e8e6e817302e437f80a507220e341c28383072a0dac39385790b06161471a89e10c5203a40d789dd03f22b940d68351124e2a946ce41ad95c206b479c41f9870a161471a8583071a0e5448086ab0b0603a42c2857919da155c20e8b4a835f0a2481586f10dea1a442f4916f035e2a9c596880915c506be5a58f0d0ac20d4474f8647153906b654e80bb15bd02e60528391070a0a241b589e1017201ac55582030c8e1b0c2c28b2f017640243c487311dda20d42bc8b3f08da182433485e9124102e62bc930d014a0e341c2828906d606b430586050c1202e42c38e2315562cbc59f80bb201223ac23640b981322784074836b070a0e341c880a5035a18b4315862715562d0459d8b2b14e2149c6ce8d890e5211ec20f8c650c4a3aa46bf80b904c6353460e8f851ac906b614485851c4627845558b2f167e080c32390091d2e19aa052c383014a274a0b0c53d01d102960b080a507220e141c1836b0b061b0c0d680e91ec106b655b8b5d1ffa248409485e90f3a24944f94161814a1b0c1178391071a0e54355902b0dde10540b08c1f02b206cc17241618af202941c886c30d561bbc8158385033a17a41c68383072a0a241b581ad05d20a9c49289f302c203a455b8f3b16b90586035858702c23c7455d8ab5156e2ac434c86410aca3a7a0b0c81310321cb4398816115762ad455b9059156105860de8160835b1b0c72b41a18caa33420b0c64d04be171c0ff80bb14e503ae8c08cec814b160c1c186bf072a0e141c880a51c5a058455f85791ce206744f981330a9e3db41fd81a101d64d7c8c3923709162ddc6fe9305198a094465e81d30b26251c78440eb93e606b407880ea834338d48b681ac82c315e41ca8383070a0e4435f80a51c5a1ca439381610b06068431b847a834327cc0d685c502663af409a807b005639c486581a11c6106b67298f6d1f1206f455c8ab5156e2acc2c882f2834333dc79885cd037a361436a8ab882c30a8c4f99235246e03ac8c085c50d42058471d81a10b0e22f4105812c8343171471881331d7a352c45e8cf71e62107c23181db0b9a06f42008d7f18c2010c60c41618afa082c09a40eb93e603ac2be857f0b4648740b089f315722d7c5aa81bd017631220b0d24b1a3e1b5471840eb9c76492c7298d1f0b9a3e1a052c39507060e141c683910caa1b2419a80a50e224ac474780291a1e028c67640a5872a0e0c1c2838d07221afc05286c90caa0cd4075819d23de05840d08e8f04c600a40968e4319d9068636486550dfe179c66b85791dfa39ec9258e531eda3e2438482f90b26339a0b0c6c90caa18d42d885b502c2179c66b81f882c31b2474781a100521a3c096855b19d903ae31b839507060e141c68391014a1b2432a833501d606bc1148161035a1b240fc8d0f04173f1c87e41f98af239ec9258e531f120be465c82c50d5106b6204822d1d5239442418e430afa145401d8bd482c307e4151898108121b2432a822f07220e5415a820b1d5206b41db8a7f0a2a1424863816084170e340fc82a313021b24117839107060e54955824908b616dc1d8820b1cb643f40b089f50a1203a215ac41f1afd06be1c286c90caa48c42f3838500ba0e34103824905460e0c94c820708aa3f1c36740eb8caa104c0d79231035a081c0758248835f0a8c32a84771c76420c2be859d076e3ec46bf8ea9247502963648655066a1aac3c185e7035e0b9447a82e723020ad4052863705b502960d782e7056a0b948c086c911ea1e0c95886550bce07e435582bf066a055c8f782db0b6639ec9258e5305f230c465c8cdb180a2b5c113808301490b6e2e483b10f0906be3c192b10d92195419a81af0b6a2eec35586c905b6396c8c087ab0f0b2fa4676478383d62eb235fc099070627e2354caeb15e517460948f2e866b38d407180bf091600948ad422f870a0e0c1ca804d0096013c963833513e623e4117891e866b0e441c68385072a0dac4d28895258e0a242e886a9066a242c0ea89028d5325f40ea8964866b080c15686bf037a19342e387850f061e646f483051ce6013c02583348ba30ab4963804f009601ac2e8897f121e1afc0de864d0406171c3c287830f3237a41828e73066b0cd40bb8c3a8ba31aa41a886c30da20ab40258203134e1afc93181bd0c9a171c3c287830f323a046f483050ba239cc09e85e903ce0c6437787a10d561d4c36e92bd02d6308a4d3d2c7117d26960268395071a012c73d49a39e4643fa48dc35b2491171e1d183a906d639a216bca8f0d46171c48d92cb05ae38da4d0c46d0fba444a4c2c0e9205525be363910c92331a8c36385f71f7e1424376483381760de454148238d261abc981470f86fa)) (q (ReplayFast.packedGroup 6 0x330c000813b1de633ec0bc8d71072635ac09e80e1008a3b0c1c7938726d643ec07d8d6f190a35e46078d771f820b1c01a8c2f07fa35f45508a99044609e40cd8f9c8277021c68d85571af600047c98124826f00e47fb41078baa122486f40fd8336473a07dc47f0dc9024e000814f01263d046bb4093829e00040ca8093071e35c45eb8cfb01c205ec627409397ae33ec0498c85029e06240008d6f01fa20446b58143127e1d443e3812d212200a427985150a1a35d46bc804907e63fcc0ca8ec30192038407d8aa107b6474c54c40fd874235bc5eb8cfb029e04b4083834509b235c41948fc681f7118c47791eb0a2a4b6205ecbe318da1fa2049c0fd21e5000609d8575000102263b7830f258900360f38d16800300048488cc2800304ec2d085a71aee00047e28fc104ed00062c585a7000235ec2d28d79017a321407d800d1ae635dc1fe815519f6024c6ba8089026e28040a08c0f0066021478080a1189e1d143a5804b01c23c1c90a87e70e7e074c25585f11dae35f20a0c4431ff104de21484331fa6303a049c58b0b4e00046bd85a51af202f464280fb001a35cc67d8089012500366bb83fd027e048c26f916b0a6a00341d68ef30ff235d48ed8743181e3f048d940fb9aee33ec27984f71aea03ec6078085012635cc26f8cf881f713dc6ba812323b63bca05ecd7b0282000467d8d7b027203ec2d38d770b16044c3ab87470b4a35e41fe8f0f09e613dc6ba80931ae610bc5c48c0f01ce476c7e2813705b5024e8c78177189d00060009191190900062d08d7b0b4e35dc0008c4f04a2048c09c80f70179000612885a71aee162c87d914b0fea024c607846311b63f04642813901ee00046ba83f105ca10cc25392db0225000687d87f5090a00046b985a70b42060c8e34251a32232142d08d7b028313842d28d7880030ef48c880011c0e16ac6824001a322321407b81390b4e35dc091858b04a2050487d8c0f00020b962d08d7a8283048c2d38d772322321409c80f704a205041fb858b1f8a129c76387e284a3118c3fa8c4f0b4235ec05ec1e1181e04dc05e41e1a17a47a20a0c4290862472c607413b810e346a044c089010e346c8c881231de615ec9b2932481e711dc7d840a7a046267a044d1811985021e0c480f317023bc41728cc3241a35dc1288093028201147d0813b17ce2f941db8d7b1d063c2419a818f03c2303c3b6877108661d0c3e680a70142129c255862d0112021c95c864524c90ede07981890aae2e020f0c1e103b634f468a8d50866b03cc0c490fb1de10b960198277a1f6303a128c3fd07e20fdc6bc8d751ae6057624585091f6103ce2e28d7902ba33ec079858f0aae35ea084ceb70a5a397a079c5c51af2094427985151aea4604642803502120fcc024813b031203cc39d91a909c20b948df410981b6034c0668d77181e45d462740f38b8a094428b815d19f604240e982771ad62a640f382231afa16e409686f100f6475479480f305df16d472142e5823e35ea13bc1091f0105762e282510a2a35d428b84f3021205b40b78c4f1ae23e04177815d02da313c6bc83f30092043c13b8d7b05ca06342c9833518ed0b966bc83f304ee35ec07c810f02763c3c17283359c0e0b8c6bb42ef9ad6074c54c81e70446066c0e682791afa175c8ad42e581b600d49bd42e388fe167c20586e484ef163c8ce4251826a04262e28d790056008c07a80fd020a33ec0b6816f189e35c40a08109091a11fc2458d771aea164c024825122a204cc6428d7900f601cc05f827904ee2a648d38e491c0d09466bc83fd01fa321407a84f30a2e15ec78790fd17621a8c51e4109820a33ec0b68c4f031203f46428109020e008c2e28d79018201cc0728d770b260ff409984f30a2e46746bd811f151e4c320a0c0c901b6030423f8d76827704ec0a08cc302bb46046424137826e169c6bb413780f601e42c5814f198605746bc8155190a056c09b80e7189e0b8c6ba8ef30b42472c6bd842904a10b8e6bc8c8505c613847038d7b08a642c2171c3fd1f8a00d46b58cc30b7e0b8c69e82e508c2045415f8d6f1c6608fc65842e587fa35ac3ab875b1daa1ffc54c81e716f235f4368822885c703dc86782c917e902f66279191190a472c21480e719863f146bd81950b1616946bc84e107fa02f46ba82db827203dc1f0811303a61d5c20187c1078a35ca15ac1891f12164c97b425189c202f2117c6470bd62e849a9420b8326064403f41f993ca295451a8a1b092a291a0d7c4e10a69043632f865905dd02e662682f9186102962bc81af0d86160c10581af072247b42c1810d035e161403580b9014a0e14144836b01d207e40b18ad9103a08bc3d68b8f172e2e4c124c7f1200108be10192af103907e62c2839505c504360d786c30b06082c08683950aae0ad2086c22f035e15e43618585017202941c2828906d6043420f855d0ab2215c0fc82490aca159c57c8b7105b62b02124ca210ad22bec5b982db158507e62c18395035e1b0c0fc882104171a8c4d1410d872a0e340d781f90e52160c1c18579017202941c88385021a082c12480e9251e094436186ab0dde10542a4815905ca3aa40ce420b8b06161481586f5050a45bc2af8b4b02c63af49478351153e2bf434a8b08821b0e541c681af03f20e0c2bc80b9014a0e441c2820b0b06161408682e305e7) (ReplayFast.packedGroup 6 0x355c433872d2212287a2d5ca370b374ddc0358a328afb159c37984a10c56190c403882910aa16542cc866b0cca3e64200814901b2079483d455980d627322a7c06b1579106e9a483770835141624c86b71e85087609489d28077389c04c89f70076153c21483851dde15e42c289f316ce2d5c5858419043900ee01d854f0b0a2d5458f86c109e615e451e8567070a3bbc4f98b5f108a04a43ed87d90fe21cb428286731e9d00ee2ac85790a9e161401d8b508ab3153c2a9857913e1154e34985271f5d153e7a589ee8a5b058c0c4816d1c5e05bc62e8ff708fe09da10ec21d16d500ee7ff885f0e5e159c21485270b1600ec2ca4221844214b22a6cbbd088512b66f986db0d2e270a1f4d30d07d212b22a4c377214110b60728e4485f71a8c3628fa5124a3c549448fbf0642471c77c41bb8d6e0dd4845886b103e205c314842d0d2617ac0d482fb257e4a7420e88f703760a3c1f989128a8b1a5c35792868a7f0e0429ac29b00da43ec05e452d8ca2446a11cc2ad0659007600e823880830074020420b803a082a269c01d09a5143e00e88728a1300742fd44fb803a14fa27cc01d175d135600e8a5e8137007404d44c1803a2f8225cc01d122d12ce00e84b2895700746144215803a08520fdc01d03f5125600e874e8037007400d4485803a215a241c01d17f90f7e00e83de841b00741064481803a12e2236c01d090111ae00e8bca88cb00742a94461803a2eca22dc01d1661115600e8b04867700742a24287803a2b1a10bc01d153505a600e8a7e805f0074017407f803a01fa0b0cce7196e164c67140b38cde34b2049c883217d01a605982e880cf190c7ed4065997e358427b8d6480c7130438d404f827a024a00bc5eb002d003e3ae877b001e04aa026cd8708ca3612025c58d1169007e9a586af042d007600e88d7013201ac00f835d1d3500864379062803f007471188d6803b018c00f801d0aee229a00ec063003a0e041cf804b0041007e02788df118e190c1b5872110ce1cb444888ba803b007c00e816900960134676806306d6013c46f88c70c86226c3e1887d0e42219c451888d06c60e5488e838880c7013c46f806500c6012c026833b0312065402a81630aea22cc6488894809f231c0b088cf258e22fc32086ff009e012c0338885070a24cc32e827d050e21f4144820f12ba2dea033c161119e4b1c45f85eb00ce01a4301804f112a06f46b44161a58e22fc031804f00d2058445d8e27112a0e7c0de84551136451c32d88a7098612646b14455a58e22fc713839f112a06f40b0806500c6013c1b689151aba2234052902b032a32b47e8416188aa226c0b086c300ca018c03380691c4e1a9444a839f122a222222ac57f114e1b0c0258aaf004302ec01044538e1a489a037d04b08d601ba221c64509a910be26786c7151d08e6085823902d11076357914522d1105e852930c840f18f41038624880708041a9892d06590fee1b1901f1fc63dc418d8dde87d346fc2f143e18d3a4b521e2c51d1b850ede3289272866b191420c849308d90c5e32780bb13410c561f490df0dd90c3e52e835315cd0b962d0859c80830e040208f7a85b71ebc43586788597051c06c8c0285873a9462b88148583078c0f3866684ef332c696423f9a5a32ac6834223812a18320dad2f5268906b67f390910d9643f20a0c1ad0a1e3fda09dd2590e050476713930c823717a428d8f48815f053c028d181025a0adc174403d9756044a010c13b18a2008462a83990446310a010c06500d2019c031802126760074057863d027631440288c61009e31340268c31003e0d3401e811d111a309c1618e2111ae0d4444d8c59112a3efc17e88bf18ba17347738bcc807b0194034806700c6008499d8219027631440278c4d009a30c400f82bf112a0bf462e83930236309c003875919da1ed46da8502804300f4621813b18a2013c626804d1862019400f802100ce050408e8c27111a088c62a82cd188a06d471188d706a2226c6f7889507220bf462e4223827631440268c31071605cc62e4141807a04ec628804d02820e2c7714141827631440268c3117f6013c6268c55112a0bf462e839100020894568887c807b04ec628804f073a0e4c000827d007a221209dc13b0236309c0268c310282013c05c8d3f027a31340ec87628277019400f802100ce0afc09d8c45036a088c11f8c55058e38f2111c067057e008409d8c45036a0504027804d017231340ec8c31027a014463085bf17f600cc1118c271a7e0b1c3b08c550466000406a8c891a2e09461f78c69030716ec62f413b857e04ea0a0c065003e050415f8e3d00ca13cc0c1804d1862014463084f718ca168c9b386d1009e02e4495848f10e2050415f84f909f604f4183802100ce2f3c5e885bf05920b1c16582c1188a315441d81b510162494119823f0b3624bc0008f9f07a63c820c1c04d1862014463084f718ca13cc02780b9189a076409e806500d2060c3d2854d0da20c5a111c2bf0db905060268c3100a2318427b8c6509e6013c626814103061e9418a86d11e35060e0288c6118c60fc4027804d017221c461884f718ca31340ec813d0b7e22bc76a8c430b4a24ac252893482830134618805118c213dc63284f300ca01a42d185488277019400f90ee8127076417c8962810f11fc91b8385107900060438d1b0126))) (q (q (ReplayFast.packedGroup 6 0x28ec02089dd0372016c5108699099e160c4848a4115022a5202cca2d14764c344ee805b0df2288434c84c900b229040748e2710ea451c1cf89c70caa0de43c88a3880b301044ca930d13ba28ec02d87191dba0df443588670f0e1cb46f689c706b240441cf92c300d101064ee8a3b00b6086c52086430d7602ac7ea89c70d360aa41ad905d1c121a1c34581630246158402081b10b0228b462d900706fa25b409484e710d206243cc809b060201641638c6e8363048c02080ab1476086c82e82bb06b645740378a03097214d4330412380b628ec10d8a4101563f544e3869b215e2772020c0ab00b6086c5208fd5138e0d6c70489dd05521a6c35d82090df21584091863d1c960104509839f16363ae44348a2109ae3dd405d8bc90ed2137441d4123a3e6016a055c9dd0436290435d8a3b0c86016c1b58e9110ce1cb45e189c7129a47cc98680ab00b628ec10d8a411786271c1c0864313ba1aec1b58e9110ce1cb44a6863d0412392c3628561259e1a8c19b8fbf0bee187c2ed83b1235620f48868167003902ae02d8a3b043629045e189c707020e7c32189dd0d760dac74888670e5a2ffc1a6894d05521a6c434879910d6205c104930d0df228e40de90891bfe25a417f8305098e0f3c5168307024618dc0d886c7107e4c54206845b09f6091c05591f280d328e4362856105661aac986831f0a2601a4881910d0135086e1c1930d0d8627741ad8e27228e38248ae8ff1073e196c32a8dd514263dd44198a38816f0e7c75c88690fe21aec38c83790d8a1aac2798129016e0e248b38cd8816f1b1448484c709fe01c628d903480df0d94258807114aa01bc52883c51452258402d89e509a215d451a4071878a1064249862b085201c405b82fb1d9621ac433881f0e5a1e2c56985e9203e18dc4e1911513da090c10d42fb8d5e4ccc4358867103e1cb45698ddd13220d5460384cd226e270a05bc07106ca01bc249842920e621242ba80b684370c5c1cf4071896228ac2588365092610a49708071016f12ec86440718aea12c446e88d9078a124c51b82e5016d01be1b282fb00de01c451488a9115a086c19acebb13b1086e2798dd90afa15d45104071866a10a41b28573097601bc37d86d1078a106432284930c5601c42b48ad30aaa2fc442e885510be17a43ea87dd103e20946ec872f1be210ec335821b1fba0ef421b407188520d9403883c500de0bec3638645092618ac02d8a47128a141435b8ee10bd2018c435851b0faa133c6f883bd05ad01c603782fb0d8e0d941e284930832191418b839f0cb201c442e886b15a638744f243358aea0bea037c3650962295451586990ad2124c1e282fb0d8e1a8c2ba8a410aaa01bc7d785e9079e146c28c42fb89620d941e28645092618ac21485b514aa28ac51b8929148211a41cf80bb066a1f6c740878f124a17dc18f82fa88d328ac2b48a370832171c3f985b708d21f643e98df1077a1a8c2ea85c90d8a071c94489250bee3e9418f8ef88b93172451b45d59f7e1726524886313cd171e20c87dd08d216de1e783d51f7e292205bc5690df21064322862b15a615545fc8dc710ba20942d385a30faa1f7440f8de51a6e372c21d80b70cd6052428f81e504360a522dac3c506ca106424985b5062e0e7c6ab83c50832191424985b68b6b16d451a45b790d6219c3ee881f0e5a11a43c58ad3079e17a45b0937c8b6b1064751912f062e21ac5238b7f073d01be20c86450c5611a403787d90fae17a43e9872d1052238421d87070cd60ef41128c4b133d11c6238812907aa19fa258c365085212c417285728aab18ac2aa8ad289630d942498429096228a42bc84bb00b625146e344b18af2124c21484bb096224f451044b18ad2371a21bca3d189626521b2c09900d60f14249836514a63d7c37f805b144e158c20c8645086e21ac6918ece86cb0d9403583c508321914249817f0ac210dc4358ecb1e8e2af21b2c36500d60f1404c834d0c8a294c1ae836713ee266c5b489e286cb01ac24984291ebe12ec04c84b1002a37148df835d06ce0d9451589ed13221bac4e144b18dfe016c2588fb28a333d2426784d90a310f161e28a1b0b921b442da824b078a3d1c50d45b5878a026450d43c58dfe124c21485b509e616dc2bc80e90976284c2b38573078a283a2dbc5b5143a16dc76e45b5914a228450885750b06284c50e857d1bb2419c4eb449388522d1424985b50af228722dac4930b8e16d442a8dd91d76275a2e4c06b1431171e2498a1b08523d7c5a245b790ce1cb42dacad3141d0b264fe864b1409016e0dc8a3e801701140ef82c90d02001c02d875700164dc22d5cc0517f605c460444558676047c22a459b9462230c2d58a350c52095c51b80e913de166c1cf902b138a24444ed459b9c4e28da12bca3104ae27144f785b7073e166c51a882d110201ac59c459b84ae16dc1cf89ef0c522cd445b42578b6e0e7c4f7859b0b6a095c51a45b78c8627bc2db859b0b6a28d44c9865313b516de4e285b7146627bc0358a351a86276a2dbd377070216dc4c9835b0a6916de80889c50b6e28d46af8dec8b6f16c47af8a2c8b5702642d545b58b6a28cc5e193768b6b276c407901f099628bc2f48615073d16c62da8a010b6201ac5198cff143d16d62d88d5710d21fac2c589db00d628cc1f49127186a27122d8ca350c52) (ReplayFast.packedGroup 6 0x333c0bb82d881f34db407ac00501f1021e07a811d01ea040c6cc80ef000a333c0b1817702f231546c885a7270a4664043410381ea0014667817b1a02040c07081808207040c07a815582aa16940ca418182ee3152081c103270a03d2081c1031b3a0ff460980d71b3e10cc2478cc102f634048e1874b0fce129c23181811a0101267758279009200020c0c0f5000a333c879802302ee4c9462a410382f603d48238fd321e6040c814417ba32203d208ed1911a0103ce0798d9281eb00146678d2501be03d46ce8d25023a155c6cf858f00b5047607a811f000a03d42d680f9a41a39ea07acd25000a333c8dc80df82d63402029c0db00a6366206acfb11c321a8c8599161173d02c62e68d5880a7036406980cd00a635bc6098c55095e02c2029c0d901a603346b78c1318aa46ec06f843f089e099a024c1d71ab100162e28181000a053c8cd804900a6304c06580d701aa31546cc8d6f1e5a169c04d855e80a70124002814f023a05ec87d85a718aa03446cc40499b3a03d46099181000a04746cf8c8f09c206046808c8f01f2014c6c0814b0332365c02483f321da052401e8d928333060468080f9000a039c0298d810296053c8ed81990b7e43b40e981e71302368207ac0531b0236740a581811a0200140a781b91b2e14540cc91eb22c600ac07a8c8f217236640f1821b0862364c173814921d9078e0198d811b3a052c97f82e7231e05248e38c550e6e10a490241b98302340401980531b0236740a5800500920fcc0dc89671daa1cf43a28757100a460c10c81e32302323c97f909d23464af46cf8d45057e16842dd915f237e36846ac85cd0be5078e0298d811b3a052c1f98033009206e476a87570302340485d9181191d06e60c08d01010a014c6c08005029e078c0f39181029235bc6d0806908d636620c0cbd7000905ee02d8f411981047607389528113136435586870d06466c0f68f8119ae114c0148e6480a7014c62a8005072636440bd8bd71a01014e00280e121f6254c4ac91811826367c2d385a5191e36646ce8433028a1384029821b0af641dc68040699b264bfc5624053800a1f449924005823a454408e8ebd1a4a00142c585c51e1a36742c78d9f1a0205b462a809b0751001608e91510302365c08e8d25036236040a380691b3a06640dc848b231e0b4485591631b264bfc6cc8c130112014c00241b98302365c0348d9d0332349408e81b10b7e458c04440698302365c86c8d01080e0474692816d1cde01a462a41818b8a04748b18d9d07e63494024811d03624544044405980b2367a0a4cd8103be06e2044cd9d191e02242708d9f17060ba402c40899a4a00d40a48f091b0234940a4818f0112045a08ecd25036213cc28685150a2e36746cb814907e64604647823d0656304c0c0811c83730bec6a241819b3a0fcc0248d250292162c786858f1b3e060404d833718aa10a422291e71b264bfc3a287bf037106066928d9d0b1e367c7868d81191e0524000818103c63224171920d0eae4bfc85d8d00866f360464780351b3a1e6c0788da1263e079c83d8a6d25fd0cae11e91810a1a367428a8d971a4a145c0d8832b1e1a163c8ba8d9f18aa11340b68d008657323c6ce83f31a4a0524279811d823a367c7b0811f26190c062ab8d00847b1434692823d1e1a3e0c680816d1f02315401191d8847b13cc28685151b2e36741f9918109b21aac11e8059823e016211ecc8f1a4a36746cf858f09c23c3c07a8f808363036c06980cd1b32304c8ba8c5483330ff412190b91b31060662a8d251b0205b473d8d01020a39bc6ce8d25000200cc0f180d91db6343c6cb896703621d142c58f0d23ce10a46a5413f9c4615ca030c13f09ee364c6d083f5006601140cc8d6f078214dc3dd87b70f8e06041eb85cb0b9a17b42318d5900c246340658c5483330fd401980d503ca1cdc3de83c08163423410c808b016208c411e8d4508ea037c25f824d04d636849c68d591b2e0664909877321e10bee6c081e70b763682173c0490b7e463c6cb42d981f6315215bc2b705cd090e1f983f91b2e0ec46c9421b9fd242ea0dcc3ad07de0efa0d8c04907e60b2a0cfd0cd0891048e1d884790b66473c2ec819f1c1e189208ec7fb035d02de1359206815704e401a804507e64d0a04dccc7246e11fc22582d880d300ac8c9405b80b6160c020405b94760104074805920564c32020c9dd00d20e7c51d8a410c86016402089f100b6194c265899480d328ec520864300b201044f8805b0c52093445b837500d228b493988690f32026c19589dd12be25a405b8a3881372904020835e80d301044f88a4100d22a5c4ee4069837201044f88a4100b628ec31488b708be0d34101805902c616040378a1313ba280c3878ca505122fb202cc04113e2016c51d862903723c2c034839f00b222dc5204059808227c4034839f138e0aac02d869b03723c2c51d862900b204ea034c11d00b6271c34d804103723c2c4f88a4120e2277202cc04113e2047452b40419476016c4ee930d0082265402c8069138e1a6c80d90af10ba29043c386c3155e16141bc8e59142501a6986809b00d228b402c8041132a4c344ee8a3b00b6190c76e90af06fa21ac3399011063e1e1c169839f2586146c5a68a38813721d4520406980b6288434c805913ba28ec85785831481016698680590d8e)) (q (ReplayFast.packedGroup 6 0x16940c88121072a2af464a8daf1b62138435e40598e2a1c4c30d8685223100ee5eb80a30af200ec0188b1701e500ee2bb85750af200c4903816305ca0644010812107360e741ca818901f2033c0f888d304163e4c01d83ed00b103e65708ae9153a2b7c35c8126803b3f7c7049153003903d61bf8379168503ce018839d072a09d4619409181223362077c1d513d1037e6c18daf0daa36ca06bc34505763f9a067cbc1191902c616f800480b30e7c551803d1b06305464a8c5d0b7e3bfc5be8b1900660b1c0a180cb22d2191c4e7877d10d618a440f82c080430e741cd80af00620644076839f0162058c861805905d2243415383e312e239cc2bc85750f622af4223802081630e6c35585a5006203b41ce839505121c5c05880cf0de21bd4891920f08f60152067c0ab073e062455e8d2320c6194402a886b10da02d484787870ece15ec84b8185043a166a058c031072a15fc71a805481570e7c52b837913a5025661583791559024617c8d5c81171d045e2934080fb01bc2b74031873600c4002403b8a86021a018c29b0322118403e839b05ca022c042839524b60a2416e80910062282c2bb806e80631be41a98c07055e27a401d93410c862b4c0188bf910ba087c2154091931626744c8898d00de15a42bf934106ee36c2045c4b70c6a0f2c22b845901224722043c5ff0de902161cd8e2280fb0e6c7118069010a006c14d839b073a0e5416f915d1f9e3b247f785dd172247f403e408585360a741cd80ed073a0e5403482df22ba3f3c7648fef0bba1a1c34591fd09f201f60d1807d010a26244c3899b06fa4d42042c35524be02061be89ba80fb26744f2837d24bd01a61cd800480c3071c284833b0de9016660d8b470b520cea029c6c700721bc2024c08b08410016002803d0362349201ec005019200f462a80d10196033c6cc8c131ade169c0248ec319690126047824f0462434201ed0fb000a304c06b8d9908fe169c76186e4800b014c024803d1982018462a8005199e05dc180403d80c2001473d803d1b2e101403e80490b1603bc25e84290102018462a8005199e021c64780f70272044c0bb87571a021d1c8f38c1323fa113456a81251b3d00f603080490b16014c6ce8005199e021c64780f7027201141f9808121da016407780691b2600146678087191e03dc09c803c8103014c6ce8087191e4bfc2708d9f088a04fa03ec06118aa014c6ce8005199e021c64781771a0201f4270810280fb018400280531b3a333c23b8d9709ee118c0438c8f010239ec07780f70272011487680691b2601f41eb408180a636741f984771b2d01f687587c880d3102c07a40618092162c0298d9d00c20fb41fe80fb1b3101860248053012a365c0308d991e1a33042ab80e100a636740028ccf09ee021c6478139006a0114680806908c643ec60980ab010201f420780df1b4202fc01280850e6a1f1c0e480b107b5021608e8148810302ac02480531b3a021c6478005199e03d407b8139006a011404290ed01e60eac122406981c2014c6ce8005199e13dc0438c8f264a423c85580270102304c03480df01e603d60e9814902b601fa079c035242a475a06fc24d000a333c0438c8f01ee04e401a8045081e368414b8d6f073a09bc135814914ce3642030c0531b3a0014667858b010e11fc85580fb1826102c20992ff00c102560248053000a333c04a8d251e1a483406f40958092122c2c580e123b61f2c99291991826423c680809501e6101407d40f38092014c6cc8cc1015604343128451238d02ae0298005199e021c64781391b264bfc218821a80b3001473d404980a6367402c8d97010e323c02480f309c2367c0028ccf01ea34940b58d011cf605cc6c8935f000205ec055811f237d03d60298d9d010e323c02480f309c203e46cf405980a636740438c8f009203cc2708d9f000a333c07b80f502220afc02c80f98b42016a02cc08700a603cc6ce8c8f09c2016207ac0531b3a021c02480f325fe323c2708d9f238e11146cc83fd000a333c09c8035008a1d443ab875b0eba3b543ff8d3f26c214e407a811e81e7014c6ce8005199e021c64780f702723c3c08983fd07f210041f982430ea236646c98da11b2e16cc3ae84791a7e048c6ac82fd05f236446c0842d0a1e39ea024c0531b3a00146678087191e03dc09c804509e613dc6cb80f902261d5c02491a7231603cc6cc4049800a333c0438c8f01ee04e407c81130eb61ffc0298d9d09ee365c279805f0a761b440248d2501fa360498f81d90452356207ec1d301fa368408ec1e5073a35ba07ec15b000a333c0438c8f01ee04e428784091b3219ec2368c55182605dc0f0811c81eb0c2c6c0839d01e903e60298d9d000a333c27b8d9709e6021c97f852101f2035451e40498312014c6ce8005199e13dc6cb8e7b02d605cc2458d011b2201247ba40f980a636740438c8f09c20b946cf40f58002075c0f281dd1ab2368407e8d4480a703e40bc8d2500a6162c0028ccf010e323c09c8035008a39ec0b581731a0236449af800102f63c240bc8d25000a333c0b58d0101ea366473d83f107ee365c0ae8d9282f7075c0ee8d591a2a35120bcc5a501f3001466781791a4a05ac68080f91b32016c2c8810282f30014667936b196603840358c55024a05dc08ec3011b3d040e2ab8d9e81f3104407c8d01000a) (ReplayFast.packedGroup 6 0xce467640d589c220ba067d2e114a9020608f85ac803f27dc1a98a50801b3b844ef40079396001c2c0808100b6003407689d1138a1ea44e1400d800e273c2bb805b001a007c4e18571137e03b44e88cff1395007e4e580ed13a2001c2c089c5001a18cc353817f06ba26f40d480ed13a2016c9a588690fd61fc429386af138612b42a5801f268e079c067400d939a003403589ce801b1bfc4e5800d010315dc003400d80b6270c07c89ce800f001c4e78559000e273c7a380ed26ea2742003c0ed13a227043278887139601bc31489bf01fa15d42b689c50d723a8c43488670f8a1fc43f5872d0102273434991f512ee270c26b84c91c1614848138f9524f23bd431a80d509da001c07b87570eb200343da849d00ce21e414981a906ad0356272810c810303b44e889cb138201bc4df80fd0aea271475188670e5a21a43f887c510d6207c3c386b90ada107c31486ff0c9e221c44589c309ae1a642648f8b12ee02044de920105be18f406c84f1073e0dd406a83d1020613fc0868139000e1d5c08886d91cfe19ac24e8c8682230a341478ed4821b327c27685a3077a4482081cea310d6138427b8bd318e62c0c0978467184d035626484fd0a36138426f8c9b01aa326206cc0ed13a2270475188690fe227241f283d51306138464d408181da27442ba89c50c9e18a435c89c30d323e2c1a68ea30ada21a43f8821702c602044e488631375020607689d10102162c31488871116172c4dd84c91d4621b43b388690fe21e64435881f0d72193c16981291182139c291851f030e019c36982cb01b202ec0f281c081fb272c02d89c301f303b44e886990aca3fec1d740ed8132273c2c2858301da03ce2bc805a81db27044e589c51252270a06fca0b00de293206bc5e724821782067c0f721ed02c61b480b081971b3400040b9855a080c32681bd1e3a181c78140af81ee302a051c6871645026e2cf809a812b05140d7409187222e1a01dc48d0075023636581a0810b0e8400583a2807b31b4432403b81c6121a00ec1690429006e05c8c50802f005c37f809106aa0d44537401794e22c841a78ae680170e5401d8eef0736002c00e80ed073a3b0c7f989df003645747f780f3073e073480a89e313c239c400b401b807600741ca839d01da06540a79387073600f40058099003601641f380a280770e6c7118085011a0e6c1ca915d007600f4005801d073a025414d8e09162e356c4ab80a39b06028c1638c94812b021404a808d073600f400580af001626ea057c3551311025600589e4810b00ec1cd803d001600741ce8395012a021415f803d0f0609d4051c0ed1b0633646ae813d03b20c443d0875319ba4e1c64a4095873600f4005805881230c3c56e408d87360e548088fd5056624c45544085853601a64e989e506a6262202cc9d313760d444f2400b803a03b49c3800a804330e4619401b83d60e741ca8eef013238a45c2829b05bd002e010839b073a0e5402c801b19de4574034803d1b063d9466c8c3304c62c5c1358031068e0a6c62e8d4723fa305492f80cb001501a65eb80d68037023414d8059003a0e6c07683951d864dac048808500361b447388eef007a36bc8df808b13d9006e046829b073601a400d80b080d3024400e8ec3011a0a6c1ca8e711dde0254034409181da00740ca814f26d6023414d805907360e741ca86f501be388c04882e900d21a2c81e8095811627da048c39b073a0e544e682df019e00c417a408d8736388c02c839d072a360c1cd8005073e0164010801d07360e741ca8095011a0b1c5788af5058e024457b8eef1c52400c4f94091858e062435d906710ce21b439687670146357404882f9037a42440c289f31d6202ec57640a3851206dc02e8b171bb6351c01481970c1607fc7f391092202336485a8114812b00841638143073e01640768395012a028c057805d162e351c014819703be3f9c66c8cdd0eae1d643bb87a722020c6410c81a90ced02be16381431aba02440ec81bd17ae42447f38d07004624fc05f875918ba1e9c18c81a9162a3ac405d8b0081473bbc71480910b06424204ac05907360e741ca808d8f0602bc048401b87360e745a3801b183501661cd80ed073a0e5402c8095011a028c7f38023017e35546288259073d028e1ca839d0736016404a808d014503ce7f886c301e61f92051cc791991023658b8e2922ba3bbc0468836812b0e6c002805907360e7405180af0129028e14d805900420e7405182cd1a8200c42ee8d5500520bf47f38cc881e7006c37740a3873a0e6c051809599920bf46aa826b02fa314202cc02107360e741ca82f700b20a6c03482c701460254677915d1d923fbc2ee91fd164a32e41138c04812b0e741cd8059004201a416380a305ee007404a8f4b1c4e389434582e9139a0dbc5788af315de03a4797409580d200841638095073a0e6c1f340a397ae42440578ec91e9602561be836f15ed01661bc839e8043008401dc01d01da2562018c05d0536457a010c395192a31cc1ce827a803b0e54076839b006200ec80a82e509062f5c36f8031073e0e541ce839b0076457458b848317ae02541ca839b0322008401d82e51c06169c00289e513b226ec1aa85691312275422d801d0c7a107c1e3403b806202ac2bc803b00d21694172819100420e6c1ce805905be116c043802105ca)))) (q (q (q (ReplayFast.packedGroup 6 0x3d616e82e2803f08640d7834d003e047400080f5010905d60ec817481eb4a840718bb71dc61aac26c401f823a007c1c481af00020e4416f834d003e03d43168a53073e278c10a88c9119a190c6918eb912f207fc1aa886b139a1e1c40f87831926096c3358f6d016a03340ed83ff1cbe492a16fc34d230224344e68355042906be10c81af023a0b7c000819d05c7048c76d8ee285bf000416ec19d240e038c9ae8c2081eb410407a8ada835f00141c68000803f06bc193839f03fe0a2c2bc8a3d0c5a16144f1801f14320db42a68238835f0e7c16e85790b0a28f40d78a33143208544948a26835f27dc2c386cb09a6273451e8a1903fe0a2c3168443017620ac414872d0f0237b46498379035d0b760528001059b0a2c1cf42c9942e290c51882a7073d05fe0bf908f023d0a767c18bf71f01074669b8f6b1b6106d63588122835b15e40aa417d999a048a0aac6c3261a1b0c0aa81b503a2278c4c481ad0d921ab40be835903d6277c4dd8ded10b61fac36b85eb13c105f61c1868b1f9e05f20e8c155059a1b0c293851d166505f636590070d160d146d78ce702e605f469a914b18c906d634582d8835b1b2c361854682cb0e948a58c6a82ab06b41c1802f0e4a06b4345838302aa0b3436486cb1d7a16140b2855d02ce07441a68359067a06d400386270d3604a43818ce919b221742b38379102e0e7c93881b70c6a0b220e8cfcf22ba021492b81d1012204e20d6c3830aae0b34345868320fe0e7c094858506f20a7466c81ad02450b466f690a51321055639382cd0d861a0c16e821505a204a40aa42dd8d86085434585850e4e0b3436186cb0a4e0b4416e915105be3f3c92b812909520f0c67342df8d960b3429386c30e4e0b4416e915106b23c442e842dd8d96362407481c685a30c1c184808506b2001a166c6cb0d160b341688579150e0b661c1905c853b0a747ba834a859b0b3436486c30d961ab4345838320ba0b444c48a8d15122a2c34986290bd608bc52c92eb20220d3453288f30e0508be2f5862926a608bc0de88171286213c2c686d685a31b0c3658a330d921b2c51786cb13b60b3416886cb073e13d451842d18d261b2c34592eb20220d3435989db000e28c442d830926210b3636581e285970e7c0d889fb04ea41820d2c9e7055a28ac0d8879305964b5c52485f725121a8c0d286ef060e256c4658006859706c43628a4913ce0ab496b42c38d261aec75a841d11ee04fc4bc830b0296163417642a7837a193423841559b06136466c411782aa064c709405f80be0b1c6dc8533022d0a761078fd68207056424a406b80d6040a058c06b0161007e035801e819f01ac067429780d62d6a143c06b2681022e035808a80d301ac034401780d6005a02cc06b00b1037e03580de83f301ac0fc428380d61d0213ec06b05bd09ee0358996834701ac0d1427980d63eb2135c06b23e1099e0358b7c84c701ac16e424f80d60eea124c06b204909160358efe848701ac308423f80d629e211ec06b269d08c60358944845301ac186422580d6234210ec06b1271086e0358ace842b01ac528420d80d62e2a0f6c06b133907ae03589e483c701ac51a41e180d627e20eec06b1451075e0358a4683a701ac50d41cd80d6282a0e3c06b1499070603588d4837301ac59e41b180d629520d7c06b168106860358bc6833301ac1b4419580d615ca017c287042613541a58425084e0aec0174185a15609cc5f140ed81aa03b20c0d0590492216a0bfcf45211e16b20bdd20d0fea16b20bcc9fd00de285a092c06b024905d6022813d1c8d05a6037898c82bb108c32f820c82b70e2404241579dc63dd4610415189322392025c2c3173a012c346414f9b12362c2708c8a829328940a2c06f13fd035606a93130d1236da09fc643109a1992088d27f23f647f478b8080821b180410540d784aa0c12015c133026a01e401580290392035a077c9d501de2822080c8a30f2e2852049c629012503f611a81f102ad026636285e48013002489f407d80261cd2035cb9500d5005600a854680d701f404c871900d63d1c07e407d9e8e3d7c04c805b0e3201ac47d809900fa01ac67f86bc813302647a3854e80fb2e547af806b147a02645048a2700fa294c2b185811466250452540bd8b02166a03ec06b149628640378645141201f40359127139a026452988ed06ce106c4cd407d80d6292c0378a091ada27da036c07d00da23ea03ec07d11f501b60378a0c807b002c1cc8193072600f44ab8143017a0e4c1cc800b02b64a6c107813f02220434192403d873200141c98193001600f48ae80bd000e040464a82cd1a8e23140f9806d1bdd02f68ae925b05660e7c80a911f18d500f61cc8005001600041c98193007a0c7c05e80a7044a30548e491fd234a008c7c08054817b002c1cc8193072600f418d8ad100db43ec036839f18a631aa01ec145007a43ec036839f18d607b4629403d817a09045f1839f00ba00f463541459c4602c20a1c341093504fe94d820f24f504e613e8c6b073d048e0ba823e81130544044412190b621a47e4411d8016000208ac5a71e81044603a8a92821b002c1c9915d039207341078ec905061fd407083dd00fd040e1868a1e820339047be8101068903ae0ac800b218603aa07ec56f141903e648680f7858e001a06ac0d5262503b621a89fe81b3) (ReplayFast.packedGroup 6 0x165a099c101038e024c0778201004e06c4321805b1dba21ac43487f10f0e19c42b081dd0a3a38442a58231079e18d4092813303a6260c7df81d68267058c049820102ba0e7c1358177192504be2af8163024b212c0f54101812603bc1a9869902022bfc4ec4101804e28aa077c05b004e07b44cc899f0f52264205ec23d10f6279a038c027093500ae04981ed03a608040f5807104fa077404981eb06e22c3443487f10d72132401583d51f6e075a038c3710e6639d2015c31f10d21fc426486b91eae39b403881d6804f03cc01581eb0056009c2c289d712522762056c58b031204942cb402b804e024c156836f005618a4056839f124e001c077869302760d342bc80bc81df009c0158093015a0e7c1b780ef01e6060451340ef8c5213cc4c2923d000d02f6077805a815b1614013802b0af2016c0c08e27144e009c01583850af2016c0c0812901260dbc27980e90d26040429380bd2132001c6c7807386c62642015c12901260dbc279802701d200ac7138385042a15e402d852719a604d475e90910266008c056807312a900ae0498027073e15e402d85850c8e080c36082ad03a6126405d82a72086075c0db86550d92179c1e781dd08de22647084027838e2784013839f0af2016c713809314961a4c84c899925f2281c2a9891c804f03cc2c28a17012602ec2318373049a13cc0de86c3004e317439489e102520b240158c30804f04bc7ba80c5018e423c610807700ea009c0128729232607244f085e7059106f60de8527149506f605d84630b160934279854718ca04bc8478f75260906562b28990829341c434c8aff132104fe0d2885a8127024c02b89fb027e016c0ca81bd0b3a05247e389f500de03a44f487e5010212dc2554057832a166c04982070d8a27cc0a489eb07aa274c0f089f51dba4c3c434805713d9081e0a4820713d201bc4fa4207827e016c049814913d606542cd86b90c9e07840de859d1f8e27d43148edd10d6207c4f686991f160d3420f82070dde2e6c1d4420786420c8c18f848104fa2ea422a41bd827e016c9c88149012604fc02d8193032227ac7e38719007a081c4f98ee110d21fc42d281bd0dea1b1c2f484ef0b35081e36285090ddd06f60a489eb012604fc02d8fc70de227b428d853d1306166a0ddc4f30252385a049c14913d604fc02d81e113ea27dc349809324d621546ec81950b363a8c9c84195827e052e2ba805a8293052c09fc13f13f616144f581e10292166c16689f4829304fc2c189fa827f4e7c09f411b9d8a046c583413f93da078434c858b04920ebc4fa40bd8126016c02080070d5602f41f189eb1c360b342cd40bd86a605242c18093129202f497c841f0d26010400386d10b360fa47c8887f1fc619543648fb1040e456a049c09313d64e44020800707c602f4355834d0aea166c75188690fd618d44f6927911fe4d1a049c6d106a605242bc824b112e02f402080070da22af40d4809311263f2c2788275027d05264738988827f1abc3498629027e23dc4bc841d093a125c67040ef89e604a407489011e5d02f60dd86d1017a01bc0778148817b02f402080070b02166c0de86d104f21f8442d87eb047e0d344ec86bd157a03a42bf8901032a0fa442c423f83aa382c7e58068837b02f40de81d5060506f64ff8567029715dc02d40bd8082001c1a683e313d227b456982af10b61f143f580bd05e223fc93c4041857e09f40a581bb06a23f1c4f981bd047e01044f4806f13da2b4c157885b0f8a1fac31b8beb04ae25449c44041857e09f40dd8351029627cc0de823f008227ac357862913da15dc02d8249237e1ea45d3895104ad010615f827d0c7a06ec1a8814b13e606f411f8fc7052201042ba859b1d4621a43f589ed24f20b1c9a342918d5e41944f641bd8d2e06f44f4863d0522160c4f586c90caa166c71289d30c720e7c1848cf2859b24a44f642918afe16042cd82490d9219544a6885b265627b20dec06f0afe160402d859b1ea2149c25085671e7906ee0f081eb03aa07720a5c2bf03760afc2e5814b01ba08fc13e86971f1e06dc499839f037a01620a5c5eb0d2e0d440a5857900b60a4495d884f103e412c3bc414b857e1a5c11f81bb02950a4615f81bb861201620a5c5eb201903760eb85eb029603740f081bb073e4044003900d061207aa0ddc61503d5052e0eb85eb0da21a5c003871903d60a0c30a913681bb06a40f54093864e18a432186af03521b44447889313be17ac166809312f2397402c806912e20fea049c6930fd64aec18386af0bd61b5c0a586431d024ad41f992bf03b218a40dd81a905220a5406e813f01260dac1a68084859b21a42e1429185220a4c34986af0c8618b474087eb256a1b5c95d83f312260d548fa42418996203c80f839f16b2290a0ffc6791dca379a08ece3521560902067c0cf1455035e0ff89cd073e08544f1869b01ae10a4037811d147a159c44f8a5304b706b48a4411d842a0e7c2bc8a5306f641cc75a40d783fe273400f89e305520e7c1ad8a0906f2096c51e85790aea15b408e8a33088e085c434886d0252058c3cc876701ae061a12dc01f06b60a241048a091e6a461c31e891b00ba07fc4e682150d36096c2b28a2684b7278c10a90af14a60e0c09c41ff9786007a0edc37902524ce4768401f93360b3400f41af8722000208ed11714a5)) (q (ReplayFast.packedGroup 6 0x4284321824f10d6207c335848f002a09da01cc35b06b20e5c1c6800b05120d3407a820f000e016c01c837d0d762034433872d05a2071c127897900ce17a424780a30166155c1a54039869a27840f586430c521a6c01c88e30b61014e03986d103521abc1bb8327072e0e340058289069a360c69682db20fa207c4338de9017a0284321882300a6036c0ad81231b5e058c36a83310c161b6206dcd83028e0a2449b803b1aba189c02381d90cd6199c94e80db07fe07143bd821d0e6902861a6838d00160ddc83e88670e5a028433a81c71bc21c0c0b18627024600ee01d8a7c817b0ddc16d8787040638140b6825c814341f44338de90d5e0d34912832d0c1e47d40e3407380e608541bb8397071a360c0058d2d028e01cc050805b038e02f415582b1055a3dfc6a3823303d902f61a6837705b6207c14485490c860cbc43381631bd23084196860b0cd6123c09b82768143002c1c68397069a0ddc16d8bef1a5a360c03981310512080457f80bd0372063405040bd86ee4d2420d87b10c8621bc05e40a1903e1dfc37d834d06261e843a181c70c8618b421c822b188e028205ec925027901ce05e8377069a18ec07787b10cf2219c3968155139a105c039415586ee18ec1938059000d02f61bb834d10ee219c0ff405385360d8c05e839e807318a41a6803900a61bd434885e924d63a7436c40f5833a03d2098c38d02ee1b2c39581550b0e38d4005815b0262016a0bbc155071a002c0da82dd047611ea0aac38d1e9640f40aa802a82630e3400586190cb611ec77181230b0604140988557117a2d2a0adcee321b2048a0a4cd211a6a30bc69c413f858e3274167413d94863acc0d0413b8f420c62099c5a5171904be3248c5a824b15d4015411b86a60cca080c31f06b20212077c86110de379a05cc2eb20b102c648680068157155c45c40a98922479a046cc650b26318a015c02b0b350166015859b011a02a402c8a4e815300ac2cd808d205e024c18f80a9015602c44c4820106ee07ac4f086290c861c72058c31f0056166c817808d015201a4055c05b012600ac2cd86c70d56419c055886b10ce21b4131881f0e5a1cbc1278643016208041a984cf090a160409781d30ac2046a058c24f03da44244c840aba0ce219c6f49233029207b2046c0930d8e0c7c8158e2700720014465839f015607bc59385e9011a06cc03480b904f502a626580ee80b300ac2cd870b14a640bc18f809313ce0ab40548275016201640d840a98126279c156802b0b361c2c529902f03621aac265899f047a100c4b8896e80b3267c11e8402805701640138abd004e01644f3802b00b2009c5278059004e016c0d880a7830228aa015c57700b2009c4f386c101260ab4527806f141a28740d8802b0dfa28ac0d284c90d321eb40548007059613c452485af10721fbc4314059814e00ac02c81eb0202132c80f880f024a0e7a080c0590126071c053802b004e001c08080df0c7a07ac8878869055a1bf4099839f09e2075c1f081dc826713cc0fc8c3f0b810406003805903d6024c0e3910f10d20ab4053802b0dfa04040ee83e103ae195c967412596b2075a080c02b040a18dc79b40598d72009c0498101024a001c02c82ab0d36050c42141258202029c0158027024a27844ec87a90152016a092c1010d72009c4ea89e102863a4c433872d15a62762054c56d240203bc2b6841f0c7a0c7c1b1829b20aa0ea40548ff9098104060498d43000e00ac08084cb073d040605380931a86001c0158027049a03be18f80b186c6056a053c0ef0056024c053839f06ea1ae43288e9110ce009c14188a3000e0d8c058838901b903be04980a7073e0dd435c86511d22009c058886b0f0e080c14490090aee092a06ec085007a0e9205ec093000e22041338041048902c602d86b90126029c1cf83750ca23a44433802b004e13cc141838911f6228c00383631202336409489e314c61bca053c027050600ac04983410c76132c003407181ba0852015c027014e0a0c0538071017a15dc01540a780e2024c0538991144a190c32989d8814f01c405e80930d32029c84d85f910aa15dc6ec8a68814f029c058831f012601c435c8699133220c44c48e9326060ab443492d7124a09ea053c027014e024c0138071213621546ec8edd11f501c6013899f0362024c038909b145501c60138287133e215470689e7012608040388238817b009c04980ef020204940d88a530d2602f2092c10101de024c0998705024904ce0138283020303bc02d81010266071c12781eb004e06c404981c71dba219c6f48371225a0ab443486fd0276075c80c84c903b904ee76e886b0f0e207c09d839f10d21fc43cc86430d72070411286d109d206dc17f8305058204f418c87a5027e17a45b083cf1c22077209fc6d911ca0a4c77b413b851622c49618827088617a40eb81b7173e074a099c10101de009c049812506a604fc359412586a61acc42a8dd920e23b744f04101812603bc1008027020206c40e38643024a04cc02d8027020206c40e3809301de04ec13e8e6b03d504ee76e88690fe2093c338813b02bb152c0ee413b863e0afc76e886b102e089433986d109e6057434f813b0a3614a429284f7169a075c2e9884126b60a4c2528fe082773b74436872f10d21fc409d415d9dba21b439788690fe219cc28e813b920a) (ReplayFast.packedGroup 6 0x17400c4017801e006402e8031002e07640058e53001e00640f88038802f005c022800f007e002c0188c17003207c41c68005033a2afc1528b77019203c402180af02e216ac6768f8900ca00cc034818f237200b2034cc170ede1dc45b291e30306347a021c2f900ba394a00bc00f007e002c0188c17003207c41c8804d002e00e607182a4802f002c00c8031002e076402e8d18802f002c604803314ea005c6998c430106011400c8031071a00140578c7b007234e403483f7008501a601987370e864714021c5bb1a5d00e60058d33181229d40198031072217a41ff8e6101d63dca00bc04500620e340028391001647bc69c81e7015e31ec0758d351ee61004730400f807e002c0188c1700320e340028391049a0a7c1c0827104ca09a41378a7500d200e40218bdb17ba01346048d191886278400b89890066076415f821f062205d43cf87a10e9a003c3a190ad23ce0f4430b404394ea305c0b88bfb00363134019801703b20afc188915902ea1e7c2c5877b001e38ec0e283d318c100e653a85bf182e32dc6188c05197e00cc0ec804300fe162c2d1818f19ce1dbc3b889672316337c66d85bd007101fe1f68e3b098a337c21e83ef19b5010e01987371e12010c3a1858b08c6479c21484ba80d3002c01f826f14ea16fc134824d0062305c00c8069196e30c46028cbf19c600cc0ec807f0e6e3c240218743015101fe1ff83f71a3e16ec66d4069801600fc1378a7504d20e040188c1700320e34002839100fe0134034407f8b7e05c45fd801b189a318c01989e1002e076415f877d0946456201fc00b011600fa026cbd91ed90066026803100160064688838d011a001200cc031071a001400c82c5009a001a01fd20919d9008e1c48271011d0066018838d000a0e44005807f1a76011c00c826f007e31140b88097197201ec0a6815318fe02546a68035058e041475e8c2f1a9e145c687815f1ec639c200cc0190045025604a8c448047067404b8c4501c64d7c05f8cf5004605ac0968cb8812f05c465c8edb012b05b467a407f80320e341348b17005201fc87c935f188a067409680a280ff09a4029403f819a026c0458c44803300c41c680050722002c10c807f064e00fc00c8097012a028405580f718fd02ae8c080a382e232e2050c005058a077c1ab87b30eea06aa04ac005188a0b141ab87b30eea025483681971d1e313204bc0051a220b141ab87b30eea025483681971d1e346200cc07f05460a6c150838d023a02fc0458019012e3a1a04dcd1101a6303204ac2c503be069a046c2c5000d01361c6804c80ff0a6c029c0a5071101360528b2700a500c61c880311822002c690804d011631440b68cfd21b201fa045c26f230d01fe1c88d8900163484045804d26be31442ab80cd1b16163c0c7876f1e0e041475e91811a1e13cc6458d8507e60252018c39100163484018804d0b8a2dd46c4858f1b16026c628816d0aae33f2018c391001600c4026ccc91a42492c0b5935f19f900c61c8838d000a002c69080d30116063c3b6874300fe089c6a081f104321dac3a68771006602948c0804d121a00c42ee8fb91aaa00a409a8d0f0a22145c6c2868f190e16e46c6404d871222ac1268c51215a479c0b68463085233f40828edb1a1e1e34026408b9f464604653407fa306027c67e808326be3142039c15908b5019663e8c7a8033006432f82a480a7014c141805300ca00140158abd0eca23ec691808b0c520a6c1cf932f10ce1cb4884814a80cb024c029cee906c20adc1c88716807310f423940278af23bbc361903d0b06009c01c80e9159a2ed459b8073079900e6361903d1dde014c4ba80270b061cac32d85790072055c8478c6b02fa086c56585570dbe159456440538d86002c2c1872b0cb609cc0da402780ca009c02986c3207a3bbc4ba83cd004e01fc1ea86c30e56196c4eb407f80ca1b0c81e8eef12ea014c395865b0c3201fc6d28d6104a609640008a7d18c101fe03286c31dde160c395865b0772386486f82d680e7398c0e740658b06019200ac085002a0e9a013c583004e019609986c30e56196c81e85791c2603140ad402d811a310a013c02d00a6160c361872b0cb640f4777802700fe00044ba8c6b211e0e9c373806517be094c03940658dce2f7c4ba806480ff1b0c07985830e56196c2bc916f0016005413b80850dce2f7c7c6817302c1009e37a86c30dda3bbc07980530e56196c81e8323064225d4013800118d6028403f80e101ca09dc1298d651ac6164c68c40a180ee0312013c6870c420d0c013402d81e6014c2c186c30e56196c310903d1dde15e490e919707d6437c18a802d0dea1a1c9408c6b001600541a18277169600144f98329015501ce7b78da480a71b0c81e839e807345449424015802a04c41cb838d001600e41ac8073047a014a039c03b0c3a02846108213069617145a982bb172204b4039807b01f5028605b920d00b6279c01085c50aae2d2a039d30d14a6001c4f38309004217145ba40538246155c0e840398072005409889fb00a60a6c1b18a4f0362050c1cf9269000d014e52981b113ce267c34990988073005409889fb149e06c402c86290332001c14d9327073d0056029809306b60d641c6800b05120d3401c930d000e00541be89e10c86093c0f591f513c5005600a8a4b038e266499b907c802b))) (q (q (ReplayFast.packedGroup 6 0x46fc017803316da1c7c819844109d618c457985e9203e29da019c0190b16292c8df81c70aca00cc80282990a0e142c4848f131622362a019c2991b9500be00c858b0052292c8df81c70aca151c6e58299005d00a60148027038e00642b286990066293c35d81210fe240045184033838e006401980350073009c5274035a042419a019c6c7099e242401381c70032159434c8035006600e481b8a4e807318bc0e34035838e00642b2869903461aec1be90450c622662019c027069a00c600b9251085e0aec15c85810cc206141ef8167013900a601381c70032159434c8b6d0e3e419c35d8867208a1cb431890a514ee090413340278052292c2c18027070600aa014d2430052024a017c1c70032162c8df85650d321ad40ea894f12962d7480081290fde1fc43f690750e5a202c423818b031a421c81d859524f239dc61a8b650f660d5a014c0190b1646fc36881c70aca0e0c4f085830a8e0a640178ebd19ca04a451840238a260d6418f80092322003a00cc019073e008c079814b0052293c02d838113c20df409481bb19b215dc68981b4803300641938029829600aa00cc14b003228c2011c14b146100660798a4f06fe016c2bb82e50046093400c802f1eea3ed450b401981e6293c1bf83b700b615dc172802310d21fc4264865113c204a484282d31496146c00c80bb142d0066436876710ce1cb40798a4f06fe016c0c38163003200241c582851bf6281a011c0f300ae293a00ccad3038d003e00783a8802f0d6c29f4013835a3ab2008c1e3025207aa007c0030109002617282168007002400c80a5071a0e44001826f127638d401288ab230224342ee82370445000e00c8009071a02941c8801300060e2400b814121b208b4391400380160e3400280310012004c0528391000646041c480f918f5000e1c680050062004c001810f058e02941c6839101620e22001c009001e000c8c08c9e801f00c4004801917b207648c08c80800700440b680cd0062051c1c68009003216fc0098391001e31d40828053121a3af468784f319360fcc014818f1e123c143b8802300060c2405d88f08053163c2ab8ca080471dbc3b887a323162c7464c85bb1945004e00c8009071a0e4414d8013002f054c73780510065004e00c81f1072200248c0824d00222f64018800b002e31ec6408c9f02da076463a8edb1d7a145428b807b09e6326c0af83f31ec6180c65185cd0daa004c40d85f2802f002c0049181006215041c68011053609c41328017003207c41c8824d0b7e2f6401a80231a6a35940b681d91a163b6c75e85150a2e01ec2798dbd02be3d8c3018dcd07ea01f2011c005058e00d48c085410b7e30bc011802903b233dc1778d6880530b1c014805f0a6214ac5944029806a04247844023806a150468c814903b216ec6978d6707f23ada00bc0cd01a229d40478d32802300640048bd900620e3400280a50722002c6218011189a051c0ec80290702460461382c70072319400b8a75004632ba01cc15300a2001a014c031003200245ec8c4d03b2002c621814700220e3400280a5072200e48c08389184e243416385dd002e00a47378c64807303f453a40338052177200bc0350b7e30bc63485bb18be0fe42718eb6802300c40058c43028e16fc004801903e20e34002821905360a8c11a8a7517f6017462681d9002231845d18c652302309c163868100be4314298813a802300c400c829b00ba31340ec823517f6002c53a82191886051c1c68005001e309c16385bf0d020fd4128400fa302002600c81f100620e3400283910016003c10c829b054608d411b8017002205c401d800914ea16ac68f805d03ce00cc0228c171ca6006c05780650072318401f8c6508024cc201fc159180100e601985df03861d1437b4009802e00440b8800b001e0a6c00c8237046a08640188c17071a00140528391007629d467685ab00ba394c00d81d9015e019401f804718ca31840ec8033008a0fcc27b804f0e720022008c00b001e0a6c00b8019046e08d410c8031182e07c41c68005014a0e440268c09007600cc53a8ced1886020c04f87450f721d543af8cdd18f600e469c803f1a6a010c0958011008e34c41f9896707b207642e581e91a31011e02384891881011e07f8237120d010e2798f8d0812041c7288ea8807f10540394039808a079c5b28cd51a66040c69a4017801632dc00c800f046a30140698033045a08dc151829b043200c460b838d000a029401d85bf1862020c04f87450e921d0c3da876d031e162c00b819b197e076439c83ed08b60e241938bbf18e6056415a916d08fa01fa00bc00b0032003c11b803b19da08b4721800b0062305c65b8019001e08d460280d3043208dc14d803b1862020c04f87430eda063c2c587490f6a1d142df8033071a001405280170e720fb422d8389064e2efc6398159056a11f48b6401783ce0764675826d197d003e00c81f1001e00e40188017008632fc0ec8047001632dc01f8c0501a600cc0078c17186201a439b8f090e86162c8f38429184a33b465b8f890b22155c6744069801e02941c4800b002e32dc01f8c0501a6003c0188c17003201a43a1876d031e02347c485910946022a046c1f101e20a92034c017186200fc602800f0032479c034800b186203c47c491e9093e022e14c8ce880d307c41524043801e) (ReplayFast.packedGroup 6 0x2144304846f036e374c0a8401d8aea016c00681d30932037c2c181b100a207ac833886906fa1aec26786c71212001c0ee869d0c861bec0eb90890d4610bc10882b9057600743308381192a137426d8062801b00c442a8dd910ba207c2c1857500b600fc2b28581009a1bcc833800d1232278a026c05b0aca1a643148a1d160e3b642f4851b237e294c3638500807f0cd451540318b0618a42ba805b221200fc02c8007009a25341a6806b052e00fc018802c80b3160c01f857500b6133c35582b3121240444ec896f11d21ab41cf8a27045e288a01fc03f00b21d92036c02b005a266c4c4899309a22642006d067001901ae1aa802f1299019e4f389e3260207aa02fd1fb21ba002c744403b85164cf44cf40338032049401d82890b4e0af402f8067007648342d185a705ca04942c58323063e0c848188f83023212cc240839f124601bc5898179051e02ec6138c6717f63194270803280bf019c092803b0512169c02f82bd06460c84259848102d1017e01d920d0b4e0a2c1cf812505120af4107838100bd019e092803b051248342d3802d0032004c15e830700ce0a2c1cf83810272022477140679336267c3578ecf0aea21a44c987eb24f2264201dd20d0b4e00ec2ba81b48087093c033804280ab0bcc676405381b2056a022c1cb0e05010e0d18004806b15e406785750aee00ac0a280df00d6002434c86b9006900a62ba85790aee169c2d285a1003200a48c89077239604940768fb1008600b40058243000201142f4805305c201bc5004053819e051432182290bea1ae438d886b10d2207c3f586d31c1610cc839820c808700a48c880190b4216942d3857700861bd41ce8001008b373c0228c7109c20512021c5a70b4a168401491cb232203b4207810c8053064c0c8800b005201c42d085a50b4e15d42bc85772122010c0fd803d22322e4437a86230c3e3cac5a4805305020152014c0190b4216942d385750af215dc03b800b00e6000484880431f62103c6e78c3d18e200a427b806a80874244036834d009e010c8498f2b1ff203b2036c21700d901ce2d28579007a021a038c3b507664462034c039000101760e5870080a70d2c1c78348806715ac40088030eaa1d1c8d68112805b00b400b8071006615dc063403380d2000c0278def00e601c40348003002e013c5e18209006601d403c8853023201740f981f5057a000c00b839f009e2f0c0038115000a04fc029403380e601c40348003002e013c016858b1786001c2ba8ebd00f60af42d28d5b01ce472c0c8919f022a082c2ae863d1aa60fb42078e4f000a04fc6c48fbd006501ee001839f0026013c5e18209176e00f47208f1310a6020408f805d033e06bc06a8551143e04a44ec4073809e00240164071809e00b40b3800880d3005c027802d0aee15d4803801301ba01960058156806736245eb8d5b1992322c0a78cf0805b004c0168017073d00b600c804f041209344ab803300b600140168085001e000c7618ff30002035c0348065208e039c4ac8071196a06fa038c00108c62f0c003820900e218f47258603027e3eea038c5bf239609e468484a10cc627540e68a0d113a0b0a032c04f00ca0212034d0fb1bdd00b6027824d17862edc01690fb202a01960018dee805b2f0c5db8a911976082412689570066017c0d780d7005a0c74262405f853a3b8a016c30700b6001c34b802d03d606c4038900d088217a4293906903c500b60038697060e191c02d802d13ce348c1d78c970ac2146c5a5402d800e1a5c183864700b60aa494f802d0a363c448608c9720d22922016c6b5060e09dc5a5802d035e158412a8f19177100ce02d8bc30026005c4ab839f003200cc5db8cbb098603148ff81d3143a02e450740338026005c1cf804f00b62f0c0038085001e000c0198ec3201e00048ff80d713ae074c50e844106121bcc2c68d8680af28cc0f1833f146d014e0658c50809f0d8c027405180b200fa027c35b007d0136002835b05a1011e0e9898f0a8a2862022cc9d0031010e0618004807f0064092802b007e010c2c181b08087001c01585810083190c049841b03da15244338de906ee00ac26782ab01be18f402181631ef208847a9834d00820e7c0fe82150536091c363850302162a3a021c05b03a6126406f854910da1cbc435881f102e1f743c3864306ee133c6fd856103ba16642ca852b0316063428d91bf042a1b1c021839f04060c5c05d860904c211bc58381b7079e17342f4809903ad010e0f681c1044a093427881d70d461bb42f487df0f9e19b201fc02b099e016c049800705561a6c1a8867d0c522ffc493885d10b6215440f87931c1a0b5401f88dd0b0201bc50e8a0d0932412c22181e5008637ec2b08a2b1db2173c295852f031a0a5408d816f2259010e314809302c6050c7d5403f800e024c493839f1e9600aa01dc003000100e61cf828b03d900d61a6897a8067000c8558dee80532c3c6dd4013802600a41cf402f80b606540f64029849a160c014825b07060b641ad8eef1c123a2c0428ebd1eea02440b240298b0a15e42c18019049a016c01480010516264c0f6898f12522642014c383001638d40da4027825206ec66c8d2d1d7a16242968d068033289401c8027038e00644f0803520ae278401381d514960c9c02c402793c200642c58027038e159434c80291496)) (q (ReplayFast.packedGroup 5 0x16c476e886b10ce1e1c40f872d001e00b41278011002a15840178ded000e40441ac89010dc20e7c145909f000219ac05a80030016123c0ad804a802300340158009000a016c2d88013002207ac1be802680230034015800f005a0e040018068801f0024002805b001a16c476e88690fe21ae4007801102b9003e006802b0012001402d85b11dba21b43b388690f321ae43218013002e158400d812906fa009c1c08003073e0004145802f06b6085c0b184e7030e062412a904d001d006e002805b001200342d887a913b1005e006802b0012001402d85b11dba21b43b388670e5a21a43cc886b102e1ff41c3894d069a19d40039011063e144c080839f001e045c0018189206a1bd400081db13be2f0c2f4828b195100560048edd10ce1cb4006802b005a093c379805d2022007a004c00d0056004c4f38a3703620014053805a800b15dc006802b00260024223802d049e005c0038005069a0054000801b07020074321871b00ae21a443387990e5a011410a806706fa097a00ec00d0056004c016806f141a119420f856d0c6a40a4088803308b9006e006802b005a093c009839f003e00ec01c4015800a0d340048003072e002c006802b002600b412781b500ce344c00a4005802e00340158013001200b422380050346006c06e80850512002c0fb8043091e3c4c040401b8c86003401580130012111c38d886b0f0e005c003802d06d60e04023839f1cb201b200bc00d00560024016801320220d641cf8901002e0004145806d133d005e0018064802b24dc0104009801a00ac0378015073e005c00e800300020a2c00d8ff705ca168c0118025018e3dd40248009009e2632012c0531f12003c33190c11a3d006e0068081023e05fc0198d0d00aa107c01a4017802a0e7c006802b00261b440c48191001600f42d281932122423c00086f5051a0a3c2f485090c7e00dc4ba90df0f2a04bc2a8886b102e26a405d8127003631946418c60802b00340158013002e0e0400e85a50326005401282130b4e0b94060805f005100760da8d1318420b942ad8f5b1eba05ec5a783a50dc61ba482440158702083c0c8800b007a064c37a8b9100c20d2c5b7927a801b15d402d84cf001a070411285830362007410a86af0b02037c0e9841f09323b2c434886710da1fac6f4872f03ba39f48df8df30be217bc1e480ad0fee0c1c2b08015001e157c1b58003009e058c15e81ed0126010425a922a803b16042ba805b001a160c0d8805103d6419c434879906fa133c3638909000e0aa435d81d309320074018839f041e0e0413f8dab1d820052018c49920ce21ac40f87dd06fa190c6f283170176) (ReplayFast.packedGroup 0 0xc800d0056001402d80090c86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29616 : (runProg 6 (evenMask 217) (s29616,get4 s29616 0) p29616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h91 h96 h106 h109 h111 h114 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s29616 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1032 53),(R (R Z4840 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z6742,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u114 Z2707 114)⟩,⟨⟨Z175,(R (R Z3982 u14 14) u78 78),Z175,Z175⟩,⟨Z1178,(R Z5150 u106 106),Z1178,Z1178⟩,⟨Z2013,(R (R Z7106 u64 64) u128 128),Z2013,Z2013⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z421 65),(R Z4214 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,Z5372,Z1364,Z1364⟩,⟨Z2213,(R (R Z7361 u64 64) u128 128),Z2213,Z2213⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4722,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 Z1581 96),(R Z5689 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R (R Z7696 u64 64) u128 128),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1087,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1087,Z1087⟩,⟨(R u117 Z1907 117),(R (R Z6883 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2745 117)⟩,⟨⟨(R Z250 u14 14),(R (R Z4005 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1219 96),Z5205,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2044,(R (R Z7169 u64 64) u128 128),Z2044,Z2044⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4321 u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1438 96),(R Z5429 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2245,(R (R Z7443 u64 64) u128 128),Z2245,Z2245⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u65 Z851 65),(R (R Z4768 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5773 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 Z2484 111),(R (R Z7768 u64 64) u128 128),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3841,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1123,(R (R Z4888 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1955,Z6942,Z1955,Z1955⟩,(R u53 Z2807 53)⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4033 u14 14) u78 78) u120 120),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1291,(R Z5248 u106 106),Z1291,Z1291⟩,⟨(R Z2080 u120 120),Z7229,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z557 4),Z4378,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1487,(R Z5506 u91 91),Z1487,Z1487⟩,⟨Z2278,(R (R Z7521 u64 64) u128 128),Z2278,Z2278⟩,Z3372⟩,⟨⟨Z940,(R (R Z4788 u14 14) u78 78),Z940,Z940⟩,⟨(R Z1735 u50 50),(R Z5848 u120 120),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R (R Z7832 u64 64) u128 128),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1155,Z5076,Z1155,Z1155⟩,⟨Z1976,(R (R Z7021 u64 64) u128 128),Z1976,Z1976⟩,(R Z2857 u120 120)⟩,⟨⟨(R u68 Z365 68),Z4122,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,(R Z5318 u91 91),Z1329,Z1329⟩,⟨Z2149,Z7278,Z2149,Z2149⟩,Z3087⟩,⟨⟨Z595,(R Z4554 u106 106),Z595,Z595⟩,⟨Z1533,Z5557,Z1533,Z1533⟩,⟨Z2348,(R (R Z7617 u64 64) u128 128),Z2348,Z2348⟩,Z3427⟩,⟨⟨(R u4 Z986 4),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z6425,Z1808,Z1808⟩,(R Z2661 u113 113),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),(R (R Z4846 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),(R (R Z6792 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2724 53)⟩,⟨⟨(R u1 Z182 1),(R (R Z3986 u14 14) u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1182,Z5160,Z1182,Z1182⟩,⟨(R u111 Z2020 111),Z7123,(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z428 65),Z4242,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1398,Z5383,Z1398,Z1398⟩,⟨(R u111 Z2220 111),(R (R Z7387 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3183⟩,⟨⟨Z758,(R (R (R Z4753 u14 14) u78 78) u91 91),Z758,Z758⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5704 u120 120),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z7726 u64 64) u128 128),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1098,Z1098⟩,⟨Z1924,Z6910,Z1924,Z1924⟩,(R u53 Z2755 53)⟩,⟨⟨Z264,(R (R (R Z4009 u14 14) u78 78) u106 106),Z264,Z264⟩,⟨(R u57 Z1239 57),(R Z5219 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,Z7184,Z2053,Z2053⟩,(R u121 Z2979 121)⟩,⟨⟨(R u15 Z512 15),(R Z4334 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1450,(R (R Z5450 u91 91) u120 120),Z1450,Z1450⟩,⟨Z2249,Z7456,Z2249,Z2249⟩,(R u111 Z3257 111)⟩,⟨⟨(R Z887 u50 50),(R (R Z4773 u14 14) u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5784 u106 106) u120 120),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2491,Z7783,Z2491,Z2491⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1127,(R (R Z4897 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1963,Z6964,Z1963,Z1963⟩,(R u53 Z2817 53)⟩,⟨⟨Z334,(R (R Z4037 u14 14) u78 78),Z334,Z334⟩,⟨Z1302,(R Z5268 u106 106),Z1302,Z1302⟩,⟨(R u57 Z2086 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z564 4),Z4402,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1498 u125 125),Z5525,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2290 u106 106),Z7540,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3378⟩,⟨⟨(R Z964 u91 91),(R (R Z4794 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u114 Z1744 114),Z6065,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R (R Z7842 u64 64) u128 128),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1160,Z5083,Z1160,Z1160⟩,⟨(R Z1998 u47 47),(R (R Z7036 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2882⟩,⟨⟨(R u68 Z372 68),Z4161,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,(R Z5326 u91 91),Z1337,Z1337⟩,⟨Z2157,(R (R Z7289 u64 64) u128 128),Z2157,Z2157⟩,Z3094⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4578 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1551 u78 78),Z5571,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2365,(R (R Z7632 u64 64) u128 128),Z2365,Z2365⟩,Z3467⟩,⟨⟨(R u68 Z999 68),(R (R Z4814 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z6501,Z1816,Z1816⟩,Z2666,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1065 117),(R (R Z4850 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R (R Z6838 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u65 Z208 65),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1195,Z5173,Z1195,Z1195⟩,⟨Z2032,Z7139,Z2032,Z2032⟩,Z2946⟩,⟨⟨(R Z461 u14 14),(R Z4254 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1415 u32 32),(R Z5408 u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2228 111),(R (R Z7410 u64 64) u128 128),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1637 96),(R Z5721 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2469,(R (R Z7740 u64 64) u128 128),Z2469,Z2469⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z1105,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1105,Z1105⟩,⟨Z1937,(R (R Z6916 u64 64) u128 128),Z1937,Z1937⟩,(R u53 Z2762 53)⟩,⟨⟨Z277,(R (R Z4013 u14 14) u78 78),Z277,Z277⟩,⟨(R u57 Z1253 57),(R Z5225 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2060,Z7196,Z2060,Z2060⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z543 u91 91),(R (R Z4353 u91 91) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1471,(R (R Z5466 u91 91) u106 106),Z1471,Z1471⟩,⟨Z2256,(R (R Z7473 u64 64) u128 128),Z2256,Z2256⟩,Z3339⟩,⟨⟨(R u114 Z903 114),(R (R Z4779 u14 14) u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u65 Z1689 65),(R Z5798 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2597 114),(R (R Z7793 u64 64) u128 128),(R u114 Z2597 114),(R u114 Z2597 114)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R (R Z4901 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1967,(R (R Z6991 u64 64) u128 128),Z1967,Z1967⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z341 4),(R (R Z4041 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,Z5293,Z1311,Z1311⟩,⟨(R u121 Z2123 121),Z7259,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3052⟩,⟨⟨(R u68 Z580 68),Z4410,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,Z5535,Z1507,Z1507⟩,⟨(R Z2294 u106 106),(R (R Z7577 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3412⟩,⟨⟨(R Z969 u91 91),(R (R Z4798 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1770,(R (R Z6099 u64 64) u128 128),Z1770,Z1770⟩,Z2635,Z3671⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3914 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1164,(R Z5100 u91 91),Z1164,Z1164⟩,⟨(R Z2003 u47 47),Z7048,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z379 68),Z4189,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1342,Z5333,Z1342,Z1342⟩,⟨Z2162,Z7303,Z2162,Z2162⟩,(R Z3101 u128 128)⟩,⟨⟨(R u15 Z710 15),Z4610,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1566,(R Z5653 u106 106),Z1566,Z1566⟩,⟨(R u109 Z2382 109),(R (R Z7659 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3472⟩,⟨⟨(R u68 Z1008 68),(R (R Z4819 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),Z6657,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2684,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z4856 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u53 Z1874 53),(R (R Z6868 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z3994 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),Z5185,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2038,(R (R Z7151 u64 64) u128 128),Z2038,Z2038⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z487 u78 78),(R Z4298 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1420 u32 32),Z5417,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2239,(R (R Z7422 u64 64) u128 128),Z2239,Z2239⟩,Z3211⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1644 96),(R Z5748 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7758 u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3835,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,(R (R Z4884 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1947,(R (R Z6931 u64 64) u128 128),Z1947,Z1947⟩,(R u117 Z2787 117)⟩,⟨⟨(R u15 Z295 15),(R (R Z4023 u14 14) u78 78),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u121 Z1279 121),Z5232,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2071,(R (R Z7214 u64 64) u128 128),Z2071,Z2071⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z548 4),(R Z4361 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1476,(R Z5478 u91 91),Z1476,Z1476⟩,⟨Z2267,(R (R Z7488 u64 64) u128 128),Z2267,Z2267⟩,Z3353⟩,⟨⟨Z922,(R (R Z4783 u14 14) u78 78),Z922,Z922⟩,⟨(R u65 Z1700 65),Z5814,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2601 114),(R (R Z7814 u64 64) u128 128),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3875,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1146,Z5064,Z1146,Z1146⟩,⟨Z1972,Z7004,Z1972,Z1972⟩,(R u117 Z2845 117)⟩,⟨⟨(R u4 Z351 4),(R (R Z4045 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1319,(R Z5308 u120 120),Z1319,Z1319⟩,⟨Z2137,(R (R Z7264 u64 64) u128 128),Z2137,Z2137⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z587 68),Z4494,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),(R Z5544 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u111 (R u109 Z2332 109) 111),(R (R Z7596 u64 64) u128 128),(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,Z3418⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,(R (R Z6229 u64 64) u128 128),Z1789,Z1789⟩,Z2649,Z3682⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3978 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1172,Z5114,Z1172,Z1172⟩,⟨Z2009,Z7077,Z2009,Z2009⟩,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z392 1),Z4200,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R Z5353 u106 106),Z1349,Z1349⟩,⟨Z2204,Z7334,Z2204,Z2204⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z717 15),(R Z4694 u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1570 15),Z5662,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R (R Z7681 u64 64) u128 128),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3495⟩,⟨⟨(R u68 Z1015 68),(R (R Z4824 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),(R (R Z6697 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u114 Z2696 114),Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1038 53),(R (R Z4842 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R (R Z6747 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2717 u120 120)⟩,⟨⟨(R u1 Z176 1),(R (R Z3983 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,(R (R Z5153 u106 106) u120 120),Z1179,Z1179⟩,⟨(R u111 Z2014 111),Z7108,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z422 65),(R Z4216 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1366,(R (R Z5378 u106 106) u120 120),Z1366,Z1366⟩,⟨(R Z2214 u47 47),Z7365,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4726,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1583 96),Z5691,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z7704 u64 64) u128 128),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1088,Z1088⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6886,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u117 Z2751 117)⟩,⟨⟨Z251,(R (R Z4006 u14 14) u78 78),Z251,Z251⟩,⟨(R u96 Z1222 96),(R Z5208 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2047,(R (R Z7172 u64 64) u128 128),Z2047,Z2047⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z493,(R Z4326 u91 91),Z493,Z493⟩,⟨(R u96 Z1439 96),(R Z5430 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2246,Z7449,Z2246,Z2246⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z859 u113 113),(R (R (R Z4769 u14 14) u78 78) u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5779 u106 106) u120 120),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u111 Z2485 111),Z7777,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3843,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1124,Z1124⟩,⟨Z1957,(R (R Z6945 u64 64) u128 128),Z1957,Z1957⟩,(R u53 Z2808 53)⟩,⟨⟨Z330,(R (R (R Z4034 u14 14) u78 78) u120 120),Z330,Z330⟩,⟨Z1294,Z5251,Z1294,Z1294⟩,⟨(R Z2081 u120 120),(R (R Z7237 u64 64) u128 128),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z560 4),(R Z4382 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u125 125),(R Z5507 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2285,Z7522,Z2285,Z2285⟩,Z3373⟩,⟨⟨Z941,(R (R (R Z4789 u14 14) u78 78) u106 106),Z941,Z941⟩,⟨(R Z1736 u50 50),Z5851,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7833,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1156,(R Z5078 u106 106),Z1156,Z1156⟩,⟨Z1977,(R (R Z7026 u64 64) u128 128),Z1977,Z1977⟩,Z2878⟩,⟨⟨(R u68 Z366 68),Z4126,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1330,(R Z5320 u91 91),Z1330,Z1330⟩,⟨Z2151,(R (R Z7282 u64 64) u128 128),Z2151,Z2151⟩,Z3088⟩,⟨⟨Z599,(R Z4562 u106 106),Z599,Z599⟩,⟨(R u96 Z1537 96),Z5567,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2359,(R (R Z7622 u64 64) u128 128),Z2359,Z2359⟩,Z3428⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4810 u14 14) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,Z6457,Z1813,Z1813⟩,(R Z2662 u113 113),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1059 117),(R (R Z4847 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),Z6800,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u65 Z202 65),(R (R Z3987 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1186,(R Z5161 u120 120),Z1186,Z1186⟩,⟨(R u111 Z2021 111),(R (R Z7127 u64 64) u128 128),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z430 65),Z4244,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1403,(R Z5386 u120 120),Z1403,Z1403⟩,⟨(R u111 Z2221 111),(R (R Z7391 u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3203⟩,⟨⟨(R u15 Z765 15),(R (R Z4754 u14 14) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1633 96),Z5705,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2454,(R (R Z7729 u64 64) u128 128),Z2454,Z2454⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1100,Z1100⟩,⟨Z1928,Z6911,Z1928,Z1928⟩,(R u53 Z2756 53)⟩,⟨⟨Z270,(R (R (R Z4010 u14 14) u78 78) u106 106),Z270,Z270⟩,⟨(R u57 Z1242 57),(R Z5220 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,Z7186,Z2056,Z2056⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z517,(R Z4344 u91 91),Z517,Z517⟩,⟨Z1453,(R Z5452 u91 91),Z1453,Z1453⟩,⟨Z2253,Z7457,Z2253,Z2253⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z890 u50 50),(R (R (R Z4774 u14 14) u78 78) u106 106),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1659,(R (R Z5785 u106 106) u120 120),Z1659,Z1659⟩,⟨Z2493,(R (R Z7786 u64 64) u128 128),Z2493,Z2493⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1128,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1128,Z1128⟩,⟨Z1964,Z6965,Z1964,Z1964⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z335 4),(R (R Z4038 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1304,Z5278,Z1304,Z1304⟩,⟨(R u57 Z2091 57),Z7248,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z566 4),(R Z4405 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1499 u125 125),(R Z5528 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2291 u106 106),(R (R Z7556 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3380⟩,⟨⟨Z966,(R (R (R Z4795 u14 14) u78 78) u120 120),Z966,Z966⟩,⟨(R u114 Z1750 114),Z6077,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2613,(R (R Z7845 u64 64) u128 128),Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,(R Z5084 u120 120),Z1161,Z1161⟩,⟨Z2000,Z7038,Z2000,Z2000⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z373 68),Z4163,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,Z5328,Z1338,Z1338⟩,⟨Z2159,(R (R Z7292 u64 64) u128 128),Z2159,Z2159⟩,Z3098⟩,⟨⟨(R u15 Z706 15),(R Z4579 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1553,(R Z5582 u120 120),Z1553,Z1553⟩,⟨(R (R Z2370 u14 14) u45 45),(R (R Z7642 u64 64) u128 128),(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,Z3469⟩,⟨⟨(R u68 Z1002 68),(R (R Z4815 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,Z6513,Z1817,Z1817⟩,Z2671,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),(R (R Z4852 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R (R Z6847 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1198,(R Z5174 u120 120),Z1198,Z1198⟩,⟨Z2033,Z7140,Z2033,Z2033⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z462 u14 14),(R Z4273 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1417 u32 32),Z5410,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u111 Z2232 111),Z7412,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u96 Z804 96),(R (R Z4759 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1638 96),Z5723,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2472,(R (R Z7747 u64 64) u128 128),Z2472,Z2472⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3831,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,(R (R Z4873 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1939,Z6926,Z1939,Z1939⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R Z280 u78 78),(R (R Z4016 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1268 121),Z5226,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2061,Z7197,Z2061,Z2061⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4354 u91 91) u120 120),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1472,(R (R Z5470 u91 91) u106 106),Z1472,Z1472⟩,⟨Z2259,(R (R Z7478 u64 64) u128 128),Z2259,Z2259⟩,Z3341⟩,⟨⟨(R u114 Z908 114),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1692 65),Z5800,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2598 114),(R (R Z7796 u64 64) u128 128),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3601⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3868,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1134,(R (R Z4902 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1968,Z6997,Z1968,Z1968⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z345 4),(R (R Z4042 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1312,(R Z5294 u120 120),Z1312,Z1312⟩,⟨(R u121 Z2125 121),Z7260,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3066⟩,⟨⟨(R u68 Z581 68),Z4414,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1509,(R Z5538 u120 120),Z1509,Z1509⟩,⟨(R u111 (R u109 Z2322 109) 111),Z7578,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3413⟩,⟨⟨Z970,(R (R (R Z4799 u14 14) u78 78) u91 91),Z970,Z970⟩,⟨Z1773,(R (R Z6165 u64 64) u128 128),Z1773,Z1773⟩,Z2639,Z3672⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3915 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1165,Z5104,Z1165,Z1165⟩,⟨Z2004,(R (R Z7052 u64 64) u128 128),Z2004,Z2004⟩,(R u57 Z2917 57)⟩,⟨⟨Z384,Z4190,Z384,Z384⟩,⟨Z1343,(R Z5336 u120 120),Z1343,Z1343⟩,⟨Z2189,(R (R Z7306 u64 64) u128 128),Z2189,Z2189⟩,Z3102⟩,⟨⟨(R u15 Z711 15),Z4614,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),Z5656,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z7666 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3488⟩,⟨⟨(R u68 Z1010 68),(R (R Z4821 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R (R Z6669 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2690 u50 50),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R (R Z4857 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u117 Z1900 117),(R (R Z6873 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z219 65),(R (R Z3996 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1210 96),Z5192,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2039,(R (R Z7157 u64 64) u128 128),Z2039,Z2039⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4303,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R Z5419 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2242,(R (R Z7433 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z4765 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1646 96),(R Z5759 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7759,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3837,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1117,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1117,Z1117⟩,⟨Z1948,Z6933,Z1948,Z1948⟩,(R u117 Z2788 117)⟩,⟨⟨(R u15 Z301 15),(R (R Z4024 u14 14) u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1280 121),Z5233,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u120 120),Z7217,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z551 4),(R Z4362 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1479,(R Z5479 u91 91),Z1479,Z1479⟩,⟨Z2268,(R (R Z7500 u64 64) u128 128),Z2268,Z2268⟩,Z3355⟩,⟨⟨Z924,(R (R (R Z4784 u14 14) u78 78) u91 91),Z924,Z924⟩,⟨(R Z1706 u113 113),Z5815,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2602 114),(R (R Z7822 u64 64) u128 128),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3876,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,Z5066,Z1151,Z1151⟩,⟨Z1973,Z7005,Z1973,Z1973⟩,(R u117 Z2846 117)⟩,⟨⟨(R u4 Z352 4),(R (R Z4046 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1322,Z5311,Z1322,Z1322⟩,⟨Z2140,(R (R Z7271 u64 64) u128 128),Z2140,Z2140⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z589 68),(R Z4498 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1528 96),Z5552,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z7601,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,Z3420⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1790,(R (R Z6345 u64 64) u128 128),Z1790,Z1790⟩,Z2658,Z3683⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3979 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1175,Z5131,Z1175,Z1175⟩,⟨Z2010,(R (R Z7081 u64 64) u128 128),Z2010,Z2010⟩,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z398 1),Z4206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,Z5356,Z1355,Z1355⟩,⟨Z2209,(R (R Z7342 u64 64) u128 128),Z2209,Z2209⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z719 15),Z4698,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1571,(R (R Z5668 u106 106) u120 120),Z1571,Z1571⟩,⟨(R u111 Z2432 111),(R (R Z7684 u64 64) u128 128),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3498⟩,⟨⟨(R u68 Z1016 68),(R (R Z4825 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),(R (R Z6730 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2700,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1053 117),(R (R Z4844 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1851 68),(R (R Z6763 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2721 53)⟩,⟨⟨(R u1 Z180 1),(R (R Z3984 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1180,(R Z5155 u106 106),Z1180,Z1180⟩,⟨Z2016,(R (R Z7117 u64 64) u128 128),Z2016,Z2016⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z424 65),Z4226,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,(R Z5379 u106 106),Z1367,Z1367⟩,⟨(R Z2215 u47 47),Z7368,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4751 u14 14) u78 78),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 Z1588 96),Z5692,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R (R Z7717 u64 64) u128 128),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),Z1090,Z1090⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6892,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z253 u14 14),(R (R Z4007 u14 14) u78 78),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1231 u120 120),(R Z5213 u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2050,Z7176,Z2050,Z2050⟩,(R u121 Z2976 121)⟩,⟨⟨(R u15 Z499 15),(R (R Z4329 u91 91) u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1444 u91 91),(R Z5443 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2247,(R (R Z7452 u64 64) u128 128),Z2247,Z2247⟩,(R u111 Z3254 111)⟩,⟨⟨Z864,(R (R Z4770 u14 14) u78 78),Z864,Z864⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5781 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u111 Z2487 111),(R (R Z7781 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R (R Z4895 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1961,(R (R Z6958 u64 64) u128 128),Z1961,Z1961⟩,(R u53 Z2809 53)⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4035 u14 14) u78 78) u120 120),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1299,(R Z5264 u120 120),Z1299,Z1299⟩,⟨(R Z2082 u120 120),Z7238,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z561 4),Z4386,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u125 125),Z5521,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2287,(R (R Z7530 u64 64) u128 128),Z2287,Z2287⟩,Z3375⟩,⟨⟨Z942,(R (R Z4790 u14 14) u78 78),Z942,Z942⟩,⟨(R Z1738 u50 50),Z5866,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z7836 u64 64) u128 128),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1157,Z5079,Z1157,Z1157⟩,⟨Z1984,(R (R Z7030 u64 64) u128 128),Z1984,Z1984⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z4130 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,(R Z5324 u91 91),Z1335,Z1335⟩,⟨Z2154,Z7283,Z2154,Z2154⟩,Z3092⟩,⟨⟨(R u109 Z644 109),(R Z4572 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1539 96),(R Z5568 u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2360,(R (R Z7626 u64 64) u128 128),Z2360,Z2360⟩,Z3462⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,(R (R Z6489 u64 64) u128 128),Z1814,Z1814⟩,(R Z2663 u113 113),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),(R (R Z4848 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R (R Z6805 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u65 Z206 65),(R (R Z3988 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1189,Z5162,Z1189,Z1189⟩,⟨(R u111 Z2023 111),Z7128,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z431 65),Z4246,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1404,Z5388,Z1404,Z1404⟩,⟨(R u111 Z2222 111),(R (R Z7394 u64 64) u128 128),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3204⟩,⟨⟨(R u15 Z767 15),(R (R Z4756 u14 14) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1634 96),(R (R Z5713 u106 106) u120 120),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2465,(R (R Z7732 u64 64) u128 128),Z2465,Z2465⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z4869 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1931,Z6912,Z1931,Z1931⟩,(R u53 Z2757 53)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4011 u14 14) u78 78) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5221 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2057,(R (R Z7187 u64 64) u128 128),Z2057,Z2057⟩,Z2999⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4350 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1469,(R Z5457 u91 91),Z1469,Z1469⟩,⟨Z2254,(R (R Z7460 u64 64) u128 128),Z2254,Z2254⟩,Z3331⟩,⟨⟨(R u114 Z897 114),(R (R Z4775 u14 14) u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u1 Z1663 1),(R Z5786 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),Z7787,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1129,Z1129⟩,⟨Z1965,(R (R Z6970 u64 64) u128 128),Z1965,Z1965⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z339 4),(R (R Z4039 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,(R Z5281 u120 120),Z1305,Z1305⟩,⟨(R u57 Z2093 57),Z7253,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z574 68),(R Z4406 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,Z5530,Z1500,Z1500⟩,⟨(R Z2292 u106 106),(R (R Z7560 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3382⟩,⟨⟨(R Z967 u91 91),(R (R Z4796 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1760 u106 106),Z6081,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,(R (R Z7848 u64 64) u128 128),Z2623,Z2623⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3885,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1162,Z5087,Z1162,Z1162⟩,⟨(R Z2001 u47 47),Z7042,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u68 Z377 68),Z4164,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,Z5329,Z1339,Z1339⟩,⟨Z2160,Z7301,Z2160,Z2160⟩,(R Z3099 u128 128)⟩,⟨⟨(R u15 Z707 15),(R Z4582 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1564,(R Z5583 u120 120),Z1564,Z1564⟩,⟨(R u109 Z2376 109),Z7644,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3470⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,Z6581,Z1818,Z1818⟩,Z2675,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),(R (R Z4854 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),(R (R Z6855 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1203 u32 32),Z5176,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2034,(R (R Z7144 u64 64) u128 128),Z2034,Z2034⟩,(R u57 Z2949 57)⟩,⟨⟨Z464,(R Z4274 u106 106),Z464,Z464⟩,⟨Z1418,Z5411,Z1418,Z1418⟩,⟨(R u111 Z2233 111),Z7416,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4761 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1640 96),(R Z5734 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z7750,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3832,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R (R Z4874 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1942,Z6927,Z1942,Z1942⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨Z281,(R (R Z4021 u14 14) u78 78),Z281,Z281⟩,⟨(R u121 Z1270 121),Z5228,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2065,Z7198,Z2065,Z2065⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4356 u91 91) u120 120),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1473,(R Z5476 u91 91),Z1473,Z1473⟩,⟨Z2264,(R (R Z7482 u64 64) u128 128),Z2264,Z2264⟩,Z3351⟩,⟨⟨Z911,(R (R Z4781 u14 14) u78 78),Z911,Z911⟩,⟨(R u65 Z1694 65),(R Z5807 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2599 114),(R (R Z7807 u64 64) u128 128),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3873,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1135,(R (R Z4903 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1969,(R (R Z7000 u64 64) u128 128),Z1969,Z1969⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z346 4),(R (R Z4043 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,Z5296,Z1313,Z1313⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7261,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3072⟩,⟨⟨(R u68 Z583 68),Z4418,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1518,Z5539,Z1518,Z1518⟩,⟨(R u111 (R u109 Z2323 109) 111),(R (R Z7587 u64 64) u128 128),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3415⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z6213,Z1782,Z1782⟩,Z2645,Z3675⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3934 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1166,Z5108,Z1166,Z1166⟩,⟨Z2007,(R (R Z7067 u64 64) u128 128),Z2007,Z2007⟩,(R u57 Z2918 57)⟩,⟨⟨Z387,(R Z4194 u91 91),Z387,Z387⟩,⟨Z1346,Z5338,Z1346,Z1346⟩,⟨Z2191,(R (R Z7319 u64 64) u128 128),Z2191,Z2191⟩,(R Z3103 u128 128)⟩,⟨⟨(R u15 Z713 15),(R Z4658 u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1568,Z5658,Z1568,Z1568⟩,⟨(R u111 (R u109 Z2428 109) 111),(R (R Z7672 u64 64) u128 128),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3491⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),Z6673,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2692 u50 50),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R (R Z4858 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u117 Z1903 117),(R (R Z6877 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2741 117)⟩,⟨⟨Z225,(R (R Z4001 u14 14) u78 78),Z225,Z225⟩,⟨(R u96 Z1213 96),(R Z5193 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2040,(R (R Z7162 u64 64) u128 128),Z2040,Z2040⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z490 u106 106),(R Z4314 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1432 96),(R Z5424 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2243,Z7439,Z2243,Z2243⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z845 65),(R (R Z4766 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),(R Z5760 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 Z2481 111),(R (R Z7762 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3839,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1118,(R (R Z4886 u14 14) u78 78),Z1118,Z1118⟩,⟨Z1951,Z6940,Z1951,Z1951⟩,(R u117 Z2789 117)⟩,⟨⟨Z304,(R (R Z4029 u14 14) u78 78),Z304,Z304⟩,⟨(R Z1282 u91 91),Z5234,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2078,Z7220,Z2078,Z2078⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z554 4),(R Z4366 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1481,(R Z5492 u91 91),Z1481,Z1481⟩,⟨Z2274,(R (R Z7511 u64 64) u128 128),Z2274,Z2274⟩,Z3357⟩,⟨⟨Z935,(R (R Z4785 u14 14) u78 78),Z935,Z935⟩,⟨Z1712,(R Z5843 u120 120),Z1712,Z1712⟩,⟨(R u114 Z2605 114),(R (R Z7826 u64 64) u128 128),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3877,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1153,(R Z5073 u91 91),Z1153,Z1153⟩,⟨Z1974,(R (R Z7008 u64 64) u128 128),Z1974,Z1974⟩,(R u117 Z2847 117)⟩,⟨⟨(R u4 Z353 4),(R (R Z4047 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R Z5313 u91 91),Z1326,Z1326⟩,⟨Z2143,Z7273,Z2143,Z2143⟩,Z3076⟩,⟨⟨(R u68 Z590 68),Z4542,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1530 96),(R Z5555 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R Z7604 u64 64) u128 128),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3422⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1797,(R (R Z6347 u64 64) u128 128),Z1797,Z1797⟩,Z2659,Z3684⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3980 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1176,(R Z5134 u120 120),Z1176,Z1176⟩,⟨(R u111 Z2011 111),Z7086,(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),Z4210,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5366,Z1358,Z1358⟩,⟨(R Z2210 u47 47),(R (R Z7352 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z722 15),Z4700,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1572 15),(R Z5671 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 Z2433 111),(R (R Z7687 u64 64) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3505⟩,⟨⟨Z1023,(R (R Z4838 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z6733,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2701,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),(R (R Z6778 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2722 53)⟩,⟨⟨(R u1 Z181 1),(R (R Z3985 u14 14) u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1181,Z5158,Z1181,Z1181⟩,⟨(R u111 Z2018 111),Z7119,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z427 65),(R Z4238 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5380 u106 106),Z1394,Z1394⟩,⟨(R u111 Z2216 111),(R (R Z7369 u64 64) u128 128),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4752 u14 14) u78 78),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1594,(R Z5703 u120 120),Z1594,Z1594⟩,⟨(R u111 Z2444 111),(R (R Z7722 u64 64) u128 128),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1093,Z1093⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z6900 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,Z2753⟩,⟨⟨(R Z254 u14 14),(R (R Z4008 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1235,(R Z5215 u91 91),Z1235,Z1235⟩,⟨Z2052,Z7182,Z2052,Z2052⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u15 Z505 15),(R (R Z4330 u91 91) u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1447,(R Z5447 u91 91),Z1447,Z1447⟩,⟨Z2248,Z7455,Z2248,Z2248⟩,(R u111 Z3256 111)⟩,⟨⟨Z885,(R (R Z4772 u14 14) u78 78),Z885,Z885⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5783 u106 106) u120 120),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u111 Z2489 111),Z7782,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1126,(R (R Z4896 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1962,Z6962,Z1962,Z1962⟩,(R u53 Z2810 53)⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4036 u14 14) u78 78) u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1300,Z5267,Z1300,Z1300⟩,⟨Z2083,Z7243,Z2083,Z2083⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z563 4),Z4393,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1497 u125 125),Z5523,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2289 u106 106),(R (R Z7538 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3376⟩,⟨⟨Z950,(R (R Z4792 u14 14) u78 78),Z950,Z950⟩,⟨Z1739,(R Z5871 u120 120),Z1739,Z1739⟩,⟨(R u114 (R Z2610 u113 113) 114),(R (R Z7839 u64 64) u128 128),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,Z5081,Z1158,Z1158⟩,⟨Z1990,(R (R Z7033 u64 64) u128 128),Z1990,Z1990⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z371 68),Z4134,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,(R Z5325 u91 91),Z1336,Z1336⟩,⟨Z2155,(R (R Z7286 u64 64) u128 128),Z2155,Z2155⟩,Z3093⟩,⟨⟨(R u109 Z645 109),(R (R Z4574 u106 106) u120 120),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1541 96),Z5570,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2362,(R (R Z7629 u64 64) u128 128),Z2362,Z2362⟩,Z3465⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R (R Z6491 u64 64) u128 128),Z1815,Z1815⟩,(R Z2665 u113 113),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R (R Z6828 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u65 Z207 65),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1192,Z5163,Z1192,Z1192⟩,⟨Z2030,(R (R Z7136 u64 64) u128 128),Z2030,Z2030⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨Z1409,Z5401,Z1409,Z1409⟩,⟨Z2225,(R (R Z7397 u64 64) u128 128),Z2225,Z2225⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4757 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1635 96),(R Z5715 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2467,Z7736,Z2467,Z2467⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,(R (R Z4871 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1935,Z6913,Z1935,Z1935⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4012 u14 14) u78 78) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1250 57),Z5223,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2058,Z7191,Z2058,Z2058⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z541 u79 79),(R Z4352 u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1470,(R Z5462 u91 91),Z1470,Z1470⟩,⟨Z2255,(R (R Z7467 u64 64) u128 128),Z2255,Z2255⟩,Z3337⟩,⟨⟨(R u114 Z899 114),(R (R Z4777 u14 14) u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u1 Z1666 1),(R Z5787 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7790 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1130,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1130,Z1130⟩,⟨Z1966,(R (R Z6981 u64 64) u128 128),Z1966,Z1966⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z340 4),(R (R Z4040 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,Z5283,Z1310,Z1310⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z7256 u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R Z3050 u91 91)⟩,⟨⟨(R u68 Z577 68),(R Z4407 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,Z5531,Z1505,Z1505⟩,⟨Z2293,(R (R Z7566 u64 64) u128 128),Z2293,Z2293⟩,Z3385⟩,⟨⟨(R Z968 u91 91),(R (R Z4797 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1765,(R (R Z6097 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2634,(R (R Z7851 u64 64) u128 128),Z2634,Z2634⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1163,(R Z5088 u91 91),Z1163,Z1163⟩,⟨(R Z2002 u47 47),Z7044,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u68 Z378 68),Z4178,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,Z5331,Z1340,Z1340⟩,⟨Z2161,Z7302,Z2161,Z2161⟩,(R Z3100 u128 128)⟩,⟨⟨(R u15 Z708 15),(R Z4586 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1565 15),Z5586,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u109 Z2377 109),(R (R Z7651 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3471⟩,⟨⟨(R u68 Z1006 68),(R (R Z4817 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R (R Z6597 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2683,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1070,Z1070⟩,⟨Z1871,(R (R Z6862 u64 64) u128 128),Z1871,Z1871⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z214 65),(R (R Z3993 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),Z5177,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2036,Z7146,Z2036,Z2036⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z466 u14 14),(R Z4297 u120 120),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1419 u32 32),(R Z5414 u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2234 111),Z7421,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R Z3209 u125 125)⟩,⟨⟨Z811,(R (R Z4763 u14 14) u78 78),Z811,Z811⟩,⟨(R u96 Z1643 96),Z5736,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7753 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3833,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,(R (R Z4875 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1945,Z6928,Z1945,Z1945⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u15 Z290 15),(R (R Z4022 u14 14) u78 78),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1271 121),(R Z5231 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2067,(R (R Z7201 u64 64) u128 128),Z2067,Z2067⟩,(R u57 Z3010 57)⟩,⟨⟨Z546,(R Z4358 u91 91),Z546,Z546⟩,⟨Z1474,(R (R Z5477 u91 91) u120 120),Z1474,Z1474⟩,⟨Z2266,(R (R Z7485 u64 64) u128 128),Z2266,Z2266⟩,Z3352⟩,⟨⟨Z917,(R (R Z4782 u14 14) u78 78),Z917,Z917⟩,⟨(R u65 Z1698 65),(R Z5812 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2600 114),(R (R Z7811 u64 64) u128 128),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3874,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1137,Z5057,Z1137,Z1137⟩,⟨Z1971,Z7003,Z1971,Z1971⟩,(R u117 Z2844 117)⟩,⟨⟨(R u4 Z347 4),(R (R Z4044 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R Z5303 u120 120),Z1316,Z1316⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7263,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z586 68),(R Z4473 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5540,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z7588,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3417⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,Z6215,Z1787,Z1787⟩,Z2646,Z3680⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3977 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1169,(R Z5111 u120 120),Z1169,Z1169⟩,⟨(R u111 Z2008 111),Z7071,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z389 1),Z4198,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,Z5339,Z1347,Z1347⟩,⟨Z2198,(R (R Z7331 u64 64) u128 128),Z2198,Z2198⟩,(R Z3104 u128 128)⟩,⟨⟨(R u15 Z716 15),Z4668,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1569 15),(R Z5659 u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R (R Z7677 u64 64) u128 128),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3493⟩,⟨⟨(R u68 Z1013 68),(R (R Z4823 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),(R (R Z6685 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u114 Z2694 114),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1084,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1084,Z1084⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z6880 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u117 Z2744 117)⟩,⟨⟨(R Z249 u14 14),(R (R Z4002 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1216 96),Z5201,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2042,(R (R Z7166 u64 64) u128 128),Z2042,Z2042⟩,(R Z2972 u50 50)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4316 u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1433 96),(R Z5428 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2244,Z7442,Z2244,Z2244⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u65 Z849 65),(R (R Z4767 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1653 96),(R Z5772 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u111 Z2482 111),(R (R Z7765 u64 64) u128 128),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3840,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,(R (R Z4887 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1954,Z6941,Z1954,Z1954⟩,Z2806⟩,⟨⟨(R Z328 u79 79),(R (R Z4032 u14 14) u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1288,Z5247,Z1288,Z1288⟩,⟨(R Z2079 u120 120),(R (R Z7226 u64 64) u128 128),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z555 4),Z4374,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,(R (R Z5504 u91 91) u120 120),Z1485,Z1485⟩,⟨Z2276,Z7513,Z2276,Z2276⟩,Z3359⟩,⟨⟨Z938,(R (R Z4787 u14 14) u78 78),Z938,Z938⟩,⟨Z1734,Z5845,Z1734,Z1734⟩,⟨(R u114 Z2606 114),(R (R Z7829 u64 64) u128 128),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1154,Z5074,Z1154,Z1154⟩,⟨Z1975,(R (R Z7015 u64 64) u128 128),Z1975,Z1975⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z361 68),(R (R Z4048 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R Z5316 u91 91),Z1328,Z1328⟩,⟨Z2147,(R (R Z7277 u64 64) u128 128),Z2147,Z2147⟩,Z3086⟩,⟨⟨(R u68 Z592 68),Z4546,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1531,Z5556,Z1531,Z1531⟩,⟨(R (R u109 Z2346 109) u125 125),Z7613,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3425⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z6403,Z1805,Z1805⟩,(R Z2660 u113 113),Z3686⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z3981 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1177,Z5136,Z1177,Z1177⟩,⟨(R u111 Z2012 111),(R (R Z7094 u64 64) u128 128),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),(R Z4213 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,(R Z5369 u120 120),Z1363,Z1363⟩,⟨(R Z2212 u47 47),Z7358,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3158⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4704,(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R u15 Z1573 15),Z5673,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 Z2435 111),Z7688,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3531⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z6740,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u114 Z2706 114),Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29616 ok29616)
