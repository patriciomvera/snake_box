import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s15004 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8117288053041151606810) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 68723570860085) (lf 909411) (lf 7896134291938117009438)) (node (lf 11879456911) (lf 12953575585) (lf 16980590780) (lf 1135006070465806388)) (node (lf 34636831121431) (lf 8781650092566125265038) (lf 3424599) (lf 9298077853035035983936)) (node (lf 1417261) (lf 14832853205) (lf 139647037456438) (lf 1130506871703568422))) (node (node (node (lf 581639) (lf 8191147093527231856678) (lf 581639) (lf 581639)) (lf 16980123837) (lf 8523735143) (lf 6862999537914772619308)) (node (lf 10403111059) (lf 98530627489893313900199942) (lf 3547567) (lf 9371873829932193398836)) (node (lf 86441664369572614550798350) (lf 14698569923) (lf 3539303) (lf 9371981922920320254016)) (node (lf 91277957943850287122169870) (lf 6376054815) (lf 963882479503720524) (lf 5903633721598635327502))) (node (node (node (lf 10403029131) (lf 8191291226307494019142) (lf 10403029131) (lf 10403029131)) (lf 34638576148527) (lf 974947) (lf 9371810775139363586092)) (node (lf 1677910037) (lf 14698520779) (lf 3522847) (lf 1135020364117164086)) (node (lf 8191075032088930599054) (lf 14967038103) (lf 3383707) (lf 9298194953222417596492)) (node (lf 12550824099) (lf 122610245034143) (lf 1144031962157006934) (lf 8191102044336818536462))) (node (node (lf 81605370723245044590043142) (lf 1144019871287689374) (lf 7986798679) (lf 1135009369000722478)) (node (lf 14832378011) (lf 44535523106831) (lf 3473723) (lf 9371810782835944980538)) (node (lf 12081004706) (lf 9224371956933029675210) (lf 9060139054) (lf 9372081013107238862932)) (node (lf 94905178124558541550665770) (lf 761937) (lf 837756396002263070) (lf 8117261029244364079126)))) (node (node (node (node (lf 1597575) (lf 8117315077937450762272) (lf 1597575) (lf 1597575)) (lf 68723839311917) (lf 811051) (lf 9298113863140357341214)) (node (lf 14026940557) (lf 869299194305052832) (lf 140204511707358) (lf 9297996781644673400884)) (node (lf 52231030448159) (lf 14027448525) (lf 3391835) (lf 9298086860234290741312)) (node (lf 11879686315) (lf 139103053717709) (lf 1035930177937129530) (lf 1130512370738184252))) (node (node (node (lf 1630343) (lf 8191210143922015158310) (lf 1630343) (lf 1630343)) (lf 9298023808194401697964) (lf 8523735087) (lf 9371756731943835041836)) (node (lf 10182981059645284720644) (lf 118211393151171) (lf 3244301) (lf 9298194940028278063156)) (node (lf 88521357582479) (lf 1531287651155091538) (lf 3482023) (lf 9371873843126332932172)) (node (lf 35737416622125) (lf 52232909938767) (lf 1144026464598868044) (lf 8117243010447808053262))) (node (node (lf 11476787339) (lf 69823216705583) (lf 811059) (lf 9298122878036193493036)) (node (lf 50031738740763) (lf 14698504387) (lf 3506479) (lf 1035945568885194806)) (node (lf 1318945) (lf 1761493) (lf 3506559) (lf 8043744299713359953998)) (node (lf 1387172460931489842) (lf 140202699579551) (lf 1135033558995271782) (lf 7305766415188206534670))) (node (node (lf 927828394321764486) (lf 1581121) (lf 1040507) (lf 1135012667535654958)) (node (lf 14832607393) (lf 100949364644900102929465414) (lf 3547567) (lf 9371864826031473524794)) (node (lf 11208507526) (lf 9224371956382669815962) (lf 138547525812270) (lf 9298194960918998990938)) (node (lf 94905178124557991190806554) (lf 843875) (lf 7084387480700872769566) (lf 8117288050842128351254)))) (node (node (node (node (lf 1335443) (lf 7674692299359418548256) (lf 1335443) (lf 1335443)) (lf 103916399665325) (lf 1958091) (lf 9298140884738121613342)) (node (lf 1204243) (lf 13624729795) (lf 8523849793) (lf 8486367063997741006900)) (node (lf 34636696870927) (lf 1728595) (lf 3539291) (lf 9298113881832055013440)) (node (lf 11879686285) (lf 1135028616763703500) (lf 927847085414924352) (lf 103361073143868))) (node (node (node (lf 598041) (lf 8191345257408394657840) (lf 598041) (lf 598041)) (lf 35738356244511) (lf 1958095) (lf 7084387488397454164012)) (node (lf 47832447049751) (lf 1035945575395639430) (lf 3178773) (lf 1135009369000722486)) (node (lf 122608365609119) (lf 1761367) (lf 3449251) (lf 9298113888429124780108)) (node (lf 105564995944592) (lf 69825364451359) (lf 1035941173053407310) (lf 8117261024846317568014))) (node (node (lf 11610988683) (lf 69823216672799) (lf 1728691) (lf 9372080991117006307372)) (node (lf 14698143899) (lf 14027432139) (lf 3408183) (lf 1135033558256894006)) (node (lf 12953329823) (lf 104576584825608357357961290) (lf 927828393717252126) (lf 9371927887421373104206)) (node (lf 12685058227) (lf 1144036915530088606) (lf 9297933719155262193694) (lf 8117459183229922230286))) (node (node (lf 2214731791) (lf 4362592289) (lf 2089211) (lf 1135019264605519918)) (node (lf 990895282853200012) (lf 122609573945547) (lf 3457357) (lf 9298140900131284402234)) (node (lf 3154485291) (lf 8389369947) (lf 918833289090400308) (lf 138001326563388)) (node (lf 9224227824150620029082) (lf 108203214782563297027211302) (lf 7822284265248361283614) (lf 8191201127926667378710)))) (node (node (node (node (lf 106501) (lf 8117459193125526880288) (lf 106501) (lf 106501)) (lf 139100906021037) (lf 8389501005) (lf 94561624244268)) (node (lf 10134659219) (lf 14228750530) (lf 3195139) (lf 7896125296833490157620)) (node (lf 52228882882575) (lf 14698586323) (lf 3514795) (lf 8486484164185122619456)) (node (lf 34637904994319) (lf 8523604059) (lf 1035933476472012864) (lf 8117459182130410602508))) (node (node (node (lf 1006739467) (lf 7674737351848366751806) (lf 1006739467) (lf 1006739467)) (lf 69823350956087) (lf 1949904) (lf 7527136367765052981292)) (node (lf 86871553228934) (lf 5302231115) (lf 3326231) (lf 954875276826345526)) (node (lf 122606218076303) (lf 14967038163) (lf 3416479) (lf 9298122895628379537484)) (node (lf 3959873587) (lf 122610245099727) (lf 1135023663390621780) (lf 8117288046444081840142))) (node (node (lf 43433863553039) (lf 140200686117023) (lf 7852433461) (lf 105557411676206)) (node (lf 14698373275) (lf 121510062301325) (lf 3522871) (lf 7896071256936496496698)) (node (lf 1466531) (lf 104576584825607806998102042) (lf 837764097751072812) (lf 9298140914424935563348)) (node (lf 93696104730988573316399126) (lf 6376103969) (lf 6862999530218191224862) (lf 8191345242015231868948))) (node (node (lf 3288604689) (lf 4362477601) (lf 8389566525) (lf 1135024762163740718)) (node (lf 18144022454287) (lf 122609573945487) (lf 3457359) (lf 7822338327135587500096)) (node (lf 12550774955) (lf 6241820749) (lf 112159246352438) (lf 846759199962005526)) (node (lf 35738222026805) (lf 15503769766) (lf 7822338308443889827870) (lf 8191246163922941165590))))) (node (node (node (node (node (lf 1138823) (lf 8191075029336124031002) (lf 1138823) (lf 1138823)) (lf 68723570860077) (lf 909387) (lf 8043708244528061857822)) (node (lf 14026940559) (lf 12953559217) (lf 139104999932092) (lf 1144013269854765108)) (node (lf 52229017165847) (lf 8781650092016033906830) (lf 3473751) (lf 9371864829330008408128)) (node (lf 33538393350157) (lf 139103053766861) (lf 864793392096739386) (lf 846773493613166640))) (node (node (node (lf 1171591) (lf 7010609516003201613862) (lf 1171591) (lf 1171591)) (lf 12685058221) (lf 7449927759) (lf 7084360466799689891884)) (node (lf 12013723795) (lf 98531217785703672605851654) (lf 3178761) (lf 9298113875234985246772)) (node (lf 88521357615255) (lf 14698569875) (lf 3178857) (lf 9372081002112122585152)) (node (lf 91277957943850287122137102) (lf 8523604047) (lf 981896878013235276) (lf 6124994650483552600078))) (node (node (node (lf 11476770955) (lf 8191345269503022563398) (lf 11476770955) (lf 11476770955)) (lf 34638576148511) (lf 974931) (lf 7822338316140471222316)) (node (lf 2214797335) (lf 13893198019) (lf 3178785) (lf 1144027563506122806)) (node (lf 8191210140627843104918) (lf 14430036119) (lf 3408255) (lf 9371981929517390020684)) (node (lf 12550824083) (lf 140202699612319) (lf 1035947770123173978) (lf 8191147080333092323342))) (node (node (lf 711647915559436422) (lf 1144019871287689374) (lf 7986798647) (lf 1144016568389681198)) (node (lf 12684845197) (lf 52232238784527) (lf 3506491) (lf 7822338323837052616762)) (node (lf 1368103) (lf 9224371956933029675162) (lf 102263641554990) (lf 9298140915524447191126)) (node (lf 94905178124558541550665754) (lf 761889) (lf 864777994169139230) (lf 8191048005539336503318)))) (node (node (node (node (lf 1204363) (lf 6936768493214165762080) (lf 1204363) (lf 1204363)) (lf 68723570810925) (lf 614443) (lf 9371900839435329765406)) (node (lf 11879587985) (lf 1630403) (lf 140204511707326) (lf 9371783757939645825076)) (node (lf 17044242358287) (lf 14027448465) (lf 3440987) (lf 9371873836529263165504)) (node (lf 12684992683) (lf 14832804045) (lf 1135009369739460666) (lf 936852083230507068))) (node (node (node (lf 204807) (lf 8191345251910836518950) (lf 204807) (lf 204807)) (lf 1564735) (lf 7449731119) (lf 837764092583657516)) (node (lf 14295670933) (lf 127008023109831) (lf 3162383) (lf 9371981916323250487348)) (node (lf 105014166282391) (lf 1810645) (lf 3391859) (lf 7896161338824648720460)) (node (lf 12953460909) (lf 52232909938719) (lf 954876379760590926) (lf 8191029986742780477454))) (node (node (lf 13624270987) (lf 69823216705567) (lf 679987) (lf 9298140892434703007788)) (node (lf 10404368998033136959498) (lf 14698504331) (lf 3522863) (lf 1135024762163740726)) (node (lf 4362346527) (lf 1753300) (lf 3539327) (lf 9298122896727891165262)) (node (lf 12685058227) (lf 140202699514015) (lf 1144040758250029158) (lf 7674701296663068655630))) (node (node (lf 927828394254614662) (lf 4362592317) (lf 1007707) (lf 1144019866924613678)) (node (lf 846764701211852940) (lf 100949364644900102929465358) (lf 3162439) (lf 9298086856935755857978)) (node (lf 15436406918) (lf 1810525) (lf 139647037456430) (lf 9371981937213971415130)) (node (lf 105015911276699) (lf 811075) (lf 9297996769550045495326) (lf 8191075027137100775446)))) (node (node (node (node (lf 1597587) (lf 8191201133424225517600) (lf 1597587) (lf 1597587)) (lf 12685107381) (lf 1958059) (lf 9371927861033094037534)) (node (lf 1543675923) (lf 14161633475) (lf 1040449) (lf 9298023803242437673012)) (node (lf 52228882915343) (lf 5839167571) (lf 3375457) (lf 9371900858127027437632)) (node (lf 846773498580123788) (lf 1826911) (lf 954868683179196480) (lf 138001326604348))) (node (node (node (lf 79791760605869320014184452) (lf 8191210156016643063868) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 69823350956091) (lf 17114718439) (lf 7896044227642150830124)) (node (lf 84022336846697872777953286) (lf 1035945575865442438) (lf 3195157) (lf 1144016568389681206)) (node (lf 87421577519247) (lf 52232641372183) (lf 3187075) (lf 9371900864724097204300)) (node (lf 1466419) (lf 69825364418639) (lf 1135020364855738446) (lf 8191048001141289992206))) (node (node (lf 11611021453) (lf 69823216607263) (lf 16778936498) (lf 837768490630152238)) (node (lf 12550627475) (lf 121510062301387) (lf 3424567) (lf 1144040757645852726)) (node (lf 105563922088080) (lf 104576584825608357357961242) (lf 981871589245796382) (lf 9298194954321929224270)) (node (lf 1548469) (lf 1144036915530023070) (lf 9371720695450234617886) (lf 8117504219226196017166))) (node (node (lf 5435957263) (lf 35738221944865) (lf 2056411) (lf 1144026463994478638)) (node (lf 990895282853150860) (lf 122609573945543) (lf 3490125) (lf 9298194943326812946490)) (node (lf 3959791659) (lf 51133398294605) (lf 1135006071204577332) (lf 846753702403866636)) (node (lf 9224227824150619963546) (lf 131407143297191) (lf 8043645194133278556190) (lf 8117423158830949711894)))) (node (node (node (node (lf 172037) (lf 8117504229121800667168) (lf 172037) (lf 172037)) (lf 16980091067) (lf 8389500973) (lf 837764092583591980)) (node (lf 10403094675) (lf 1630279) (lf 3227907) (lf 9298077846437966217268)) (node (lf 52231030431767) (lf 14698602707) (lf 3424615) (lf 9298140903429819285568)) (node (lf 34637770711055) (lf 6376087583) (lf 1135012668274344000) (lf 8191345237617185357836))) (node (node (node (lf 1812045835) (lf 8191246185913173721150) (lf 1812045835) (lf 1812045835)) (lf 35738356146207) (lf 1949872) (lf 8043645201829859950636)) (node (lf 117657878806662) (lf 6107537483) (lf 3244315) (lf 963882476215304246)) (node (lf 122606218043535) (lf 14430134471) (lf 3441021) (lf 9371909871923351961676)) (node (lf 12550840499) (lf 140202699612375) (lf 1144030862645379156) (lf 8191075022739054264334))) (node (node (lf 43433863667727) (lf 140200551866527) (lf 8523800679) (lf 138546787041326)) (node (lf 8043618172539877081226) (lf 990906280989769868) (lf 3359035) (lf 8043645209526441345082)) (node (lf 11476983971) (lf 122610379350219) (lf 864785695515344940) (lf 9371927890719907987540)) (node (lf 1581237) (lf 778321) (lf 7084360459103108497438) (lf 5903651740395191353366))) (node (node (lf 5436219409) (lf 12953575613) (lf 8389369917) (lf 1135026961187029038)) (node (lf 34636831121435) (lf 8191291231262545068174) (lf 3490127) (lf 7896125303430559924288)) (node (lf 11611234443) (lf 8389369941) (lf 116557292929078) (lf 846761398985261082)) (node (lf 35738222026797) (lf 130857387475110) (lf 7896125284738862252062) (lf 8191345243114743496726))))) (node (node (node (node (node (lf 1204359) (lf 8191210137324945391642) (lf 1204359) (lf 1204359)) (lf 35738221977645) (lf 909355) (lf 9298086841542593069086)) (node (lf 10805715085) (lf 106115557105825) (lf 2089087) (lf 7084387492795500675124)) (node (lf 34636831121423) (lf 1712209) (lf 3490135) (lf 8043708263219759530048)) (node (lf 59927477755949) (lf 14832853197) (lf 918836587625283642) (lf 855787289937690684))) (node (node (node (lf 1237127) (lf 7305766428382346068006) (lf 1237127) (lf 1237127)) (lf 16980091061) (lf 7449927727) (lf 7896017206044386557996)) (node (lf 14161207443) (lf 98531217821732469624815622) (lf 3326217) (lf 9298122882434240004148)) (node (lf 88521357615247) (lf 8043744303020015894674) (lf 3211625) (lf 7822347340931912024140)) (node (lf 91277957943849737030778894) (lf 6375989279) (lf 1035940073541779532) (lf 6936651389728249266190))) (node (node (node (lf 13624254603) (lf 8191345275000580702288) (lf 13624254603) (lf 13624254603)) (lf 69823216705591) (lf 974899) (lf 9371864818334892130348)) (node (lf 2214797333) (lf 14698537163) (lf 3211553) (lf 1135023662652096566)) (node (lf 8191210140627843104910) (lf 122609976533143) (lf 3441023) (lf 9372081008709192351820)) (node (lf 837768498751226002) (lf 140202699579599) (lf 1135026961925505114) (lf 7010609502809062080526))) (node (node (lf 7600770206283894702214) (lf 139650863194270) (lf 7986667575) (lf 918839882200645678)) (node (lf 14832328845) (lf 43435743043599) (lf 3522875) (lf 7896125300132025040954)) (node (lf 30239724216359) (lf 9224371956933029609626) (lf 105562176487470) (lf 9371927891819419615318)) (node (lf 94905178124558541550600218) (lf 663585) (lf 1134993975837900830) (lf 6936696430122569564182)))) (node (node (node (node (lf 1335435) (lf 7010555469509138186272) (lf 1335435) (lf 1335435)) (lf 106115557187757) (lf 109412288176133264657432618) (lf 9298122870339612098590)) (node (lf 14027071633) (lf 1663171) (lf 140204511576254) (lf 7896071253637961613364)) (node (lf 34636696870935) (lf 14027432081) (lf 3473755) (lf 8043735284817523802176)) (node (lf 11611234445) (lf 16980353237) (lf 1144016568994218042) (lf 990895278759051324))) (node (node (node (lf 204805) (lf 7010609521500759752752) (lf 204805) (lf 204805)) (lf 35738356244535) (lf 1958119) (lf 1135001672419295276)) (node (lf 116560313360530) (lf 963883583311200390) (lf 3211535) (lf 9372080995515052818484)) (node (lf 122606352326807) (lf 14832803989) (lf 3424627) (lf 8043735291414593568844)) (node (lf 11879686289) (lf 69825364451407) (lf 963883579015348302) (lf 5903651735997144842254))) (node (node (lf 9887652990688889487364) (lf 34638307647519) (lf 111830139851395718072385586) (lf 9298194935630231552044)) (node (lf 10671579283) (lf 1679437) (lf 3375413) (lf 1135026961187029046)) (node (lf 10625612834976808763408) (lf 1794139) (lf 864777998933950494) (lf 9371909873022863589454)) (node (lf 1482931) (lf 1144036915530088654) (lf 1144052852877934716) (lf 8117423154432903200782))) (node (node (lf 1187857) (lf 35738356162593) (lf 1007675) (lf 954875276826345518)) (node (lf 990879889287708812) (lf 100949364644899552838074382) (lf 3211591) (lf 9298113878533520130106)) (node (lf 7046832169) (lf 6241869909) (lf 837768495797583924) (lf 9372081016405773746266)) (node (lf 105015911211163) (lf 811043) (lf 9371783745845017919518) (lf 8117315072439892623382)))) (node (node (node (node (lf 1597603) (lf 8117423164328507850784) (lf 1597603) (lf 1597603)) (lf 139100906021045) (lf 1663147) (lf 9298194927933650157598)) (node (lf 1812111379) (lf 14295867587) (lf 1024065) (lf 9371810779537410097204)) (node (lf 52231030431771) (lf 6107603027) (lf 3473761) (lf 9298122889031309770816)) (node (lf 34637904994343) (lf 6376087639) (lf 963875882433953856) (lf 6936723446222775697420))) (node (node (node (lf 1187975) (lf 8191291220809935880252) (lf 1187975) (lf 1187975)) (lf 35738356211759) (lf 17114718415) (lf 9297996777246626889772)) (node (lf 84023517438318590189256710) (lf 5436416071) (lf 3211543) (lf 1135012667535654966)) (node (lf 105014032031895) (lf 12618104422856248672326) (lf 3219847) (lf 8043744298613848326220)) (node (lf 3691421747) (lf 69825364418591) (lf 1144027564110495822) (lf 6936696425724523053070))) (node (node (lf 13758734477) (lf 106115691405471) (lf 8389566549) (lf 1144013269854748718)) (node (lf 14698111123) (lf 14832771277) (lf 3473719) (lf 1144052852273938486)) (node (lf 1368227) (lf 104576584825608357357895706) (lf 1134993976576671774) (lf 9372081009808703979598)) (node (lf 1482901) (lf 1144036915261587614) (lf 1134993975837835294) (lf 8191291195521168441358))) (node (node (lf 2214731789) (lf 4362575921) (lf 2056379) (lf 1135020364117164078)) (node (lf 1302559) (lf 131405666967751) (lf 3408207) (lf 9371981919621785370682)) (node (lf 3959808043) (lf 68725718605909) (lf 1144013270459334708) (lf 846754801915494414)) (node (lf 9224218816401005428890) (lf 15973802182) (lf 9298023791147809767454) (lf 8191210135125922136086)))) (node (node (node (node (lf 122887) (lf 8191291205416773091360) (lf 122887) (lf 122887)) (lf 12953559221) (lf 7315497005) (lf 1135001672419229740)) (node (lf 12013707411) (lf 47834058006599) (lf 3416479) (lf 9371864822732938641460)) (node (lf 52231030431759) (lf 14430134467) (lf 3457383) (lf 9371927879724791709760)) (node (lf 91276186993368266130636814) (lf 6376054863) (lf 1144019867529101376) (lf 990868890815528972))) (node (node (node (lf 1812062219) (lf 8191291221909447508030) (lf 1812062219) (lf 1812062219)) (lf 69823350956079) (lf 15973613744) (lf 8486367059599694495788)) (node (lf 117658348609670) (lf 6107553867) (lf 3408159) (lf 1135019264605519926)) (node (lf 122608365592727) (lf 14430134423) (lf 3473789) (lf 9298140910026889052236)) (node (lf 12148170915) (lf 122610245099679) (lf 981902375571374166) (lf 7010510423617259749390))) (node (node (lf 81604190059559036492267526) (lf 105565935583390) (lf 8523800663) (lf 139646432886830)) (node (lf 10805797013) (lf 1695823) (lf 3391803) (lf 8486367067296275890234)) (node (lf 1417379) (lf 122610379350171) (lf 1135001673158066220) (lf 9298194957620464107604)) (node (lf 1573044) (lf 6376005665) (lf 9297969747952281223198) (lf 6125012669280108625942))) (node (node (lf 9731956877) (lf 106115691421873) (lf 114852565098911132447113276) (lf 1135033558256893998)) (node (lf 52229017165851) (lf 8781587041621250719886) (lf 3539279) (lf 8043699256020504772672)) (node (lf 12550758563) (lf 8389369933) (lf 119855827861558) (lf 846764697520144416)) (node (lf 68723839311931) (lf 1621353597059530792) (lf 9298077834343338311710) (lf 990874388373667862))))) (node (node (node (node (node (lf 1335431) (lf 8191345245313766752282) (lf 1335431) (lf 1335431)) (lf 68723839311925) (lf 811083) (lf 9371873817837565493278)) (node (lf 11879456909) (lf 12953460897) (lf 115457101795695841518534718) (lf 7896044232040197341236)) (node (lf 52229017165839) (lf 5436465229) (lf 3359067) (lf 8486430120989594075200)) (node (lf 59926672416781) (lf 16980353243) (lf 981886982408585274) (lf 891816086956720188))) (node (node (node (lf 1368199) (lf 7674701309857208188966) (lf 1368199) (lf 1368199)) (lf 16980091053) (lf 8523735119) (lf 9297969755648862617644)) (node (lf 10182981044251920580612) (lf 98531217821735768159698950) (lf 3195149) (lf 9298140896832749518900)) (node (lf 105014166282395) (lf 1744981) (lf 3457387) (lf 9298086866831360507980)) (node (lf 1450033) (lf 8523603999) (lf 1135019265344110668) (lf 7010438366023221690382))) (node (node (node (lf 10403045515) (lf 999920070535397468) (lf 10403045515) (lf 10403045515)) (lf 34638576082975) (lf 811091) (lf 9298086849239174463532)) (node (lf 1269787) (lf 13893197963) (lf 3457327) (lf 1144030862041055286)) (node (lf 8191210140627843072142) (lf 999917328870719638) (lf 3473791) (lf 9298113889528636407886)) (node (lf 1482805) (lf 122609976598687) (lf 1144034161180262490) (lf 8191201123528620867598))) (node (node (lf 927820697673220230) (lf 139650796044446) (lf 1024123) (lf 1035933474257109038)) (node (lf 14832607387) (lf 52232104501263) (lf 3350935) (lf 9298077849736501100602)) (node (lf 56628540203047) (lf 9224362949183415074970) (lf 119855827861550) (lf 9372081014206750490710)) (node (lf 94905178115550791936065562) (lf 1585318752055590944) (lf 1144001175226859550) (lf 7010483406417541988374)))) (node (node (node (node (lf 1597579) (lf 7010609512704666730528) (lf 1597579) (lf 1597579)) (lf 12953559227) (lf 2056431) (lf 9371909846634584522782)) (node (lf 14027202705) (lf 1728707) (lf 1040509) (lf 8043645206227906461748)) (node (lf 52228882915351) (lf 114912791199888) (lf 3490139) (lf 8486457142587358347328)) (node (lf 12685025453) (lf 16980353229) (lf 918839886160166976) (lf 999902478013808700))) (node (node (node (lf 335897) (lf 8191210149419573297200) (lf 335897) (lf 335897)) (lf 35738356244527) (lf 2089199) (lf 1144008871808253996)) (node (lf 1237015) (lf 1035941177349128326) (lf 3326223) (lf 864793387331960886)) (node (lf 122606352326799) (lf 1745045) (lf 3252619) (lf 8486457149184428113996)) (node (lf 12953460881) (lf 52232909873183) (lf 981897977524863054) (lf 7010456380421731205134))) (node (node (lf 9887797105876965343236) (lf 69823216672815) (lf 2056371) (lf 9371981911925203976236)) (node (lf 12550660251) (lf 12249124504285802504266) (lf 3424565) (lf 1144034160575987766)) (node (lf 10805829777) (lf 52233044189211) (lf 918821194462494750) (lf 9298140911126400680014)) (node (lf 12148170901) (lf 1004422578034032798) (lf 6862963501421172195358) (lf 8191210130727875624974))) (node (node (lf 1140973581) (lf 4362592305) (lf 2072827) (lf 963882476215304238)) (node (lf 990895282853200020) (lf 114912858300615) (lf 3342663) (lf 9298122885732774887482)) (node (lf 1400875) (lf 6241869901) (lf 864790093561856052) (lf 9372081023002843512934)) (node (lf 9224227824150620029098) (lf 57731273252903) (lf 7600923336363444011038) (lf 8191102048734865047574)))) (node (node (node (node (lf 873787397950750854) (lf 8191210140623480274976) (lf 873787397950750854) (lf 873787397950750854)) (lf 12685107373) (lf 137454927036586) (lf 9372080983420424912926)) (node (lf 1812127763) (lf 1745101) (lf 3162371) (lf 7822338320538517733428)) (node (lf 34636696838159) (lf 6107619411) (lf 3490145) (lf 9371909865326282195008)) (node (lf 26941189316623) (lf 6376087631) (lf 981890280943468608) (lf 8117315066942334484492))) (node (node (node (lf 1179782) (lf 8191345264005464424508) (lf 1179782) (lf 1179782)) (lf 35738356211743) (lf 16040730801) (lf 9371783753541599313964)) (node (lf 118208171532435) (lf 7047028807) (lf 3227927) (lf 1144019866924613686)) (node (lf 122606218076311) (lf 12618104422856248672278) (lf 3375485) (lf 8486466156383682871372)) (node (lf 3959857203) (lf 69825364353055) (lf 981901276059746388) (lf 7010483402019495477262))) (node (node (lf 918828891648401546) (lf 140200686117051) (lf 8389566517) (lf 102258474139694)) (node (lf 14698111115) (lf 14027432077) (lf 3506487) (lf 7822284280641524072506)) (node (lf 1400995) (lf 104576584816600607743361050) (lf 1144001175831429150) (lf 9298122900026426048596)) (node (lf 11437512784544503578662) (lf 778333) (lf 1144001175226794014) (lf 8191345238716696985614))) (node (node (lf 3288473613) (lf 4362575905) (lf 2072701) (lf 1135023662652096558)) (node (lf 18144022454295) (lf 114912858267791) (lf 3440975) (lf 9372080998813587701818)) (node (lf 11611234467) (lf 68725718605901) (lf 105562176487478) (lf 846758100450377748)) (node (lf 1548349) (lf 15973802150) (lf 9371810767442782191646) (lf 8117459187627968741398)))) (node (node (node (node (lf 188423) (lf 8191345248612301635616) (lf 188423) (lf 188423)) (lf 12953559213) (lf 1957999) (lf 1144008871808188460)) (node (lf 14161191059) (lf 56630687948871) (lf 3514795) (lf 9298086853637220974644)) (node (lf 86441664369572614550798358) (lf 14430134419) (lf 3506535) (lf 9298194946625347829824)) (node (lf 91277957943850287122169894) (lf 8523604055) (lf 927853682484691020) (lf 5682272792713718054926))) (node (node (node (lf 9597722763) (lf 8191345265104976052286) (lf 9597722763) (lf 9597722763)) (lf 69823350956063) (lf 1704112) (lf 9298023798844391161900)) (node (lf 963857191810515078) (lf 13893214411) (lf 3490079) (lf 1144026463994478646)) (node (lf 7010483411371519295630) (lf 14967038151) (lf 3539325) (lf 9371927886321861476428)) (node (lf 12148170899) (lf 140202699612367) (lf 1135024762902249558) (lf 8117315068041846112270))) (node (node (lf 81605370651179753903570950) (lf 139650863194298) (lf 8523800631) (lf 864793387331960878)) (node (lf 12684894363) (lf 52232238784583) (lf 3440955) (lf 9298023806540972556346)) (node (lf 1482925) (lf 122610245066907) (lf 1144008872412823596) (lf 9371981933915436531796)) (node (lf 1531963) (lf 778273) (lf 9371756724247253647390) (lf 7010456384819777716246))) (node (node (lf 10805715087) (lf 12953575601) (lf 16980590812) (lf 1144052852273938478)) (node (lf 18144022421519) (lf 8781650092566125297806) (lf 3424597) (lf 8486421113790339317824)) (node (lf 12550758539) (lf 121510733455565) (lf 138547525812278) (lf 846767996055027750)) (node (lf 33539064504365) (lf 892971) (lf 9371864810638310735902) (lf 7010483408616565243930))))))
set_option maxRecDepth 524288 in
private def p15004 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28405c485586360d82425c17503d1212621a848889ef13dc28083348d0b0204034453582e2103217dc41105f50dce15d83728a6711cc42a453188da22ba297c46910f5012e011804a8a5311cc42542b180520ac228cc4231091082610486848a0b11cc47044ff88da215a279c01f118513a6235889c86e711ac1b941e588da0792026c0190099013e00c804e816b007c05a40b3803e02ca02ec01d00b9017e00e805e80c3007403040a9803602a2053c01b014d0a8e01082a2854b008415242a180420a82153c021054d00062978000896f14bc25b44d989d21362260c4e9098113be28c850489cf146427944bf8a3212fa206c5290819133e29884ce894b14c427f44a389ce13ba24cc5350931125e299849680671294019449b894600ca000c49b0001126624c800089cb139427485398a96121a284c3b1049603240f1844b08d207942058445080a121c2a185390a120d620f0c46d03c107a623681e883c711b40f141e788da079a23ec46708f9121e234848686ab11ac1aa435988d60d621a8c46b06a10d4e235835286af11ac1ab489988e2232a248c02311310bfe18482fe88df11bc248481588ea205244ac47111290abe01482ae911b009444644f188e613c243cc47310f121de23a8876855b00a415642b380520aca246c4710919122e238848a891311c4244436588e60d921b1c47306c50da6239836886c311cc1b0436788e60d9a033c02300cd01ae011806a8177009405d40bf804a02fa05ec025017901a6011806880c7008c03140658046019205cc025017107be23a81ee83e311d40f841f388ea07ca0fac47503e9120e237848288ff11bc23f48eb88ce23aa443c473110d21461078266892f125c000404b80c601240258416863f05fc0be8453063b0c7418f8016808303cc077804100ad0bae234842705d6121c27dc85109f523b61d383990c2123ae23584690ed90fd621883f491d30ae418382ea91cf0e8c1cf874a91cb10a4210867c91c70e8c1cc874e85ff10c415f82fe91c30c6422948df8e3e0a7c38a48dd8f9e20f4170883a91b720043f4810b0f71236621883090879235e218830b0879214e15e885291ab10c421d485782ea215a469c8d102c6069c0cf48d1885a10ea27cc52909f10cee19d8452919f11b40ba824103c123360da81d690d3104c21e444d90d21132465c42f09150fde21683f68a37146c29884f68c630cfc1a181468a5714e4295844c8c471a1431882010c451a16101820b0d0918a631482010c6d232624785ca918f123c2c048c5891e15aa461c09301691d961ca839707321d323a4c7490eca0e743a84749873e0e8c3a448c191820db41b7873091831cf41bc8758917f22fc12482330cd122fe33f822f0e4522f612786608ab31ac42ac86d4916b06dc0dc868089a714c4269452d8a6214b422644ab8a6612aa3c4c7890dbe091435a4789846608e4358478184821b52253c535094d15b624986de8ab709142acc2490cb512462078475116a10ec21c808f006e21c4003802907ee1e4c3c484910b0616643c082030402156c0af856e8923103c1fb802908e211d42ac87810922172a2acc209040e07f42ac815f0ad91e2620783f7005211d42e4858b0b361e243c0479383b606ac0b0478983f607e42ae815f0ae51e063c9878107de1e2245dc08d006d22e60298192916f007c25a80b4916b103c23a81d308760a0c0c782289167020c01b48b1835e00da457c1e510ca0d6242ac367082e0c8c190817b02ee005a40ac21710a9037e06f80e71029219627284e90a21141e432850683b311940ec48ad88de0e3423f48ab8116054a280c5310a0122a628c84fa914f023c01b48a589d21392451c4d50a3b14a428e48a188da06e412181e087eb0aac1fa489f89b614da44ec317072a0d4244dc46d01920e6c1aa488187d2220244cc08100c9076605881d8852b0a5400b489786120bf2443c2c106320dfc1b3484f88ea21340fa884f0382070c443484d88ea10540be817f1099149e18b8336881b149c2064895885e1222449c2c51115221623a84510382070c4428368858f0b1c280489180aa064a2a0c5410a0d223e214886a8a2f10c4439449f893e145a446c0a1017d222e2188416858f14c42a242c3858e0b0c00b43f187d20fc2287c49f0a1d222629c8508910f0b2c442c2c9002d127624e85089107220c2a244f186360ef41b444cb8a5213c21b9c31506e60d42250c4a10995220e298851a91030a7c1f845038a3a14a4281487b890e21ec0cf487f881a1434294852690fb141c2a08536898f14a4263487b898e14a42a34169804e05a2157c28b055d12ce2598535098921e618d8362813b027c04e845290ef06ec0f748758672114a1f9c3f3082d0a460148291057e0ab2158c28b056121ce23a8179082d21c6013803690df0b0420b416b804e05aa275c53309d5137626e8539097921b6123805b02411206237848090d711a422f8251090d21a6296853109bd219e189833489b7150426d48658a82144a24ec49d0a85212e425836890c711bc113848090c311cc1608366823f02c408f485f88e60c6c1dc82c506c12176239831b07720b141b4485b8a86216629c84dc90af06dc0f0485582f207ca429c46b062a0dd41a84851893e1522427c36708a207d2426c36710970c84191801690930e7415c829f05d1) (q (ReplayFast.packedGroup 6 0x6ac21d44cf899e072243fc3e9084a21fa4f6c025004604fa496c16709be134c0eb452d8a7614dc2968541125927ae0a8828885b70c2421c406580ca269416d42ab81a20aaa4b2c96503d127a623681730f8f0ae43e342ab8556279e42b83468a23090c0dc80c90a2127960d588d893c70dac23f444d8496254a200c24b13c6254c200844c93c7092c1da849d0a86121a4f0c2250905277e1128480937b0af44de49dd843e276e0d5828893b3104c0c9436981ae0b2c1b449d781b2240a4eac0d1077a21e24e9c1d108a527461b080e706d1249e0b881a9124d068626381a09397143c1b943f182ce0fc2457c3ad115d0e0e1c18482893b11b442c89ca80cf127444e4047828e050c023806685ff0bfc46c49cf877e21224e6c21308a1272e204852a93930f0c4e3c0d1135114c615e80c904620ebc298433786120afc19b49c586da271245bc499018222da4e2c397115d270e16082da8c47188c075499f819e099218fc1bb063e2402224c99f08a51026204844903c127061ba893293670dd44d94901837624024dfc2b9081926f6215840c87f7009c01483fa8fcb0c543f241a18476068248bc3e9122d26ee43281e493730c6c229435789be0d5c203852c922f118429647f1813602b2288c46d0a16144429688a5081207a23f2c2bd06ad1f1e20e840c8f6b1ed43f2811910251ee63dc87e90232207a3d2c7c70fe2041c3d247c7820603fc3e342118422245a0bec17d02fe07d24dbc6150bca059c2ea428d851a0a624dac6d5046a19fa4d9c31506ad26c60128023028d22160d5843c86cb05d40dc8167033f075c0cf84c709a90c8e190888506c60d9419182cb002d0c8619082c906c126be06781bb120526b642c81e891a7234c1fb4517858a145a090c429076e016c090848692a706dc0ff8952925f11d4497431f88ea0c7a4b6c07312d913061da84c0823f0ed408f4509876214224b4c1b9135922ee01288ba91d30e944744967858a25a2494c3b7125113ce06084f280930204024407d80fa259a4d6c173048a07824cfc1bf133d26ae0a7803693530b041c28364934f21940f3440b84421202176c1a508160bb2268c52b09a2075a4d2c08305f204e447b49a3810224124c8c0891321268616a832b1315267e0de8016933b023c187499b81060c3a1bbc431057e105a167c41905760ddc16742ff85fe2666040804a932f0ae4167499386ca0d9c18d83d48983047c260854b10d504864c98120932b01fc47b4993897e152242ac3bd10a9264616b8056809f00e4037804e931f063420b42a185be0a824b6c11112d900ce2518032931b0b5414c498b85160a624c4c2d7061d261e01d804e85430ad415049858702260e18c83669303028c05f497f813202ea4bec31906c525ee2ab803692f306ec43a4977800a00da4bac159038925ce001803692df07342294137826e25ba4b8c08d061d12ee179833f0559073e05681cf08a5011606284ba8087010c022841692df0d04446496d85c2017a4b5c085006d23060fc822f09fd0f161e288488e5b25ac460837b06fa1cb24b5c371118125a61e083608093012403340b38182024c059403f80fa00fc0314967807e019a266c4db09992596205835692c7022418741e38a2222940f1488581ae035400b415582aa0582427c08d011e0a22228c0d9070a213a20ac437082d05fe228888482fb10540be817f0a512586160836092bf23444ab8954842b0854240495d916210fa4adc0b10fd522161b482cb1109256615c82e892af023c0d84955885a10e24a9c17303c1047e128811e92a302340a9494f81b2221a4a6c0d912970c6c48c493188ea24c2052c0bb014702940518452895f128c2574301838205f40fa41d583aa02b217dc2fb0601252611e822f046a1aca4a3c319070203441b1437f85820dfa311c07d0c4525161a180ba8977025405344b7894e12b2065c097019602d425b84ba80cb00fc03e806492870b141e0836892831a4c31f81ff0dbd18d634481fb0c4d081610281f90c69188e01f80568c430c5c18987588413188c10481fd040e188226ec24702ea21b426e81e4927f094c49ec429090d24ee08587b6927306d449148fb88aa23ea0f7c179042e07ba297c4290a5d24de2228486926b080427f4933862a0d4a0f8c265042607c2498c1bb063e21da44dc2bb113507660b381d885870b0c20b492f863e07d2496c40706a1249622b841b124924ae12b848c9253109c435492782ce067a451c8a303ad2496105847c92470fa4231852c83e306ec0f84535885614d2490c1a7034122860b982031141068602d842b0341247e0dc81d891d3016c21588e88a4f02c423285269207085c481491d85820cda48dc1fb02e6079248cc2c1070a0d9a48bc17910ed0a3e229828f05310cde02a82da858f0b1c19b49158a1e0d4a489c0d9109d24460ac8160921f0364107884e921b0cd414d83f987f2242e0aa816892130a2c1564907837a0a52482c04700c5240e0bc81f49203084c0fa48ff866a1404285450984961394284406b808e01aa47ec87d08f923ee20d847c91f3126425648f7808e019247ac221090523ce1b782bb09d10dfe1bf88f186320d82461c36f11851466183851891df020c0344389871211fa470c38f0905232e1c7847e91870aec1a848af862a227615e835090f70ca4252850a90af) (ReplayFast.packedGroup 6 0x139444183b2910303d447785ee83b309340ec448b836e122a429c201113d149e22a8852869f094c1a74071847201c20d1c3b90345110e214844287570eac29347d5848222023e9c3bf14591e4e0378a1682730eec298406582720192296c46b0a591abe23389be8bdf094c4fa45b788d626f21d6c3ad0bee0e9438543ad874e0e8c2f74383891e171215fc0f90f51063e0c7837106da16e20c7c5b706f61712071c18f0862038a0c7c0230052038c17d82fd057e0b141e8800906920a62071c18f01c611fc2e640e3831e16d407185a9060e155c011837d0fa6016c2b540e3831e0eb400382c11326038c2e684950b3a1e4c21f40e38706038c4e1418f891e0eb4011818f13c216cc2aa83a30d5e06ec47085a7060e15a402d87d508960f52470c3ad058203644c946af831e27842d983a3084e15541d680290b16092c2bf89290372151c2a183f910b217241f486af0636238406388610b4e057c4f4855c91c3212c2b446af8aaa16cc014802507aa16fc058829f0ff1120e11e86ae831f063c23f8554831f063c24188e1075a009c00383f70b9210e421f816108b610440d589930ad2166c063814b0241063e003843f031e0582470c47f0b65210608281010f550eb61e9803514aa054c1d685c70b6a0e5c518836f06e216a447085cc875b00d452a815307a60eb40148027091e23d42d985c514620fdc1b683e10b9216e44208349053e16fa52ac3d314ae0eb452c8a550aa129660118025103a21141f287b894af171c2da839714ab28c440ec3e307c22072518c029004628c2143c2871155294e1d1831706690a461fc83f708de23444aa815b052210524f9c3a3072e184a24dc01900de126a4d9c32f03ab02740ea48fd804a00da460c07305c20182266c45506ea23f44d9448b88ae08044f94435886a122a0e4c1b7118213340e44a5184ba2262527c16709c90b4e1698994949b0dd422a841911fa0dca525c11302161faa524c7bb021e1e8249dc7ff12761f9a4adc3a112b5195e073885c83c7078c1a944c3853e219a026c03900de013450b43b181a213c21d6c3ad07620edc2d743ad8aa20eb42a944b7869e19ac1188662869f092c11f865e8247028409180b881970d3c19980ca809b12dc02644ab8472195a038c237045a17b202ec07100ba12ac261814c86cb118c212824106c9291e2c085cb02ce15aa32ac6550d15291636a868304021aca521c65d0cd608dc2eb4a418dc2090435b46298c52082c101868a83f7194437b81fb0e4528fe1bd837d0e6528f624a859c94770dbc3b64a3986e20df439f4917922e137a03ac075146f03140a64a35891e1c6a519c48f0e2128c642287d705c2210a4b0c31b12c114c618d8530945b0b145164897886200a401182bf112d228e451858b11f311fc004832b071e0a62451c007091e12542c68583085e1e4c21d489194322242219c43307f5227621882f1087121b64a2834300260ab2298c02500520d1a02fc8f900bd0486129812088a3026405c43af805200da155c1b9045a11940b388a309c909ce1078450826b04d442b41a386360aaa0cec1a3080a06720d0c231075e21b415e8175019214c41ac827303421432223c541088e227248fc243123d28be07c87ce94470c641c08a22945b10d4181489f836e115c44f49b988ba0ed424344e588c2139249ac47305961122467c45b090d0d7e1af84889103118c46744cf836e24d41008457099d13962118880889711cc4dc44438896110c12484e510952406067890085db10ac02d83a505d928ae217843890db032415e886d097a222442c83590896212a169c2d30871265621c899d0875049609289948ea30e943a846af8492093c357485585820e1442a485390a60dd447e4a2984ae226249bc45f090d0ca61bc83130651248e06889188deb11a421382b9081a13842a3893703c11bce0dc892285530aa41a345898b121bca36ec1ab087d16262c4848104421b7424986f5144f10bc50f4a25870a217a511c2c5077e0d82448c21f03562242379c6f3091e1bd42178589143d28860d58192943f10ec4538438943b0f0c44a43cb879621224a1c31901a2250a50dc0d1110d096612c88989433104c21d452b836a116429543c9879212220adc15b02d1285e01c805c891b052424689b104e209e441783e5114e20f2246c27104f220bc249814b07ca20f4047848d12f5285605680ea83df07bc4cf890294270c644b340a9896602a2508c2bb0819283e10081fd0d290b3e26582ce90df11cc437496d807a25b21d9c45d076524761c2891c925b011c0408146919f06e449688ce9143106c45048e1844223820f4c24303d128361bd870094170c1c4cb4a0986f21d1232ac2410ca9028e05180b886af090c1ab48cf8372233a503c859140b05d40f0470587321c12501c38713a907260fc81c8940310c417e4959860e2562161c431058527fe1c0897c93fb054406880ee937f10644df44cf899e137a033c9fb075a019a16dc43105b527ee21383ad090d0ece21383b3090d033621480cc93f3104421d49f789fe18720c4c189082d03362138674816f033405b814293eb016c1db87ce8f8f1f1c2a349f382ea227a4b2c1b903d10bfe21882fe8a2300140564357837211ac064851106ae25924f8c1ab1122104c4f7489f913e0782450c2031142227e44f847c93df))) (q (ReplayFast.packedGroup 6 0x234420587cd006e15fc2e487d50ad11f364518036872f236410f81f70f9a00dc2af85b50b8e16ec1cb85278836149a3e6c40b0b9a00da06fc0df0f9918c61e3863090270c6c4e843db87b6206a3dcc31b05822742301c7b90c061fec07f87d681bf1fcc07f80de8e0f044c3db42b5856a1c1a3f2c4031482204a3a6c9d312e9195606483fa8c37186c3a68655020622120f1c0c903c5195e32b83908c6318c417d47b5863621823d2c2dd1101196e3d287b487f70db41fd461b818e186a31ec3a70cb518de31b863c80c301cc030449b803a126a3d4c3d710391d4610f89f08c07040c08387a8896f12dc3018750896f180c3f2434f90ca246a11dc4b7069e091c11d86e0927b04fc1a0814486770cec17d480786da1db2382c70510030e5c1d1871c8e0b1c1438547e987a20f5416289828fc31fa440380fd02061f823f4c8010fd2043c40f49058106241249dc209128124d638486eb03f21a7a0f1c31503c5245616a80f28397072c11448ff8e220dc438648f581de03b402a822891b7169c1b785c48f331e6438048b3810e00da15fc07f02a502be45980af057e236a022c2790089201e40380f70ff507460e889109143115445048e586f60db438d48e186ba0e4246fc1770a51235e46b8a0d0df1235e1bc837d0e2122ce05787e08bc301c42f082330bcd226e4bb897301b51e661b7871a8b9f173c10085d08967237c3844045946e12cc02241eb83d6114a3b2c7990ec92216083879e8ecb24ec3b287ad022e1f6a080c0f70202040c4024081804602023ccc7650f320414080879e8197043c065487d8bd209142fb40a9859a013a026c199009901d606280a900e920d605080ba9027100c335475187361d42408c0ad0ed91f964f986068f6311c423983d08f3b0c4c163c45d058d0fee18a83fa8f331f7c3ff80ff0f5d1d963b2811101f604343d04765927603e407b87a68c371d3430d80f701fa1eaa3a6c74d0c3629223a6c7ad0fb60464401474986de226a1bac375138221f447d418d804622ca0abc18d02ae0582383c2e112da12bc15146ff811226221b0c319058a0e041b0461b81f2292a30cc6190c3502be05788db01ee03fc3d84637836e06e4341461b8c3618da040c081006d10d61e88435079d142622d85088d93121416e83a307a62372315c17312c9187e02d82ea8c37186c127862a8c33186430f46b38d6620d41ef88108d670f6c1f288128d23092412082470bcd199e22f81d685070a0c46b80368cb70e941d0874c8c031804303839d0c1d18061d383a3073e180232cc7650e91180e1d18399074e180a32ac7e301fe1eca329c427090e0ecc3cb845f0d9118f635981b50d15187e31782410c3d186612482450c3114ae15d836f06a907960ba824903c91326164893487e310941f8442d843e03aa1b3c4950ed902b624a871c813f260c1b3809f0159102632a8245049e194a203c2d70531068e0d1885c8807120c32c82450cbd0fee0ad839912290fce0ad839913950186171806086d7092449e435182b613bc14f8a5285a7117c0ad850f073211a41b6831506a2100c20384870a56150a0adc48f02b615241cc83fb05a603341f942d382b60fec1b5839907f20a6c16e82db05a619c422e831711fe23ca1b5c36b07f7056c1cc85490f2e10a4243845f02de1b421f9c48708be196a1b5c15b073215243cb867c82b711fc0ad816f885a0fca0adc49302de0dac0ad83990a921e5c1c6870e87e723444aa83fb114d0dae205816f82b60fcc0b7848f0d8a0d24365416f82de0dac1cc854908ba0c5c243840308110fce0b7836b0732152422f848713f6100c21483f3062e1026274850b0a0224321f9c48f05a719d41fa867882df0e642a4816f08be1e74243416f891e0e642a487970da1056e247832707320d341f9839102b605bc47280cd061225520b7c5490f2e1324243845f0cb61b440ba88d282b713241cc85490f2e0b4c24783f3069a0c9c1c8815b02de16220adc327069a0e440ad88e50f310fce24082d389260fcc2478327073215243cb84c909c623841698431069a199c1c883090c7a221410e8955081118f6334863d0e3d199e0fb89df0442089c4af866709fe1a4231ec1750852234a169c327073215243cb834d0b121f9416943f383ee123c193839909c60d3447083f30442087410f82d30c7a27dc313463d92a625a434044098c9a254c35443f3873215243cb849311c207dc24784e307e6162438f870708120e3c11389c5084e1bfc31e89e90a190fce1cc832711c20d3421683f305a60e3c4ca43f3892607dc247831506d6138c1f9870900ce1114502866891c3123c2a4849307321e5c10d820f042e257c38f48cf88be1b423f2c22107e7089c4af42d3872215243cb8589099205be247866108de10b41fc83f70852234c16d82d302de0fca0adc42d08ea0fe41fb82db05a6056c1f9479d891e23923ccc3990f2e121c247845f09021b423cbc421119d13364dd87e487ff0dd415e84cd0fca0ffc4d34057892a1d52021c04300ad11ae2358a10876b1e643cb83ef0f390b1e1da80b1058e238204ec09d0159220e127888291c30ed4435489f870e11fa211c21b09010ea6230829f08460ea415e831709ee0ba2093c127011b022c046843e824f0a0409381529107059c441444f885e09920e0c44f038607040bc82c29107) (q (ReplayFast.packedGroup 6 0x100c2fb43ff93b210ea07dc3ff01f628ba1ffc805020a1eca1fac3f502021f8c08487de87f7043c08a87e687eb03ec07b87f487b711cc16288df11150de62ed85f5040217a21bac5cf03fe082c2f5436382f228821acc7cf0fea03fc40b4353900604343f5414d818605321a7c24910950a560bd817705290cee1338288867328fc504876086071d1c33b87570d8a220c3ae42fd8496094c33042858bd607e42ee427d861a00da117c3190fd20d8a114c4731125089e479850f02b50876249876c83cb056c287835883ab1eec08b87ea83a719fc3c086f680cb10c4184806511b107461ef83da839710bc21e41b38f320dc41be86fc8283239447f40ed88620c0a040c48d102d01964cc82fc80af015c109820f03b9015e032889900ae10bc1e4827d04b90196271805700ca02040768141072e06be24981b282830194040805701da08a40a084730636274a0a0c0ed0692123c0a084930e2105062b684930e3617d41ff865481db07dc0d788b110e2228c1fb80df074e123c10e837881bf123c2aa408180ca015c1a480ed0282089c45581cb035a0e5c040826312f6009429885cd0eca0dec1ae80de8397072c2254141835606bc458897b114617342dd855f0b020dec45040ed81da22ac0e8814103c907460d683970102098c44d897b004a1d920a0c1f701da050424a81d10dee1db43288617062a03241cd8231069e0d4a0a0c5f70b3a1c7439186e107360e5c06483750c8103b6142827d035e22c444d802500461d942ab406580ae0ce40328141100e015c19c80650282124c07641b3891e166a076c33900ae01940a080650692123c23780810e36166c3c4803711660fec04580c7088a07540764065877a14c41cb806482830ce41a481e50672015c1fa81d103ee125423785cd0dee1db41cb865102e602044538037011619fc11781b310ea114c19d833d0eaa050406384cc83671bdc33f822f02e606cc0f0825f03a618c43aa444581ce097c49e43f58b3a1c7439186e107ea08a41cbc1ad006d0ce602b828504fa06bc458846f136225dc19c874c86f314e42b440658636019411440579036015a032c4c91025015e02b889f072e01944038227869207963b081c9892a1c4a032c057113e01920d0c85b0f2d0196032849300ca015c0e48397069207dc11181a10cae079410b87cc83cb123c36f87090e020ffc334830705720e9c02d88e905d613d42228a06834301941cb81c900ae088c0d0894d00ad06861d3848f0dbe0ffc0fb87b912960cfc06383f90e3e1e5c2a1885903ca19a2032c05703920e5c1a48065044e068423e86570296085c24a87450eaa19441bc83a5060e10741f385150996265a0d0c057072e0d240fb872306f611540d0847d80ae2534032c05703920e5c1a4806508fa052c26e8657092a1d143aa8379074a0c1c1f3851509f223a433f44dd88fa0e5c0e4805700ca23640fb87b912960e4c063849502961bdc3aa84dd0cfd11f61cb81c900ae0894032c34903ee17dc391837b08aa01940d0c6570e061c2c20c847d0a7a132c50540658f7228941c2894b05820d0403280df84c608ec06f405783920e5c1a481a100ae142410d88068a13068410d8349072e07240d08057103a0d241cb81c90342015c2848493091e144c46a88008a272714287854912521ad2284c4930447123c2fa40578a7607dc10d8811044e0e6c111814b00ae07444e285410a260f9c182843e84470744391822308aa2192113c5f7044b125430b41a183920e5c1a481a10a4e201c11288d103ee124c2f886d70e1e10842844225892623442f986db0e320e9c12587970a86216411282270d1e254c31d4527872e07240d084e30a4e20762498a348a4f124c293880111b2123c1ff83f30e01149e4e2850f02b6123c24983ff8bea0d9e12586de83430e5c1a481a10e26125440e876083430d2440e81c9072e07dc0d08057044717dc391871d0e160e6c52688d90e050686111886106ce0c5424a8617034219fa111c1f70bee1b84391871d0a4e088c0648695036e0ffa403c349092628ca400c48f0e111bce4c583f88a771c4c24a821b0ec107260e4839704260772293c7230e3a2004293864083930724271c47f0692089c37941c98a7607242498349092a1d820e4c1c9092614ea0e8c37b100d015e46a8056839311bc29d8397069207240e8815f03b9074e271850f138a0d9a0e4c86103a610fc18680370b9a15d42b584550391219618a887b1389218624a86f68a770d2440e853b072e0d244328861146521961a4831b077a215414689d090c3123c38d878907e6056c380850f11b22714384453b869214ec40ec22708fe1bce1c787cc8a7714ec18d83bd13f2274229dc39706921c4c39186e10e3a207443083f5862a11541bd846d03ee088c32088fb0a7614dc2a089c50e160fd435b86f30e41218638e846f0e261c8c1bd81f7013a218421f843b060a10c43858801138a141c1f348618dc21a540db872302920f7c526870311b223d438580c707fd20761c882d5087d0e5e1cb881b885e10ea37ac85b06d514e645a8249140a22942a58797119e0daa1cbc397087d1106213841d02e6254c37a88a5088214e21cbc3970692206a32bc65710bd206e10f87cd88de07460e8828e872f083c1a4846f061a0e5c18d891901aa1d363a68452872f083c0fb8397091e) (ReplayFast.packedGroup 6 0x16aa19bc17108d50ca6011802907ad0bee24a82eb89261732165c59b091e1672161c50b0a020eac2bf42858b8a12542cb42638b4e12542c7417b8052008c1c982fb072622540bd85b5048f123c2d9417b872622540bd85b48453169c2e283730b7108161c783870b3e0dcc2d740e38a76063c1a480e283fb054406889ec83f3008c012815104aa033c09f41a38f7a2094170882681c70e2c44b80e314360f320bdc399073e0e9c2d785ad140615420aec46307e103b607887f101e50356266836480a311941b8839480270f0c2ad801303f215cc2498a270d59004e1e1855b040a1a4c0db81a300a207f40ae80c701ae004c162833706161c040318669048e212c26f88a5094a152c06a871108b2262c19480ed07720a1206ac55b048e0f0c1c08a2310be15b414284291371004e0ae81a30786166c10281f702f61c041c28055086e21bc0bb80d500260c8a0aec1a300a205740fb82050786166c2ad853912a21c040fe8935074a19a4477824711d213e42a38a270cd210ac0fe856d04c626e43cb87a50eca0a1438f834507f105761e1815d0d2505ee02881fd0ab60f0c34981b705d624d2009c3c30d261c4422c839300a207f40d1855b036e166c236820503ee19a4123817b077e0eec00982851212031c18983f91096245c38f417b80a207f42ad83c30cd2091c0ba8693036e15b4214817b018e0d3c23e84e108b6131c469871e82f7014410281a30786166c34981f70026057621884f0802714e437f829912a2004c50a405183460f0c2cd820503ee034402883c10a721bfc21b899480a303440d1820503ee01444ff815c80a311cc028817b059610540c9415d87860344102859b034605741468528839711cc16183da8347068c50e83c3040a156c48e8701045224d40d181fd0cd205d4474824709fa128449081ca85d7031c33488e9048e13d442c884a8453273c0d1c2050786156c239856d05d6120c11482c3086207e40db81770b3619a41b381fd074e13c4063847d08ba116c14281a30e3d13c61e1855b03f2166c162820510ba14cc1c0834a86cf0b1406883c10a510bae1e1855b05d607e427842eb8786156c45f83c3040a24742b782eb126a160c2b683a306ce0ef412f883c86cf15b449a83a3084e0a141d9854709f225644aa84b285d707f41e1856d074e0d9c102891d126a160c2b782b909262554334871f00b6116c1754583860e15be1e1855b0e0207e4241456d8a5a1ab22adc3c30d121b7c2b6855b14a115b6249852c8ab70f0c2b68a1d0ded14e61c282c100aa247421b85328787125429c429587020f0c14a45398a72123c51382068a5b081c37b81f90e45140e10386ac886f10dc4ec448389061254278c48309261ab219bc385066d132634a856f144d120e349856f091e289c34a43798372117c23e41c3879e225205dc099038602ea098c13106f109b62188962839f015c1a540cb8076032a0e1c33d039d06a619780f281a7070c0698902833f0e04487419182ce06a40b8819e810f021c0c8424390fa094412186e080bb0414136819900b902be1c8872d015d11ee301847b0cb50bfe23384828563099440a406586120b044aa82ff00ca0ee4158443593520e1429642578636132427841f384ca07ca118c257086a24aa0f1c1e308161ce4118848f0e7508c62d08a2683c7078c2ad89df0e71078e37d858313c61a6437d81e30bf6140c249873a83c7078c21186e483c707e40db81e3113e1cd20f1c2310736078c456872a8b07125439c455b892a1bea281c6fb0cde226412d86bb0dca125439c848102de07dc3ea873681df03c4077803f08a202ba116c7e5129208b214ac0d112f9035644380d5052908b6201822d0fc90d4e213879c8203140c26140fd86a603f4080422d8cba08b43314207941e1b84103868a888307fc2204559839e03aa2abc21f13b1115605886b487f7094c30f43f5810623da167c2cf0a190b262098438802b003c00a82c90a5107ae23881ea86cf08fc1b3436387ea185a088c26713b504061a9836308aa04043ef40fd8212115207dc0fd01f60454084811d0f5903ee07e80fb100604443dd40fd87f603f438387fe81fb03f408387ae87f703ec40b43f58c0a18342ea85e5110618521ebc3f505f50436063810c86c703f41fd41e9837207a20e8c3d703a108361068362851b0b441464541837e241a1a8c46106a114ee46d837106fa168a104c3cf04b60f32102c93b0412081431a45398b0615bc100859a828f15640a388bc832306440d845278f62149a296c3d30f6a0f52293c3d111260f5221ec431082e0bc421e42c3801a000c005817b05850b6616c896289bb058400a8298863b19a4247866a8553208c41681970f89005e00b831d0551100e26e84028a2b096c44c44c388c2130a289c70b053e1c82271c4e30e450e5618b83950a591426011802901d913fe4da872288d70fa4212846a89c719a412786b4895708d421289268907106c29a41478ab6074a0a2c147106a0512201c4830956100a26ec233080513360d3843a891b092437a84fe88fb0dac42d834e833706640cd882087eb2274500435386a60fd440b445587f61ffc08d87da86f300d40a942858e2a1b64100868c83fb0de414281fd040e1762086c455088a04343d54455822211121a9c3f506a511163e7880502161fd211dc23b0bc2)))) (q (q (ReplayFast.packedGroup 6 0xc48940e38006257206fc003144d036e001817c815f000c18f406780062732027c00306450106001890e806f000c4984035800605fa014c003125d009e0018540804b000c4264023800600da004c8751129001e08b87e2800b040c3db40038006001c02081a30012008c01280030082001c242802701ea0f44002824b03be00d444d84450502186a013c009081600a409880270aa900a600380410012102c1c1402780120544003802908ba010420581890006121418b81310b92009c44b83cd0b6626c41158350804f0014004840b000e169c461850f0a920dac2b44005800e0014004840b114607e406f4005800a001c004840b091e15fa002c003000e00242058005000e00242058189004e123c2e4402780060104003848501ea0f4401280b1004e1fbc0b38567000e09443cb85450a020eaa020c007091e0624004840b0b920104162800700520e7c28483c10aaa013c1c0898501b2162c12587970a9212fc07380c7000e047c05883e30271013e00381890012102c2e484210b720c4c16380e68083001c001848501f20d2a014c0090816000c0038005891e16fa001c0050262000c004800701c623e42e2818906920e642e485b9031e116c18a802907220c242d98067046615a2014c029004e210c41583ef108d001629880038262002400188f902a215540a4800703120d242e4845b000a0ee40bd85b3018e04842b440058726001c24280e3060a0f4c0c7889707ce141c1144003815e031c1c98009000e121447c81890006036406880571146013c088824b091e17242ae87970a862164315857e8007001c24288f901c6000c18480af07a603d424780c70726002400385550b66034406785c50b160af42b4823308860792001c34901c6053401a830f05e202bc00183c7000a0ee406d88730012083c23a88f911c201044bc8510815f05ec09f804f069202ba0bdc0e3006a0ee44a5830e815f001c004840b0046009424280af112e0f4a09fc0070046009409f83c7077a08ac47c81310b6617140ad83490a1e063c45785b88263123c003404f8012001c247817a801300244568007001204c41c783870362013c2c981af049e15920d8c5770af615e42be83f3047a1582098c131000d06be003838f070e163c1f9859683470e7c1cc85bc831300a41fc414d806a10c41874131809e121423f82ca809f124c0034009835e001e00480e3006a001c02788ad02620c3c511853a82630a5c004404f800e0024071804f06de0532027c0090b8e22b42e6834906fa03e444b85a8800f002401a8029009e22b400385cd0b8e0d241fc88c90702170407c8a1312f604c409cc029004e00943f687f707de1ff2098c0b1118d03e60718035061e016650d83d506fd001e45680290046009421980070b9217143e98139052a0e042d985bf0aaa0a7c3fb80b10afd001e21988ad01c60c1401a802700460094003830f078a0f2c51185bd0aa6170c14283a10ace15f411881670162161c44d891f0f461f7426b80f9093e0f9a003c0e306120e2c24a81891392253c1bf8139086600a4011802511321414003813100b20ca42a68595053e1f443fb80ff1031062614282590692070a027c1890012071445680e3006a013c0d182cd05760c3c1e283cb0361013e45680e3052e013c22b826303b615c20e2c8ad05f617342ce845703b615d20c4c00901c60c140c4814d057622b42e683490b820b3c274418981c6013c0c441b18b7e155416184e8809f0b3401a830f10920bc4027418981c60c1401a81a3052e0c3c1e2818903c5068e14b88ad0b4d062618b833108ee10cc1a68189112e0f2c2d2854f04c608c4230858506ae15e20c4c895066210cc1a68345079e0ea412c8328829b0c1401485a907121734184834907f223242da83a90b81016612385b28013038c1468009009f11c401a842f113210ec13f818903610026004829911960b340718407034600d40148027004600942dd85cd05f60dec1fc83090b3a172c2da83b50ad6291c3f687bf00b60164027897b094e0544262814d1011068e07180091319001e002800703b607120bdc40b0aa9038e0bd889901c6068c011802907ae16d20d1c48f01c600a401188f907ae16ca073c40b0afd038e0bd80e3034607f407382050b35039e44c80350052008c012848108fe0e1c07480e7027e1d94364897a840b226417541a382f6038c0fe840b0afe102c2b481a30052059c1fc85c8834700a40138023034507f60fe840b0ad215fc1268241040908ce1298249040907f61198899069e07f42b2824f0aed07f61a7823d084607f21a7c56b0b3a08d42c042338ad2166c11a857e83fb15942b582330ac5038e0bd834f091e22641b3846708ee0b7401a8029004a25ec2b581fd02a207e402385c713ba27b42c680e307260af42af80c702ea0fe41aa841b10fe172a1a7c17b113200a4013802307f2231402d848f069e291c3de436788ee1254165434f8ad609342c0417b945605ea194c4950b3105ee0bd848f02f628f413f843e840b162c0fc855482f705ec5158205081617342b486dd0aba05c4205856900520fe42e483a30652069c21f43298456116c29781670afd081651588f905d6166a0bdc22b02f60ca41028a2b0b690d1644a83cf092a09642c84247892a1642102c02907f216c43cb85431112091c456847f040a) (q (ReplayFast.packedGroup 6 0x5ec00480d9013611d4217889903d607b41928293082d00260dd8475001200dc0dd899f005101be0bd806f085e018421c406f80de021c075406f80c2267c164887680db115438a406983361f040ca87c280cb0f34104889880c306ec23a80610242008c18581db08a6286443b81f5089e0994244835f10ea0822031c89504c901860678061004602240a780ea80c302ac057834a80bf017c456806080bf037c102805f090a17c423f848113be0e1c2f185db0be601c416940618bea123c02fc0df0bed01761898519053e13da026c2e305be1f22025c1130236047408a879e80930cb4216404581b2036a021c0cf01e100f651c8a3b0e8900ee0f187270e8a1af433888830e8100e646b8493067100ce0348431009500be414882f032e1f3a015c3a710d500860e58a4e803f051c0e9400388e6000a00ec47300c9006e16b826c803306ac1ff400f820a0132005c2d7011209b4021400180c600ac005801900021dd400789151335002e00c80010eea00843c3800f0ee600ac00d8779001625c409288ef05aa1dec097878d01961e3a00cc02b00021dd40108787001e1dcc00d877900c61ddc0498019003e0fb41f583e905ba0be43c78333054e13b42518499097200ec279877b01ea2412000c0210f0e003c3b9801b0ef2018c3bb80930032007c1f683eb00721264276800105ba00ba000c3eb07da006c3bc80630eee024c00c801f001e1dcc01c8499096a12b424b80210f0e002c019800109e602cc3c9829d09360594485877e800300ac00d87790032018c3bb8093001e1dcc00f83eb07da00e400084a9003a1df4054897080670fac1f6801b0ef2018c3bb80930032007c00787730072126427680210f0e00be01e87908043003c3b9801b0ef2018c3bb8093003200ac00f83ed07d60a2c25d878f00420ab4198802f0eea00e408c88b6805f00cc145800f0ee600ac25d878f00420ab419889a10f1a006c3bc8083061e0b3401780f5021e0fd43bd4033801e1dcc015828b09761e3c010877100da01dc037830f0f061dd41688049082900be031877700361de427984b507b2129c3be8987024a1dea010c01b0ef2018c3bb8093003200ac00f82dd05ee1dd4037803902320082007c01b0ef2018c3bb80930056002c3b8800f064e00cc19886ff05ba029c258879109d600f40178786807b0fac1f482b7054500ce00783270056022400d877900c61ddc049800b07d60fa437f82dd014e12c427582a7075e1e1a007c02b080e003c16b8991051a1dc4136898e805f022416b890905ea0bbc4c78042803300ac00c8773005b0224011402b805600bc3be402b8f1600b43bd81170ee6006401d802b0eea00c603f80228057006c3bc8097021600aa016c0e10f160f843c6402b80e6006c3bc801f00160fb41f58499004212d416e82e1016a1e1c198890880430fb41f5805e803b006c3bc80f701fe040c3bd8775134a1e3a00dc791003a02f42288777003600b43c180310f1601ec0b68020803b00ac00e877a805703d4018878b005a1e0c1f58137014204d441a81330f1e25143c283310eea1e1c0cc82a1095e230200ec01d0efa00c43c58033007a00aa019c01d0efa00c43c5803300571dd409d802a806700c43c5802d0f06002c1ee805d0f1e04f43c2401d81ea00c43c5802d0f060fb41f583e9024604ac09681290ef61e143c78775056a066400e803d0f0e01844a284ad0122026424c801b0eed00c601888bb0ef900c63b880a3005a1e0c03c80f5006225fc41a834b0eee1dec193804480630d041ef878e805b00b447e878b01161df43b883dd0f1e0d04052402d811e23f2010c3430f0e0084005802d056e00ca017c3e50f1500b61f583e906620d0c3c382b7054900ae1ee878e8017002c3be80c30ef203143bb8771065e02ea005c00b02461de406080dd0eed002e3bd80630eee03043bc8095005a00ac1f683eb03fa1dcc042802f0a46125c01e87750252002a017c791006200bc1f483fc83fb1dec03187770f220254016802b006200bc1f683eb07d200ec24c852507f9018e3b889b28017018c00580b880e301c40fe8237047208920fec07103fa081611185f683fb09441268a4280e3086c1108071048507e6222811383f2044c08787a683f31ebc08c87de83cb14b4281400386360da400141cb8a3614620e2c9390b11070e06f86630386123c33041c381be198c20584930cbd06c602b81af8046213c071419d92660d5415d805a83231404261405b80b61be42058731091e037c399417d81a205f202dc6f30e5e1ae4231866d046a059c0d8842f04d2064439281c303c60f2444c85f904ba016c0d782150d2e233426a843b098e069c0ce41c388c608d40b38a4f053e0aac28f85210dc622a425084d909560bb446686430bf21a5c12d821083231bcc39786b908c619b411a81b1084a0f2c0e186e3092a1cc410a84810d2e08640da81910c85070e0d8826903be29420e0c21301cd06c62498732835f1254398419f87f20cfc1a5418f831e102c38680df033d068e2178872833f124c3ad418f81be1d6c24787588007000c22441898006072a0bfc003033d05f60018256802b000c00a417b800622c200bc003002d0536001827c8293000c1cb413f8006287a09cc003050504c600181c08243000c4534117800625aa088c003135503e6001827281cf) (ReplayFast.packedGroup 6 0x9640f3400b8122002c022409181be02420d7c20f035d08060fc82010a2a09ca100c49503f507fe164890083f707ec0fc821883f7124c28a813a83f305ec12a820f13d507d61db83fa80bb0e7402e411b80f6257a002c11b000900d610b803481df03d407740f181b208ba029c0d1070203c4029802283bf11740db840083a3015c419411f84a2047c26084bd080a26b20e4c0cd090d06ae22e8220813f034404f89fc8017017c247800a834b0e2c311419782a209540c3c17b0511061601e8493036505b602f80d1022900a60e8802882bb182c1bd80448183030431982010c4905560f680c103fe0432087c63d0c01039e097819102760d9409a40b5891e0722046c08d0045026624a849303f5011606f8196805f00bc1388045005e09bc405404584d600be017804504ee20b2022c279005f203413a880e8017039c05a824f005e08ac06f819703ea117c0fc842902e20114243854700160a4c297404581be099c0cb8393008a0922005c0e7016a00bc0fc817102f608ac00581850a3a131c06f819703f210a40fa846911a205b404c88d507d205740d2820505ca1032005c51d098e039c05a802f021e07e40b880df032e10a40fa846f02f6093c0e3822b08d20004468843f02da026446a800b02aa05740d282050f2a0b940c3853481cf039c1a48751005e08ac0fa810f01be065c0d582d303be05ec1338517041a258c21f40e782f623440b6802f01be085414a80e713ca09fa14ac0df032e08ac1cf87970a8622242a384f911e614640ef82050a2e099a127c02f01be2142087c1db021d00be0ed810f02f606c410a80df032e0e7c0fa81b503f2093c22f8429090e1514269843f0046199c0c6830b02c60f54017429382c60fdc04c424f83ea037c0cb824f03f1081610280df091e181a014c7a9005108be1c0822e83e303640f840ed81fe03b20d6c1ad11710a3648483f8804f221c06b80268517084c004428582f610ea067c0df0dd2123c067428387f20d2448440ad815a045a08cc8950cb1001608c800480e3025409280c10166220c05d403b80e200ea036c07100d900e6038803883cb01c40f2401380e2004a13fc07106c509f603882fc84e701c418e426d80e2138a134c07109fd098e03888be803f01c400f425d80e20c0a0a0c071028106ce03881b284b701c4259403d80e200f212cc07106e907ee03881fa819b01c4066425780e21cb2126c0710c41092603888ec848f01c4471424380e223aa120c07111cd08f603888b4847301c43c4423580e218fa119c0710e0108c603886d0845301c435a422580e21ac2111c0710d99088603886ca843b01c433d421b80e219f210cc0710cd10856038860c842301c433c420980e21baa103c0710e950816038860483fb01c434f41f980e217520fac0710bc907b603886ee83d701c434441df80e218420ebc0710de1074e0388762839701c43b441bb80e21d820d5c0710c11066e0388676833301c438f419780e2185a0cac0710d81064603886d482db01c430a416b80e21b7a0b2c0710ea5051e0388708827b01c433a413b80e219fa09cc0710ecd04de0388714826b01c437b412f80e21dba096c0710e4504ae0388754825301c43a2412580e21942091c0710e9d045e038876c822b01c438d411380e21a02087c0710bb9043603886a4821701c4353410580e2189a081c0710d510406038869281ff01c41c840f780e219c2073c0710bf90376038873c81b701c435e40d580e21a6a067c0710dcd032e0388740818b01c430e40c380e2192a060c0710c9102ee0388646816b01c42e840b380e21932054c0710d89029e0388710814b01c435140a180e21bb204dc5df0416174a04cc071136d025e15e89250a7a14dc22382fe812b01c4316848f01be18ba049c071092a0872048c071092a124c30b40719196277c038408b883a0cda044c1910a89021e06c823a80ff144c38b40798202139203bc3d3096e20fa026c8dd009a1f2c1738838806b039c4eb80d906b600d2018c0df00ee00c424a848f0d6e05bc3ea872080ef00c4247849503be081c101815f0c8100c60bd88d1091e00c403b81db03be05ec0ba807900fe08ac12086d302a20fa4212828913ba186404380850d7d021e1be89250a7a1abc09c86c280ff076c247803100ee01e40ef863702ea2814452853f00fe1f5404386bf08320df44294087810e0dc41bd86cf14361b1a043c17b124a2244317407f83be123c0ed8637006201dc50288a50a7e01e40bd807f0916249420c864f11221d0a03fc37d06e20dec3a1876b14361d7a03cc48f0d061f54355407783be076c31b817b02ea11dc0fb82010c52291420488d10d5600641f4842502ce118c06a805503ae10c434e84d50d5e1a82018c1df04ce01e401881f7035d00c603c869103be099c03f817b00ee0a240b58031055102160a6843e80ef01e40bd80770d22077c133848f087e10ec50c890b086223bc02b8527005e133c31e85de80ff01e403dc17b11a101e60ee807783b61a4424a848f0d6e242c23781b908ce0fdc39083e902ce118c3ea847909a20c444b7407381a22612038c86308fe0e3426e4069836e1272017c069005d001e08681f9000e1eca037c3e90f8d0026030843f00de02ac0dd806100120b240fa40098012033c0bd80610592099443b4029908a0f9440f400980de))) (q (ReplayFast.packedGroup 6 0x37c00f404f81be0f52026c0df04cd012e06f866a808f037c1e6404381be0f4a01ec0df0dc100e606f81ba8053037c0c8401581be04ea007c0df0271003606f81348013037c097400581be04aa001c003051a037c006800300c2196404682b301be097c116883b0102010a001c00d00060d2402b80ff000a01540a483fe800b037c046805703ba00240068003069203fc002825f045a046c007801510da00a416a86b3009a0264385848f028d00a606f8005011a0034001834901fe015c0ee800904be003c05b846f026601f40254015855e0d1a007c33d008e24b4186843e801b00144a389c701a2005414c400781be097a002c00f050e037c001800f01c20014074800d000e21a40f9801181be0982007c005001a037c000843f0d0a041c30d400d88de028a002c003000a254402b82d9001a114442b80ea801b037c477895101960002002c95111de0014001834b01be0e0401c400381be003c001808d005223bc0068005002227e4478803980c20982008c34b001b11bc0468029001e23bc00083490146037c301803912c201fa001c0df001e000400183a5074e0eb424a812a8007003c01e804f001a00442488003017e017c03a806a80bf037c00080f1050e098411d805e8007037c43c8087000501ae06f806b000202fc03b837b091e1fec38b80b10d6d01de06f8137028e04b41a9822880eb037c02780110002052c2498495032203f400180bf02720a1c4ad400381be0c8443c800301b2004c13081d0807b003c01e80df069201fc03a80770476026c0ee4075889e04fa01ec0df08de003c4c0800100ea0f8404184930126125401e813902560a441d4812e8107037c05681b3091e0a44036825b05661fe203ac00f121201d203fc0df00d605041b6809280eb000403a814b050e207a017c085011a0484014400f801e0534017400f801e00be0888028801f037c007894701ea258c187814f011e0d2408c8185103e1e6c4188279005e077203ac0df07f2210c021c07f091e096a017c327038e02ac03a87d8801f037c06d825701ba258c187814f011e020c0e78043001e1c1412f802e801f037c40f879b10621f5c41b8183001e097c41f40dd811a00a206dc9d50695035606f837d124a14f4265841b092a123c505870a813b037c24a848f0c81014e10f809d02a2014a04ec0df02f6087c046833a81230a14218817b087e1bfc46882af081e0d240d8809d00ae0a0407580f3029a03b4068835d0121032606f80010016032423e40d381a20f040c440af8292234201bc213015e00da067c167119902be1458127015d03060b98175018901960aa80c10416080c34340058002019400240c38486063c085811703a6075c0618459049a077a05cc2db003902d6505820680d702d405384930375017602e813680cb223407d406180c200cc05c406381be0f42030c06100ca018c0328061017a00040358005050e254421f406b80c202f4032806b000d018603081dc817310c446a8957087102b60568371025900ce06f8033135e0772019c1ef02620f4c0bc8217035a034c05c8153000205e410b81ad0066032e1328004812f08040e1403b84ae067200ec01d0076037c094401d892a037c01d8703003a000404b81f9019d025e01d8096803b007406f803b019e025e0188672803b00ec04b80cb14521cfc10780d9060200740ed8160819700ec06f8702812f032c01d809701aa1c0c31c842f0346225421d843905e2267206ac34d08ea03d401d8a29024a083c322817b02f2034c05c820d04b200fc23d80e50c35032e01d86731452199204bc3710736037c01d870302f6076c34e809711aa1ca2030c1ff0426018202dc43113dd00ee24784930466076c06a823301b6057422f803b01ba0e6402d820f032e000407b888f0a8a134c466816302ce0fdc065405b81b60574169805b02860d240f1414382ba056c2778399038e117c18b890d01961e5c2a284d30285057608e8245019d00ee119848502f6076c14288d1087e235437f803b0aae2444225414381aa06d4067824501ee059c3334125850206ba08ec20f011a08ac0c3400b80020924005410f812a09440924109821a0a7c0814107800209944d1800481fb08fc11b81908137084c01b405187f20bcc21f404b93a61562002c0050135011609b8199028e146411940078002014415f8006800b011400287a7020e1f9a003c04b000d026e04d8358806711d401940f981ea043c1ea805f013721040ea405f81ea0f54087835880a303f40a18000808b0014084811d0f41002e1cd81168003037c117821500be000400582550bda0076106802d0db9002e00582150bbe174c04d80510c16057447d853709b6007400582150136174c0ae860b11f614f4265841b00be17fc14284311416081200ec2150ba6017c00e80f9086a17b4063804480a3002c10a805f02fe093c2f6400180be000410f8001001608543098371045e177c2f381b508ae174c492805100ae183a000c00b042a184c11785df04d6174c04d80010bae017c0bd800b06e2249429e841b02e216dc46a820484d7085412a85ed00be05ec21f805f005a083212cc43d07a5095610a800b049f00c42eb422f83b6017a10ac48f0015024618d89e680bf024402f41e781b20ac2012c0d908e60e1421a802506ed01160b98044836f0b144c24045836e) (q (ReplayFast.packedGroup 6 0x354030809d0062007c01e4007800a00040038009092a123c03e800c801700040048005092a123c003802500190026000801b0006001c1de834b0002006c00480078036001424780010016012c00080b100160014018803d006e001a006c03d0062012a005c4950009001e0ee8001800200541a54001800e00041a4808d02f6038c011827b031a27e4185814500e6011a003c32b011a038c01681a880030cac1a4808d08de05ec0028001014610fc0038041041e018c0c6847a800f01340bd843f08de028c0008349011a008c0c6830b01010016008800f001a001400e838b02f623640038043005d00160098005001e0004006807502b6143c008846f000e002c1b782270e9214ac06383490146018c0f6808d0c36083c3f0803f0092023a008c00d0032083c10f81f70022003c0008007002e024404340198022001c007800b000200340bd80050026005c08e812502b6143c042803a802f0004002827d0032005c0f5865501490066002827d044a19540544017800a000413e845f05a606d405080c90335004e0088007001e002c000810b000a088c128845f043a24fc2a284d3119a058c0b383f70395003e00681db001a005c0028007001e091c0fc80cd0132056c2878019002607f408981eb138a24dc052854310b2024c048829700ca089c00e4013801a026400c8017000a056c454800f019a001c123817b087e0244468830500260084055801d05a60a5c12e4021800a056c273841d06de089c05a4019801e00340bd821f00321bfc21f4017800a001c0078247001a07e409181d7084e0044085822308be091449b854509a601ec10e80cf0395003e007800c8023076c006c007001a006c00b400d801a01540138007000a004408a810104520b4c010400d80be001c19880b10172001c0028057000e00142498115000a001c249839f08ba23cc18b850d0a16140419a829b07f20664006803303f6022c11a4027811a0a2c002849308060014003811502b6143c00d80b1028e2714010c349014d006e218813e802f010c001401189260012003c0050926001a004c3490006013c039841100b22652003c01106920024008817f02f6001c002846903b60434089805303d60e7c082824502e6005c141805903fa194c081801d084e01ba00bc005048a0d844a181b700a200040638103034207a2008c009000e00140088017048200140ed809b014a04340fe81130626109c3ce800103f207ac12289370a8a1404433890d0211005e004801583b60242008c00f0013001c080801100120d2c225885d077205f40de81bf01ae215c00b40098022029c004801d000e04040028003028e067c18382b90332116c02e817d000207d410c40118012001c080800506920e0409b81c1001a00440a38283008a13ec1d94011800e04041c081c102d60c6411481b9001a0d2409b800512ce06dc00080bd0022031c036811f07c61fca004c007020211cc0048319004e114a004c0070202019c0b5834d000a0024063816d074e08a41bc82188013029c003810100ce05ac1c280050f6a26a409b821905b60e4c0cf845d06d6051c0448198800f001c0e381dc800f001c0c081c700120364107830102c10026002800900020e9c0bd800704fa0054112844d114a152c3cb88d104610056002800104fa05ec0c081c7002a150c42c8953087e024446a88ef009a070c056804f0bdd005600280010056107c1424009800e0024007c431050900260fc81c7000a11a40048a1b070a215449182c10522097404f824101360c4404c81c908b207dc2a2854300d207141124009803a002404c80050746109c0fc8441044a117c49b854709f2256414d83f90b12003c04b400983f200140ca845f041209144a988a50a96072412081c70121001e0e3800700120244009c17b11a2235403880c4801f151426980ce8013071c10f801902ae006a003c007000a08d40698003028e0ef409b8229043202bc4418198800f001c004800500020e9c0e38007046a01fc009816b091a0182004c00102f6002400788d10165003e04a8001010600141d387970a8a134c06780c4801300141d381c700b61d4403d8099039200742a3854509f2134c004800f027a14640488210801f016c03d84f90012071c4748195036a076404882068013086c4748164800f001422f845b012a02bc1184005800e00d401c800f003a242c1fb8009005204fc21880150042001201cc46f06920a3c0ac81cd02c100d648583f7006a053421f80e303ba069c01b8076806b0b6c00282970072242c1fb80090052003c1ce807902ce0052003c00702be006c0ee401f806601fc01a83b0803705ec10f82850dba006c0c940078052104c0bc8177002a007c0af818b02d205bc0048167050a001c03588228163011c001407584a601d2056c20903fa113405d403b869a095c01d80c701fe03ba055c19504420af4174829b053e0fe4118409b88be06aa04cc11d003d024e11e80c103c1023e19681a480eb047412581c280bf04dc249800e80af089c03a811480ab015c249805e801b08e402a800c810f037c061405981be0162041c0df021d002e06f800a8103037c07c407f81be079a012c0df004901f606f81f080ef037c073407181be01c203ac0df012501ae06f81e480c3037c139405f81be09b202bc0df04d1015606f8262803f) (ReplayFast.packedGroup 0 0x14000801b0006123c24a8009009e002c00e80070992)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15004 : (runProg 6 (evenMask 217) (s15004,get4 s15004 0) p15004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h112 h114 h120 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u50 := (R u114 Z2560 114)
  have u116 := (R u124 (R u120 (R u114 Z2703 114) 120) 124)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u114 Z2780 114) 117) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u98 := (R (R (R (R u114 (R Z2607 u113 113) 114) u116 116) u118 118) u122 122)
  have u82 := (R (R (R (R u114 (R Z2608 u113 113) 114) u116 116) u118 118) u122 122)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u76 := (R u108 (R u92 (R u68 Z592 68) 92) 108)
  have u18 := (R u82 Z864 82)
  have u84 := (R u92 (R u82 (R u68 Z1010 68) 82) 92)
  have u28 := (R u92 Z1394 92)
  have u34 := (R u98 Z1712 98)
  have u100 := (R u108 (R u98 (R u68 Z1859 68) 98) 108)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s15004 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z7303,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1507,(R u53 Z2726 53),Z5003⟩,⟨(R u68 Z366 68),(R u92 Z1638 92),(R (R (R Z3206 u118 118) u122 122) u128 128),(R Z5325 u91 91)⟩,⟨Z711,Z2028,Z3719,Z5596⟩,⟨Z1076,(R u78 Z2381 78),(R Z4368 u91 91),Z6412⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z7575,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u78 Z1542 78),(R u53 Z2817 53),Z5074⟩,⟨(R u65 Z424 65),Z1787,Z3339,Z5372⟩,⟨Z729,(R u121 Z2126 121),Z3792,Z5646⟩,⟨Z1153,(R u48 Z2408 48),Z4480,Z6902⟩⟩,⟨⟨⟨(R u65 Z206 65),Z7820,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1564,(R u57 Z2920 57),Z5126⟩,⟨(R u4 Z548 4),(R u117 Z1905 117),Z3467,(R Z5462 u91 91)⟩,⟨Z753,(R u108 Z2222 108),Z3881,Z5700⟩,⟨(R u121 Z1279 121),Z2442,Z4620,Z6968⟩⟩,⟨⟨Z306,(R Z1602 u91 91),(R u57 Z3013 57),(R Z5233 u87 87)⟩,⟨(R u78 Z682 78),Z1984,Z3594,Z5520⟩,⟨(R (R u82 (R Z911 u66 66) 82) u84 84),Z2342,(R (R Z4196 u87 87) u91 91),Z5788⟩,⟨Z1469,(R u64 (R u48 Z2468 48) 64),(R Z4952 u91 91),Z7184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7419,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1515,(R u53 Z2732 53),Z5019⟩,⟨(R u68 Z373 68),(R Z1656 u128 128),(R (R Z3258 u123 123) u128 128),Z5338⟩,⟨Z715,(R u120 Z2059 120),Z3735,Z5606⟩,⟨(R u82 Z1103 82),Z2391,Z4404,Z6544⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z7602,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1548,(R u53 Z2821 53),Z5087⟩,⟨(R Z466 u14 14),Z1802,Z3375,Z5410⟩,⟨Z736,(R (R Z2157 u34 34) u44 44),Z3830,Z5662⟩,⟨Z1184,Z2412,Z4512,Z6913⟩⟩,⟨⟨(R u65 Z213 65),Z1568,(R u57 Z2927 57),Z5163⟩,⟨Z615,(R u117 Z1914 117),Z3542,(R Z5476 u91 91)⟩,⟨Z758,(R u124 (R u108 Z2271 108) 124),Z3885,Z5717⟩,⟨(R (R Z1310 u18 18) u28 28),Z2446,Z4704,Z7002⟩⟩,⟨⟨(R Z332 u87 87),Z1606,(R u57 (R u53 Z3116 53) 57),(R Z5245 u87 87)⟩,⟨(R u78 Z694 78),Z1998,Z3620,Z5531⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z2347,(R Z4248 u87 87),Z5830⟩,⟨Z1473,(R u57 (R u53 Z2518 53) 57),Z4966,Z7198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7447,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1531,(R u117 Z2744 117),Z5034⟩,⟨Z387,(R u65 Z1698 65),(R u64 Z3268 64),Z5347⟩,⟨Z719,Z2083,Z3741,Z5615⟩,⟨(R u82 Z1114 82),(R Z2395 u112 112),Z4428,(R Z6561 u116 116)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z7682,(R u4 Z156 4),(R u4 Z156 4)⟩,Z1556,(R u120 (R u117 Z2835 117) 120),Z5102⟩,⟨Z512,(R Z1815 u100 100),Z3412,(R Z5429 u91 91)⟩,⟨Z741,Z2189,Z3861,Z5670⟩,⟨(R (R Z1229 u84 84) u87 87),Z2417,Z4536,Z6928⟩⟩,⟨⟨(R u78 Z262 78),Z1572,(R u121 Z2944 121),Z5192⟩,⟨(R u78 Z629 78),(R u98 Z1951 98),Z3574,(R Z5501 u91 91)⟩,⟨(R u78 Z787 78),Z2316,Z4080,Z5731⟩,⟨(R u82 Z1319 82),(R Z2450 u112 112),Z4919,Z7018⟩⟩,⟨⟨(R u4 Z339 4),(R u64 Z1616 64),(R u121 (R u117 Z3142 117) 121),(R Z5256 u87 87)⟩,⟨(R u78 Z702 78),Z2005,Z3675,Z5564⟩,⟨(R u53 Z1027 53),(R u48 Z2351 48),Z4268,Z5914⟩,⟨Z1496,Z2639,Z4981,Z7254⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7470,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1535,(R u53 Z2761 53),(R (R Z5058 u87 87) u91 91)⟩,⟨(R u65 Z415 65),(R (R u98 (R Z1760 u66 66) 98) u100 100),Z3319,Z5354⟩,⟨Z723,(R u121 Z2115 121),Z3763,Z5627⟩,⟨Z1137,(R u48 Z2404 48),Z4452,Z6865⟩⟩,⟨⟨⟨(R u1 Z176 1),Z7776,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1560,(R (R u120 (R (R Z2906 u116 116) u118 118) 120) u128 128),Z5115⟩,⟨(R (R Z540 u76 76) u91 91),(R u53 Z1874 53),Z3430,(R Z5444 u91 91)⟩,⟨Z746,(R u108 Z2216 108),Z3875,Z5678⟩,⟨(R u57 Z1248 57),Z2438,Z4584,Z6942⟩⟩,⟨⟨Z291,Z1589,(R u57 Z2956 57),(R (R Z5209 u87 87) u91 91)⟩,⟨(R u78 Z635 78),Z1965,Z3579,Z5512⟩,⟨(R u82 (R u65 Z845 65) 82),Z2321,Z4136,Z5766⟩,⟨Z1367,(R u48 Z2458 48),Z4938,Z7167⟩⟩,⟨⟨(R u4 Z351 4),(R u64 Z1626 64),(R u64 Z3171 64),(R Z5283 u87 87)⟩,⟨Z707,Z2012,Z3684,Z5588⟩,⟨(R u117 Z1058 117),(R u48 Z2359 48),(R Z4324 u91 91),Z6193⟩,⟨Z1501,(R (R (R Z2663 u113 113) u116 116) u123 123),Z4992,Z7275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z7304,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1509,(R u53 Z2728 53),Z5004⟩,⟨(R u68 Z367 68),(R u92 Z1643 92),(R (R Z3208 u118 118) u128 128),(R Z5326 u91 91)⟩,⟨Z712,Z2029,Z3721,Z5597⟩,⟨Z1090,Z2382,Z4372,Z6453⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z7588,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u78 Z1543 78),(R u53 Z2818 53),Z5075⟩,⟨(R u65 Z427 65),Z1788,Z3351,Z5380⟩,⟨Z732,(R u121 Z2128 121),Z3793,Z5652⟩,⟨Z1154,(R u48 Z2409 48),Z4484,Z6904⟩⟩,⟨⟨⟨(R u65 Z207 65),Z7827,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1565,(R u57 Z2921 57),Z5128⟩,⟨(R u4 Z551 4),(R u117 Z1909 117),Z3469,(R Z5463 u91 91)⟩,⟨Z754,(R u108 Z2224 108),Z3882,Z5701⟩,⟨(R u121 Z1280 121),Z2443,Z4632,Z6979⟩⟩,⟨⟨(R Z328 u87 87),(R Z1603 u87 87),(R u57 Z3014 57),(R Z5234 u87 87)⟩,⟨(R u78 Z686 78),Z1986,Z3595,Z5522⟩,⟨Z917,Z2344,(R Z4200 u87 87),Z5794⟩,⟨Z1470,(R u64 (R u48 Z2470 48) 64),(R Z4953 u91 91),Z7185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7424,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1518,(R u53 Z2735 53),Z5020⟩,⟨(R u68 Z377 68),(R u98 (R u65 Z1689 65) 98),(R (R Z3259 u123 123) u128 128),Z5339⟩,⟨Z716,(R u120 Z2066 120),Z3737,Z5607⟩,⟨(R u82 Z1107 82),(R u78 Z2392 78),Z4416,Z6545⟩⟩,⟨⟨⟨(R u4 Z145 4),Z7627,(R u4 Z145 4),(R u4 Z145 4)⟩,Z1553,(R u53 Z2822 53),(R Z5088 u91 91)⟩,⟨(R u78 Z485 78),Z1808,Z3382,Z5411⟩,⟨Z737,(R u108 (R u98 Z2173 98) 108),Z3835,Z5663⟩,⟨(R u120 Z1223 120),Z2414,Z4516,Z6914⟩⟩,⟨⟨(R u65 Z214 65),Z1569,(R u57 Z2928 57),Z5170⟩,⟨(R Z621 u14 14),(R u117 Z1917 117),Z3543,(R Z5479 u91 91)⟩,⟨(R u48 Z768 48),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z3886,Z5723⟩,⟨(R u92 Z1315 92),Z2447,Z4708,Z7003⟩⟩,⟨⟨(R Z333 u87 87),(R u64 Z1610 64),(R u57 (R u53 Z3122 53) 57),(R Z5246 u87 87)⟩,⟨(R u78 Z699 78),Z2001,Z3642,Z5540⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z2348,(R Z4252 u87 87),Z5831⟩,⟨Z1485,(R u57 (R u53 Z2524 53) 57),Z4977,Z7199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7450,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u78 Z1532 78),(R u117 Z2745 117),Z5035⟩,⟨(R u1 Z389 1),(R u65 Z1703 65),(R u64 (R u48 Z3274 48) 64),Z5350⟩,⟨Z720,(R u57 Z2086 57),Z3758,Z5616⟩,⟨(R Z1126 u118 118),Z2401,Z4432,(R Z6564 u116 116)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z7738,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1557,(R u117 Z2843 117),Z5106⟩,⟨Z514,(R Z1816 u100 100),Z3413,(R Z5430 u91 91)⟩,⟨Z742,Z2207,Z3866,Z5671⟩,⟨Z1235,Z2418,Z4548,Z6929⟩⟩,⟨⟨(R u78 Z268 78),Z1573,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R Z5194 u87 87)⟩,⟨(R u78 Z631 78),Z1952,Z3575,(R Z5502 u91 91)⟩,⟨(R (R Z809 u76 76) u112 112),Z2318,Z4092,Z5745⟩,⟨(R u92 (R u82 Z1325 82) 92),(R Z2451 u112 112),Z4920,Z7023⟩⟩,⟨⟨(R u4 Z341 4),Z1620,(R u121 (R u117 Z3148 117) 121),(R Z5257 u87 87)⟩,⟨(R u78 Z704 78),Z2008,Z3677,Z5579⟩,⟨(R u53 Z1032 53),Z2353,Z4308,Z5989⟩,⟨Z1497,Z2658,Z4983,Z7261⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7475,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u78 Z1536 78),(R u53 Z2762 53),(R Z5059 u87 87)⟩,⟨(R u65 Z418 65),Z1765,Z3321,Z5361⟩,⟨Z724,(R u121 Z2121 121),Z3787,Z5630⟩,⟨Z1146,(R u48 Z2405 48),Z4464,Z6878⟩⟩,⟨⟨⟨(R u1 Z180 1),Z7779,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1561,(R (R u120 (R (R Z2907 u116 116) u118 118) 120) u128 128),Z5119⟩,⟨(R (R Z543 u76 76) u91 91),(R u53 Z1879 53),Z3445,(R Z5445 u91 91)⟩,⟨Z749,(R u108 Z2217 108),Z3876,Z5679⟩,⟨(R u121 Z1268 121),Z2439,Z4588,Z6943⟩⟩,⟨⟨Z301,Z1595,(R u57 Z3010 57),(R (R Z5220 u87 87) u91 91)⟩,⟨Z651,(R Z1974 u118 118),Z3589,Z5513⟩,⟨(R u65 Z849 65),Z2323,Z4140,Z5767⟩,⟨(R u124 (R u92 Z1433 92) 124),(R u64 (R u48 Z2462 48) 64),Z4939,Z7173⟩⟩,⟨⟨(R u4 Z353 4),(R u92 Z1633 92),(R u64 Z3174 64),(R Z5290 u87 87)⟩,⟨Z708,Z2025,Z3686,Z5589⟩,⟨(R u117 Z1059 117),(R u48 Z2360 48),(R Z4332 u91 91),Z6253⟩,⟨Z1502,(R (R Z2665 u113 113) u123 123),Z4993,Z7287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z7367,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1511,(R u53 Z2729 53),Z5010⟩,⟨(R u68 Z371 68),Z1646,Z3211,Z5327⟩,⟨Z713,Z2030,Z3722,Z5600⟩,⟨Z1091,(R u78 Z2383 78),Z4376,Z6533⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7598,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u78 Z1545 78),(R u53 Z2819 53),Z5079⟩,⟨(R u65 Z428 65),Z1789,Z3359,Z5388⟩,⟨Z733,Z2131,Z3794,Z5653⟩,⟨Z1155,(R u48 Z2410 48),Z4496,Z6907⟩⟩,⟨⟨⟨(R u65 Z208 65),Z7837,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1566,(R u57 Z2922 57),Z5137⟩,⟨(R u4 Z557 4),(R u117 Z1911 117),Z3470,(R Z5471 u91 91)⟩,⟨Z755,Z2233,Z3883,Z5707⟩,⟨(R Z1282 u91 91),Z2444,Z4644,Z6992⟩⟩,⟨⟨Z329,(R (R Z1604 u87 87) u91 91),(R u57 Z3015 57),(R Z5235 u87 87)⟩,⟨(R u78 Z687 78),Z1990,Z3596,Z5523⟩,⟨Z922,Z2345,(R Z4204 u87 87),Z5795⟩,⟨Z1471,(R u64 (R u48 Z2474 48) 64),(R Z4964 u91 91),Z7192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7425,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1528,(R u53 Z2736 53),Z5027⟩,⟨(R u68 Z378 68),(R u98 (R u65 Z1692 65) 98),(R (R Z3260 u123 123) u128 128),Z5343⟩,⟨Z717,(R u120 Z2072 120),Z3738,Z5609⟩,⟨(R u82 Z1108 82),(R u78 Z2393 78),Z4420,Z6553⟩⟩,⟨⟨⟨(R u4 Z149 4),Z7643,(R u4 Z149 4),(R u4 Z149 4)⟩,Z1554,(R u120 (R u117 Z2833 117) 120),(R Z5100 u91 91)⟩,⟨(R (R Z490 u66 66) u76 76),(R Z1813 u100 100),Z3384,Z5417⟩,⟨Z738,(R u108 Z2175 108),Z3837,Z5664⟩,⟨(R u120 Z1224 120),Z2415,Z4520,Z6917⟩⟩,⟨⟨(R Z249 u14 14),Z1570,(R u57 Z2929 57),Z5185⟩,⟨(R u78 Z626 78),Z1924,Z3563,(R Z5486 u91 91)⟩,⟨(R Z779 u14 14),Z2295,Z4072,Z5724⟩,⟨(R u92 (R u82 Z1316 82) 92),(R Z2448 u112 112),Z4732,Z7005⟩⟩,⟨⟨Z334,Z1614,(R u57 (R u53 Z3123 53) 57),(R Z5248 u87 87)⟩,⟨(R u78 Z700 78),Z2003,Z3644,Z5549⟩,⟨(R u4 Z989 4),(R u48 Z2349 48),Z4260,Z5837⟩,⟨Z1487,(R u57 (R u53 Z2525 53) 57),Z4978,Z7223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7457,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1533,(R u117 Z2751 117),Z5049⟩,⟨(R u1 Z392 1),(R u98 Z1743 98),(R u64 (R u48 Z3280 48) 64),Z5351⟩,⟨Z721,(R u57 Z2089 57),Z3761,Z5623⟩,⟨Z1134,(R u48 Z2402 48),Z4436,Z6808⟩⟩,⟨⟨⟨(R u68 Z160 68),Z7756,(R u68 Z160 68),(R u68 Z160 68)⟩,Z1558,(R u117 Z2846 117),Z5113⟩,⟨Z515,(R u4 Z1825 4),Z3424,(R Z5441 u91 91)⟩,⟨Z743,(R Z2210 u44 44),Z3868,Z5672⟩,⟨(R u57 Z1239 57),Z2420,Z4552,Z6936⟩⟩,⟨⟨(R u78 Z274 78),Z1582,(R u57 Z2952 57),(R Z5207 u87 87)⟩,⟨(R u78 Z632 78),(R u98 Z1961 98),Z3577,(R Z5508 u91 91)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2319,Z4116,Z5752⟩,⟨(R u92 (R u82 Z1328 82) 92),(R Z2452 u112 112),(R Z4935 u87 87),Z7024⟩⟩,⟨⟨(R u4 Z345 4),(R u64 Z1621 64),(R u121 (R u117 Z3149 117) 121),(R Z5266 u87 87)⟩,⟨Z705,Z2009,Z3682,Z5580⟩,⟨(R u53 Z1038 53),Z2354,Z4312,Z6061⟩,⟨Z1498,(R (R (R Z2660 u113 113) u116 116) u123 123),Z4989,Z7262⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7476,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u78 Z1538 78),(R u53 Z2763 53),(R Z5071 u87 87)⟩,⟨(R u65 Z421 65),Z1770,Z3331,Z5362⟩,⟨Z725,(R u121 Z2123 121),Z3789,Z5631⟩,⟨Z1150,(R u48 Z2406 48),Z4468,(R Z6879 u116 116)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z7784,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1562,(R (R u120 (R Z2909 u118 118) 120) u128 128),Z5122⟩,⟨(R (R Z544 u76 76) u91 91),(R u53 Z1885 53),Z3462,(R Z5452 u91 91)⟩,⟨Z750,(R u108 Z2219 108),Z3877,Z5685⟩,⟨(R u121 Z1270 121),Z2440,Z4592,Z6962⟩⟩,⟨⟨Z302,(R (R Z1600 u87 87) u91 91),(R u57 Z3011 57),(R (R Z5221 u87 87) u91 91)⟩,⟨(R u78 Z679 78),Z1977,Z3591,Z5516⟩,⟨(R u114 (R u82 Z897 82) 114),Z2325,Z4184,Z5781⟩,⟨(R u92 (R (R (R Z1441 u76 76) u84 84) u91 91) 92),(R u48 Z2463 48),Z4950,Z7175⟩⟩,⟨⟨(R u68 Z361 68),Z1634,Z3183,(R Z5305 u87 87)⟩,⟨Z709,Z2026,Z3688,Z5590⟩,⟨(R u117 Z1067 117),(R u48 Z2362 48),(R Z4340 u91 91),Z6309⟩,⟨Z1504,(R (R Z2690 u50 50) u60 60),Z5000,(R Z7288 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z7392,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1513,(R u53 Z2731 53),Z5011⟩,⟨(R u68 Z372 68),(R u92 Z1649 92),Z3237,Z5331⟩,⟨Z714,(R u48 Z2032 48),Z3733,Z5603⟩,⟨Z1092,(R u78 Z2384 78),Z4392,Z6541⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z7599,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u78 Z1546 78),(R u53 Z2820 53),Z5086⟩,⟨(R Z462 u14 14),Z1791,Z3373,Z5395⟩,⟨Z734,Z2136,Z3806,Z5661⟩,⟨Z1182,(R u48 Z2411 48),Z4508,Z6908⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7849 u116 116),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1567,(R u57 Z2926 57),Z5146⟩,⟨Z599,(R u117 Z1913 117),Z3540,(R Z5472 u91 91)⟩,⟨Z756,(R Z2241 u123 123),Z3884,Z5715⟩,⟨Z1288,Z2445,Z4648,Z6998⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z1605 u87 87) u91 91),(R u57 (R u53 Z3110 53) 57),(R Z5242 u87 87)⟩,⟨(R u78 Z688 78),Z1995,Z3613,Z5530⟩,⟨Z935,Z2346,(R Z4224 u87 87),Z5816⟩,⟨Z1472,(R u48 (R Z2476 u44 44) 48),(R Z4965 u91 91),Z7193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7444,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u78 Z1529 78),(R u117 Z2743 117),Z5028⟩,⟨(R u68 Z379 68),(R u98 (R u65 Z1694 65) 98),(R u64 (R u48 Z3267 48) 64),Z5344⟩,⟨Z718,(R (R Z2078 u100 100) u112 112),Z3739,Z5612⟩,⟨(R u82 Z1113 82),(R u78 Z2394 78),Z4424,Z6557⟩⟩,⟨⟨⟨(R u4 Z155 4),Z7657,(R u4 Z155 4),(R u4 Z155 4)⟩,Z1555,(R u120 (R u117 Z2834 117) 120),(R Z5101 u91 91)⟩,⟨Z493,(R Z1814 u100 100),Z3390,(R Z5418 u91 91)⟩,⟨Z740,(R u108 (R u98 Z2177 98) 108),Z3854,Z5667⟩,⟨(R u120 Z1228 120),Z2416,Z4524,Z6923⟩⟩,⟨⟨(R Z250 u14 14),Z1571,(R u121 Z2941 121),Z5186⟩,⟨(R u78 Z628 78),(R Z1945 u34 34),Z3566,(R Z5487 u91 91)⟩,⟨(R u78 Z786 78),Z2299,Z4076,Z5730⟩,⟨(R u92 Z1317 92),(R Z2449 u112 112),Z4907,Z7006⟩⟩,⟨⟨(R u4 Z335 4),(R u64 Z1615 64),(R u121 (R u117 Z3136 117) 121),(R Z5249 u87 87)⟩,⟨(R u78 Z701 78),Z2004,Z3651,Z5557⟩,⟨Z1023,(R u48 Z2350 48),Z4264,Z5868⟩,⟨Z1495,Z2623,Z4980,Z7224⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z7458,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u78 Z1534 78),(R (R u117 (R Z2752 u113 113) 117) u118 118),Z5056⟩,⟨(R u1 Z398 1),(R u114 (R u98 Z1755 98) 114),Z3317,Z5353⟩,⟨Z722,(R u57 Z2095 57),Z3762,Z5624⟩,⟨Z1135,(R u48 Z2403 48),Z4440,Z6814⟩⟩,⟨⟨⟨(R (R (R (R u68 (R Z174 u66 66) 68) u76 76) u84 84) u100 100),Z7763,(R (R (R (R u68 (R Z174 u66 66) 68) u76 76) u84 84) u100 100),(R (R (R (R u68 (R Z174 u66 66) 68) u76 76) u84 84) u100 100)⟩,Z1559,(R u120 Z2895 120),Z5114⟩,⟨Z532,(R u4 Z1828 4),Z3425,(R Z5442 u91 91)⟩,⟨Z744,(R Z2212 u44 44),Z3873,Z5675⟩,⟨(R u57 Z1242 57),Z2421,Z4560,Z6937⟩⟩,⟨⟨(R Z277 u66 66),Z1583,(R u57 Z2953 57),(R (R Z5208 u87 87) u91 91)⟩,⟨(R u78 Z634 78),(R u98 Z1963 98),Z3578,Z5511⟩,⟨(R u82 (R u65 Z843 65) 82),Z2320,Z4120,Z5759⟩,⟨(R Z1363 u28 28),(R u64 (R u48 Z2457 48) 64),(R Z4936 u87 87),Z7031⟩⟩,⟨⟨(R u4 Z346 4),(R u64 Z1622 64),Z3158,(R Z5275 u87 87)⟩,⟨Z706,Z2010,Z3683,Z5586⟩,⟨(R u117 Z1056 117),Z2356,(R Z4320 u91 91),Z6129⟩,⟨Z1500,(R (R (R Z2661 u113 113) u116 116) u123 123),Z4990,Z7274⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z7483,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u78 Z1540 78),Z2806,(R Z5072 u87 87)⟩,⟨(R u65 Z422 65),Z1782,Z3337,Z5371⟩,⟨Z728,(R u121 Z2125 121),Z3791,Z5645⟩,⟨Z1151,(R u48 Z2407 48),Z4472,Z6901⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7791,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1563,(R (R u120 (R (R Z2911 u116 116) u118 118) 120) u128 128),Z5125⟩,⟨(R Z545 u91 91),(R u117 Z1900 117),Z3465,(R Z5453 u91 91)⟩,⟨Z752,(R u108 Z2220 108),Z3879,Z5686⟩,⟨(R u121 Z1271 121),Z2441,Z4616,Z6967⟩⟩,⟨⟨Z303,(R (R Z1601 u87 87) u91 91),(R u57 Z3012 57),(R Z5222 u87 87)⟩,⟨(R u78 Z681 78),Z1982,Z3593,Z5519⟩,⟨(R u114 (R u82 Z908 82) 114),Z2334,Z4188,Z5782⟩,⟨Z1447,(R u64 (R u48 Z2464 48) 64),Z4951,Z7179⟩⟩,⟨⟨(R u68 Z365 68),(R u92 Z1637 92),(R (R (R Z3205 u118 118) u122 122) u128 128),(R Z5312 u87 87)⟩,⟨Z710,Z2027,Z3710,Z5593⟩,⟨(R u117 Z1069 117),Z2379,(R Z4364 u91 91),Z6409⟩,⟨Z1505,(R u53 Z2725 53),Z5001,Z7298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15004 ok15004)
