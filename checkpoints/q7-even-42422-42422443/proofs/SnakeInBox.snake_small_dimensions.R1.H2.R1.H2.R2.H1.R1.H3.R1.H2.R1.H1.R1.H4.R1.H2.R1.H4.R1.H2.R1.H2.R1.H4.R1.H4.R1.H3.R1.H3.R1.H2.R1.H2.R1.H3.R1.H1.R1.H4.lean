import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s28947 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 9150611968144450551838) (lf 7046832169) (lf 7046832169)) (node (lf 51132458639373) (lf 140752723214348) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941731) (lf 8117360108436166410262) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 3539303) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 102266258800686) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080978823360086160) (lf 1022435873809694758) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057856721) (lf 7231871362397781671968) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5973155865) (lf 11543830572) (lf 5973155865) (lf 5973155865)) (node (lf 483373) (lf 963872580610506806) (lf 483373) (lf 483373)) (node (lf 104576584825607806998102042) (lf 8190993956846249820172) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781975) (lf 6789194543922755797030) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014032031895) (lf 1144027564110495822) (lf 105014032031895) (lf 105014032031895)) (node (lf 125907571876035) (lf 126457662455886) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132933) (lf 6789122473134578204686) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358969585) (lf 1153035866164822072) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 106663500660870) (lf 3260741) (lf 106663500660870) (lf 106663500660870)) (node (lf 3154468875) (lf 11543150636) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898083468) (lf 1022401787874983958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 8560145016600784257046) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044522893318) (lf 3391859) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132503030849709) (lf 102258474139700) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728709) (lf 140754334122032) (lf 1728709) (lf 1728709)) (node (lf 958547) (lf 7674674284960909033504) (lf 958547) (lf 958547))) (node (node (lf 120409073901723) (lf 1080959577141149742) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 1035947767908483126) (lf 8523341879) (lf 8523341879)) (node (lf 1810651) (lf 1153009474932572172) (lf 1810651) (lf 1810651)) (node (lf 136904835801273) (lf 7231952435987167510576) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805829777) (lf 16107044871) (lf 10805829777) (lf 10805829777)) (node (lf 127007486173379) (lf 9298185951520720978006) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 8560081961807954444302) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211529) (lf 1153049060707205182) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3260753) (lf 204817) (lf 204817)) (node (lf 3020201997) (lf 8486421102795223040044) (lf 3020201997) (lf 3020201997)) (node (lf 114912858267791) (lf 1022424877887946778) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 6493974574551758274586) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731789) (lf 3359103) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 927853678659469364) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038389123694614) (lf 1022425980218163268) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 8191237162221244547104) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454287) (lf 119855827861558) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551768223) (lf 8412643141396086767674) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364418591) (lf 8560117989505461846028) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389566557) (lf 8560172052492199690288) (lf 8389566557) (lf 8389566557))) (node (node (lf 88255274414891845003001860) (lf 1135043454599921784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 138553766936676) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205487591464) (lf 1153035863346249742) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211543) (lf 8191345275000580702288) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1812045835) (lf 3539291) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 138550008840236) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 140752723378208) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 1153022670011826202) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 10603446277) (lf 1812127763) (lf 1812127763)) (node (lf 2031801) (lf 15435874356) (lf 2031801) (lf 2031801)) (node (lf 1549304248486510664) (lf 1022439175163199568) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2023543) (lf 1153042461624074272) (lf 2023543) (lf 2023543))) (node (node (lf 52228882882575) (lf 981896878013235276) (lf 52228882882575) (lf 52228882882575)) (node (lf 3825606689) (lf 117661435084876) (lf 3825606689) (lf 3825606689)) (node (lf 1004422578034032798) (lf 7010438366023221690382) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304358953183) (lf 7674701319752812838968) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 127005338443943) (lf 102265185058846) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 1022395190134030348) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052579048063176) (lf 7010483406417541988374) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178789)))) (node (node (node (node (lf 155659) (lf 3277113) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 783720896652492844) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 1022407284896333838) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 7231952421693516349462) (lf 1958091) (lf 1958091))) (node (node (lf 13758472331) (lf 3309929) (lf 13758472331) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 9298086850338686091310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586627) (lf 1022418282294476848) (lf 6107586627) (lf 6107586627)) (node (lf 141303419314385) (lf 1153012774809681952) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 50031738740763) (lf 1080958477629521964) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389091373) (lf 13690830902) (lf 8389091373) (lf 8389091373)) (node (lf 9224371956933029675162) (lf 7010438364923710062604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164280) (lf 7231952430489609371686) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122608365592731) (lf 1080981565829988359) (lf 122608365592731) (lf 122608365592731)) (node (lf 125907840344261) (lf 9298185947122674466894) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 8117288046444081840142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304291885296) (lf 8560280143281303289912) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 12550774955) (lf 1135001672419278892) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784583) (lf 1022413882503069718) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980517101) (lf 8560172038198548529174) (lf 16980517101) (lf 16980517101))) (node (node (lf 113811198697611) (lf 3408249) (lf 113811198697611) (lf 113811198697611)) (node (lf 1080961229026328744) (lf 442420) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777861) (lf 1022431476971077688) (lf 1777861) (lf 1777861)) (node (lf 111830139851395718072385586) (lf 1153022670414479392) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797005) (lf 102263641554996) (lf 10805797005) (lf 10805797005)) (node (lf 34638576148527) (lf 15435874358) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810637) (lf 8560027917512914272268) (lf 1810637) (lf 1810637)) (node (lf 9187586568371679461560) (lf 8117396151526836600880) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2886000675) (lf 1035953267681312868) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 9150666042126304673878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 7305739393590442262542) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326217) (lf 8191291225207982391364) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598041) (lf 3473751) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 8412643133699505373228) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 1044959918455324698) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 8117288053041151606810) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 3473791) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855654) (lf 981897974504865844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 1022439174357893188) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389599349) (lf 8117459193125526880288) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121431) (lf 131950455947318) (lf 34636831121431) (lf 34636831121431)) (node (lf 1144019321196232862) (lf 119859250413626) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913288357382309134366) (lf 1153029266142167052) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 9445872513900345131228) (lf 8117504237917893689392) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1026915284316102818) (lf 7527046288075924013086) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14027399367) (lf 139654083887216) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659625) (lf 1153049057485979662) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326231) (lf 8191345279398627213400) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9597722763) (lf 3244383) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 9298239971626505338924) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396576851988690042896) (lf 1022424878559035428) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 62129722695761) (lf 1153042461221421082) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84022336846697872777953286) (lf 1080950779503951879) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 17046683700) (lf 1531963) (lf 1531963)) (node (lf 1549304248486395928) (lf 1022439175700070488) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8121147447) (lf 6789194542823244169252) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572614550765582) (lf 1035940073541779532) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13356277955) (lf 126457528238156) (lf 13356277955) (lf 13356277955)) (node (lf 9371950412022486253726) (lf 8117243010447808053262) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358756543) (lf 1153025970560024632) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1035920284480454790) (lf 9298077834343338311710) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 1022407284762116108) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579047833768) (lf 8191075027137100775446) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309861)))) (node (node (node (node (lf 548899) (lf 3506491) (lf 548899) (lf 548899)) (node (lf 15637749925) (lf 95669054717996) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 1022424877082640398) (lf 121510062301325) (lf 121510062301325)) (node (lf 1663147) (lf 8117396137233185439766) (lf 1663147) (lf 1663147))) (node (node (lf 918828891648401546) (lf 3285391) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450033) (lf 9371927869829187059758) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1022431476434206768) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 7305703374689027883040) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10404369013426501148682) (lf 95666571755566) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389042221) (lf 13825065014) (lf 8389042221) (lf 8389042221)) (node (lf 1810525) (lf 6493974566855176880140) (lf 1810525) (lf 1810525)) (node (lf 141303956299961) (lf 1153022670817132582) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 122608365592719) (lf 1144031962157006934) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 9298140915524447191126) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 6789140487533087719438) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 1153049060304551992) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3457357) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 1080958476085542956) (lf 11745452171) (lf 11745452171)) (node (lf 52232104501263) (lf 1022431474689376278) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676941) (lf 1153035863883120662) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1080961228892078224) (lf 136347495350324) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1098999269854691524) (lf 1044959920468590648) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007219) (lf 7969849211738563002400) (lf 2007219) (lf 2007219))) (node (node (lf 14832328845) (lf 425991) (lf 14832328845) (lf 14832328845)) (node (lf 69823216705567) (lf 1117018059967332406) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909938767) (lf 7674638245168773726220) (lf 52232909938767) (lf 52232909938767)) (node (lf 1040507) (lf 7674701315354766327856) (lf 1040507) (lf 1040507))) (node (node (lf 11476983971) (lf 1135032459483644004) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 8560117990604973473806) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260685) (lf 1153042464039993412) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384583) (lf 3211609) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 119858310889516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 1022418281220735008) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 6789194537325686030362) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 783713205641134110) (lf 11879456911) (lf 11879456911)) (node (lf 3825655861) (lf 14362001460) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 1022435875957178438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 7969930276531855818784) (lf 8389566517) (lf 8389566517))) (node (node (lf 52231030448159) (lf 918836587625283642) (lf 52231030448159) (lf 52231030448159)) (node (lf 516145) (lf 138550948364346) (lf 516145) (lf 516145)) (node (lf 140202699612367) (lf 8191345237617185357836) (lf 140202699612367) (lf 140202699612367)) (node (lf 1139548161054703836) (lf 1153040263674527792) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368103) (lf 918821190502875166) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 9298194966416557129828) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915945) (lf 7010456384819777716246) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277083) (lf 1153049062854688862) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10403045515) (lf 3391845) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 11677368366) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595533) (lf 1022438072698765348) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 6493992592248802672672) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10604437638) (lf 1144001175831429150) (lf 10604437638) (lf 10604437638)) (node (lf 105015911276699) (lf 1135032458745249844) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 140752723869788) (lf 16711885001) (lf 16711885001)) (node (lf 7986798679) (lf 1153018272636338212) (lf 7986798679) (lf 7986798679))) (node (node (lf 122606352326811) (lf 1144026464598868044) (lf 122606352326811) (lf 122606352326811)) (node (lf 14161633475) (lf 9298185946023162839116) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 6493947546356924235790) (lf 1892579) (lf 1892579)) (node (lf 140203773386943) (lf 8560172056890246201400) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2751782949) (lf 119857371365406) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 1022421578413490188) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 8191093041535610290198) (lf 893003) (lf 893003)) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 94561624293420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 1022438071222370318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533805) (lf 7231979443291280621590) (lf 8389533805) (lf 8389533805))) (node (node (lf 81604190059559036492267526) (lf 3457393) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583703085) (lf 138550143057966) (lf 7583703085) (lf 7583703085)) (node (lf 14832836819) (lf 1044959919931719728) (lf 14832836819) (lf 14832836819)) (node (lf 9445818464106941382832) (lf 8560081971703559094304) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550627467) (lf 981880385338818606) (lf 12550627467) (lf 12550627467)) (node (lf 4228341791) (lf 1035945568885194806) (lf 4228341791) (lf 4228341791)) (node (lf 1567320846287716428) (lf 7674566187574735667212) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 136905641107641) (lf 1153035864956862502) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8191210140077751713934) (lf 1117012563415990362) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821732469624815622) (lf 138552827412566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563297027211302) (lf 6789194530728616263694) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3514795) (lf 1153035866567475262) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3490127) (lf 1630343) (lf 1630343)) (node (lf 3020251149) (lf 7600977387255553949740) (lf 3020251149) (lf 3020251149)) (node (lf 114912858300615) (lf 1044959918186889238) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906480301) (lf 1153043560464629782) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 3416479) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 12482723892) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1022431477373730878) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 1153025968949411872) (lf 2056419) (lf 2056419))) (node (node (lf 1810573) (lf 102263641554998) (lf 1810573) (lf 1810573)) (node (lf 69823216607263) (lf 7600977394952135344186) (lf 69823216607263) (lf 69823216607263)) (node (lf 52232909873183) (lf 7231952416195958210572) (lf 52232909873183) (lf 52232909873183)) (node (lf 2089211) (lf 1153025970023153712) (lf 2089211) (lf 2089211))) (node (node (lf 55528894308389) (lf 1117019160485757030) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 9298194960918998990938) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 8560145012202737745934) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244303) (lf 8191345269503022563398) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646761) (lf 3391835) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1022435873407041568) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 1153018271965249562) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940557) (lf 918821194462494750) (lf 14026940557) (lf 14026940557)) (node (lf 3825639449) (lf 14630469684) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 140750776721478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2040053) (lf 1153035864554209312) (lf 2040053) (lf 2040053))) (node (node (lf 34636696870927) (lf 12483354682) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228259873) (lf 9372080998813587701818) (lf 4228259873) (lf 4228259873)) (node (lf 122609976598687) (lf 5682272792713718054926) (lf 122609976598687) (lf 122609976598687)) (node (lf 14093884496544902398014) (lf 1153043562209460272) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811084653856798556166) (lf 918821190502891550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 9298276032309361573990) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899593) (lf 6051252714582900473878) (lf 136904835899593) (lf 136904835899593)) (lf 3211553))) (node (node (node (lf 13624369291) (lf 3408231) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 918829986595913774) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080978823360118984) (lf 1022418281623388198) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192074417) (lf 7305649331493499338784) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410071) (lf 837764097751072812) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998013082) (lf 1135033558256894004) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608357357961290) (lf 6493893502061884063756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130791) (lf 8560118002699601379364) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014166282383) (lf 1035941173053407310) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 9298122896727891165262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1153006176531857422) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099197104318) (lf 1153030368606601272) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3288670245) (lf 131951999451166) (lf 3288670245) (lf 3288670245)) (node (lf 51132458688525) (lf 1022435872064864268) (lf 51132458688525) (lf 51132458688525)) (node (lf 811083) (lf 1153012774138593302) (lf 811083) (lf 811083)) (lf 3457327))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 7046897705) (lf 9298185920734395400222) (lf 7046897705) (lf 7046897705)) (node (lf 59929625468941) (lf 1022399588314824718) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941707) (lf 8191147084731138834454) (lf 1941707) (lf 1941707))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131404458745999) (lf 112161863598126) (lf 131404458745999) (lf 131404458745999)) (node (lf 1080978823225868432) (lf 1022439172344627238) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057856689) (lf 7674593220167616217120) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 1026915279751708679) (lf 1269787) (lf 1269787)) (node (lf 1024059) (lf 981886979388424246) (lf 1024059) (lf 1024059)) (node (lf 122610379350219) (lf 1152999579327774732) (lf 122610379350219) (lf 122610379350219)) (node (lf 2039929) (lf 8560081975002093977638) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076311) (lf 981902375571374166) (lf 122606218076311) (lf 122606218076311)) (node (lf 13758931139) (lf 131955220676686) (lf 13758931139) (lf 13758931139)) (node (lf 130307766132901) (lf 7010483402019495477262) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224751857) (lf 8191327247407931654200) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 106501) (lf 3293509) (lf 106501) (lf 106501)) (node (lf 90067113590792198824411146) (lf 1026915279751774252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1022405086409916438) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 1153025968278323222) (lf 8389501005) (lf 8389501005))) (node (node (lf 96217938927759) (lf 3424627) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030833321) (lf 112155286749236) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832836805) (lf 1022421581366280248) (lf 14832836805) (lf 14832836805)) (node (lf 958515) (lf 8117396142730743578656) (lf 958515) (lf 958515))) (node (node (lf 120409073868939) (lf 1116988374160179246) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228243487) (lf 1135026961187029046) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 6789140486433576091660) (lf 14832853197) (lf 14832853197)) (node (lf 9445854497302812360920) (lf 7305739412282139934768) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10805821584) (lf 16107233392) (lf 10805821584) (lf 10805821584)) (node (lf 127008023044291) (lf 8855473100950141190230) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 1153018271159943182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3342673) (lf 335889) (lf 335889)) (node (lf 97318390292621) (lf 8855355984270085161004) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945487) (lf 1022431474957811738) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211023) (lf 6789122479731647971354) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 3383707) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 13690830900) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 1022431477776384068) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 8560172043696106668064) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121435) (lf 1105974) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015844126878) (lf 9298086856935755857978) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825364353055) (lf 1153022669072302092) (lf 69825364353055) (lf 69825364353055)) (node (lf 14020088513050675347548) (lf 1153029268558086192) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125905692565667) (lf 1144050653854679160) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094345) (lf 131956831289446) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205353373736) (lf 8191345238716696985614) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227927) (lf 1153042464845299792) (lf 3227927) (lf 3227927)))) (node (node (node (lf 5033271307) (lf 3195229) (lf 5033271307) (lf 5033271307)) (node (lf 34637770743847) (lf 139649520484396) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523155985) (lf 1022408385884373028) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718383) (lf 1153025968546758682) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 10604306462) (lf 1237015) (lf 1237015)) (node (lf 16644513960) (lf 16107044916) (lf 16644513960) (lf 16644513960)) (node (lf 1549287205854838808) (lf 1044959922079203408) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8523817079) (lf 8560289137286418513952) (lf 8523817079) (lf 8523817079))) (node (node (lf 52231030431767) (lf 13691314252) (lf 52231030431767) (lf 52231030431767)) (node (lf 1441185969377509408) (lf 119860458373196) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1144036915530088606) (lf 7231799294908138962958) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358953151) (lf 7969849224932702535736) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 127005338427555) (lf 8855274911780210950174) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214411) (lf 1022399588180606988) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063144) (lf 7231844335302459260950) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195173)))) (node (node (node (node (lf 286731) (lf 3309881) (lf 286731) (lf 286731)) (node (lf 15637749927) (lf 783720896786710572) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 1022408384407977998) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 7305739397988488773654) (lf 1958059) (lf 1958059))) (node (node (lf 11611021453) (lf 3359083) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715651726) (lf 117659421818926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586579) (lf 1022424879364341808) (lf 6107586579) (lf 6107586579)) (node (lf 141303419314353) (lf 6789194540624220913696) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10404224882845061103626) (lf 1116987274648551468) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 434221) (lf 1035940071326974006) (lf 434221) (lf 434221)) (node (lf 9224371956933029609626) (lf 8191029985643268849676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496543863466033208) (lf 7674674288259443916838) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014031999119) (lf 1080981567373705302) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369576645) (lf 9298194954321929224270) (lf 15369576645) (lf 15369576645)) (node (lf 8707908163813707907236) (lf 8191075022739054264334) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304291852528) (lf 1153042463234687032) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 122887) (lf 3227975) (lf 122887) (lf 122887)) (node (lf 11611234443) (lf 1144008871808237612) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 1022418280549646358) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177933) (lf 8191246163922941165590) (lf 16175177933) (lf 16175177933))) (node (node (lf 113811198828687) (lf 3424633) (lf 113811198828687) (lf 113811198828687)) (node (lf 8855234388183685070992) (lf 125351036895284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 2007257) (lf 1022435875017654328) (lf 2007257) (lf 2007257)) (node (lf 2023669) (lf 7231979448788838760480) (lf 2023669) (lf 2023669))) (node (node (lf 14832378011) (lf 112159246352436) (lf 14832378011) (lf 14832378011)) (node (lf 69823216705591) (lf 16107044918) (lf 69823216705591) (lf 69823216705591)) (node (lf 2072797) (lf 1153011673955860492) (lf 2072797) (lf 2072797)) (node (lf 9445854497302006923448) (lf 8191183127821809025072) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11208532131) (lf 1080989262411497479) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 9298239994716249522262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 7674674275065304383502) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 8560226106682844512324) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598057) (lf 3490135) (lf 598057) (lf 598057)) (node (lf 130303739076749) (lf 9298086849239174463532) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439694991) (lf 1022407286104293408) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449927727) (lf 8191075029336124031002) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 3506559) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 13825065012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1044959921273897028) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 8191246169420499304480) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165847) (lf 136348502523958) (lf 52229017165847) (lf 52229017165847)) (node (lf 139650795946142) (lf 125356808634426) (lf 139650795946142) (lf 139650795946142)) (node (lf 122610245099727) (lf 1153030365653811212) (lf 122610245099727) (lf 122610245099727)) (node (lf 1153060609606975724) (lf 8191291214212866113584) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 125355601207458) (lf 94568603549726) (lf 125355601207458) (lf 125355601207458)) (node (lf 14564270279) (lf 138555109113976) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803303) (lf 5903651740395191353366) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162395) (lf 1153043564893814872) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10403029131) (lf 3277151) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 9298276000423524368428) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 1022425978070679588) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 1153043560733065242) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517438318590189256710) (lf 1080950781048127518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341787) (lf 1035953265466703924) (lf 4228341787) (lf 4228341787)) (node (lf 14564384969) (lf 1044959922616074328) (lf 14564384969) (lf 14564384969)) (node (lf 8523800679) (lf 7674638258362913259556) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357615255) (lf 1080976068271767559) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624713411) (lf 131955086458956) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 8191029986742780477454) (lf 827491) (lf 827491)) (node (lf 140204310388959) (lf 7305793459875714990136) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1035923583082487942) (lf 113260301500446) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198019) (lf 1022408384273760268) (lf 13893198019) (lf 13893198019)) (node (lf 9150666052578913616040) (lf 8560009908611962896406) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 8855220876281263800364) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 1022425976594284558) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023323630321834) (lf 8191183113528157863958) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 125356003328046) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 1022435874480783408) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107210014896) (lf 7674638256163890004000) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671579275) (lf 837765197262700590) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 1135020364117164086) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 6789122472035066576908) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775325369) (lf 7674701309857208188966) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7010483411371519295630) (lf 14630838362) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 56630687948871) (lf 125358687682646) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 8560027918612425900046) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260675) (lf 1153029269497610302) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1171591) (lf 3408207) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 102266124582956) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 1022435872735952918) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 8191345243114743496726) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581174406) (lf 3219847) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466419) (lf 138546787041332) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 140752723574840) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 8117423164328507850784) (lf 2023651) (lf 2023651))) (node (node (lf 1319053) (lf 1105972) (lf 1319053) (lf 1319053)) (node (lf 34638307647519) (lf 1117019159478976566) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825364451415) (lf 8117360102938608271372) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007707) (lf 7969849220534656024624) (lf 1007707) (lf 1007707))) (node (node (lf 12013854883) (lf 1144039658738401380) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 131956025983066) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 1153022669206519822) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326221) (lf 1153049061109858372) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3227993) (lf 1646727) (lf 1646727)) (node (lf 1062946280693907596) (lf 8486484153190006341676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8191291231262545068174) (lf 1022424878290599968) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 7010555466210603302938) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 86870478716958) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136309) (lf 1035945568885194804) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191327264458147414166) (lf 1022438074980466758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 8117504229121800667168) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044242358287) (lf 927843786880041018) (lf 17044242358287) (lf 17044242358287)) (node (lf 516129) (lf 139650460008506) (lf 516129) (lf 516129)) (node (lf 122610245034143) (lf 1153042460281896972) (lf 122610245034143) (lf 122610245034143)) (node (lf 2089087) (lf 8191345257408394657840) (lf 2089087) (lf 2089087))) (node (node (lf 30239724199971) (lf 10603626526) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638012101) (lf 9298240002412830916708) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803301) (lf 8117261029244364079126) (lf 136905372803301) (lf 136905372803301)) (lf 3490079))) (node (node (node (lf 11476787339) (lf 3424613) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 1035923578652360750) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 1044959919126413348) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488242360368) (lf 6789140497428692369440) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14362534022) (lf 783720902222528556) (lf 14362534022) (lf 14362534022)) (node (lf 102816351084699) (lf 1144039658134208564) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354006221000) (lf 140752723886174) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986798647) (lf 7231952429390097743908) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521357582479) (lf 963883579015348302) (lf 88521357582479) (lf 88521357582479)) (node (lf 8338874188302428700867) (lf 9372026965513663807564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 7010456380421731205134) (lf 1859779) (lf 1859779)) (node (lf 9445881521099734106334) (lf 7674737348549831868472) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288670247) (lf 9298140884738121613342) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 1022424876948422668) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 8560027923010472411158) (lf 909411) (lf 909411)) (lf 3244331)))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 837764092583641132) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1022439170734014478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 7674701301061115166742) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370651179753903570950) (lf 3482023) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703081) (lf 139649654702126) (lf 7583703081) (lf 7583703081)) (node (lf 14564352197) (lf 140749300326448) (lf 14564352197) (lf 14564352197)) (node (lf 9445818463007429755056) (lf 1153018272367902752) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14698111115) (lf 11678048302) (lf 14698111115) (lf 14698111115)) (node (lf 8523341883) (lf 1117010363385823286) (lf 8523341883) (lf 8523341883)) (node (lf 191323345494092) (lf 8117288045344570212364) (lf 191323345494092) (lf 191323345494092)) (node (lf 141303956185305) (lf 1153042462026727462) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1318945) (lf 1144034161180262490) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 139652339056726) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 7010555459613533536270) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 1153040264614051902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139271) (lf 3178833) (lf 139271) (lf 139271)) (node (lf 3288703013) (lf 7896125292435443646508) (lf 3288703013) (lf 3288703013)) (node (lf 122609573945547) (lf 140752723296278) (lf 122609573945547) (lf 122609573945547)) (node (lf 9298240007367613317292) (lf 1153049058022850582) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2214731791) (lf 3441021) (lf 2214731791) (lf 2214731791)) (node (lf 12483715234) (lf 1026922976333217844) (lf 12483715234) (lf 12483715234)) (node (lf 52232641372183) (lf 1022435875420307518) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 7305793446681575456800) (lf 2056403) (lf 2056403))) (node (node (lf 120957017735308) (lf 112159246352438) (lf 120957017735308) (lf 120957017735308)) (node (lf 105015911243935) (lf 112162668904506) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825364451359) (lf 7305739392490930634764) (lf 69825364451359) (lf 69825364451359)) (node (lf 2056411) (lf 7674728336952530599984) (lf 2056411) (lf 2056411))) (node (node (lf 55528894341157) (lf 1135033558995271782) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 9372081016405773746266) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642281) (lf 1153025967741452302) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260687) (lf 1153042464174211142) (lf 3260687) (lf 3260687)))) (node (node (node (lf 109962438246534) (lf 3440987) (lf 109962438246534) (lf 109962438246534)) (node (lf 26941189349415) (lf 126455380754476) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 1022438072430329888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 7674674281662374150170) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 927828393717252126) (lf 11879587985) (lf 11879587985)) (node (lf 8120639541) (lf 1080983764853276724) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 140752723689542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 8117540257918819696672) (lf 16980549861) (lf 16980549861))) (node (node (lf 52228882915343) (lf 1080966174210916410) (lf 52228882915343) (lf 52228882915343)) (node (lf 466993) (lf 113263388508236) (lf 466993) (lf 466993)) (node (lf 140202699579551) (lf 5903633721598635327502) (lf 140202699579551) (lf 140202699579551)) (node (lf 14093884496544365527102) (lf 1153049059767681072) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120682653817520134) (lf 10603642910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 9372081023002843512934) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 6125039690877872898070) (lf 136904835899561) (lf 136904835899561)) (lf 3244321))) (node (node (node (lf 7453250302387237781643) (lf 3424615) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 981880382318624814) (lf 96218744414351) (lf 96218744414351)) (node (lf 941365585509941392) (lf 1022424878693253158) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303419363505) (lf 7674584212968361459744) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972893719) (lf 918828887084204039) (lf 5972893719) (lf 5972893719)) (node (lf 1126002723126591642) (lf 1117024657037197364) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608357357961242) (lf 6789041407241773760524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 8560172045895129923620) (lf 16712130775) (lf 16712130775))) (node (node (lf 122606352326799) (lf 1080977167783411719) (lf 122606352326799) (lf 122606352326799)) (node (lf 11953940559313576148996) (lf 119860592590926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280644) (lf 6051252710184853962766) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9408965512754617893054) (lf 8117504242315940200504) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825541157) (lf 138549069316126) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140421) (lf 1022438071088152588) (lf 51132727140421) (lf 51132727140421)) (node (lf 614443) (lf 6789194535126662774806) (lf 614443) (lf 614443)) (lf 3522863))))) (node (node (node (node (node (lf 90119) (lf 3473719) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 9150620975343705309214) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 1022401787338113038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 1153018271696814102) (lf 1941675) (lf 1941675))) (node (node (lf 9887797121270329483268) (lf 3211625) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7010555477762724118670) (lf 113261375242286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 1044959919260631078) (lf 1728595) (lf 1728595)) (node (lf 141303419347121) (lf 8117315077937450762272) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 32437673615379) (lf 1080958476085460997) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959857197) (lf 12482723894) (lf 3959857197) (lf 3959857197)) (node (lf 122610245001371) (lf 5903633720499123699724) (lf 122610245001371) (lf 122610245001371)) (node (lf 66527500640313) (lf 1153018272770555942) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 105014032031887) (lf 14362402902) (lf 105014032031887) (lf 105014032031887)) (node (lf 15369543875) (lf 138552290541646) (lf 15369543875) (lf 15369543875)) (node (lf 128108474179749) (lf 7231844330904412749838) (lf 128108474179749) (lf 128108474179749)) (node (lf 1157564759124410608) (lf 1153040264211398712) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 303109) (lf 3342661) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 1080958476085526572) (lf 11745468587) (lf 11745468587)) (node (lf 52232238784587) (lf 1022407285433204758) (lf 52232238784587) (lf 52232238784587)) (node (lf 8389500973) (lf 7674728322658879438870) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198713999) (lf 3252619) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030833297) (lf 113254932594740) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810649) (lf 1022424879901212728) (lf 1810649) (lf 1810649)) (node (lf 974931) (lf 8191183119025716002848) (lf 974931) (lf 974931))) (node (node (lf 981886983952621706) (lf 1135002772669693998) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8523341871) (lf 1144034160575987766) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 7231862344203410636812) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360888) (lf 7674674293757002055728) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1335331) (lf 16912539772) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 9150621006130030886998) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 7010591488410552565774) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260681) (lf 8560181070686570725444) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3359063) (lf 598033) (lf 598033)) (node (lf 95119232770189) (lf 9298077842039919706156) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 1022435873004388378) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 7010483408616565243930) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 1026932871938015284) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1022435875822960708) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 7674737335355692335136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165851) (lf 126452897726518) (lf 52229017165851) (lf 52229017165851)) (node (lf 139650796044462) (lf 117660227125306) (lf 139650796044462) (lf 139650796044462)) (node (lf 12913148743045081579550) (lf 1153025967607234572) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 141304224719085) (lf 7674737344151785357360) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905692598437) (lf 1144052852877934716) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159881) (lf 138553901154406) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 1153042460416114702) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277079) (lf 1153043564356943952) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1812062219) (lf 3244381) (lf 1812062219) (lf 1812062219)) (node (lf 25841409253391) (lf 8855473077860397006892) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 1022413883442593828) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 1153035864151556122) (lf 16040714415) (lf 16040714415))) (node (node (lf 30238650343447) (lf 1026907585519583262) (lf 30238650343447) (lf 30238650343447)) (node (lf 16644513960) (lf 16643981364) (lf 16644513960) (lf 16644513960)) (node (lf 1549304248486510616) (lf 140751447810128) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8121147495) (lf 1153043561135718432) (lf 8121147495) (lf 8121147495))) (node (node (lf 52231030431759) (lf 1026932871938015239) (lf 52231030431759) (lf 52231030431759)) (node (lf 1597507) (lf 8855419052257054507084) (lf 1597507) (lf 1597507)) (node (lf 1144036915530023070) (lf 7305586271203111387150) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304358887647) (lf 8117423177522647384120) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 783718705347707014) (lf 9297996769550045495326) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980291) (lf 1022401787203895308) (lf 13758980291) (lf 13758980291)) (node (lf 8855486620552901755048) (lf 7674566193072293806102) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227941)))) (node (node (node (node (lf 548875) (lf 3391803) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 6862972516317008347180) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323589) (lf 1022413881966198798) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859787) (lf 7674674279463350894614) (lf 1859787) (lf 1859787))) (node (node (lf 13758505101) (lf 3391851) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715618958) (lf 9298122879135705120814) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761491) (lf 1022425978875985968) (lf 1761491) (lf 1761491)) (node (lf 132506789224625) (lf 7010555469509138186272) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10404368998033136959498) (lf 1135001673158066220) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1024053) (lf 1135019264605519926) (lf 1024053) (lf 1024053)) (node (lf 9224362949183415074970) (lf 6051252709085342334988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141303956300009) (lf 8117396146029278461990) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 122606218043535) (lf 1117010364392734806) (lf 122606218043535) (lf 122606218043535)) (node (lf 15369609413) (lf 9372081009808703979598) (lf 15369609413) (lf 15369609413)) (node (lf 9003056068993060733092) (lf 8560009904213916385294) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304157634800) (lf 8560289150480558047288) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 188423) (lf 3260743) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 918828887084285996) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784527) (lf 1022424877619511318) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177901) (lf 1153030366324899862) (lf 16175177901) (lf 16175177901))) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1080961229026328720) (lf 126450682740788) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1810629) (lf 1022438074040942648) (lf 1810629) (lf 1810629)) (node (lf 2007267) (lf 7305766425083811184672) (lf 2007267) (lf 2007267))) (node (node (lf 1269901) (lf 119855827861556) (lf 1269901) (lf 1269901)) (node (lf 34638576082975) (lf 16912449590) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980353229) (lf 6789194529629104635916) (lf 16980353229) (lf 16980353229)) (node (lf 9445854496202495295672) (lf 8560118009296671146032) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11476967587) (lf 1080989263955099748) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 9372081014206750490710) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 8117396132835138928654) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195149) (lf 1153035866970128452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3539287) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 792728653582860428) (lf 117659287601196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609439662223) (lf 1022408385615937568) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735119) (lf 1153009475872096282) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 3539327) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 1035941170838618164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 140752723673156) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 8560181050895361425440) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121423) (lf 138547525812278) (lf 34636831121423) (lf 34636831121423)) (node (lf 1144019321196232862) (lf 126456320278586) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612375) (lf 8191291194421656813580) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609606975708) (lf 8560226095687728234544) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 125355869642914) (lf 9297933719155262193694) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012103) (lf 139654889193596) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 6493947550754970746902) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195163) (lf 1153043565162250332) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 9372080991117006307372) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716465226540187664) (lf 1022431475628900388) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510992464) (lf 1153049058291286042) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546404981246148614) (lf 1116979578067157022) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959840811) (lf 1080989262411497524) (lf 3959840811) (lf 3959840811)) (node (lf 16711885015) (lf 140752723837016) (lf 16711885015) (lf 16711885015)) (node (lf 8523800663) (lf 8117360116132747804708) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521357615247) (lf 1117004866834595916) (lf 88521357615247) (lf 88521357615247)) (node (lf 13624729795) (lf 138552156323916) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1153003977508569102) (lf 843875) (lf 843875)) (node (lf 140204310388927) (lf 7674728341350577111096) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1035923583015338118) (lf 9298086841542593069086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 1022413881831981068) (lf 14698537163) (lf 14698537163)) (node (lf 909421) (lf 1153009475603660822) (lf 909421) (lf 909421)) (lf 3227943)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 9297942734051098345516) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 1022431474152505358) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8560117995003019984918) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 3408241) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695688749) (lf 126455514972206) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 1022438073504071728) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 8117360113933724549152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550660251) (lf 918829990555516974) (lf 12550660251) (lf 12550660251)) (node (lf 4228341815) (lf 14362001462) (lf 4228341815) (lf 4228341815)) (node (lf 191321265094732) (lf 7231844329804901122060) (lf 191321265094732) (lf 191321265094732)) (node (lf 141303956283625) (lf 1153025969352065062) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191075032088930599054) (lf 1026940570868416602) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98530627489893313900199942) (lf 126458199326806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 8191102044336818536462) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293443) (lf 1153030369009254462) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1237127) (lf 3440975) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 9150422824656682041388) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 1022439171270885398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484301) (lf 1153042460952985622) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842271574514024582) (lf 3375485) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3691421747) (lf 139646432886836) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 1022424880303865918) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 8191210140623480274976) (lf 2023635) (lf 2023635))) (node (node (lf 1810593) (lf 131950455947316) (lf 1810593) (lf 1810593)) (node (lf 69823216672815) (lf 1135033558256894006) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938719) (lf 8560081960708442816524) (lf 52232909938719) (lf 52232909938719)) (node (lf 1007675) (lf 8117423173124600873008) (lf 1007675) (lf 1007675))) (node (node (lf 12013887651) (lf 1080990361923141639) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 138553095848026) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 7674701296663068655630) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162383) (lf 8560226107782356140102) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384593) (lf 3277145) (lf 1384593) (lf 1384593)) (node (lf 1062944631225090188) (lf 8855419034664868462636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781587041621250719886) (lf 1022425977802244128) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114734831) (lf 7674638252865355120666) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715085) (lf 86870478733342) (lf 10805715085) (lf 10805715085)) (node (lf 3825655833) (lf 1135024762163740724) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 1022439174492110918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980582645) (lf 8191291205416773091360) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636696870935) (lf 963872583899070522) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228325425) (lf 9298185936127558189114) (lf 4228325425) (lf 4228325425)) (node (lf 140202699612319) (lf 1153043559793541132) (lf 140202699612319) (lf 140202699612319)) (node (lf 14093884496544902529118) (lf 8560280138883256778800) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628540203047) (lf 1026907583170379806) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335817) (lf 9298276031209849946212) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388489) (lf 8191048005539336503318) (lf 132506789388489) (lf 132506789388489)) (lf 3522847))) (node (node (node (lf 13624270987) (lf 3457381) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 1080959575597154350) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579145) (lf 140752723410980) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 7010501426313609642016) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117658348609670) (lf 94567060111404) (lf 117658348609670) (lf 117658348609670)) (node (lf 1126004372998078634) (lf 1080990361923141684) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1794139) (lf 140753059471464) (lf 1794139) (lf 1794139)) (node (lf 7986667575) (lf 7674674287159932289060) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014166282391) (lf 981897977524863054) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 117661569302606) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 8117261024846317568014) (lf 1859747) (lf 1859747)) (node (lf 9445881521099734106302) (lf 7969885253729721565240) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3825541159) (lf 125354929586206) (lf 3825541159) (lf 3825541159)) (node (lf 8043708269824413548682) (lf 1022425976460066828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909387) (lf 7674593214670058078230) (lf 909387) (lf 909387)) (lf 3359023)))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 918828887084269612) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 1044959917650018318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 8117423158830949711894) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723237347941498886) (lf 3506545) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524526761) (lf 9298239972726016966702) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777875) (lf 140752723509296) (lf 1777875) (lf 1777875)) (node (lf 974965) (lf 7010591498306157215776) (lf 974965) (lf 974965))) (node (node (lf 14698373275) (lf 1035923580867362862) (lf 14698373275) (lf 14698373275)) (node (lf 4228309039) (lf 1135024762163740726) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 8191075021639542636556) (lf 14832853197) (lf 14832853197)) (node (lf 141303956185273) (lf 1153049059096592422) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214846489) (lf 15301927012) (lf 2214846489) (lf 2214846489)) (node (lf 127008023060679) (lf 8486529212276024311894) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 7674638246268285353998) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 1153042463637340222) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204807) (lf 3211601) (lf 204807) (lf 204807)) (node (lf 26941055082509) (lf 8043699245025388494892) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 1022405086678351898) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 6051252716781923729434) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 3473789) (lf 3288473615) (lf 3288473615)) (node (lf 3825639461) (lf 1135009369000722484) (lf 3825639461) (lf 3825639461)) (node (lf 103367511432038939215151174) (lf 1022439173955239998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056371) (lf 7674728328156437577760) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 113258757996598) (lf 1302559) (lf 1302559)) (node (lf 140200551866543) (lf 8043708259921224646714) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418639) (lf 7674674273965792755724) (lf 69825364418639) (lf 69825364418639)) (node (lf 2056379) (lf 8117450194722365145136) (lf 2056379) (lf 2056379))) (node (node (lf 88253503491431971867082756) (lf 1144040758250029158) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 126459138850916) (lf 5973286981) (lf 5973286981)) (node (lf 108807456308923179341512744) (lf 1153030365788028942) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326223) (lf 1153043563685855302) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 131952938975276) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 1022439171941974048) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 8117396139432208695322) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 963857190736281630) (lf 14027071633) (lf 14027071633)) (node (lf 94300641405253634983526424) (lf 1135026961187029044) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777753) (lf 1022435876628267088) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 8191345248612301635616) (lf 2072821) (lf 2072821))) (node (node (lf 52231030431771) (lf 1144016568994218042) (lf 52231030431771) (lf 52231030431771)) (node (lf 466977) (lf 8855365009061525962828) (lf 466977) (lf 466977)) (node (lf 140202699514015) (lf 6493929531958414721038) (lf 140202699514015) (lf 140202699514015)) (node (lf 115457101795695841518534718) (lf 7231979461982978293816) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120685952419553286) (lf 1026907583170396190) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302231115) (lf 9298276037806919712880) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 6493974572352735019030) (lf 136905372803273) (lf 136905372803273)) (lf 3277089))) (node (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 11677384750) (lf 105015105904783) (lf 105015105904783)) (node (lf 8855378520966094717072) (lf 1022425978204897318) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507191877809) (lf 8560027928508030550048) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825475609) (lf 918828891043889196) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 1144052852273938484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 7010402336126691033100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114783975) (lf 1153035864822644772) (lf 17114783975) (lf 17114783975))) (node (node (lf 122608365609119) (lf 1117005966346223694) (lf 122608365609119) (lf 122608365609119)) (node (lf 11953940561512800755716) (lf 9298140911126400680014) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 107598678076773038304280612) (lf 6125039686479826386958) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002361) (lf 8191291218610912624696) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7046766629) (lf 139648580960286) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1022439170599796748) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 7010555464011580047382) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424565))))) (node (node (node (node (node (lf 548871) (lf 3522871) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 9372080983420424912926) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082885) (lf 1022405085873045518) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958115) (lf 7010591492808599076886) (lf 1958115) (lf 1958115))) (node (node (lf 11610988683) (lf 3228009) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651750) (lf 8486430111093989425198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 140752723427366) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 8560036935707285307424) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029859659795) (lf 1080958476085460999) (lf 50029859659795) (lf 50029859659795)) (node (lf 8389091381) (lf 1135009369000722486) (lf 8389091381) (lf 8389091381)) (node (lf 9224371956933029675210) (lf 6789077436038792790028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543863466164312) (lf 7010591501604692099110) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 122606218076303) (lf 1035945571099918422) (lf 122606218076303) (lf 122606218076303)) (node (lf 13758963909) (lf 139651802185806) (lf 13758963909) (lf 13758963909)) (node (lf 9003074085041039229124) (lf 7674566188674247294990) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304291885304) (lf 8191345261806441168952) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 565253) (lf 3162439) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 1116987273641361452) (lf 11611234467) (lf 11611234467)) (node (lf 44535523139599) (lf 1022408384944848918) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177957) (lf 8191237156723686408214) (lf 16175177957) (lf 16175177957))) (node (node (lf 113810124955787) (lf 3375481) (lf 113810124955787) (lf 113810124955787)) (node (lf 797232803100295312) (lf 117653515976756) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443449541) (lf 1022425979412856888) (lf 16443449541) (lf 16443449541)) (node (lf 679987) (lf 8560118000500578123808) (lf 679987) (lf 679987))) (node (node (lf 1319067) (lf 1144009971924451374) (lf 1319067) (lf 1319067)) (node (lf 8523341855) (lf 15301640246) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 7674584201973245181964) (lf 16980353229) (lf 16980353229)) (node (lf 9445854497302812229816) (lf 7969822198936891752496) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 9298194958719975735382) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076843046387410583718) (lf 7231952417295469838350) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293449) (lf 1153030369411907652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335897) (lf 3424599) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 113261241024556) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 1022438072027676698) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 7674566195271317061658) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 3441023) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 1080976068271767604) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1022438074846249028) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 7969885240535582031904) (lf 2007157) (lf 2007157))) (node (node (lf 18144022421519) (lf 131948911968263) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650796044446) (lf 9298122885732774887482) (lf 139650796044446) (lf 139650796044446)) (node (lf 12913288357382577569822) (lf 8191237151226128269324) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141304224653533) (lf 1153030368069730352) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 94569275629730) (lf 6862963501421172195358) (lf 94569275629730) (lf 94569275629730)) (node (lf 13490512069) (lf 138554572243056) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 1153043559927758862) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293463) (lf 1153049061915164752) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2885804043) (lf 3277149) (lf 2885804043) (lf 2885804043)) (node (lf 34637770711055) (lf 9298194935630231552044) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 1022418281489170468) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 8191345245313766752282) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 1035914784774340638) (lf 47832447049751) (lf 47832447049751)) (node (lf 16644513960) (lf 16912449588) (lf 16644513960) (lf 16644513960)) (node (lf 12691900403601495359512) (lf 140752723771472) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 1153049058693939232) (lf 8121147479) (lf 8121147479))) (node (node (lf 86441664369572614550798358) (lf 1026932874287022156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4765294659) (lf 125358016593996) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915261587614) (lf 7674521152677973508110) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304358887615) (lf 8560145035292481929272) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8486285992611741450374) (lf 112160789856286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 1022405085738827788) (lf 14698520779) (lf 14698520779)) (node (lf 9150634525732254580904) (lf 8117288050842128351254) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260709)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 7527055302971760164908) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 1022418280012775438) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 7969822184643240591382) (lf 1859755) (lf 1859755))) (node (node (lf 13758734477) (lf 3457387) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959233624260750) (lf 119858445107246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794259) (lf 936845486160740400) (lf 1794259) (lf 1794259)) (node (lf 141303419117745) (lf 7231916398394055458848) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404369013426501148690) (lf 1144008872412823596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1024045) (lf 963883575726948406) (lf 1024045) (lf 1024045)) (node (lf 9224371956382669815962) (lf 6125039685380314759180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956299993) (lf 8560118003799113007142) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 122608365592727) (lf 1135024762163740677) (lf 122608365592727) (lf 122608365592727)) (node (lf 1026932878649893058) (lf 119861129461846) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003074083391570215076) (lf 1153009475066789902) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162371) (lf 1153043562746331192) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 11543167020) (lf 12550791339) (lf 12550791339)) (node (lf 52232104534031) (lf 1022425977131155478) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980484325) (lf 8191291199919214952470) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600770206283894702214) (lf 3506553) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1080961229026295952) (lf 131948911968308) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 2007237) (lf 1022439173552586808) (lf 2007237) (lf 2007237)) (node (lf 2007251) (lf 7674701306558673305632) (lf 2007251) (lf 2007251))) (node (node (lf 1810587) (lf 425989) (lf 1810587) (lf 1810587)) (node (lf 69823216705583) (lf 1035953265466703926) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 7231916387398939181068) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 1153022671488221232) (lf 1024123) (lf 1024123))) (node (node (lf 12013838499) (lf 1117018060974129252) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 125358956118106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 8191183109130111352846) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244301) (lf 8191345268403510935620) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3178841) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 9298122878036193493036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405532684431) (lf 1022413883174158368) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735087) (lf 6789140494130157486106) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 774706006386376734) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 1135020364117164084) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1022431477910601798) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 1153030366995988512) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165839) (lf 139647037456438) (lf 52229017165839) (lf 52229017165839)) (node (lf 516153) (lf 131953878499386) (lf 516153) (lf 516153)) (node (lf 122610245099679) (lf 1153035863212032012) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153060609606910172) (lf 1153035865627951152) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 125355869667493) (lf 837756396002246686) (lf 125355869667493) (lf 125355869667493)) (node (lf 14027399365) (lf 9150621013826612281444) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 6789095455934860443670) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244315) (lf 1153049062720471132) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 95661135921198) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 1022435873675477028) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992432) (lf 6125057710773940551712) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517546408279848181766) (lf 1134993976576671774) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 94905178124557991190806554) (lf 1117018059967332404) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043081) (lf 1044959922884509788) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800631) (lf 8560081973902582349860) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014166282395) (lf 1135019265344110668) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161600707) (lf 139651667968076) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 5903651735997144842254) (lf 1876195) (lf 1876195)) (node (lf 140204310257855) (lf 8117450199120411656248) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1384489) (lf 117658348077086) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1022418279878557708) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 6789140491931134230550) (lf 893027) (lf 893027)) (lf 3260711)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 9371729710346070769708) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 1022435872199081998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194661) (lf 1153022669743390742) (lf 7584194661) (lf 7584194661))) (node (node (lf 43433863667727) (lf 3441009) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 131953073193006) (lf 7583703087) (lf 7583703087)) (node (lf 14698569923) (lf 1022439173015715888) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107209818288) (lf 8191147090228696973344) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14698143899) (lf 927837189810274350) (lf 14698143899) (lf 14698143899)) (node (lf 4228341807) (lf 1026938369496236086) (lf 4228341807) (lf 4228341807)) (node (lf 191323345494106) (lf 7305631306099873546252) (lf 191323345494106) (lf 191323345494106)) (node (lf 141303956283577) (lf 1153030367398641702) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8191210140627843104918) (lf 1035947770123173978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 131955757547606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 1153012773601722382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3416479) (lf 8117504245614475083838) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 3457359) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 9371783753541599313964) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 1130525562327777302) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 8560289131788860375062) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 963872580610506804) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1022425979815510078) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 8560145022098342395936) (lf 2023603) (lf 2023603))) (node (node (lf 14832377997) (lf 139647037456436) (lf 14832377997) (lf 14832377997)) (node (lf 69823216672799) (lf 1144052852273938486) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451407) (lf 1153018271025725452) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072827) (lf 8560145030894435418160) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 1080990363466727526) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 139652607492186) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 8191210130727875624974) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211535) (lf 1153035867104346182) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646737) (lf 3359067) (lf 1646737) (lf 1646737)) (node (lf 1062946280693858444) (lf 9298140892434703007788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297806) (lf 1022431475360464928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 8191147086930162090010) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456909) (lf 837756401169678366) (lf 11879456909) (lf 11879456909)) (node (lf 8120639543) (lf 1144031961552699444) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 1044959921408114758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 8560226086891635212320) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915351) (lf 981886982408585274) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228325409) (lf 9372062984415078187066) (lf 4228325409) (lf 4228325409)) (node (lf 140202699579599) (lf 1153049057351761932) (lf 140202699579599) (lf 140202699579599)) (node (lf 14093884496544902529086) (lf 1153042462697816112) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88858040197222780681601030) (lf 1134993975837884446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 9298240003512342544486) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388457) (lf 1153006177068728342) (lf 132506789388457) (lf 132506789388457)) (lf 3178785))) (node (node (node (lf 11476885643) (lf 3359079) (lf 11476885643) (lf 11476885643)) (node (lf 131404458762415) (lf 1135002771930906670) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178579089) (lf 1022413883576811558) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363561) (lf 7231862355198526914592) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214797335) (lf 837764092583575559) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078618) (lf 1117019159478976564) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52233044189211) (lf 5903597691702104670220) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114800375) (lf 8117396144929766834212) (lf 17114800375) (lf 17114800375))) (node (node (lf 122606352326807) (lf 13825531982) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953832472922519257092) (lf 9150548944137946316878) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 8191048001141289992206) (lf 1876069) (lf 1876069)) (node (lf 9445881521099733975230) (lf 8191246182614638837816) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7046766631) (lf 126454441230366) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 1022431474018287628) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 8191102048734865047574) (lf 909355) (lf 909355)) (lf 3408175)))) (node (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 927836086473228332) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 140752723230734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 8191210135125922136086) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723245044590043142) (lf 3359091) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524526737) (lf 9372080992216517935150) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832787653) (lf 140749300523056) (lf 14832787653) (lf 14832787653)) (node (lf 958563) (lf 7231952427191074488352) (lf 958563) (lf 958563))) (node (node (lf 102815008776331) (lf 1080959575597105159) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309023) (lf 14630469686) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 8560009903114404757516) (lf 16980353243) (lf 16980353243)) (node (lf 141303956054201) (lf 7010591507102250238000) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1297054836638023696) (lf 15436144742) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 118211393151171) (lf 9150611998930776129622) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805189808295) (lf 8191147080333092323342) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178761) (lf 1153043563148984382) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598023) (lf 3244369) (lf 598023) (lf 598023)) (node (lf 3288702989) (lf 112161729380396) (lf 3288702989) (lf 3288702989)) (node (lf 122609573945543) (lf 1022418280818081818) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584211047) (lf 6125039693076896153626) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 3506557) (lf 5435957263) (lf 5435957263)) (node (lf 11363716797751741530148) (lf 1144016568389681204) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038939215151126) (lf 1044959920871243838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 8117450185926272122912) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454295) (lf 117656804573238) (lf 18144022454295) (lf 18144022454295)) (node (lf 140200551866527) (lf 113262180548666) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232641437727) (lf 8117396131735627300876) (lf 52232641437727) (lf 52232641437727)) (node (lf 2072701) (lf 8191237171017337569328) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 1144046255204073479) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 131956697071716) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 8191291195521168441358) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162391) (lf 1153049061244076102) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 136350985551916) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 1044959918857977888) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911023) (lf 8191183115727181119514) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 981871589245796382) (lf 14027202705) (lf 14027202705)) (node (lf 1515688) (lf 15301640244) (lf 1515688) (lf 1515688)) (node (lf 66526426882121) (lf 1022438075651555408) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007269) (lf 8560280130087163756576) (lf 2007269) (lf 2007269))) (node (node (lf 34636696838159) (lf 927853682484691020) (lf 34636696838159) (lf 34636696838159)) (node (lf 401441) (lf 9298086866831360507980) (lf 401441) (lf 401441)) (node (lf 1144036915530088654) (lf 6789077437138304417806) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304358953199) (lf 7305766438277950718008) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811120685952352403462) (lf 7527109338470707314718) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107537483) (lf 9372081032898448162936) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803241) (lf 6789122477532624715798) (lf 136905372803241) (lf 136905372803241)) (lf 3326241))) (node (node (node (lf 9887652990688889487364) (lf 3506535) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105872015) (lf 1135002771930923054) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080978823360118928) (lf 1022431475763118118) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 141303419347177) (lf 6789149504627947126816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5972959257) (lf 927836090298646572) (lf 5972959257) (lf 5972959257)) (node (lf 483381) (lf 918836583665713206) (lf 483381) (lf 483381)) (node (lf 104576584816600607743361050) (lf 7674485122781442850828) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783959) (lf 8560280132286187012132) (lf 17114783959) (lf 17114783959))) (node (node (lf 87421577519247) (lf 1135020364855738446) (lf 87421577519247) (lf 87421577519247)) (node (lf 13490495683) (lf 125358150811726) (lf 13490495683) (lf 13490495683)) (node (lf 107598678076771388835266596) (lf 6493974567954688507918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304359002353) (lf 8560226100085774745656) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3825606697) (lf 8486529181489698734110) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 1044959917515800588) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958125) (lf 7674638250666331865110) (lf 1958125) (lf 1958125)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p28947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7e421819f102a1f7a878d0f1009943de02690f70379448e3da88b10fae067a890c0d100b509c613881e6909f213c3dfc8b10f7d228645c88a10d5123d6183830911e9441e0cf91070f85447e2898b6ea23b0ef4274511ba1fe1e8288cc25f1221445e88b8b870a622e6a88bc5330a6e2dd288acbb71d8f2dec29e8b8e8f5b3b1c3d651138dd61bcc59b5111918e200e4568802a21f1b4c451c8ad11461aa2429c8a510a544363eb910b91621ed2884c853220f22943ed510586360c8458351038dd6191c26b84d50a5e0e443ae906d0b29203e43e880e90931bc425e88490b29440641e90ff91661eb287ec0db00b524a61868303125143ee045825295770c341818aba932b265402d50f9933a016a87bc7e30f4140de026903710a943c687887a2a1eb0f0407f84e908de43ce42990f1914a20fa877c2a500b51e9602687a51122215427450ed84260b7a875c033051d1f9645287e4a1d3034c02d50e78542439632c828aa1c71cdc2958fd6a1c308ac1138020a1bf0dbc1b484b0a1bb03740d150db822a3f8a83fc7390cc641fa86cc7390dfa196c3ba50c18dea43027f5c7370dba3faa86bc0db0345427e84f8774908f22b442345e3891e178a41cc86f1071435610990d381be016a409c81910254346402887d913621f2867c29304d5433606f84832197016415850498ada4122864c6eb0c8e1d52863c0d1015d431615c8020a187183435f850ca183039c16650bf8726165285ec4b121770e0c01050b98b5a19ba85bc21305cd42d62388454a1670f4c02d50b187ce123c28e850ca15f1cf424b82fb1faa0ae483a50ad8e7a14ac36e8fd70e9a42ae314878a8f9722c43e550a9a06e013224bc73d0c2208cc11a8496a14f08442f4480b90da202a852c487097d428e39e833d0ef14286315869089f7190427d509f8d6e0bd2447c6410ea917f644785fca13b19543b9509b87da422a839c6ff0ee522de39e86c3057241cc28747978f2e22da84cc4610ce1416e39983df0c46416a84bc22f0c25425605584568f3b0e3420b44fb8e6623043ce84faa1271cf4117833d0cc60bd435b877a90af18e442b506b8452215e04782528f3b215c3aa879d0d3a22d43a14fff9186215a27dc73309fa13ec2fa906a82471cf409183f31ffe424a3adc7310eb5424e39e823502460bea848c6dd0a561d32847c64d0eb53fe639e8ff8a11b19543bc48c18e5e2304462879d0f2e22d442c84fd09f617c4350874289b3124401042ad8e7a0cfc3bd42a9855a015415444d389b21ad426947578c9e1cc437783350ead422e32b8612a1130fbc1f58020a10f1cc43a187fb210b1cc437586470ead16662b68598a10715c432e83a50e0216a2840c3e320bd41fe19e8774a0fb082c1028588911715c42ba81e690bf1e7444585fc8f331e6442f507b8e7a1d4283cc6230a263fd629b873120f21d0c45a879d10ae23047fa50798a6e0f8432687310d3a1a843aa847f09f141de45c8858a0eb0fcc839c3f100410f961f483e5004111fe23f8858a0e301e41b88020a0df0a64337506da09e231a835c6a50ea941a62b985750041419e376853d0ea920c644d8830a0cb047c01050639fb2224a830c48d09ad417e31c901ca0bb0f7c398905b918a1e5c42c88c10f3a22d428987430d4213e282cc64120af1cc43ab50558ade1b6c3178588a0a708bc145503d8ade18cc80e47fba07a23023cdc79b0ff541461ad82c8a09f22b443d504d843e09a2825c21d052a09a2446c88d0bf941261c98598909321f444d8848a08f0954822c0d7055d410e0478254a083087c15b82ee8eab1cc43aa4883904e220a81fc857207b230c45a47f991361fe281dc7f91136232281cc1e50cbe07a281bc8910f4940d61b483a8a06708140d581ca9da300dc103827103c93b1e45987d88223124c284410f822200240874ec59d8a3b1c1da8ed0a06340c474582031d3140c60ff82011d4d3b161db83c11d8940be2b8859d0c2540b60d581c8a05700e41b683e3074d40a62b78573071d409e1038205049d408e8118ec307763b5a75dcebb076a0ecc75e4ebb9d8a0eec75d4ecda04e3b341d98ec2a04f0ee41df8ebaa04b111c1b683a6a0470f0c1df8ebca03f407c81083ad075610fc1b48416a0430f1c1e48416a03f111c7e9501d8e7a08a43095017844a405a80dc0370412016a80cc3c9087e120280bc65f0511405601c83cd00b5404e773866b1db1404674b87691d35403e2b887390dfa1b12806c3d70e3a1a242f447e391661f8a805c03700b540261028037035607a2803c0d701b23a4a802c037040e07aa413c8b1104d400e1eb805aa003199422d447f8f2e231223cc47900ae11fa7ffc6c30a1d3ff61cf80208aff15ac36986210afd3fa639b8fe89ff715bc2c34ff985ee0be435886050ea13fde3e188a50f713fd6398864d07c21d5435284f8902f1e6c40b4ff387a21c8a7f8c73b0926152c1f685069fdf1cec249854b07da143a7f6c56f071a163a406c8b910193fae29587489fd314ac3a8457f837615fa7f3c3d30bd13f96398885710b21e743cb88b5118a1d0c2f687549fc708a417c4fe18e62193c10e87571fbf17f4462888d917222327eec2b903d13f6e36682db0e153f6646188c09faf1b743a84fd58a1a1b0c17d44978a1a125c0104fd386da0eba2f1c51f0a0d17862f080590bc5) (ReplayFast.packedGroup 6 0x47061bb8815009946fe365857aa37b1c1c8ddc86d114d161e2ec8586871318c41c48ffaa373228446251978c5e465a8dbc071015946d607884d6a2f71b548bd51b3842e17928d8c6cb0b5e1c228d7c22905f546b61f0848710f221fc83b88391096140421b8153098146ae145828d045a07a28d4c4bd108e216a8d3c22f05e9469603880b4a1eb18c487a51a38f9a0dda8d0c3ed091e1484283519f891e14741c684b0a33b1e443db519b8f7e1e4a8ccc6df1ff5465e36d8ffa8f3b18c43ce519580e2431a8c9c071015d4646331918f8dee1dca8c6c51d091e141a8c5c6630ef146263118742a20718c488151878d924616311851322f240fc3a1518381a602ca8c0c66120e545fe29686350e9d45f626184f2a2f718d42968748a2f3121c289917787be13e28accd8f029235b28a4c2150bc944a61f084f8a2370f7c27e51038dbe43d61c68ffaa17f08542f4509f8dee41763308772a09720d442384bca08703440595041843a17f2229c60908a5407e1b483aa9fab16bc38348c38e62440a45cc023223522ce0199176909315b442445878ade161a458c0c921e922b637890be91571ce484f48a58c32417244fc039203d226e39e8fd491331cc48ac48918e764522444c739225109c601b8270910f084c87e48778c8a412a439c639208521c619490408af715ac2bd45958ada16520dfc025037d070601281c0837b00940de4379804e0de21bbc02706ed0dee013837a8107008c041407f804601fa040c02301010216011808481db00b407640eb805a03aa077c02d01dd03a601680e8813300ac04c409d8056027204dc02b0135028601580a0813f00ac04f41d9805e07620edc02f03b5075e01781d683bf00bc0ef437d804e0df20eec02f03b90e5e0188396873300c41cc439580620e521cdc03107351d6639887588b2f15b42cb486f917221c2354c8c30d5121b64618876908b230c42247ff91861ffa009c8910025208644888208fdf22443f747e791221f9a3d8c8910f611eee44887ba90832244420482d912220b2415c8a5110d207e452881e8fdb22943f647c3914a1f0a40cc8a51055201e40c88068fab20643ea484b90de212a3e9c86f0fa517f644d85fc90c7226c44c4843915a22aa3fec8ad0ff920964568872902b2054412482f902a210a40ec815105d1fce43688888fe321b43f847e990da1fa23c8c8b30f211fae45988628f9b22cc40e47a991661f323c7c8b10f1d1e9e45887ea8d53227c35442238fe6088a026c7a900991e863d3804c8f3f1e8402647938f3e0132009c79300251e563ca80128f231e440094859918a22e442c8500a11f1cc484742ef8e6a0bba3a1c72f0e851d76398875c89fb1ccc27e45018e66140227cc73309f113fe39984fe8afb15ac2be5169807245a28b5c03922d545960199164a29b15cc8a6513f8e7244fa896c7392259431e01990c6a28718ac8a1506b8c7241aa7f1c73d1fc5436e39e90daa1cf0894873508d8e72423284ec7392139428e33190a2a0e71ce48395039806e40e27ebc7371fad424639b9090a0fb15bc83e5035807240d2833c64d20cd044639d8110a04b00e4812502d840a40b2803c0d5200d403610b900c83cb00dc0f241e7806e079a0f4c03703d107b601b81ec875700e41d543af80720eba1d4c03907510e9e01c83a6875b00e41d64fd380723f4a3bbc7390eed1dd639c87748ef31ce43bc47738e721dca3bdc7390ef507ae01b81ea9fbb00dc7ee450b8e76142a284c73b0a110bf639e82fc8a1f1cec28745078e76141a286c73b0a19178e39d85e28e9b1cdc3a643738ae60dca058c033016102d601980b48b5315c42d440f3806a03ca07ac03501e902ce01980b2815b00cc05640af806602ba078c03501e116262b785888b1b15bc2c645a78ae2169a2d2c5710b49168e2b885a28b4315c42d042f58e7a0bd217bc73d05ed0be639e82f885f71cf417d458b8ade162a2c7c56f0b1d1d4639b87508e9f1cdc3a7474b8e6e1d2a3a4c7370e9145b6019916ca2b71cbc8ad50b18e7642c2893c627224d430e39d90c2911700dc4454d2b847e08ec695478f8f1e004a8bbc0ad00e645d603a8612953b37240a08e6c94d329a414b8299142929a654e829314d145ce1d5857306de1b128b8c60f046a08cc3628495892a00828b7c60f0c1a01ec834516d81a610f48b2516b887245a61b683a8a2cf1ab43598722a2cb01d40575163806600dc14451618dae15bc2c48725041e452a8afc6d70ba61c8a8aecbb50a7627ea8adc7330e622eea8acc64b0dd61d728abc56b0ada2f428aac6eb0dda2e9a7f9cdbb04be3c522c3c6d71fe6161a8a9c6fb0db213b4393515189da134a396cb850a6e2ed2395c72b0d561cb28a7c3ef014e01ea8a6c3cb07a20dca8a5c2df0e49452636c848f0d89451e0288017039545167248de702a636228a1c65708e21a5a8a0c56d0c961bcc0ea8596a25715c4895513f8dee44b289ec6f720fd44ae2e586f9225544ee3298692a2731b643924837913620da89bc5330ea944d6308841ea2670aec3625131856a0b4416447f591861fd2897c1f11909446e026911b010944b632a8774a257194c2d151298ab64272893c56f224d21ee43d88ad1069449e36b85d30b0d4496294841e90eb226c43a47b5805622c43da809a86931ce439e827506911e8e45287a30099)) (q (ReplayFast.packedGroup 6 0xea2659ccf519da1c14659535f8ae215d40f4535d8ade15d410881caa6b708441285029a2fe40a29acc5710ae6130c1d5535788164d561e7838ea6a70a8c10b8692a6a30b14611534f8ab64d361ea84f2a697013440a837ca69311542af5347879e03642078482a68b15bc2b8805300a217929a1cc670af232929a0c56f0ae2267c4ce85ad13454b1e06c92c6a67f036423d533d8bba1a4299dc53d13d54ce62a18b749d8f083c0e54ce98ea6445c7634cd599aa33a425c8c34a66f0a843495335842e0b7a999c06b20d14cc63bf909ca65f037c240532d8db61d42995c11b00414ca632086e320ad40de81b84e2a64f17fc302828aa64b06cc15d5323a0664c7c410c6331ff5133e41088548997132c26786c4a64308240f4531f8356071a98ec1cb206608442d1531b857208cc17a51c98b5247242d053198b1e08447fd53178c7209522bdc6cb0af54c5638887170d89481e06e9206a627047429190aea6231a1c33e8612916f1b0c45b530f890e140281fc6ef20ad1a6e3dd87d08d331a6c2ff8698915b15b445644ffa07e13fa986c6610aba0ab2985c0f109b54c267498eaf06aa3a8245bc50f07e622da89bc6ed226d4c1e31982528a4f149c7eb4fed8dbe3fb2982c77f0e954c0e1909056a60316b431f906ea5ff1c1c8dd8594a5fb1c042d0506f8c3a41ba930d26120ad1aa615a86a88d8f0e4c833853d119220dc21944bf8d461a7435086c71006211c16584bf059e137439352fb835607928f4c6c325be47a417d52efa5de232297cc86f112922be45788c6a5ef22a438452f5891a13ca2bdc5b50af522a643788a8a5e73f6482b52f18b5a15ea977c8630cdd4bb68318754a5d7164c7e751c78ba2471c2d445df8bbe016a974c4790906034c22d52e782a64a22972c26703ad4b8e40e87bc8843179490d85ea883310843018418a5c303243ef8468a5bf0ae411982faa5bb1fa441152db8b26076296cc1c325af18cc2c4483f81921f6c41f819f08d204f42118ffca5ab001404052d38f7e1e9c07481d7027a096405652d1819e42ca3e4c6270bcd116640e87c888a7114c22c52cf806200b471552cd8cb61dea965c377102a1eca964c0df09054b1e2088482a58b0364240400f81d2003c0eb52c3853201fa960c2af0426085439552bf891e148408b8508a57b0f341d652bb8cc60d043bc52b98bfe182420e528782ae13dc94352b7826a3d5a95ac5ad17493f463358fd0a567016402a84808f6b01943da52b1855e083412a52af87721e8a956c0df09024aae02c82aea553180c308824ea54f10242098612a54b07ec012802d01f242a2253c21707b21c842f5449b8936129c362527d819a49f2951c1af03954a862c285eaa53f131c079529d8e420b8a94dc58503954a6609e80f0a52f1eec435529589ee4a2a949c00901014a4616281a703b54a2602f9288a51f43fc3db528d80be0272944c09b25121eda945c0e1021a03ac3e187cea51343fc040528780c201fc08687cb0f553ff603480cd015d154e1f685530a1d125624a8ffd09a14a1611491af0572094c12a9283841a072a92ad08924a94a0610781c8a4ff051c07b926f01c21ee43e180eaa4fb01a404848af90861c22425c84b115d49ee29991f0a4f328cc1878b50a4ef033402d52758a662eba939c5ed20ad49c605e80bb1d2549be032809aa4db032405f8d7ea4d71f0c07452698782338a878c1f121e1499e6688c810b2633aa1a4c0d104ea0d244595265892a1352931c6b70d86135280fc3c7203d498642188c6a4bf069c0de525d848e072292dc27501a20a9a92cc30f06060c3450d5257819e02ca92ac65d0c25494e0a98d82a4a3181417d5245863e4912927c1fd2151493617b82f90d6e182c3ba524b845e0bf2924c6e30eb1491e08182faa48b039c37a923ea4070cf4901524385660bea920c6d50e4548fe168923d856a0b2a91dc0e7059548e631b874a8ff71b8c3fd52378cba1c041d285a0a46b06ec369857ca4670ad445152318bf60bba917c6d50e4d48b61128252a4570894145522981820212913c663067a1dea912c20d055d488e16b870aa443422430947fb8e861fec3ac5171a2e20bea83ec6d720f9487e37b8776a43b01a401046258c4a1d0a90dc6f90b51486637981d52282434686882c8a08319448205217846a0be290ac3e107be2d72909c5ef0e85484635488b4a41f075478a520d858a1c2a905c61104a5482607386f52149481e06a841aa40b08240f552038cc608bc455520180ae068a8ffd03f09f90e0e1c184b0a3fb18cc2c751fb823a42ba8fcc6370ea147de11482f4a3eb0f9c291850ca1e343c423551f38f32232c3ac51f18dc61b247f251ef8c3e1b3c3a151ed8a5a1d428f5c073016947a611a84d8a0fb1be483e518d87ce46328f3c6fd0cb61dca8f2c639011e10727f2cfe509f217c42fa87430ff61d528f1c3270eb147862d58722a36b1be41d2848d09da46d283ec5c720f9475e7bc84b91c2d41f62d085a70bfe197c83e91d703c9477e24784b0a3bb197c2d051db835e071a8ecc63b0c25475e0d58588a33f0da41d350f5a33e43d48eac3d909e5474e32d86fd07960f642d051d18cb61bf42d485a1041617aa8e7c48d0961473609f8e229d9f3b64767842b1b1d472e41487cd06f1472610581e4a38f06cc0f251c5903e0df28e1d07709f1) (ReplayFast.packedGroup 6 0x49562b89254892b156424a51718e7a45c2461c56d11853f7e3988fde899f0ef4267510981fe44229edc3b327b5501e07c9406a76b07dc9da51c78d6e471a8d6c539235945ce01c9172a8d70f14a35546581725192a26c6192899507e0a9941ea20f03848835427817e509a2a3c0650a8d4b9e05f92e6a7df03049f752cb81ee4b2a363c64d0d8d43d636f90f4a927196ca49503f8c8240fa076c0fb01d90dde1e28376a85302fca1453cf817e4f3a9e5c3bf27954eee07d93baa7bf10249ef536d81ee4db29cec0d127394d4e3169352a51302e494452d1842e4b4296dc1f725b546c637291b0a90b035ca42547d888651f294dc21125354fd606693f4a5430844950529d842e4a722c2c3d30b09460637f9180a4bf07c492f457b8c2e15ea9c6c60127194e9e0c393a6915b1924456528d81724a3292ec20d24b949c605f9270a4db032c93648898dfe2222138c20704e121c639a8870a5f7081497d5377819a4dda966c6fd2599149e31a8526a33f0f1c8cf516b879245aa81ac3c72069524e37e91c89fbf15b47ef9084a923051c0a58daea91f0b5c384548d854248b2a2bc6f728ad142e0d0805a87cf0f9c291850aa917084c02d54898cbe1692a43c38f003a0242a42c20d048e0ac2a41c20d038d139626480f289c3138402484e4a9031b7c2c6547f8f9a2212257c3c9087e0eb2250c4a1095e1b12076c4b901c203b2a3ec18d230551ee01680fb0f4551e60fb8579037f069c0df54778dae1622a3ac657055d4e8606880b1274245d2a39c231050245d2a38c0d3088651be0c39192a8db199422a546b840651a608087a2a84b18b434a437782025092003c027103e1e8c0038376a8cf03448db546588024a22a31d1d10bc151860a0939aa00717fc305824e80f30854801407780f201dc309545f88865176069847aa8b718ac30944cf899e0ddaa2cc6ff2259515e3c0909ca8ab198c1a08774a8a746bc80e9451823241a2a27c0d11165513614b866ea89715cc2b886bf0d661344a24c3c90751507e9e680e1283d511e88587bf01360024074428d80ae13ca142c28d0c160a12135c64504d551164f5855b16e94cb6317932ca88718143a850c5a0d21b641b490c50d894bc630b92f0a883033c8c9543f8bfe1dea424c3930b5a2122a1ec50d02e2141aa1dc5550eed4fe61dd836708524fe2a0ad0ff282950e63138588a86f01540d1540785ba501c07453d3874e4f4c1d5543587fe50c602f9430a86717847f6c6311fd950c605c8080848b0914309454589ee1512a17c027077642a2a16c7ad010150ae1e5805aa85301949e752e787fe4b9aa13c159279d509638284e8a84742a43ee819ea843199c23c52cb827e067a12bc3fd2596505a126c24d0c0a095aa0fcff701d1507625c84e2899f133c271541b838e20840e5541982f6068a94bc40f08f5151e05f842d09ee026c94b8546a82f03141fe8080a82b018404054138dfe155c9de541189ee27c2883c0f7027e441c075540f842e016aa06c5212817123c2865409819e068aa03c80b0f8d501610482dea807017c05c809aa80304f40d153ff8ba64ff63138692a27f1e0489f53fb87960e9a9fcc4bb07294fde0c580f4a7eb3ff419d9376a7e7084480a53efa1fe1f349f74509891e1422478c8f100b54fc63308778a7df10041bb800d01014abe01892aea7db06bc15d53eb802a016a9f4c3b5085211a29f3c183276d4f962008080a5eb015c97a53e380aa0b7a9f0c3d501ba11ea9efc43b267d4f761b5838ea7b700c41b391c0a7b3085c2f353d796ce2ebc2898bc0a7ab052c9b153d38cba168a037c06d00de184a2c2c585071d4f461338098a63f081498f53cf8856026a9e6c15324dd4f2e1b38593072d4f260c291b6a78f1b743a653c5891a136a9e1c0d500b54f061ea8482a77f0ecc1b3839510530ddc3e68828a77b19843bd51818aae489a224c557230109e6224844f0c2509be13782790c254eee25c80eaa7730f342cd9168a5430f4c9505109833e442427153b7898a03d29dac02f0772164c3d087f103b54ece01280fb005a0f1492753b181ee038409f910701d14ebe2259164a75b0eb41d78057003a02c29d5c44d074d480690084f2a75307c40d381c0a74f11348c953a5890211ec9d1c62b083d4e86039826f01614e7e1e3844d233d400e06f9002a73b09cc0f3801b01614e6e0328098a7331b6c0e55397897230e29cac35d06be32229c9c07120d149fe05d927ea71b183c9c65391806a41a408980f0a71f02ec60a538d84aa4ad412953818cd6315a7f4c6370d5a3fa2577c56f0ae22bac57785b115d944be9c0912f18e54e2e066938980d202b29c3c0c1270b018403f52b58ade15d49414ba98ade15c45d492b5173d4e0e0bd828e95f72bec57b538183fa07dc631537f804e009463450f7834e43da9bec423267d4dee06080c917ed4de613a82aea6ef01a40585375a6ea32640f98c84a6eb08040fb8c76a6b30f2c9ac536b818201849b5537380aa0b9a5d2c05905cd2e8e2b78571173a2e942da8ba2909f03ac42784e295f716b457d537195da16bc57a536f817242a29b6c0c100c204fc9b5c07f0f5b1eb40cf536985ae2aa29b3c56f0aea3b1a5dfcbbf177a16d45e14bbf8b5e16c45df53658af2314a9b1c0f701d54d86018802d185d33b635986bf0ae215cc26b84d5087e))) (q (q (ReplayFast.packedGroup 6 0x3f5aa12c2a12849556eaad95c70ea61c0cae4c52b2155571e36e955aa4630da41c7480d901a41dc91848218dbe20829c1c17d27054cde3168659266d57160a9928aab87195c22a5135a26a215a910c657244157062908508909f03ec4274795804a1e549d442cd805e00b41665231a4621402a86c6232a1956c6304841eaabb56c429b955c972327cc0738b90ab7f49f4a6f83ef08ad56f6290854eab770f143d1481385ae0b2a408d057210a19345c545f5902623344088799090e14cc3ae85f50a0156e632c8288ab6f184414455b589664a2aad9c3a509b556c632685370eb914f6326853d0eb92a263278a88ab5f089414455ad8c06182434955ab8e02197c2d14a898c9a2a221f4c08907d21072983c229260d48f6169923cab2708a415352fd900e0b2a2e2c65f25f9168632987010b8a1682a64c2b515b14bce2a883ed2992552a939c62d0d251d0e32995928be7083c80145efa4e617bc2f992f30e8553ce2da94f2a537089c94d55a985f2182caa251ed8c6a47b2ad3c56b242247baad2c39f06e5568e3809532a283083c801935290e3015405191aa901f16c4438880f2281564e3139592ab430f5c23d5591843e5642acfc20b03d549ce39788a11146231445d9272ab3b16c42ca559b88fe44daaccc641226d565e30e861b147d42560558665212a5656308828aab27171434955918ca20f7442f558f8eea1ddc3308560ab1b182c129558b8c4e3fea939d2730e85562632685430ea9561e31682528b33191c2cc55858a6627baa55c5b5177916260e394ab0b114e76103939cab07081c155558196da2e142308bc6aaf755ec561557f823a46baabec1af0d89153e08b854eaaf72b8c2308acaaaf31bfc36255778c521dfc3a4454f8a9e0442ab8c7772ae21deaabac11d0a4a0bec308850caae715449de55718caa1e32ab7c2cb01c61352ab6c321064a29f2ab0c3252ac13f7e3238fdeaad73a346fe81471b3555a635b877aaacf22fc8c450ab8e9a42ac3a855658a822e3aab1d53b14ba0a4c54b554faab62ae41868b50a4f3553c93c55618c9e415a99dc54113e14ce699c854126754ce699c89eea5e74bcc45a555f864e2782aaec47f22512a6e54d8b5315030c945405555aaaa55742a1853b16f555765db8539170d556e181955985fe2b9aaabd55715ce0c2c5305557861a0c3c510555593fa27c429b89eaa12f196484b53178cb24c5aaa9d37703292a6e18d83171535554610382a6aa9f0c0c1808a60aa9b1ce43319096a557015c955554b8aa24172aa4c55b0eed551e08a8560892f047424b54cb8aaa0cfc09094caaa8b1bfc2ad82ac87cf045c1f355438c5611c4a725445a88a27ac2ab89eea88b04f42ae9444aa830a84a9fc22510ad54f623883e323c954ee14c8297142154e60c98769032954de1a095358aba4ef2a99d4b723911aa63549222aa6353ac20f46a98d52229aa97c33d234d1aa637486a8aa5b196c2d0552b852e52f2a8ec6ff0cc65472a94c62f0b1d549e2ad877aaa4b15749665523852e548aa8ec55b2a39548e3228670aa430cfc86d536985b64da2a8fc6632a3b0d043bd52238dd2488aa8dd4d7063e1da474e8da5028e381aa8cc6590695545e08a834a964b18343624a91964a0c745485507aa0e020291dc6f524755456117951386760be2a88c6f90b41543e35886b70e5154361ee85fcaa1700dc01c85a88fdf075c3f787c4a9a318fca68550980b2079aa83d10108d15416319858aaa07051c0cf542d80c20304a16550190da19baa7fc6430cdd44ce00f9132a9fb15b432485fca9f7190ca7a54f981924ec2a7bcd3d07f634e2a7ac4610cd953ce2bd94f1a5f219b23cac7e90f2953be32d86fd0b4553b61c991ad115953ae301861104a953a696685e0a9cf186c30b8b70a9cb0f8c20e49cd93ca0c044e654e39ef60ff469f54e1828236b2919c6e92465537e06b8090a9bb3a5c72081571bb9536e6c281611bc50dae1b583f4a9b336246f381611db9535ea488ea51bbe05846c05491a922384c0a78d5ea9ab390c75281571bbd393e72781411b2142663219098a9a7053c6ae4e019ea6052c70051bb85ae07548dd54d18b6219baa67ce511e5613dc79454cd9e56052c6fd4bdd867a2f5e11782f897a72f745e985af17ad2f662da8bd8a9970bf430586110ef6532635a850ea4970cf492554c786ba3a52a62cf1f06be3a723ffc7ff114d530e2ff8609082d53061ba8416a97f0f4c2f55443a8860beaa5ec6450cdd52ee37c85a2a97301344178468a96f00e41d18020a96b08240f354b38c12143a436c86d11253e0e10a82b09c1f3e0c70784bb1ee952c602b90caa95f037c15854ad850e431c14745898bd2162298cd3190bd23feaa55d4a500b20f4c0e38588a953045417c42f7822a0bda8ddc6e50c7e16c42cb91bb0e11529e06882b0a94b163c98c81c6a12b199484a503f864240faa51c22f06760bf2a50c3270a761d628e1d137090e14cc8e188c4a93f41bc42f8892a93b18b434b4269859209a4a4dc7f9100952662da9328a89b1914a26548f8c72107a994c6e9291d47fe1ef851323fe47ba977d2ef0dc60d6c99454978c5a5256114824ea65316d4457c8af26514bbe3208617265216d49775027845218b48135317844a18b43095283879a0e9a85cc2972171177e31c93172506094a2eec5dd0bbd) (ReplayFast.packedGroup 6 0xb7ab67d6cf199d5b36b668c54a4d349a41e283c319b949a69348ceaada30ee41db8ceaa6af15bc2b99356ad9f338c2c98c7ead9b31342c98c5ead9706241474cdb99b633d2b64c71f05c95b1e2b8857526415b16660857918d5514e187830328a5336e643859319b55aeeb5d94a2ad87100445c494f929e26f40ea8926a95f084ca5756c18e3e0b82b5fccf5199a15e463a56bda6ca317ab5dc11f20d1514630786c10c020bec0969450ad27183c3609692ad7305e40d156b787b20854b2656838ade15d4b4156b598da2fa41fe8c68ad672fcc1ff8cc2ad630bfc5ac56af861a0c0c55f56ad8ade15c410b96aca8a7181c30686c10c022afc49b945314555ab61e985e6a23f447c5e656ab97fe30e49b68c48ad53037434b56a797ce313c11e8c4aa8a30954487945098433084602814718795a9610581e6ad47021c12a56a1840e222ab4fcc9518e208f45fd569d9912319c11e8beead37301c1ae8c0ead3331e42c98ca6ad2f103c1c756958ae215cc26383aa98c7318c2bc8c7aad27514417d5365a6ca312ab48c133024e45ba639cc73047a2ffa88fd11f176d593e30686012c9d108610893f307b21082b43c5750ae65a1ab47c17503455a36105888aad1715bc2b8968980ae01542f25687a656430ab42c66b19394e569ca8c5106b6313ab41c20d03914e0662f9381189d5a066388579198d46f639383d92291165e37286cb0b5e46f42cb567f8d6615bc2b886ad0bc2082cb3ec7272cf70f642f2567987aa1202b3bc3d72c9943a61ea90e8aceb18647fa56739e9e3bf411e8d4eace313b4391527b890e49ea7dccfc11b8610ac7dc4fbd9b8210c47db4dc79f8a3ef42158dc6acdf1bfc24994ca8beb0fb42fa566d8cc20f8c22d50b58cae00e401983e321693f563728fd4acd716b45a656698cb61bf4a854a9d953a3b9ab33c6570c0610ec348566587960f5422856638b965442867c21d219d598637783212261532e01a803909b517be15a85eea6171adc98554b38242532c35b86c3296553ce5c98b9b17322e5c30f864129e550ae26280f2a0a30ffc2169288a09b03ec9454881807250aa403c651056e0c5437a81d5164a22043cd880720a24132b2fc11d1fc5526e860949b04d959761748342acb7060407856598a264622406c0ad236e485a2fbc48f0a42587a2fac66108b50bbe29984870bea203417788c50bee1d72b2bc3c90755412637685410eb92c9637890488a1f1cec592850eacab15c438083a50cba1b1499285a8abb71444aed56538dba55dab28c0d1055d527e30e949eac9f022420f564d8ae215bc2f35639ac7222d2b25c5a90b460db494156498c5e1e32b23d2350f19591610881c884670ae411982fcac8718148715641a0fe0aa25e5c31115c9297e5e58a5f06162b92824c649209158fe24388a29fcb14cc3768fe497972b9491a830d179547ce8f984fc90f7199c3c545998b3221ec21b56298b5258a42d1563d9b66385c0a38ea8aa63199c3c650f7805e43da850c655214152cea59877aa9eb18e4a9852ff890e042428047358ad61cd444994f48dcf1b9c1c9864925fd3ace7598ee10ed23b72a7ac64329e9564632991c88c4315ac310548d8c5a523239ac7352b2158ee7a185791de1554606882732aa151060b69440a5ff16bc97f56399fb21d5ab1bc51123dd53d62da94f4ac6b0c843ac46218c424102b19c39f08a1478e37191e2ac6314dc84754c18a2253023f3c7e7101128162d68a048eb719043ad426b852a09aab17c5ad115953b637894ecac5b037c23e562b8a6a45e2ae8c5ad2ba10e861d091c8ac530f3410885ea8eab1a0c309464d8c9a14dc3aa560d87c25832a26c86328992f562d885ad17a9589e36c8726a1ab1b5c32a86f721a958963308450ac470f2c1d55621852e4262b0fc3ed0aa2141a2f1c5e30c06438ab0ec13509614ffe3c19602a1ab189c2e993ff0b0e1a4486a8724a1f718b487d561b80ee0492b0cc0db0561585e0388124ac2b10ac718561387ae503ab08cdc7028e38e2b07c2db0d9a1c22b06c64d2385582e37b877d20b958262ae909eac0f0a6484c5605822e42c22a9c1170aa5580e3148feaac0306d415d52e9879e4ba27f7c1171fdd4c0e3779302abff123427684d4abfb114422a80ab0ac557ee37b877aabf320dc21b50f783e243da007c7c30fda003aa3ac05f0131513e068944f28ea02caafbc6d50e914b2e0a380bb259644349cd55d386b23da2292c0d70561125eae98525092d004e00987d10215544e11781152a2557d631c822910e6023c1c681c307ca107aa8bd1f72a2e46baaf9c5352309559e3cc9566abe3121c2989128abdf0b847b455ed87be17f2af5c62921c557a618082ff1455579e295932ca2830a8c8a050978e7a425aa13c065284d151e0ad85468a7b1bb429e45998dd61662aa4c6ff2a91539e30c94e6a5a300cc9684ec7835e3b1aae9c525023a0bec35895d31135431601c90c4abcb556c17f8ae8abc701542f555e18c561a4a91ac52b236318dc7eb48a98c4216bc91a88a92361577e381878aa0e717fc83953318d564cc2aeec3d508f5576e31b874eaa5b1bf4a9655d9836207b2aebc5b10b5e2bb2aeac0ab2001574e3018750aba318fc33655c580ca5712ae7c6ff2615426630d9098ab9b0a841a255b38e0256caae5c7032b931b74ae455c78c06)) (q (ReplayFast.packedGroup 6 0x330e27b84bb251505ae617935707221acc303860d0d7e4374a1e816b02e205bc22d8bfd0ef63042660cc2f01262f946458065014232d63dc87c318f65b945f14c8b81ba05640a98bf12d1e2f8a63dc0e1277612a45fc468d8ade15c43464c69876e51a25bdc56f0ae215cc62b83cf185e0e3c5f383f70046017c05c808125121ebc3d5813d2216027412c8b7b2d1a313412f8c4f0d1b1a348a44b7b98be2dec2548c5896f70ee4015946b18a24d9c62581fd28f603c4611451980fa14645bd84ad18b52dee03e809308ba2cf6099813516792b260f4912e8a33024c22e83b500fa144428c8ac902662cf6306856f0c0215cc20e838f00a65a42564cc3d025a02fc5f3805f07fe541a3dec7690ac9146628886bf0c1a040c28680650722181c049845d08aa0ed405f856f0ae614641fb838f00a60f4c56493cf0f7a20bc2368b7b0a2615bc30085710d5a1d44b488b89171616b462f4ac98a221afc30681030a1a183c36086010d5a0bec3a88ac9168604245be4ac98a262cf41838ac88a33144430681030722181c049845d08aa0ed405f860f0d8218043568469107620f488587eb28520bec3a8851906062cfa28cc51902122d0a3dac0bf0126181c3068571206a407c211845708d2133441d94510f69314e67a968519cd31063ba855e985f15bc2b983cf2d2d304649b86b30d7e15c481a84db19d12fce66a8bf3096a12dc6174bf399a212ec6194a3fa51e01fa262c4b9220d01f603e8c69098a28fc5f98c11025e04e48b78c2d831a03c2608c4c526d92fce26293b0947f1acc35f80350072135a262c4c5006e31ec028805318d201f49ac8cc10ae2267c27685932c9a332a262cc6900fa1314616925f198e13ac834964f1822314c099969117e64e34a2f96fb2d6628fa608d06918d201f42628c2d096633246458c4118222fcc652c0c1220d3046634807d098a30b407b84b31992497c8348c8b1882038407587c50f76593c2759359198201a4608942924fe4df46614c8b825a044c5f9938d2df6272a5dfcbbf14bd31a6b6c8cc501ea30b492f8c692d0e430c096812717e6314cb7e8cc9271a233a634c07d26b233049578c7b198a03d461686070c1a183c2b8856118d200cc6088455133e164c6659677268a329434682c51916458c88c4c6980fa33142b1935919824abc63d80f5185a15c4634929d1996164c5948ccd058e1da465a537f97622da42898bc498d3331403e8563194a5bcc66280f5185a4abc63d82c501f241a403e85610ac64d6466086b30c0e18342b785750eea5b840e58c6926fe069cb73934d09e6330c22a83d900d2332c5f980c527695b9e278871b00b6332c05b93b4adc31acc303877500fa4d6466092af18f615c402c84f30e36332c2c98b28a55f331407a8c2d00fa1acc303860f0ae215d43568037255e158c2b096d903d25b1c51581ed28a60164279872520d21da4054828aadb3331407a93b1985a497c9b6c6bf0d5a12c292fc12f24bd4abe2ba85732d0e4cac92fc1351882314c664925e998b01f46628177031e314c1a98cb4998b30b49578cc518814abe03e9701022606248348c11196a00dcb6c8c7b2dc24a061638910998b01f430786c102063314099817b02fa0bec65a82eb12b245ba662c103027a01f435f860f0d8215d42b986ad18a603dc92f928105f64db46628cc3033e12c43eb935922163304a148c1100664872662c0f700fa15c42578cc1033e441c3ed84b9198a4d341ae8ca526ce5b1c390937f225e4abc665536d8ae2032406380bb1986322c60884af006606442218cc100f232d49ce8ccb05d631ec2c98b4ca503314c5f980c126da4ec49408ca5058a5b9c63d5281a50243b4645536da6da2fca92fc0e102722fcc03096fd270e1ebc3d587e50f96042c17f835d2dce329463d936724be31a2b7fc68f2591332609f814718825c046084bbf8ade15c45df407d99925bfc663807d188213dc30686bf0a0e183c36086010d5a0bec3a88b4906062ed203ec07d025a2fca03ed6ff0c021ab403e97078ea25c169c69556ae0703dc0cf56ff99921294662812f026a04e46208c5317e6051407f96feae0300cc9c956578ae215ccb2b56ffa6d65bf611b96fb848208fc634968319155be6103827311155bde394870514bd5bd613a93c8a50315bc2ba8237047a4a046344011a5b6164c0088398acef085c3909676ade71da466656f18192067a3f3c02f03ee1e7a0dec2dd0fce06f2b76c0352dda5a42b77c1272dc95bb60b990d6add705e486b56e9842a1a2c2f256e7ad8e514c652836119155b9601a916e83af07d416281d6adc7044c83456e18ae215d412c826703da31eab6fc0bb018e3032b51c60f0c025a8ab6ec20b2ced59fe35986ad2cfe1c92b6dc5af14bd5146a28813f0282300ab6cc6070c1e5b5e0198037051d5aee1638c2a96b31a2c5ac51bd8d6615bc2b886ad237a1c92a29c5710aea081c0f450eba8a600dc8755351a6a23142875c6070c1e0cec87594529f073e0c63b54538d825aeaa28cc2302a6301a7c1c2c518512d66b458f82945715c42ba820b03d124de2b786011456451c49b90e3138a0c44183945112b928ae5ac8fe928a628ac1809693157d514e18582ff2d2628da5acd45315fa0bfcb498b58a8a70c34a2956d5984e30e42c98c2ea6a34d446265211890e1bd490856d380b2) (ReplayFast.packedGroup 6 0x31e4b5d8ca28d2715c434982d115ed1a4e93396d509720b0c65b45e78d661ab43948a5f0bce1a4c3828ca7097230aa349ccdd29f230ca273c6b30d7e135c02c86ad0e5249a434987b509cd0c261848ba917460b4cb4c47b58ade15c452f8b930b5e2e52349c6c124b63fa48d78b9906062d121f4c07d06ee30b435986bf09a203ca0b5c56f0c0215cc0b54377806615bc3008573078e05ae1c783e920d1020e03e808302d60ddc0198133271a180435687512d0e00ccb4981332e02033c35986070c1e15d42b981a32d7205cc0bd80210ef6453c49b8c11197a496488246898d1e1e322f3cc4518921c1461f44e799d632fc62484e718710dde09a8082861315c45778afb2db616d457a416b8612020c0b5837689cf03840aa884e86ef049c0999691171231a2184c0830bce01f41848b3d2d221a249a2430980fa020c2738083019e179c03e83d306ee15bc2b9838f0f6a1acc35f860f0c0215c461786890d2612042f285e10886082c108871b09a20944443970117e6149c526969d06122eac58e82991f050c2630786c106220c2417d8ab68107179c0b5807d0106301a3dac71d2d590dde2b785712dd1020e2b7857301060f4c1c780330c1a18042ba84ad06ee487420e43778ae615bc04184a918b20f4c1c783f70ae230bc3448693201a1a345f385e518aa314462787b503de00c41db8101161d020e0198377079e034c529948b095231642b8869314a65be4b668b771896317c359856f0d5a3144394870501062f3c0dd8af694a730bc5f38c4f0186183c3008b7704a25a9c62f85710d2631541dc80310ade15cc1e7838f07ee4d5c62d80d3189607f430686bf09525c0462c8083187a143462880611172020480d80fb0f5e3134b668c230fda069c0ec8a5304b213dca3e8c5c86ef2ddc01986070c1e18042b88575095231641bb93810d2a2efc83480692d4e094453293210ade18042b996cd078e12b41f4838e86ef00cc2b9857518ae0ddc0628c2686ef2ddcb7c80d1006615d42b98377184f48745f34377989a00bc2548c5918be315c1e18c4b03fa009461390a910aa43b41bb8c50984f12a462c810118a2084c02d83c72d9a0e1c2b884ad18b60ffc5b44bbf98a2317c35986ad09ba5bda5bbd36718a2317c35986ad09525bdc62c4b0f818622e2041c56f0ae60f3c1c783f7185e2f9c62c9701187a018404187af10a60dda2f3c16b0bce31823dac56f0aea08dcb2296a68bcf01f425485e68d27110481a45e780fa1ed434984e70bce4b4460f45e78ae615bc1e9838f0d5a049c85880dd0d66181c2b887270bc2179cb6e847100a240d4b4881a3184e05cc3b9944b17e6304461a8b0f195e0b1464144e787a6139a349c69316ed2bee2b88afb15dd139e306856f0c0215cc273838e96ef1804303869122ce2efc67a44e78a52139a349c07d079e03743da86b30d7e1a4c2408c1f08861104268857100fa407c1e780dd0902459c303860d08b6221c5f98a5f0d66181c3b9807d079e40a422e856f29e5221e0b980f48d270f3c2b78573071e03748b386070c0215c42388693206a307c0198c41110e32cc61396ed17e62dda634c571006600dc6098c1d1816164c4cf4c418d661afc0d1817b02e6136a3dacc1f019e00cc30384230d66068cb71817b02e61ed43b98c1119e51ed629090c289cf04cc20e416b80fa05ac27387b4984f1acc30386bf03462d040bb817d23ea135c62044e780fa024c2738b3c9493338c2158cd689cf01f461780932dde01f4254856f0ae60f3c1c783f7185e15c4211903509ce1ebca188bf517f22f8c1db84b9024e2f940a987cb81c2213a273c07d095215c4211903509ce2fcc35f86b309ae024c4c2969089cf1f0c2548571206a1afc35984d70ade15cc1e7838f07ee30bc06e93570126181c3068481024e14342af856102fa44fc3ba96910d12014409e82e709ce2f945fa8c7b17c5139e015802300be02e4a1887ab0f9629242738ca728d6335a524cc33188a054c070810b05d632ea273c0b90046199c42980dd0056024c303860f0c020edc273947b18d230ac9b3901b184a309c0d38a490d1a085c1448c2904a2016c11e825f11e52926613882b0fda30e4b6a92db0b82097c38190b71851139e06e856f0aea07bc02d803709ce072c89744e7808e07bc1db856f0ae2179c344870309ce12e461d47b58ae2108c81a8c550856315c2b78573079e0e3c1fb8c2f17ce50c43d78853185e2f9c05c8023079e15bc2ba84a918b20edc3da8c23097251ec07d81ef09ce072c3818c4b2c9a07f462f47b5812600d49c8916e82d701f430086ad02d6292462a87b526ae30bcb834b7b8ea2555a3dac56f0ae60f1c1c783f70ae240d401c80930c0e183462b845726b231641e08b7b26661ed461e4b7b8c1a1804256841c949301f42b7857314920f3c617838f07ee2dec65a8bf496f730bc06e809316f62e2601c916e96f700e45a0d6e30345292603e8093167914665c48a4906122d020b5c09300fa14645bd816b167933060ba80f082d705ac2b78573079e0e3c1fb8cb5a51204f486e416b985e05ac5f68127017a30bc5f28cb517c6054c9e687b90f8631ea65ac0932dc905ae617809302d62f940328c8b1982010465a809a998330bc9ab8bfb01ba330412c96a117d6099c5f8968f17ca322c0328be319862ff4662c17d21ad)))) (q (q (q (ReplayFast.packedGroup 6 0x22c603e83750c1a180434791252781222e03e856f0ae2300c60e8c0b181e0b144a28b2f0af243f41068c08910b068c10983d511161a3c442488b8c0e18343078481055e4e0caea4885983e220e019948a909f0f5402280c30172076c05b8c07189e213c22184810d1e3182427ca6503b61a34b7c96cd18be31540198c2300fa0dd435986bf0ade15c462e84db09762e749b2820d21d1170603e837526d9116625b80e102ae213a02ec3c919d901160228bf500722f8c0ed8be7008201f41ba86bf0ae215cc3568135024e2fec5f284b126b20f2c8348bfd0756017427b81572b6901165f18045008602dc03e83750c1a180422c84b3097612e45fe8bf9110a2f8405f80bd17ee2fb41ea934d0d1a514c3818bff094a2fac2c9841f274a120c21186672796220c2e0445980fa0d9c5f1845917ee02fc5f0970117ca03844458bfd0852055c515488b817e2f84442c1db17ce02dca0c445983b62f9c03e836717c60104022845917c202f45f6868d17fe049c5f280e1191603ac3e2882d0732164c445445983b62f9c03e836717c602dcb808be501c250045158423026a01f41ba860d0d7e1804356841f27c212c2184c03300fa0dd4359860d0d7e05ec09a93a52d0e0f5426b856083b7011405b807d018202ec45881db26f62f8434696f917fe2fac5328bf506ce164c1848be32e022f94070813f110a0e6422c9362910b29945fa807d06ea183425d84b917fa2fe422183d5094a4e92184c0c103b602ec5f080332726076c06088b101762f84b7c8beb26f61a345ff8a6517ea164c019807d0d661afc30786c10ade15c45f282fb169a0bac5f8827503164fdca3e84d117fa43a40a2820d13fe15e45f441db83b6020c18441db9162514c05d808303b62774609807d11621a3460e85750ade49746048579008a010c35985710d5a302c2c98ac915de2f3c2df8723110a1a3c3f194af046e51e2577c70305c12b2660b8c1d0d6615bc2b886ad0e52303c1bdc705179d076e05d808313ba304c03e88b10d1a30742ba856f24ba30242bc80b70ae20f540ed8c0328a6302c2c989a92916303c1628b2e83b70f5403e80bb01062774609836711621a3460e85750ade49746048579008a02dc01a948b00b6303c1038c0b0b26076c411837a83b7069c02280430fe21fa43f981db27520b4c2df4a2b8082011451549dd80fa22c434680bb010630742ba856f24ba30242bc80b70792294c21f89dd258e1a3c60f49dd807201f41ba86bf0d5a2774b4a84b093bb306c0cd856f1806052ca458c0f28a6302c16289dd26660652532c44114a50bbe03e83752d8a164c63142b78dde0adc1774a538ae215cca24468d87ae1a32515ca2b01d50e561b383948fdf1fbc0744a2b8f8a20b41ca48b1adbe2bd4041c03300d241a203ec07d0952020a445d45317d51a4e187851a89cf0ed485444c58ade15d49ba925d225d107606896f482d750543cf40a981a251ba053c4550ac1020e03e84ad010601f42b785710ae602a41e9838f07ee4d740538c2f025a0234349816b2c9a179480a8035006600a401b87030cce2994184841d19ba31bc6688c1719020ed4012842b21e110764588c43199e131461840a7815215cc03e856f26ba0f4c1c780830c1a180420e84e70d1a2bd44458c9318ca03fc51580a703e231da053c3d30d1a324c2b88a2b014e31dc6768c29005e407c64683b70bcd222e1af8082815301f40548c2f1116029e2b98575006a00849c880f101e645bc053818d2895222e03e80a9079e15bc2b9838f185e183c2ba888b14a6177c0e64a53810602ec2b8807d079e33b480f8aef14ca4d8461784e714a62ffc5fc8be317ea2fa425c81fd206d294e03e8c2f09ce020c05d856f0ae60f3c1c783f70ae215d4a1887af0f4607bc564488b8ae201f405483cf19da407c61780830ade15d4529970111164e340e64a53810601f461783cf0ae233b480f8aef15ee15bc529888b228e45ba529c0830182008c2b8807d079e33b480f93610ade15cc1c783f7185e15d401980d30042016c02e81ef14a52bde5f08bf917c62fd4b8084b917ca04fc3e54af5818e03045f64a5394ca294a577d6d119a20f1466b4a6581fe03dc6194a53a1521e7c3ee90ff033e02045f1813f17c9222e2739361183a305c6048be11806304c1e280ff03fa03042f3c4b9206d02a603e86930bce222c30086ad0ea202a41f4c901061e2692054c0a907d201f2445c60d0ade15cc8f2838f00a65a8c83443e9ada605aa054c07d0d26179c35986ad0e520fa40548cb314bd1a4e02c805102d5179e2b7857503950fa6041819b2d3649a404185e706120fa41ae802b195232b46588c3f18ce07f409680250f3e2fbc87f94348bcf03fc07e8caa89cf00940118be887d300ac041807d0ae205041bb819f04b21f5c3ee910b24de108c81a83e921520094636942918d50fa60f7888b225d0dde0a0912328c10c26064938e81535c0403e803302d601641bb9687010615c42ba857300420fa40f480690aea01642b781cb09ce02a4b558c73193102a630386010d2a1acc35f84d70d5a1ca42b780a90bce2ea45d185af162d02a635986ad0e521afc26b830917e61a4c0c887690f7a02a41a544e78d8201642738bf3110e179c349925b04ea06443b491af0699221e675939719ad1a4e35986ad0e521ed416b86928f6b) (ReplayFast.packedGroup 6 0x342c1fe88fb12ca08f42bc8e030d0638da13dc02f1bee017405180830c4e40b46f8803d1a164b3c1e486870d0248c47018e371c4e08f42bc8902810700ac6b592cf04f638bc069808284f709ec71b81db134109ee13d805d007a342c14080a3005635ac0178df7041616042c18e271be20ff447d823d1c060344155427b80ba00f4685802f1bee4b3c816803f1be238dc0ed89ab12d615e418492311c4d017601e8d0b014600bc6fb92cf0c7218b4319803f1c6e01741e483091c5e076c4b5405d814618cc3168639005635ac96792311c4e09ec71780d300b909ee967802f1bee028c3168633007e38dc31c803d1a16076c1fe896a807b0a04051802b1ad600bc6fb92cf26ee1104717803d0c72092c31686331be200fc71b81db04f626aa01fc20b079a166c2f2403da59e00ac6b5828126ee110471780cd271204f421180a30c0a00bc6fb927d07ee00f46f4817902da387c6ea82f92aa20bac70182ef11ed00f601e803f25c10c261e483c71c5e0ff471342ef814600ac6b5802f1bee08dc11d823f1be2342c816863124f90a060158d6b005e37dc13f8e1f04e6380c1aa94051c2509ee2bc82719c4e09b61e39230814b034c13840a3805635ac0178df7259e30dc61a826d00ae03440698e2f05de09ec13f82810146029470f8613277245a471b8695259a076c59589bf066e23a2177c02b1ad609b40698e2f019a342c0688e0300aa00bc6fb92cf03ca07ac97d81b10b3a166c6f882511c6e1a5411e81db120d09b60158d6b005e37dc9678c37186a0bbc1848279036209b40f241db83b619ac701426da59e00bc6fb837b0b3638dc61b802b1ad60bbc18483a50b3e30d413c821b089e22cc2208e2f040e082470186951c2619ac48f8989128e1bd413689bf277a05e41ae8de884db00ac01783350c9e09b481d875c86f74b3c0178df705de30dc0158d6b061230d4aec8278861302c400e801b00e601d4817950907510bbe0158d6b005e37dc9678029186e30d413d8273050251cc13c8e030c2602bc9dc8e3705de0dec34a83c9061245aa1bdd2cf06da0f6c014897b06f60e747e981e300410e76015802f00620e74a8e89b5137e19242cc437b805245a4184c1e100b50bbe0158d6b259e199c3358e2f04e30f24220848083b7199c0178df7005635ac13982072ca1020e1e4805d888211f2022c02300564dba01dc1db008a00ec0998c22807701140ed81330076315c05f805c8077076c02281330aea15bc177925d189604b461e80e10d82183c17d86010d5a04e43a88c5b007601f41ba85710d1a5af40418c0728a201941848c5506ce09c4a298c4d2d9a069c5a683070f2909c661e94510ade15c42ba8a0317a2064c13896cc8613076c020965714a610fc259929518b90bbe02281db0266313c05e805d8106301a022c1db00fa0dd435f86ad008a030c26d805d2c3a313a02ec50f09b60174b2b81db016e01f41ba856f0ae21a3417794530612308c62c8c5f2d9a315425c8b9d26ce4d92184c68d0612459c85b43098346084c35986070c1e1a3ca5782af1fd24e0ca8f878885df143c34684db00ba595c02280b903b602dc35985710d5a1ca4a29837b06120bbc6198c3918565b5438243098d661ab439487b518a10bbea2986b30d1a1ab4394805d2cae180418482ef19661a2409a875085df15bc2b88b3116662c6c17788868f6b15c462c8c5f2d9a1c163828b3286135a0c7f494530d661a34356872900ba595c2b8868919662ccc58d926709722fcc609844306110deea2986b30d1a1ab4394805d2cae4d443da837b2d063fa43448c3b058a321a1bdc6b30d5a1ca42b78571109e30cc61c96d513ba0dea427c6b30d5a1ca4441884e8f6b514c60796eb0f69220e03e83750ade0b1463e8c8518c612e43828b9e80bb1acc35f805d09ad213e65582c51901143e26d8045018602e406281db016e315c60a8c912df231fc66e8c310d66181c35f860f0d825ae40d18cb902f605b41638ce109aa1dec17e84b716020c6c49b44db808a030c05c80c5016e213c60a8c910066143c1e5948b0d661b04356850f0d7215c41e5917309660114062884f09b6030c64880b9182a5be463f8c3119520b1406281db18ae02e460a8041016e1acc0d1813d02f205b40778cb92a6a310c3e0893701c201843d4831b0215143e26d8045017203144278c1503b6315c0618c910c0e1834228817b21ad136e4278045018a030c64880b9182a5be463f803303b6315c61880b70d66181c35f86c10ae21ab4441805907b20f2c67196cf110a5ae40d18b41197205ec28782c72d92338426d8773222e2c82442c045018a030c64880b9182a5be463f8c3100fa0dd43068601083615bc2b88ca9058a2cbc5858579256a5ad2441d6f918fe00cc618807d0ade15c42b983a92916016c654820d042a0b146368ce32d9e15e4597484f816e01f41ba860d07aa213c44193e10a524e92441c07d1106011406180b9181a29946468c290846110c64b84bb277e10042528c949107011405c80b7109e220c53280392cae4d6460d8c03096601040d1813d16823014030928b026a13dc60c4883910a22c4a29868d07aa220c44548b1910a1a34a2988b11117307460985931815221634683d528a62214458888a93bb01f41ba857918c64d0c1628c2491631a341ea86b30d5a22c43928c4109e5)) (q (ReplayFast.packedGroup 6 0x232c8e187590c9e0c4c54c91a722092d26290852b169214a424286c3091a2e646028511171e231483b8c02980b14cc5da4c03976a45dc5b64b8f8dc62ed429991370eb2193c1898a99234e556c5a84b498a4212346018b8f0dc61b0c29485210a223014ab08a8f1692469c189833b26761d62602c6c9118a1e5c8c48b6296931484aad8b4898071b24371848d0d861214294851123e249ec29d89ef16c2462427f88b502063f64aad8b45294655845454bfd831e03c25fcc06102152fd6109820f04992fce05c938481db00b407683b723352fc607d83b72839133e07f84ce91870bec96f86c124411fbe0708153021902662b786d70d89003e3199476801707cc00787b90132002400587ee910f1bbc37d84ed22a6123444382cf0b560b2c07188c297df0f24220945c80f30f5403c44ff87be596428984fe97db03bc7fb940280df01bc0484beb8456021c089914e97d30f5c2414be7852a52f25f2c7332bd92f8e04794eb23c92f8601980cd281d2efe2e986909757036423e4ba9841e0b7a5d1c8ad20da419a5c4d5b728d90cd619a8b88973f03840aa810a973b1bc41c986490a620f84243904b0865179e07d85e68b072e742c18f4907fa3cf22c1c4010b052e766998d3107f634ba5c4c1d50a792dde11f823b1a4d2d0632a9518967f1ce4abc46bd8d7a0ae41149220967b045419f95a88a7b2c94836853c96670a349e04b318cc6196c0f34b2fa7321d2a590c3d521a52c6e8ac815f029a37b258bc0f901d1139e01884e68b97172c97d4b0f81825c0a585c6c326152c0601290f68dcf1b2c3734a538d9e294a445c46111152bee304964a95ef1924a764af58a6a48221cac3b307292bbe19f94b28beb15442fa4ac9817251d201ec02d007929962a6966e8d531b343544a538e5e569a51fc72f2a1927363669232938f1b2c97748af8dc622ba4c4c6cb2931229601393da8e0b0f6410a90fc800b0ff400387af01020014006870489cf0324273489b939a0c0c18789c68e0358e48c4403f807e1c0401c803308a6158c1f684550c1626fc7eb89a51252047444d48998daa41ea409c6d50ea11d7671a8dc5028e3b823a7ce3502a63712380ca3f007e3fc44d38033007226fc229852f11c6264c4b1874f1346195c22a87010a263f5c4d247018e02267c1ef88e30eba246c19c8899118a41dc24684fd131224cc52f810311c6013c019803500a2068c173914505b653823aec701133e1bac32383df11c6013c019803500ba0c4c3ae81a3118e2314246880320ee262427e84f914be040c3539145128604fc409474f9fe2264c0198039137e114c29786670c82294c332946d00ba0c4c380899f0dd61d74452848d134a26243c5874e8e031c04a854a539fe2264c00a80171236294c4cf865d2b45294e19c861b0c820f7c398856d1132232445285fd134a08748d88900947f00fc01c803307c6115432e89bf082e0dd4a3690b5134e114c29788e31346246c4cf83391132232443a804f00a2014c246879d131243e42bd8a5e93bb00e401a86fb09da41824dfc5ff0c06115201fc03f134d25ee0a6815f1bc90fa6192832711a100fe01f88e312ee25ec2b384931312297c3719589118e210c1f484dd1fb624ca4dac2db12650fa6249898914be00e401a84d70d6e556c4ac95752afe0fa24c4c039006a13b4231c6fb09ad02561ee8463012a10d24bdc8e30a8625ec4da89a1131126d62a1804f002a00cc01a89dd1b7e35ac09f8d77231a258c1ff8d010122047491a89590606269201fc565134e00fc471899312ee0f844d08989136a423c46388c5108641dc4df89dd807200d40a38e2b085638ba4dfc99311c600e401b8033006a36546b5813f0a021a843528487130a134c8a884dd14be48344a149b5806600d44d5c14d029235aa4d0c04f0345262601c80331daa362c2158eca92f700e40198fb88b9740242e59337263d25d69b981a292d703fc0cf489d907222722e6c5cd227501ce8b680b3015e120423d80730cb2516a4b2c4bb220d251e06891b7015e0f8c137416b804605aa49bc13f01d50dde05d8376923f0eec01380c901fa1e7a483c14f033d240e01180b90f2523ee06080c91a9d23de1ea96fe91d30eec1e18fa4916357ec13f900091170f743218432910f1bec36c967086ab221c75c83551d51221e1b095d2910b1adc36194cb2b4a0082441c025249d213e07d80ea8f6b118459f4795849a094c0d681ca8f07016ca4582150e4901e606f807929161c9239ac6270ba651da382c02707fa0eec8e046898bfe182c12a46879b923e841338f1c8d0705340af8ddc8d0334dc1208ef08b3f185c39a459d83aa2c922ccc617064a193c85c90632109160e1ff8f3a8b03194cb31450f83aa598226dc2b50611113e320866e814718a405143a58c8241ba1cec6f90b961c8a1bdc3df0a26470a138c271083d0c262b5910e85df056c0a98de88503362c0ab8d5a84f739149298de084e30f8c24041db80be02e451f947481471e0cafb4083844a0ac202ec03700661844304828e807f00fc29d854312e900fe46d853711bd00f6017802b259e37dc6b580a3050200f4685805d010618ac318902d007e37c471b82711c0608f4483890303b615e4717840d1c4d09c606895828107028c96780830c4e09c413d8e2f005e37dc02e80a30106189c8168df1007a) (ReplayFast.packedGroup 6 0x379c6f58e799bb2376c6f181a70af20fec0e092dd06f935f67218ddf1b023a9c739904b1d3d3246648845d204630fc0128d7d0f4237ac6ed8de30fd238fe2bc93a8987f30fc6bd842308560eb473c4d7da54a20247258d7d1c7e3a1c740904b82a615e44ea503b9a0a344c7258d0ea05b119c561808f2aad40a63ee9502a02b2024725500d8fb2540a800cea31a2650d46c04ffb9dbe3634a1a8d1e9fef0d74a484ff19bb20af46ef4fe59b4a05246af4595852224cc4988ae715a2016c30c81ef040e42a427394ef07862b8431f86f10b29322e0f7900b19153ec67d88e5302be37327dccda31cb2054c7024fb182b2054c6fe4fada38a1eba7d2ce9b1b46051c7024fa19d3604fc7024b1b963636ec75c81471c45060e0c184d69f07199c6128d951cda0bac7d04f3787fa505c00287af0b7247120e3c22d044a071a78ec02b1ab53c3e1e084589e0701c40c281249e0316e41be4d959b2a297a646c26703b5095e1dd8256923f051c0a6891f1c0d322e6468c8a979f0d7469645bb81f200122d9c5bb0b7216cc5e74ed580664482765c0b719fe00cc02d4eb7a7d602420ebc1a703ad31f612f8c7d029a05246ac4eaf98623d62755d3832a3d3a9674d8e9786ba3cba725c2c505b9330e0ab8cc29c8b02e40628d9c96b7054c6ff446588ce11945ad4e3d9c7a03040648d309c7b34440628e929c6f422480046738ce635fc05c8d1099ff33fc71e8e369c4f389c6c34e3d818a02fc67b4e379a3202e46c34cff8182032405d8cfe86af3c941ab8f309c5f3c941618f3080230ee40084e2b9c9a363c0a98dec9c4f25ec7574d9f828e052c6cf4e219e5a0d5c79b4e199b82051c7184df789764efa6f8c03324ed315e1778c569bab49c49368d9c9b2b16c4a554cf9870e016a33acd7f1bba058474b4673818202ec67c45ed8cea17b43394d779e5e3a6c1ab8f3884e309c42414d758cbe542a6b5ce651db204fc7184d6586be0d6c7544d4b9f020d8476c4d4985322402118c23122ea0a22617c667185e2a0a697c0bd1b0d34ae2f4966900b5349e38d878c8c7718ec0374d2580720f1c02d4d0b86a23aba684c1872c2d33ce06380cb1dad08f611e808499db0504a014ceb80563592674d51f0161179e01685e699cf0a6452c4ce19c76051c6e448f385320a5c4794cdd933a16b44cf4cd581a60412668d0ff2585333614c88b884ff09fc97d4ccb87aa332606c8482998f060407a4cbf8e5213b40794cbd8f1a1e2ca1f90e2997703740824cb981c24a1a65bc52b0f1932d63198cb38dae3fea657cc3315d132ae1e584c709e51cee39c873b0ac5329e6a98fb11cd201841b3825699471da43c3441b8c02183420d4c99885650a49718394992f3a941ad8e969927091ca6f4c91805e00ac6be41f39922324c10081f31e1d324e6488f0103ee3cb2648c1f5040607fc7814c8d83ee080c73f4c8b9d0e07d47534c8780be095a48fc02b1a1238647108e1b00be080ca0b90ff123d132e26580f499074a9c048418383061342640d217004131fe7958f7d0cd63e3263ecdd11c8a051c6b9425f84be05640a181551ab5097e13d8141027e3582005c25f00150bbe14082ef027e05146b5428198fa0bbc1404c7d9ade372c0b08e4a98f705e492b4c7798ee31ec6a983fb1a9131ee1fe83ff1f6131de7d68d4f08023f0a639cda308563d1a637cdc7085a10a46de4b039a0610ac6a5478f8efa1b54340c52b0e9917ee1dd8004872f34ac340410783aa14fc1c985fa820b0f3c241409d80ca0ecc1b3802700561e8c3c987b9104e1e3c937809d072e041408381d5160531b61b9802098d3121c8d495f098cf1e0486a42b787ca417a084c109056d2016112856f0c66184a2fdc0970ca24304a4d88050bf657e2632c03321d1126e3898ec70935318e1e792c88f970f043e54c5f8d621b0c2584c5d8c1a181c22a47a78856509c9718396800300b4a23809b00021e4a008c7a7104e004262cc0d9079e4a5a40ec81d0f650bbe0a082ee98af35c472081471b99315633295fc9877199461d4c4980360aea622c1b303d1310e0719145027e051c6ba4c11a2e630441d54871a35621c402c848296331bbc37586ed163131061e084e8987f39bc6bd8dd91c7a0b14a0f4c31986227f45cd8535176d30f62d68b68841700dc105805a987702ac8d54c378ce2418c82c4c35835e0732543c6450c8618fc5434c3395b214cc5684c31986255944f84c318a765612617ca9708c22a12616c461148d30a6120857914b11656a808594984f1becaff4c25969e1ed63da8b3a983f3964732866b1cd9306e30285ff2dad305e01380250046349260ad1172229304e75b85791d55304600f82ba981f37540a38d76981b1b8cb074c0b8aaa4afa601c6c509620dd403e4b8f863e0ad4399848701ce2284400923e96930794104820b0e49294e37b912d21b259f439245ef937e1a5a24fc6cf2309126624c852b179a0c345744499971e2d24290852b0932127c24686b5090a1abc2948a5f0a22294c5688b150da21bbc19085ee94a71bb46058c03181a1b3c5298fe529922c7a601d1270b8e300a605c30d15b22b846058ac2981b2ebc5b38b2724ea416cb1a4c0b8c8e0dea604c6ed1629301ea8589b8971f14ac2948521091a12143618b8e98071e243914b8f8a222e645da8b6d0dda30141ef8c030f32))) (q (q (ReplayFast.packedGroup 6 0xaf4511830f15e1013674c8e8f077e009c1fd82dd009a22948e081c1102a3a441b28e7106fa0eac0d785770cb64c7216ece9924da37c416e820529de40b461f9103038a49f216ece8f1d3252047388579057a2b7a13cce8b0cd63a9a0dec70f0e3e13c438d86d90e72199c16e81bd1106146c13c849d0952129409d829d11ee037c2408271209619842fb86010c0a18e436282a92a6e16e214ece0d1efe3db477a8d3d1ef600b407b8241077e07f406096c284f31b6438d84f10e1e1df4441871f09da1ce406b904b29de12a4a40849d025a102472d8e0d1efe3c2c7b68ef5027e15e44ea95391daa09e41548bdd2a6e304492c85191ee62f441c98ba084f332a411b824304920a74a3c93770fc2108c13c882727963dca4eaca0313a9220e39c84a9093a304a2dcc595067a16e491345959892049228dc35d0379145606b829d17ba165402d41c1804a15e41df934a837b129416e870f0e3e13c438d86d90e72199c0e0849d0952304ca408515192206f228acd131d423a9c73985151d3d06f639c86d90e361c3c24e84a91826520433382dd038213c40de8d051bd637646f18de50a2b23dc06f82710c7230a20dec4a90e721b6438d870f093a304c60b94810efa13c43818667005a03e4441813b037a39ec6868e7d1cee23dc06f848104e20efc21186610c720aa412c81d70a2a35ea0ebc90322164a320dec0f90cce146c47b80df04e20fdc31c82a904b22c040eb8d1f037a3a1a0ebc579077e0df441187f103ae30a46874b0181f2345474081bd858a069c12082bd0379220e01b82071daa2c847658d871da63af48118d190fd31e8c02f87af27c9146e28d8ed68b73110c147451b9da63af48118d1908323a0c2bc840106fa2dc441187e9061e51e228ac41d28e257ea0e0c70f0e3e13c438d86d90e06035ca428c8b20961274254812d0812379476b8e7b1d7a15e47508e4701c23a0c0d3851501f20b1415e806925a61f840e0440981ae23dc240808f0812022420986610552149402890690e721b14aa696010c2514567418e471b0e0b1407082bd02a6501a16ec4a508ba1df4387871f09e213b438d86d90e061ce426e849d0952304ca4082dd0a36034476a904b03de53bc2dc8419182e0d7441f85151c2a33f468345158776032401680f7000a50bc0268d3f0fba219c4178514907f117420c8f711a723dbc1ff87e7987a2d9a2dcc0d1209653bc76a81ef29020d742dc8e151c1237bc2bc8c3f15bd16e6064802d01ee1f9c01383bb0b721e8477b8f891e1a1fa42bc8d1a8fcf03dc0648f711de63c243f383c3160208dcaab45b9877603241fd800707760fec41f451b85ba1ce4609948108ba146c20c8c43008e06e402588831c1106e677b81fd1f11012e1fd8ac316ce16e40dc8ef8808f012c02380c903f6080c77f8df31df634a46c993ef2019310e22e841929020d746218e151a0e382467ecdef1afa3842621cc170192117401680f711060eec002804d1a4634fc6a088150af253dc1be488381ee00b40648f711b4e3bcc1e18883205121261fd8b669013052c0a4814719fa1da46804515877603241fd8515033e11a44528b6716c22da432186f1235a58ba28dc2dd0e72304c333812d01ae54e4825851b03de1314822805b0d8a2f742cac0170575146e06b948106ba16547278d911bde3bcc77b802b01ee146c4e945958b2a357c70a8e091b9e15e40a089f48b2b412ca7780c9005a03dc2ca87e7285e1f4428d8dad18863974070806505fe042a28dc0c9285e219c28d47e7987e3dc22cac0f7005a009482594ef0192165443387e707761e7c02687e3105e20247868e3f1f1120261dd80c907f62b445708adf13a614542348535090e18fc42447e79b4e051c4e9451b87f60c3428d45958192165216ec7391826520422e82dd01a2322c82594ef0fce10644048ea31a263a9c7398e9f1afb0ffc6ed4809a902202416cc0f905b235f2404c45d2046520440482bd1a1a39dc06280049bb715e45b3480988ba10646be880908ce2b0a3f3c45d20461f9c7518ea71ce639fc74f857907f60df441187e91a374ea418594788fcf346c07c87e69a3711748118de71bd63fc473c47e7a9021f9c15e8e7d187f30fc2d6830d178930fe1868bc08fcf1174811902d101237ac6ec8ddb1bc600940d387e70af21f8c0e04809805a202473b8e6f285e4052404c02d08ba408c01292a5009a202440a8e4b1d0e3a1482f8e8085bb1ce46098c3f0fe60b74648c1fb040639f2609d2b5041a55f4a0d42dd901652043f985bf05b20b72405c02d1e391fce22e90231d46344c75390011ce63a7c1ff87af0af247122dfcc1708ba33fc811804d0f4620543d78ffb101616fc3f980051a19202e68d80051d7d1fce82f85bf9a2a50d46c242dd982e117467f90230e7235f4648802d01f2390c3d087a3040e202c3f987af26be0b747fd86c5058631140d985911da216fc6098e749923117420c8ea31a263a9c7398c911d3d390e07c87a1101640ec72580051d0135f622e84191bce34146f58dd91bc632461ff8579158930fe333812d01ae5214a9c8c8b2902412ca778c911fe230fc7218d811d4e39cc74f81530af2280e1868a02987f03e46be80bf057a30fa82fc57907f60df26bec2bd1af53246a408c911af9412e01b820700b53246a40845d204653bc8168c9101f2) (ReplayFast.packedGroup 6 0x13cc2ad855725663ff429380a718fa16dc0f683531e61029e12f85b71a163a4a036c667000a1e3491a8809014e199c00281f90f1a1da4a9c8c7d0a4e332c333878d0a56438c301849d0a1a1da491a852700da288c2ab88b0944713cc2b083cb137d029e33380050f1a48d405388098a4e49f2053c667000a07e43c687692a72097c2938ccb0cce1e3429590e30c0612742868769246a149c0368765101213ac1e580a69013199c3c692350a4e13cc2ab880883f3001417081f9000a199c4eac5270f19149602c84f283f3001433381f92c8e49f2066c0cd00d233a47fe427b8976038451541f9800a199c13d805700b20f541e584530f1a48d4292809100d654e44ea81f911612756333878d246a0a04404497b829e356213dc12d04f523a62f485e1042254a213dc667000a09ec27988158dfe32f213dc8150cce00143c69539246a332413d876721c6180c0fc8457116316dc40fc35d06be3c9240ac667000a1e34a9c827b050220542ff90e2902b199c664878d246a438c3018457101316dc3f4ce9306b63a822dbc6672af615e618589ca84f70014333827b2c8e01b2273cd6712f6386a220c66108ae114c1f583aa80db149415494df040e198c036828e84f7199c002964704f510fe064819f0fb61f743d184e711d10df62188f7284f71d8c3b380d727821494a6f95bf042a081c00e94ef07524f1427940c7818e3752138c663235507e60fc8c5684bf09ec12f8d6f02be372a026c04d1ba908f66e681451c05080670981451b9d07fe92c8a6883f30d84a6b41ed8532272a0ded32d1a4d0676996878c81374fb4362404d819634ba002c6670db21c6c27684f10e3e1c3c0de804d095207b4220809f000a0fdc29481ff06c2026c0ce83bf1a82385414c8359010a3d9c87f87690fb23e340ebc14b161d067620c910307ee1ce4333819d0402385461581d71bde12740fc86c4840300b407b8ccc833b009c6838d41005a03dc0e091c1114a348c1b2819d1a75026e881852907ee3dc469c8e0904020ee42db809b1ed5080607b802d047e22e20ffc41922060fdc33384410e720d6c74f8c511a263a9c24e86c503ae39cc0fccc35254618e402a827083af0efc2bc8fad0479067681993d2800f001c4ea8518813740ac20f863919cd001636c871b0e3e06f425481ed013e199c278804d0882001404d409f840207e40ff81f31df1001638f871b0cce00140ce83bb077e075c9e080d306c2350470a809f1b61075e1b08f7e833b06741b08e08833b199c21f93c101a60d8469c8da7013f051c14c829703b50016333837d000a027c9e0847901a6108c3f483611abe00ac0eb84a51c220674a3247e986c2341a04fc3611c2a19ac7064005804e199c01680f7000a4f0423c80d30846027c28c81d706c212946d6409f81ee00b43d187b910120d8414b809f19f5001607b802d0fd214640028361094a3dea3f4c3611a7a19ac6a0437d8cce0df43f48e091c5203f43358e25278211e406984231ac600ac0eb47e98cce00b407b843f278211e4069842303ae0d846d3443f86c23db43358f7086fb0d8469c409b8cce13c402684a903da11040de871f0e3640c404d837d20463b341df847917de10fc6f58d1f1b1a108c771816128ca129476f437d8e361c7c02684a903da199c2788441037a40c404d870f0db21ce42228673184637ac3358de5278201540698d5b00be127425286c51bce10049f287af103e0df42bb857925463762339d0310cce19cc07c82791d4212949e084791d46034c2118d8128ca535c0af87691d3919ce0168667000a146433993c108f2034c21181d7094a3622339c4a51da5146601387a30f5e10049f2800d238111161ad8d128137199c68a8de31d863a7c01680f90cd63af49e0847901a6108c6c2805f03ae3b3421f8ec129b6026c66887b683af017c01187a303ae1ebc14a807e888302dc06380cb017a030c67b8d151a0a34649e0848107ee108c22184411a3a37dc68b41ed895201340de870f0e3e13c438d86d90cce12742528519220607b440a910307ee1b64204873906ba34447478ddd1d32313c01680f9077e070436288b91ce208dc61a41ed88321ce405b803b0ce6120413886c518ca10f42228443088218e4a968c35043206cc45881ec8a331294254804d037a1c7c278871b0db2199c28c87e9102b34b47458f211bf63cb47948023005a03dc1df93ef102a1e7a3f4c66709e206f40268519094a12a438f871b0db2102451193c101a60d743f44b01a8ca36823f4cd111d1e377474c8e95101635fc01180f9077e1fa2511c35d140734447478ddd204616ec749481583fa20524eac7af25a920560f98ee88a3302dc2418e3c881307cc204404d837a1df4387871f09e213b438d86d90e7204e424e84a9025a013428c835f0cce37ec7908f2d19123ca4728802d01ee1b1409f88151e4a3324881808f186a3ba42bc8adf11070c2c52c4815877e009c06483fb033e1f643ed87cd1e021e8a2dccc35039a146e2ba86c48a331b6438d84ed09e21c7c387877d037a04e424e84a906ba01320f9c1ef264607ca204c1fb04063bba026c7390cce40c402682791d423a2c7538e9f18a2036436284832206023c61a8e730af20b7611d8a58809b0d6c39c86671bba3a646278e8f1d2a00b407c86c5009a3a4c80384832206023c61a8e710af2)) (q (ReplayFast.packedGroup 6 0x1c3ca8f80050f1e13c4276871b0db206840ba873909ba199c148904b05520abca779521041a003c26493bd02f23044220966d11ed1326a90951f0342199c24084c902de16e4ae0804b150e539c3388897209e146c18682ff0b2d146e28d8303157116e62948be289931dec3448129019a066210cc005034205d4333878d246a14ac26484eb0dfe4f14a8e82a90432082c9f9932d0a4e2cf465e85e1278205e40b790830266012c2dc8ce716ee282417f8297141916e66ff8f491caa3d2c6988eeb1c8a090465c4219800a199c3c6923509925474154848d0dfe532c275850b0a561b7439c932d21c62cf42dc860104324c9459f44c98cce1e3491a86dd037213cc9a689ff07a2474c0f690e30bfe180c3029665148a132451a8ae5123e287a51aca1f05fe0c2c5a685b114691326333878d21c618142648a45867e52a250fcf7f06b63d324eacd950fe654ec2cfceef057a3cb2272cab115562a8c5508aa50b3e29ba0bac175276e139248fc6672bae16d457548e998fe36ac7bf8e5b02b616da272c17509ca13b407a44e5800a05d40d18cab051a4bd4ae74175800a199c0bb8175259a13941ec871b1a4e1b7425488e88a8f3cac7288d990a8e3ca2272c4e50db21c3c65f44e5800a05d40bb866709ca32f240fcf3b1e923d146ce8f4b103e34c241fcba509e5207e2189464800b5b040024373804213641b94465877e0ee47d141b98e364752002c005285606e21acd41b0dbe072a1abd30906ae0d841ac8f60837306e400280f309d6129423286670f1a48d441f80f12cb60d041548527027633243f4c81f0fd120fe655866708ba03c40c5833f08a6132629387f305fe30920dcc465000a06e4264866719791ed62ca8abb060659aa2cbcb4d168e2d54b178b428b2b2f545ec8bd08097012c3f9454d8a52107c20b808d0901146e5678af915ba2e7456a446589da06e6079800480970bfc3da40058096001439c866703721d843b284a909561274502878d246a4c7c2dc85a903d90c6600d8124837306e402580050cce0c643c68cbd246a1bfc29281ce863312a40258667000a06e49668319232e1e3218cc3d9214d07b68cb83d911d106e602584ab093a001425486670151067617893ec81531d8c39c80a92c8e16e2054c7630e7215bc36281af0f1a48d431794a480db506c951851a809700141708595000a199c02589d51489012e2ca87650ec21da403680050e72199c255849d0952129409d8a0503da06742dd804b0f1a438c30086030c0a1b141b980a90066061c0388021057206cc2a68287051a46da054d52d0b66310c40f404b940a199c2dd804b0aae02a40dc429d9f6a0ecc7d541b98eca1d843b487390cce1e3491a90e30552180430286c52a5a0a3c1038fdd03720d7414e41b98aae54b420c8a1f1b2a1ed448f83191b71012e333828d09e6016423240478372011c025883e88cb1e3491a82b085b305240a38db483db01b42ca87610956127425484a502762c3c0028a0508321da43338ebb0b2e06742dd952d03da11942fb855709e6014c16c80711a12112c98d8c6c833b129400286670339165e75e8ed31a323a846f285971d4207ec73d4b0f8e7202dc67f8b0f2c3e51ba587c0b7007633fc3628033030e01c49d38d0905724ebc6364b01806233aa522cb330aae11e250fc55b0966279c23094449407280c0a1813f1bf9280e72981491b9920566168a2c901715849d7940a8fe7199cabd45bb87b22814a31446588ca36547618d1f1bd616ec753454d8ab615340924595800a0b842ca45b38cce17842d9467386ea01f49ee91d88b7f03dc07e8d071bde38246148e148b67027c2d98f2d0813027c204459781f2001e200800685b3202c3f982d90b7d16560028667196e165400286670b2e20549a64597948a16543338005259a178403684dd161e48d458084a9083219cc8718cbd0bfe181435b82f516e20a1c0e88d9514be280c31f859714b20c045a54a0394b60a647104673a046287c501866b1d7a34646f280c30ce52e8600e812496030aa4331877b0dfe27fe14690cb09e51656522806d000a1ce43338763161e1b7491a852b160227fc1ec85eb0bc2015410a91d5091a56cc8078481174212a42f185952a3e2dc2580c52b0dba438c09d8601093a0bc436249ff961e14ac91a86dd0ec6291403680050e72199c24e84a90bc6289c5f7852721c618043628c1311ee4f0423c80d30846165409e951f13fe36547aa8f41160234d2609c763161e01b4254852b246a199c609951f05522dc2609c7390ec6127458786dd17de438c30086c50bc616525f7cb0f174314ac036813a96e354ec20c858315860bfc59d4a03a06238f45018e8a944f53bc992900e943f408c74c8ec31a3e37ac67986729437114c1e584409413287c5048a27143a167c50d4b0f8cce00143c64a458dbe001433384a92c92163a511d4d714034da452f49ff85320a5c50482ff141916de2db8a010b6227fa502c3cb22f927c60a48e0c837306e40fd82031dfd22c64588f611c360b1478948b1916238341608df491630b0c1638f0a8753279c1d489f090134e2c2ae937684bf31f412f45b78b6a28121d4c51313f50a563da8c2f052a30b45228307143907e605383a883db199c2f08c910b663a9a053c573226501b60968667000a07e43c692350ed201b45d290b705ce) (q (ReplayFast.packedGroup 6 0x17fc06e80d50b2d002e7a78f191f0238c46e080bd01f2002a405c2c7058a3da22cbc597240d1e0e12395048e9f1b5491c45158f5204320c9c4a50f06064c07a851509e6474c8ea828d0952199c5998005212220fc4ea874f0aa2502c4058603233228346b58a1e941b13946ca8a9c8e9f149414680050cce277c4ff9379104228343a78a18941b2a8c1d449df941a29141d449d5944e050c97983a9102b3b841ae8f8a8327157428a878309e6474c8ea84a90276199c599800503260cfc1a092ab1609064e002924d102a208493e8192902b36547c18fc68f6b297c2d88b688f07145427983d123a60a348ea86671666001484881a30aba05f4926878313fe20847c187b51f8d1e0e9268aba8a2b2bac36c8783218603d437b889109e2502c1f98551000a205409d8ffd0dee199c4ea8b310a2a537a4eac66708f205042728b00902b1bdc3c190c311222bac00289df0ee23314a0586112812068c02790af06864c941444783800a13c436c881513aa04ec24e866719921bdc39c8783141a1c846b28f5693ab2054575856108460014a0481a301ba035407a84a918ee37143a792891aa5205657584f10db2001484889d50276127437b80050e72199c5a5878381ae2cc43c1913d00a259a440a914a969703d43338cc9075205045228be11aca22c24eac00515d6158421186f713be1dc466289d4961f258c4d2851313252756002909107521bdc36c87392812068c02a80dd01aa27d407a84a9093a1b1455589d5227a06d699282bb036a0a224eacc7713aa0a5c5414aeb89e21b6437b80050cce5824a2a8aeb02fa0cfc09d8b0f1663035c82280510f052c3e3338479000a2c160258b019db20d7c7a74aeb8dee0014b04924d28aa2bac09d880903252bae27886d90cce0684575878300a20aba575c66708f22aee0258f9906a23d3a558c6d50e992aae6e08e6502a638c23a7c74f1cd12a9613a9042954758f41ae8e2a954335947524a8781ae1e0a522c7f3183e04fc6b588b10cd638ea0a1c1431c9a37b40aa8eb8946b0ea47e18ca71f75289e2b0880b2816097c30184e52332287e2db8fc6943316dc7e741438286398c0a48dd68287050c8e649e980a613ca4efc7752b1e1824a0549d193d2274418389de941b3f0c7ab866b1f9d050671581411af2051c6eb4a09a512368a4fbd63b1eb527d633385710ade59ec6294141828204fc6b649d59b4634dc70292e71cb123a66a58f4e91633e8472c481580b6179400b82bb013117462e8805a832703cc0c947f3a0263a6a3b3ce67027e38ca139c44d04e616a203bc071049201da387c56b0d9e47bc39992108cb73a340aa8e408c77123cb0f406b80d602422f5c11d2a8d106e2dc8139083516ee07981948b73180430684168b2f128c95c454d87ca42ec1b9451ba6363202272c9e708c227aa222c4451a21132674a835b1d4511960168b00881310fc2329422874f06ac598423d847a052c09f8e56813f102404f8ee903fa3cb2125c2151da909269ac8c5c84870f8ca474207840e31120fcc6010c1e09520f6c2430492184a0decb7f08c22d9a0dcc9f713ea27bc4f586e714bd05d6301920a816317fcac640a987960eb204dd2ab09e501ee10a94a6800b5b0433381b909da32dc0dc86ff09d613b4246809b02ea001433384ab095204cc09380b10ed21d9c05493c50346435c3c6805501ba033c996852721c617ac301860508ae01ec0fc92df17ba54cc0de81ed06b623a20fcc667034601542f584ab0e7213240fc41bd8fe6365461782970b3d02c60dc84ed0cce02c40de83a683db3d340f685b68163199c0028175013606e427686ff095604cc09394130162591c254848d0346435c3c68cbd21ba013c067932d0a4e438c7fc84c32d22180c3029327167e01ec1b981b30096092a1d3c5bb29d102c6058952c86df4fac09242ad8dbe4b5a0dcc2ad0f1e06e4aab42ad800a026c90041b9800a06e404d873909561274254813310424e34156870f0346435c362805525460932156d2352a6107b672a8b5b1b3902c626192cc813705d400287390cce068405881710ed21d843b2855d0ab606e404d857123a659a4a77952d09e61204285904b040a40948cf83a70db21e3c0f0948106de029ca9082f90c0a153431d81ed055a54ec7178dfe855b04d4156830d061e2862156ca690b062c320f6c7f3185e0ab414b851a8137026c0f6878f2aad0ab640a8311165907b604d80050162156c0dc855d0ed205ec0b881750cce1e349a784f313fe1b74295805907a207b40e7852721c63fe499389d503d6092e51a88b109c9026e00280b10aba1d943b08769034205d433392352a421e3427882ad0266026a122c24b04890ab60bd922b044a412c9c1409b89e21b6439c809b0cce120482582af041a16e402588b104332aa417f8b04816300140d0866704321b6438d84ed09e21c3c05893bd261a05e415684c9893a289a156c73918221104b3693c08163086438784f109da1c6c36c87390162196ca9682ad074e0dbc05340b1800a086427884c90e1e13b436c81750b2e04cc1d6866703421204a8f813d016205e419f84a5033312a420c804b2a76207a058c77b0c1652a43bd86072a3e068439c8127033202c424e8c490d89165e10c800509921c3ca9086d90e7204cc04dc24d271a127404d451b85a20c7478f44c98432) (ReplayFast.packedGroup 6 0x14940f5800a8097011c02584a90cce00148f38099095603348cc92bb01621494a9d81cf13d1012e02380050ef20cfc2548667000a011c8f38099095603348cc84a5269a10640258d951f8d03361ec93190bc1026602380050cce033404c91910dee12ac3da4099894a00140238113019a435c07a91e70152464433392ab231e0d64303921f0dee1ce425484ab093a031c362932f0bd60264178804b11d103360238005020e044c07a91e701521bdc09980cd0cce13c496285eb025a0502083c4a503320014023811301ea041c8c7860b0bfe1ce430386f704a6487c8c8823d2bee12a4255849d018e1b14178811a833304ec083c047000a463c8c8860b0bfe1ce437b860704a6044c8f38667095212ac24e80c70d8a11e415981990b1e067408341998956001437b85b30345044e02380050cce06648c886f70cea464495582a901e6463c304860b0bfe479c05489eb13fe08548a4824b055e065402782550952070c089837293ff464450f82a893d70aa406d92b0833312940cc49e9872e27dc52c4199808e03cc37b8199019a04cc4edc12d032906660028047231e066425480c68333199c23c819880db3d540368d32903f34447388e8f18523a620ccc199008e00148c7921f067e04f48c891e701524ae425480b1027654ec0c2804b103d0666333819913ab0374b3c4199808e00148c79191243e31ec058833f027a479c054819893930f6485f47b589e22cc23b8cff708c9102629284088ed7053c0a58d6c8ceb4aac36c8b308b2f16dc2cb41b98cce001402391e708e6137488181b88bd727ac28ccc6f1f7a371a282c35b1f21002e555800a819702fc0658da28017272400544659bda3b940b08d8e8693107413a834924a20d0a210c3d52c590d5e1ab89fe86b32a948c5904286af20844ea40c3818603147a742ab96be0c345604295a69a05e450d423d830a46920d6c6751b3e534c701411b8cce11e414a40ad98ee31bc5af8b39060e2b0204cc28105de02266eb814b1cd501de11e94dc808f02240968047011204bc04c80a680db3bb46148f3c808f02240968667141e2ccc044800509561274023855d0aa20a34502806d00e2342490180ac80db15442ae86610e7209244df845500ee184409288ab0ede0aaa023ca0f0112011c146946e808f199c5078b3301124f9c00280470aaa13cc8ea91d3024e01b42b789d480db022450780470aaa049c27991d323aa12ac254866716664f9c002806d0ede046c0d6406d8112283c0238555024e13cc8e9849d0a0a45348ea89e9095612a43338b3327ce001439c806d035b16344ea411b941e011c27991d3093a0224282914d23aa27a429285550952199c59993e7000a1ce4036876b2012199c1ac82e3024e046c0d694ad25561fcc4ed406d893a12ac36281af2655011e50791d500da15840028089025e4f9c37e80a908ca1dbc3b584ab0952199c5078b3302e2149427983b106ae163467f82e31b2a1ed441f8fcf1f8e355c7d980470a310d5e80485250952199c599835905c617ac0d6828f01360d5a155c7390ee21082036c49d095612a43338a0f0112001439c828d0a4a13cc8ea856123a60624a2a87750bfe182c8cc806d04aa0aaca9d8d951eb5283e044812d0131276e333847909ca276c4e4ce311e320b147c0410798ee0e5c51d8a39139228b45208107141d163e2ed91db0b1d108636282f12c3502660028089025e2ac4aab8089000a199c50f8721144e1dc404c8a530c02183cb4591bd2cfe10841284a53800a022450f8667144e02640c484f1093a12ac37b87390d8a0bc40ce824d22920854b34805b053e0d0a0cec21125450266044849d095612a437b8739013206748fe4a27943e1c84278849d09561bdc39c90d90eea17fc30586070cc21b145138a5322924d6a513c4ab095247f42f593ec943f12ac37b872514332fd416f4a0da6e62a824eaca0d1b2a33842728fc68f6b3b9c4ea87b4941b365477349f59c0a052479c49d59a423b841ff8ed88fe71fcc6708fa50cd623a24e8c0bb0182340a1abc04b06ad0a5663b89d111d20a547d241078666041a474ce191db116ce02a914a887f2c4404b8a7c8813035c04782b0853b10fca1184090539165e6e48e6d1dce4b2c71d447387b217a4108943284e34364138438991ce075446a41ff836207920d0c3e328d9064e0d08f5a8113064c0448005011e45fcaab40a7a69a027625484188113064c29490b101121584254841908e6068c09d408da8a23082044c193216200141fb87390cce023429289e9269e14a42cb876f02fa063c0c8833f06820b9c04d89f5009a12a4255849d09e647545028419014e1b148e98389183e1fcc0448021264a16cc47481a503fe19ac04e4597832614a4333808d269e14942ae800507ee43648ea80a9220612a42558419011e03cc17389ff0b6636540ff42bb8c72094a0ffcf911eb63f1c7df8fb31c7603e406588a4811b15740c990b1000a45fc29787390cce1bdc36c84f128aa14a404684810952127420d84190d8a04cc04788091662530c3ba80f3067e4c9415d80a7002e06949fd805b03de165c390866703fe359474b483f81ee03f470b41ff83fe40422cbc04d0fe6307ca9d809d9c0a3d3c7828da31e8e31cc7a180f70139068678285931e8d023604681a10275031e2ff95b0809b031c02640bd8c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b43ac88cb0fa6059c25c83471d5919361858301156d16de2db8bc888ef279417f89d6833306648fd954e88eb070c39a43838bba1c8a1a7c47708ea016a10ac21506a20d3c7454215a98a0d6c74641fb8db20e0a0ccc19903f61e24770878906be0d747ab90ed1f1507eeaab819903f6157c60a8edd06be3d4c15282a306ba287c7c341fbaa9e066410a81fb0ac5085631686bd23ee1cf411488c3084604546188fc91f9a3b7407f866706be3d4c347841d2cb63f0410a847307821f7c23641fb8e7a08a431686bd118606248fb4199aa9e19343c487412aae066488f81fb061a19045618ad106f62b620ccc3f70e7a08dc835808f0c7204ec0cc8115023230c407a89471dca3f2c6aa846513a203fc3d692288e8319343c4954f22b62e645da8bcd178e121c37685330c8244dc46388c520ee1d045b6955707be28b45734741aaae1cf4835808f0c7204ec0cc811502323b944fd80f5128e1daa326c64d0e82286c88f830d18662b0c568918515b1286eaa7864d2aae18ac39e906b2a7a023c2af813b022a04644a380f5061a023c09d811513a6286c232464daa9e456c5cc8bb5179a121c60286ed144e2db41ef864d2aad287eb69805a8c9b2b9c50f8b850c9a231c4629077145b1404081813b25be46bc04382b318be008418483851781287e3168a1f0d7a1e648fb88cb06261d62513cb99179a1bb46028bb5090e555ca9e808f170a04ec08183e110b2193250fc62d04521cf44618a0502060f6c2804a1ba0d6023c34782a3054a33e420c4a0f9b16057c6f44a058c5a422a0e0c07d0382229463549ffabca2d4a2d0d0330b4240222fdc07d08020fec5fb41fb978e2ecc2898b6a837331c465681fb00fa316c5fd81b90bf6337a4f8c78d2c8101ce069807293d7274c18689fa93d31954a4e49df81b2320a4edce2d1c76164c6fc49c987b20f5434a497b80fa0efc1d98cd6926f00cc01c8452920f3eec9758f1a92070a8c877489b867e55223f9c5d322c11fbe39886eb23724322182cb4f15c60c1452e47b599b626a23a4d0730e9109be8b2826e8f4f50c49478ac88137148404d44fb8c3213ea239d4d908e638cc0a38dc28f073fcc12e82611b2d05661da87a682ab1e0c3da815502b235b23dacd7902be375a3c1cdbb1c46054c731458f9f62163a177cd37194a3962140c2ef0502303c0a5897a8ef3500c6d147718fae1f643df90ff252603aa124c0e104911196232876b8ed658423b3cf9d1c6a057c6e246bd8d821af2341c0bb120d17ee06285fa8ceb14a4afa419d8dba0672195c05105c90bbe08182ee82130cac08445db81fe31021d3c61d17cd092607b8936805700ac48141f183e24a420f9c24903e506fe0f881be801f176c0074205840a0e9a31dc55515dd05ae060816a8bd71cf486245b7970e11845b745b393e23d822cbcf391cb205747ac458f9b3635740aa8d708a133a246fc81471b2d11f6ab586831aba05246bf44738296053c6b44421991a3ce2204c6ff2a4d0d660c4834c86af3ce470282c31e5d0d560c0834d86aa35da0f9c60d0c0e115a04fc1f3013d0d262ac8452868701943f743199f8a3f447ac42ad8cca5654a3642aba9e215f213cc2791f8235441fe8fae852b4164831844e850f53dc1ff84011ed909e613c8d4707f6353213cc3ff08023ea211fc5ff0c0a0a1a0e2c1c5055908ee13c8ea0842b032405d8dbe837303f407b8e10833b149c8fc927c8333045408e8562823708ec11f8d0c82270bc41a3410785e20d3204dd0752815003e0e2800e813303749e0404ba5da19c2023c6170c3a2962005c047000a03cc0258099025a022400280470016427c252804b01364f1c17081071136199c85182a91541041e00280470016427c07993f10cc2417435b86b30096026c1708099025a12a48f38667235e0d0c12c8aa113920d243c18596815b02b43b381450296374a056ce491bce055c76e4089811239346f681571dc9026602380050016427c170804b23ce199c04c89c91541026600280470016129431d809b015a041c82e909f05c2012c25486b30d6e19849f8842301e6479c333809906920aa441087710b6e3f3c6ab8fb328ca3722083d3f123ce428c7818ba1024a0c64b1180151c6d033606991b6815b012c053c4a502750226044813f028a38e204dc00b008e001484f86672576026c04cc005008e002c84f82e11542012e0058047000a4fc484f91e7052a4802005c0990cce002c0538409014e001402380f3001602b40258ffd0952199c8f38099139210841ab404b825a012a056c133014f129425584a90cce001402391e70132002c054934d0d02029c1ac841918ee146415540a7a576026a025d2bb2aa5002e04c800b269a0332005c4ab000a1294005874d008e04b4284804b014e03d404c866723aa02b44ef40cd8cce0264002804723ce11cc025800b014e3ff407a87f3037102b61ea8baa814f002c023800525764ddc07989db009704cc005c4a50132029c2528005278e199c00280990096002c1ea8a0d08f9002e002804723ce0264252804b23aa002c07a84a901520a3427983b1015a464c3f985ea815b14245228a348097002c04c920080171294254809900164d3420c400b800a12949e3800501320b845508005008e0264170804b0bfe1de419f80f32576129425491e701524d3463d816f015a) (ReplayFast.packedGroup 6 0x1804afb8bfb18e223d4120890c840707cc03c807d06ea16e40fc812721862c3c0f980390fce07c4019807d19a6306466f8bfb06ce321a0fcc13300f107ce03c81f10c02204cb498133083507c609a8078838332b41ad8c9483731ab403c807d06ea1afcb0e408d8c1e15bc30082512d3e296203ccb1700f217040f9871b03f200dc1018039006a2c0495a84a503820fdc47b81f1011a04b42fd81b8811b00cc01a808d042507c64bd8203160231440f88c4a842700e403e8027005200d401d8375053907e630081f910265a4c109841ba71a49e2109c1f90c02204cb4985750ae6008404392788407084c10181f718f1084e65881f5190907ce58b86b30d5a01e4392868d0426170401981f300fa0dd425284ed083633c401c807d0ae226144cf897712c60e4c1fd8cce84272c5c35986ad00f21c942e083d9237a18043a589032d2649e20fcc4a50b8101e658b85c10d661ab438f872104264d9c0fc80df2d8e01e4440807d06ea15bc2b896bf0f6907e62e0871f0e42181c2e087210e3e4d9c3568b170d6613c40fc46078c0e1804348934119e907e654381f900fa15bc67a8c01185231d20e0c03b00fa15c42b984ed114a588c66b936103810b763078601049e01f41ba856f192a33bc638968105b92c5e2e08b170e3e4e5258bcb3318c11f9e03e83b30776333a3e9c56f0ae21f9c5b545c18b822ce458b87d30d5a1acc3938b5902724e3259cd395162f18048718b1726ce07e4aab4b3386be3272598c561067e157a58bc1390b812c163328b888d3718a498244458d3611124ceca5f133a16bc4cf47a180a60144b2641f1989a308c01d807d004e4d843d087f12d9a07c2580cb0118a203e46114b0181ee03f461547558caa1f2233cc6790ea9280e22184788e771cec5014aef878a0ef47b841cb816209340ba903d0395280e2b1909b0acd196e501865b1bb92bae32b861308761a5a4fcc411267d1f2634c87c90d2d139627289f89583195432b85649577093494d8252943f419428d486b8dc6498438545498a92287c4354ab7956e3d3a3c1c7831e723c141338da2956f3d1c6d18f4319323962558c43124dd2a9626b882984da12c22e8c59b2d490e661b383b310520e62271c4d50ba21b0c8b8446d89c643cc2364aa38d86135a54ec4d3007249922e8c6ab0d5e13522dbcc25063616da277c4ef00b5173e2e785d09503297c574955b157129f67f48a7c84130c6c5404183841240e208fc4ed091a1bec0c1811f0bd529f61148637016205d43094a7ba6e2297a3cac6390f29287e3dd940287e30ad41688a1e824304841f847ef8db24782054c0a90fdd294e3199160948b189c5df42ab8c2e0aaa08dc487023529062a38f2494774cd43914a398b620b5c18e91bb0d46486251bc01f075528d6192832114f51fbe86f83ae8a03140423f908e86a315b43f7422d845a0d422cac59517a528b6889915517b5289e36487068daf1b5c39149d7a0420eb22e3c5c713ae41f250fc6f503aa0c748688b2494371974a5d49fd8d6e1c9a1f8d0eb0676425c11983f087e716ac14a43f187e60fc402e802093cb0b1426048518d6621424ebd19f1969274636886cf15bd273e117959291974c9cab148678cb20a84a4e47ad8f5a325a0d9c1b31691193635b87248a3f147c3264859acce570a42bc0b9283d214635686c10d7e300a402c3690b09071613681c51a491feeb6993e3090511de23b8303061a273a3f5cbf505cd1f4e35686b30e5117562eb85d500b51a5630186090d2911c68cf902b27450f4e238865727fa4d52105c3d304151eb61af835d1e55091e64982470036520a34dc35f179d0d0e1af8f5883db02e41a1869b2799035e06b81ed00dd0b0e1618b168e83136485e47359b6e387c0a38eb48e2b4ce45cd89fd0a7e2e1a001d10d24dd0006a2380010f261ee4001926a8e1b1ad4258422b8c7205d442b841f0456089c85d464dab8e502a28bc6651009143638a870d0d8913a602b95e286a3078c14441998d921fea020c5c1033201048d8834794c609d61858ae88083066402082751fae18a48d88527265a1f4c6188563068e0d44081813b01e60674140830b13a50d461a8864109c213a4283c30b15a113a62439137118a41dc28083df06162b0a270c30b15b10d465cb8bb316d627e4376848707be2164a50434794a229345108a5913961bb4369856b171e28ba13ad1b1020a0c040b3c30b1571046e320959b0a0104160828a32808347ec0208198820b0bfc5104041a65a1cfc7eb93c70a4e46c436e86290c06123c283852f0a1a040c8ef878b09ea045c09680f50ace1cd413a826d0e8201043d6864d14990106211870304da145c432886710a6210427081051d8a13a402080fb1bca34141ff8468820b09b40828c6300aa073c08d8e9117e2377208dc3510236059c4e542758ace14bc3c5870304da0d7c1a9835d119621443f58517068e0aa4631946d04ea529c1098f64868f0d1c79a48cb86a60d7c07f84e90bb60f1418285ed11263f643ad87408e6b232c3a087350636557a465c26d06be0d4c1ae88cb0552318ca368275294e084c7b148cb868e3cca3efc26d25d11f4e7eb86050c52180c2ff8527265a045417d813b18be03cc0ce826d268e4d240ca47ad9bce3b2425c8eda8ed75a245f44741abd22afc1858a368e6b0d1c75841678dda)) (q (ReplayFast.packedGroup 6 0x44243b8884f078a0fdc0048f5b100a01fa042c0851ea203fc0318f5903ee381425b89ef09a604b469b80c103ae44243eb87d90ee20f141de87bf21fe0fdc7ad8f4327aa2014004807f872e01fa0fbc0f1010b04549e3954e80c7110c69b840f027a066c94c88b11f4a0fac702814b1eb251c47a7824500e2089c01689f5037e327c64d812f1eae0ffc04281ef03ee3d6c031885505ce4a7438185db1ea102163d188b910ca1a4a031c7b110820214234846f010208e43218063293d07de0fe81f71de209fc7824443a532066c09688b0881f066c55043eb80460eee0968d36848b0f041da83bb1ea23d1c7a1844d0986467a03ec031037e066c0968d370046030403e81ef05be2a82113c0b7019202bc2218f4e837f03dc0788e0480df328406c840f079e01bc93981bf07d6161495441bf837e103c1e7838f0032328406c806f24e6584c0998aa0837f328406c840f079e01bc34e8227048a3bc4300842324e608dc2bb87430bae5a9478281bf0fc2442c8598df1006a368c7028133025a3a6c72c80bb279901be0378627290d01f61db807d284640dc702813d0cfb12cc07a4675896e44221bec37d1b5e3df42158f7686fb0df46d484291b550df6216837c869f1cec7074277a292543a0d7c52904ee183c33a92df022a4c6c114887320d6083498981af01be2c84093805b069e0f24955833d01e215942698040835f023c29484190cfa19d400d822925be045431c82770c1e41ac39e868d263621cc0d7931311ee15943b784a091ef049c91a80f108ca27aa34dc30d13a519f6294923504ee183c33a906b0e7a4c6c1148873035e023c33e95170ec623dc956869a91ef14a4047868f0d37128420c467daa820cf43c442778c1219d498d82770a52479213bd06b04ee08a4439820d01be19f415746758452023c33a85de85274cc434d426983aa0a4c10e8268918723b44c68af713310a261a58b410511026e08e809a9167198c3ba489187fe50b2447c2eb173d03a607082c701d122166cb82c51ad9220e081814090d70f24a96485f8346036cb54465f891a1b7432f445b88b63354228485986963f8a428d30d067e1adc17b48138c3653ea3f3d32d23f229623e9cb09246a2d843f395e70fa6121c561830b11fa125c51e47d396c21bb440987d320b2231c56182b50e620c24441481f8bfe180c30289bf08a20644a544813abd62daa3f3cb3b05fe0c0491a8a1c8fa70c8418d8325064e2bfc4ec951314f11ed619f80b5ac8652a203ad1eb00ea02d23d0c6fb0db212342b7474b8c86217a206c6cd05b621aa203c40d080e15c239dc4b9096e3dda35fcf8f1d52052c70b40898d7e0222014c05f005100ee1c9803a8ae718b42b946d38ad61b4c0624721a11258cc01046bd8c4e1af2372c8670c0245b487346d183e6545a362c6e9247901d603a85708d83040c92146bfa36e119235ec21b0ae1179e4e785e68d7314ec33cc53713d9000600086788d67000439d46ad80022baa06bc00101ad1436000850c8d3b0004502469980024c52348c00113bd091600082448997000426542b780020ada118c0010461126e000849a80df0004037468d8002251a039c00100e5197e0008b3e8c7f0004a27461380024882307c0012101183600090968c0f0004aa6460180024c5a250c001094117ee00093a08bcf000498845c180024a9a2dcc001116515d600088908ae7000480e45718002184a2b7c0010d8914c60788c2689f31964a12414d829a381a262c0f504bd1246ab0930314fd11c698d8a1e883718b4114809887b31b443678ac487a71b941e9426fa0860004068826e87a718fcace42dd85ae297a14ec3ed02460ae444242738d6227f2014c3bb0051046e299811a84832164229422d9fa6275a109d54308e1080e1e9869883f7471ca8841f9892207ea0f9c62d0d7907c632f822c8383144c82d888f0d3a0f7c352956709f101b6126806c8373093440f40ed87763cda062c6f5171d026639e88c2811b03ec076407d876e179a03cc65d04e500ee2988c6880031ab4300860d00fa0dd40dc8001040600ec09381330ea2430c20f8b0e807700040dc807d06ea183430081f300f233bc1df808d0cce07c40938133188e107c5fd803b00c223dc0148cde811b06e403c8cef000201f41ba860d0c0204cc20f8bfb01321f4c1fe8cde80f306e403c856f0ae25adc1ec93d9038100ee0dc808d26ce0702014c3fd018a505c880846e800301e42b88203006e00e43d080012d9a267a000c20300f215bc2b8899d00f2080c3d08039006a00ec027803700a606e403e83750c1a33bc61c8cd703f203dc000842308f64e941fb84c51149000603c87a1006a30e40198c1d028e03dc01b8c85037233bc01c897b007600a4028807d28ca2ffc2628001058a0b94658420384064e3435681b90c022dea101c5750ae600840dc86010d5a021c5bd408d837201f41ba9681011907e6019803918ba06e403e83750b7201e43d08ce3183a0fec524895e83e71ae40dc885083e333c40dcc52b02725c1203cc07d06ea183435f860f0ade18042ba807903e601440dc81f104261c6c101881303f2107c47b825313420724a1e8b0f05b9080e0f88601102607c4101421383e207cc03c807d06ea183430095f703f2107c09390c3161e07e49c6856f03e6451c30786c100f2049c17d895903e2) (ReplayFast.packedGroup 6 0xac0b98e9b027a50b40cf8d370fae1f74885884100923d0c0378f4f28524fa46d1818d1eb1012601880270766508a015c1731d3602ec6d1818b069900360158f5707ee3d1c009813d1942381407c80491d3603bc72c80e1021a3d6425d8cc3285a25940068d37019228ac7a7842300fd043600982cf07ee381407c8e9b01de39640868da303220d32086ce050176441c70281ef09723d44452805e81df381400982cf01de0d647ac40ef9d36004c07c82cf027a12ec0778da3030a0d32077c0bb0d061dc41dd40498026381407c8f47059e04f40248da3021a39640b7817106ae3d6425d843101de1f143dd940303ad04360248da31c0a00ac7ab8f47002604f40708065018605f479c82c30f8203de3d4888e8187368c03280131c0a03e412240498026381407c802b1eae3d1c167813d02f605e40b68f5906ae396425d80e101de1f043d4804900d704cc69b40499cb20184086402f827a01ac2a2402b9e8e00c400981ef027a012469b802301ee3a6c0b98e0501f200bc7a780c3076a42a43c9802b0f8a442c72c942901c2368c16181791e7100be00980f71d3605cc70280f9009234dc1fb8f47027a102c7a183b306ce00ac72c80e1005e02e46d181791e720b0c8d187c08057004c0b98e0501f20b3c0f7813d02da05bc0b88da306ae3d6405c802b0862511a07bc0491a6e0fdc7a3801303de03f406080f71e9e102c4528f4281ef03040118f4700620ed40b58e5929723d1c639842904fd01261fb8f470026104420a8f4f1e8603dc0248e9a81ef3d1c1b38013027a05cc70280f900d600bc065817b02da3d6413d8e5880d73d1c639842902f63d62024c0fd019200be0f788a4802707bc02a8059027a3cbc80d820f042e3c147788f5b034e004c74d804903b201ac7a780f71e8e080c1fb802f082a3d0c4fb836706f2208c40d87f1104e4b6c9e5825908464ddc639402f83263d3c0648ef1004a3c14017942301fe3d4425484ab13ee530c2c685a51779080e7a780c9042e07641078ef1004a015402c901b1e0a00bc0f781391eae508c07f8f51095212ac7a189f70b1a212207bcf2f00263a6c0358f4f0192085c02481d9041e3bc4012805500b2406c782802f03de04f407b90a90fba5bc207bc0f701fe381494f8f5080d73cbc10b804903b2004c74d820f1de2009402a805920363c1401781ef00de3d0c4fb806b267e4b144fc83f70826199caf085cd0cb24ddc6d180bb04065124116836509660de426787cd1ea21e7c26380f71c09080e7ad8f4703260d9c2de947f06f101ae797820f042e012403789f71e8607640098e9b1eb6015402c901b1e0a04f4211806b09060fdc1018f4706ce472c9e542039e5e085c024806f041e016402a813d00263a6c03584830826162c9638f5713ee40647ac83e7175e13dc0fbc12d1cb101ae211820f042e27dc7a181d91de2009402a805920363c140178f5b03de199c8a1865726a601ac0fb927d1cb2368c93787b9103220ac3d193cb0b8603dc07f8f470e0638146558f5080df31649a3865700dd07667ad83c3077e0ee47a78f431e8e31649a38369040505fe211847a80933cbc0098e9b1a6e03041078ef1004a015402c901b1e0a00bc10b8f5b03de04f41418f5100920efc02fc4a91e85012609e81ef1e5e085c02a805920363c14017820f1de200940098e9b1a6e030402f94231d36012407b80ff1c0a3d440c7965b03163d6472c80f3253e368c2598f4703260764218881d0735017e0098e9b1a6e03041078ef1004a015402c901b1e0a069c01782171eb607bc09e8f3900be368c13e8e0502fe39641418f5109523d0c0ec87af0fca095a141c0ff078a508a13ec13d03de015402c901b042e083c7788f05034e00940098e9b1a6e3ce402f8da301823d6c07b82c704fa3d449d987c501de03a425b8e5904ff061c7ac427d81ee34dc06082171eb6015402c901b1e0a083c0f78ef1004a00bc2548f43077e1e7c3f18257872e51e20eccd37072e4e1a02fc0c11e0a00bc7ad805f04ce4f443dc87ed25ca076416381931c0a4a7c7a880ff2b75004e02a805920363c14107813d002605b4094816f1b4634dc1cb8420802739640bb820f1de2009402a805920363c140d3802f00a204f409a81331a6e2fd41cb8061278e49e41748bf900261f441b287b10a362fcc0bc8da2848b330c7ac417782e638140708196821b39647ac859709ee04320b9c0f119823ce40938e5902e605dc6d18f5901e6552409e81350266153c7ab8d3709ee02e4175810f0fa21eec9cd8259146a2a42001c0bb00061a0a0fbc0c1017634dc93e8da281db04bc09c82ee81033d3c1e080fb1cb212cc25c8f47026634dc061806107fe02043d587b3221620bc0fb846908de3d0c211825701da0d949418f5a83ef4e7c8cf8da30196108c9e641d7825234da0cbc1271cb101fe0cb819526ee09f414185c080fb13dc030904c80133d5c69b80ff00c603040cf87d900fe3d0c3ed88530fae442c2978c9f1936002472c8891285a4dac7a783f708060fe41e7945f1b460ddc6768651043a22344198433076e2fc4884867d1c0900260048e0501ea133403e8f4680ff0ef49f7400981fe018c69b80c1033e1f6c4298bf11e8e1f5c88583c706d20024259919f2756108c3bc400981fe018c69b80c1033e1f6c4298bf11e8e1f6487f87d70f7e))) (q (q (ReplayFast.packedGroup 6 0x2474d81271cb204d47ab80231ea205cc702845d00261f2c0408f588047008c7ab8009026a3a6a011c0091d3600340118025a1ba3d3a011c45d001a002474d802513ce0ffc0118d36804b14440048e9b001a0274011c0d503450026006806300123d440138d37004a3d3c011851107fe02744f3402380463d5a012c0251cb204bc0128e5900123d441ea80271a6e030400681bf00c632840cf87d921fe03c4702802b28621dc46d184b300e651c49a6909f23423aba015cf57004e34dc0048f510802017a013c1f7004b008c7ab800d00c64f1c08188e313f6274c183831113c2272c857906b0751008e00484a51ea10026011800d001200ac72c4009804e008c012800d037e018c016800912d61f6c429911d1e8601bc6208f4e805b04e469b800d00c6066c55080f11c0a038401682e917f21f443d8938717520e5a016c00d0a5611da013c40f005a009c72c402d80460034015c12f025a0022013c7030046009400681bf00c603c470288e1033e441c3ed84df28f607bc1714025818234dc00680bb1b4601a41134023801a008c2598f59096e03d4702402389ba018c00689ef004603b4702800d01e1008e7ac8063001a3d5c042811128223962006c00d05be3cbc01881731c0a00ac7ac817102f605f472c8da31e72019401180f70f6d008e09e81731c0a00ac7ac817b02e239640be8f390046009478280271ea2368c133828509660194006939b1592028405b80cb1a6e108c4408f4f1e8e0f54240934d07264f0c895891c804f0b1c6d18267096603ec25c80e91e8e1f1c3e287f10f764e6c02180cb03ba3d3c2c884ae804b008c25981731c0a00ac7ac81711cb203840be8f3902f6368c016800d027a00dc0178271004e007c0d2823303e206c40d590e5051630ec77883af004a3d1c25c8f5113aa01ac02d8f4f017a16da013c037001a142c0178259004605cc702802b1eb205c472c817b1b4605f4016800d027a0ec40228f5109723d1c1e483cd078e3d3c7ad8f430196009c9cd87b928d651ec79781fd03063bc40e3828a808b00ac7ac817d02f600340178271004612cc0b88e591b4601940b98e0501c204f41ea83cb1e9e3d1c15694290abe1edc27a8514805f00dc0158f5902fa3ce40bd8da302e23964006802f1ea201240f38591008a0f541e883cb00c101260158f5902e205f4119804880d701941ea83d11e9e3d0ca148367233901260158f5902fa3ce4006804903d501867a38f4f1e860d9c0ac402f80563d640b88e5902e63814070817d1e72003409e802f0f8a0b0c79781e5240a08cc024402f804612cc0b98e0509723d1c0178f5b00563d640be8f3902f6003403083c91e9e032c9d992fb1de101860be817103ca007c11983ab0093436454d402f879a17442cd8a36804700ac7ac81711cb204f40b98e05005e008c7a84045801a142a017c1731c0a00ac7ac817102fa3ce40bd8da3001a04f4030802f01ba0112017c13d00563d640b8817b00c2003401780390a1500be0158f5902f605c409e84a9156d00ae0b98e05001a00ac7a881271cb201246d18033019e3194440805b1e9e3d1c1e884bb1e864fe440c8869005e4ada024c02b1ea205cc702800d009212ec7a380390796142a024c093024e00ac7a8813d009201861ea83d107962ada024c00d0a16049c0b98e051cb20384006813d00723d1c21880490f8a04a416f8f2e80931eec416940328520e5469b8f4f00de3d0a022d00b00b63c141428267250100ae0cb81731c0a12dc09e802381c2213c3e090ff0f5204cc69b80610056042c0bc8da306022fca009c4b70f9500360068e59024e0112006c00d0026015402c813d00460fdc02480fd1d3605cc70280f9026604d469b8f5700c201ac8158213095210649d280a508462822035c4b309864a2c27b8f588093004c16780491c0a05cc550404980263d4401183f7059e2a840708101027a01ac3e080eb058612dc024406ba1fe1ea40998d372862368c0bc802a8093043479c404580fe004a011c013004600c60778e9a8047004c09e817302ee38140118da302f23ce416187c10f5201ac015cf3902e63814030888e8047004c0b98e0501f205dc16781ef00aa016409e81331a6e008c7ac817d1e720d5c16188570f821f1421190ff008a11eca18845f1e9d008e0b98e05256e015402c905109ee3d3c0bf81ec801b004c7a3802b1cb203f474d81731c0a038409487c10f5200340bd817d1b463ce4032888e801b04f47a3802b1cb203f474d801302e638140708129001a34dc09b8f570f821ea47ac84f7018605e479c82eb021d00360098f4701fa3a6c0158e5902e6381407c800d1eb2008c0188f5680470184661400d8046004c7a380fd1d3600ac72c81731c0a038409487c50f76003416781ef027a05ec0be8da306ae02e49e69429011a108c7a793e11ea100c60158e5900c2008c0098f4701fa3a6c0b98e0501c204a43e287c10f5203e401880b91b4605e44478f38806300c40f78049215104a60b98e0501f204f416180eb1e7212ec086c17d1eb103f600980ef833601fe1678aa080573d1c00982cf0056381407c8aa11c0a04f4094816d02de05c469b8da306ae3d6421884bb17d901261db83b31ea2128c7a1402b80260b3c0b98354801b3d1c00982cf001a05cc01583551cb100ae0b98e9b002603f41fb82cf03de) (ReplayFast.packedGroup 6 0x5ec4bb418185ca04a20bdc12100d205ec0bfc9c102fe00e40198181004505fe16b894c82f704840348033004600e40bd817f03030cac094417f824201a40bf892310ce2f2c485417f80d200cc01c85190046025c476817d06ba3b3a0bdc12100d200cc011803900a20b9c4da81299f0210ac7bc412180d200e4019812101bb146406e41218ea604a401c8581062601a4027803300a2014c09082412b86174c1ed861107da580c4ee817b02fe23143cb89a5161e416c8f7899482ff43243ac86ed130d05ee4b7896912c2259c5b090c90d9e187c24388c506a23f7c83b82b305da4c3c9238950824301a40908179ac062692090c75302f2048401fc5232c0a00fa090c0390b0214bc4ee8521091e00fc2a9818928160f6c30183130e5e269c4cf8963130a25dc2b686472192188c5d183930a7a2324462888d0b5620dc34a843704ca246c09082a111ea2562094c9dd025105e64ee855e82ef4324181895720b62542034c06902e70c3449941718606254a0acc98514be258c8c3899281ef23b446c918711bd01a60ac89a501ee01a20b6c99b12ae0cbc48c416b806e00cc32c828e81fb00e401a86b7154503de3bf95ca80d31c0c07b804f006e005400c803300a2014c034816b2bbe59a43b4852b246a03f41588091071e0a14479858311fa0c2c495416b8e061e2c29680f700d21c0c02780370066014402996690ed234ac99682e7246a0ac414288f319ba250c16b8f2c80d3577cb3489b70e0648d407e8909126a01a44d6415982b226944d1816b14be1b540b8897702da11844b1852d0c6a22648fc8959060224020b8c039006626fc871416d934e25dc8f6923512c60f74027801500a22404158809102d905be4ee856282db186c39886432c0e0a6444a8c8f1a6208e4446416b8efa297a0acd5eb134904a629490b5007e58142af411b91d642d446c4111807200dc4c089bd0cba486a086c5811375040637c8d7481fb18bc36d801700a248d42c440f781ba24cc4a180390066014416882df06f90376019803908a625da06cc033006a097c0a082810f02328a006c667009e014412c82970019030e08e95c0816f012437b877d245d02ae37b877d2481027e2a18539177501b6a6a8201029604fc72f404d812e030a003c04d0aba0a4c0038851060901364289278800f157433380eb000e1124a8e82a90cc255147f794132c161ce4ab186dd091a595452f848d0dfe1d4c002852b09aa13441708a01030204a41c894cf01ee2ec2003c0eb0a561574003806d0cce03ac05595250682002cb058753009a05bc17082a92ac62804520404d8aba03acb0582e106820aa409e8753009a558c5008f2b1e4a3c9c7458129078219d46fd406d800e199c07580ab2a4a0d04154855d0016582c0c581852ac60b845008f2b1e4a3c9c6fd8f0f1ca1001e2ae8667020202ac07580fd2c16001caf384e8800f157433380eb2c16040405591e701fa4dcc06c80dd016e0154a92834105521bf400586610e72168ca9692fb03fe10e481790550e8e1d143ef80f3013e558c500806d03723c9c7908d2d0b7e2bbc00340fd89062fa443540ab8202199c33080fd068202ac08690cd10e1043605583410aba4254a58844081fb19842ae8667020203ac0058111021a2144154960b01fa558c52f80f305c228047958f271e4237ec1de81588223199c075800b0aba582c09e866108461ce43a986030c220fbc0888691087210f417082a92ac628047958f271b3234b479184b50a91044608d855d0cce03acb0582e10016214408882a901fa1d4cab18a5f14023cac7928f27078204a46fd8159896e11645ca8a8b101e2d12094c18b0302151a08dc0eb0aba04449de86ab0ea1044629580ea821b407c22d41018a4e03aa07ec851043103de2d883d310da17b2075c0eb060603da07cc76b0ff61ca207bd55901d503b61f1852923ca101c07640ef8d9a1b2c57840ed811e090a075c85116a221441868ab881d30cfc17b40d5a5461432065c7ff2489030eb10889d017b190c1ee8461086902beb5796b0814b5abc57e40a18c5a0a84ad781ab049d027636c84a51476589a046cabd14ee2acc56a8acf100e2be2042c6270fe502063a7954e80ff389c16c84e680eb1bfc24686dd0a561d2400280f109a901ce36e8ff90a4e510c035c6b700e5018e295806280d30b6c454406380d201ac36e806280d7147c03485650dba473c03587510c52149c09d8cbb0a3e01a42b286dd239e01ac09d8527265a09b43a886030bfe502422a406b8a4e4cb413686dd0ea218a40ce9347137d01a636e86ff0a4e4cb4034806181e20182034c6dd2aee155c29384790e9a1df428f87bd265a197c03484b3098613aca318005165612a403582dd05c24c947b28f5f1ec23c1c7b38f5d0b260fec1cc407397fa0182037c075046202ba035c31f062a278a034c0690dba14ac7fc87690e9901a629586dd28861b7435b8527265a03c4030806389da42aa030c48d1549017e055855906764c6c238839f1c6d0126276800a808b04b4ac340438bf24c3a018c5290e8100be2978531186100b61ef811a8057274c34d89fb246a15e2013c6ab0e19009653480088047008c6d9805105bd008e01b8035110a250a009c17d134100361578009804600340048e9b02e6004ca048fb8804700240938e9a8027002474d800d004a)) (q (ReplayFast.packedGroup 6 0x246cb34899f01ba250c0148037241d03764a19669067e0cf406e89b712420754475804f006e00cc01a817881bb0cf4041c00d123500a607b8029063a2522014c0f7062600a4b34805100a603742f4831d2cd200dc019894b0106251206ec31300661bdc3ba866101ba0ccc49e80970045037618986f70eea0374330966911ce236c46a81d502a5037606c90db01ba23cc00440f7862600a448d80d980ba306c30340298052246c18b8958817f25dc015855d126d020e2d8868680530c4c39c804f006e00cc028828500ba306c33180830ae1006603480390066006408d810d017e04441fb802928b244fc84680d901ee0174ae1817081ef14bc0ac85510aba0054092816b01ee23720b5c033006a05520acc93d122e0ca44a940d9a25a1adc028913f2cd2014c32a87c923ee0362014c04f007200cc01a805100a6056432b95c30bde0fb402e802901ba0fa44cd88f10a262c6c0aa812b0ecd0376027805121b60a9a014c03300720564ae1805d07da05b4014895d1226193c19c88d706920dec4aa4029806600e40ac95c300ba24dc297804f00a2014c06e831b005223c44e18349230e26420acc981064a245c02e8c1b02d5044605f811b003204440ac898112be18ac192891700ba05ae306831b12a5056601c8033216a570c4b8805d064a2452088c0bf003201a48468111007200cc85a95c30aba24ec02e88d906662452088c11b12ed03ee2fa8976805300cc01c89812b86017449383ed133642d44b886230c220f6c49b852f0cae1cbc2c08a45022200a44d9864b0d9e27744c886f1090e45e442e885b0bfa228c10f82b305ea257205fc01900d23e6401c8f95076a00cc01180bf006a388c08d866702d605647c984a91f3612e407d846c82d702fc235883b107a442c87f93cd2862398c0968d4482b30fec1fe8f9d02723512086c11b003201a4b018033007225fcae1805d02b225fc01980392b860174492894d006e3c5401a8e230072014440581d5021a0b920acc925063a2532094c033004600e401a8128823700640348039006600d401180fd0236057c094d6151c59046e0ac81530066008c01c80fd04ce046c468816b10ce017460d8607119e0c0446b411b807200cc01180fd02a6014408d913f05ca04a416089428237054c0198023007203f413385190846157c08d811700ba50320b5c04f00a2014c47888d100ba306c306831b11ad0566a2c81530066008c01c80fd04ce046c02e8c1b0c1a269c18d89588237249c190891081fb3e642158f9481bb0cc4196892681b3013c02889cf02d60a9a014c56b0ada26a200cc069003200e4019852f01b9006603480d902360064b01897e8033046c0348019030605fa00cc06902a603f408d81592cd2006443393ff137624940ea894c803300e403480330a3203f408d81590caa013c028801922f618ac34b82a7198a0d0409088ee803301a407e811b02b21954522804f00a6014475b8019071e005c0e4806901fa046c0ac8667005205ecb0189b082f705ecb01890c82f73bf401c80330a32013c0289673054e33140dd83410242234a014c033004600e42158b0300523e9a0acc0692c06271208dc0d901fa01a4027805100a6056408d8981031223c208dc15902360364034897702f60634b2e88670602233a0c6c04f031105ee0bd833d10ce0c3c47c417b82a600e42c080330046013c0bd88d10313068c090417b812e0e220bcc1a30a11056601c811b0b0203640348159067e0d040b8815306062d3449c81d51225056608d80d901fa01a44c0815910ce0cec487830112b905660348153007216044a741538066008c01c80371e2e10ac78c411b81fa269c06c80690236302c532805100a659a43aa815312e605644be4153807200cc28c855521ae054a08dc05100d2014cb34875501b2046c44490d712ee054e0158121806600e47678023006a23a40a3842b1c59046e03480d902a6046c4be812102b3236c49e803500a20b5c07382e51c2d048619f8170823701a406c815302364284090833f125104862d596690242230c4dc4121acd216ac09088d512822bdc4a241218066008c01c805105ca04820a9c033004600e4028898d12e60b9449f812185ae04a208dc05100a659a43aa86550e721cbc0198023009e00e401b8015003200d41fa811b131a25cc5b08983130e1b241ee86230a26596445e88b529fa3ffc10d84fd000215c44ed862d02a60a9c1a088dc8237258c00a801907ea264c32a96690e72461c8c2917912fa26e434f86cf10ba192451f86bd135d036607e8069007200cc49b8657216a570c2f783db07da05e406c811b0aae056208dd0b5009e00cc01a805100a6270c4b8899b0d92461c2898cc52cb2264445a85591ffe23c444184fc81b301a407e8179006600e4ae183ed048242d42e980d912e2266c4d989dd0d9e46144c840d9a16a00cc01c80690482174c0bc873f2b860fb432b85ef126e199c2ab9609161e036408d88dd11be127c47240d9998a1cfc0348033006a0364097875c81fb01a4090817b2c06269418990b5006600e412085ab2b860fb4b0186570bde1d4c0c292490dc61b2446388c510861e5c383870909ba06244b08b0f24f623043128b61020623f407e91af2b99062682d82db125906164cc896d20b643243ac86e1180d05ee034960302f5060e034960282f7) (ReplayFast.packedGroup 6 0x71c097802b023a052c22287a1018a03340c040c58fd24f5c1ff856b15862c245b68b6316c20f64062414b8f5a13240a58e0106c238420f3c0b10452093498381c92b0e077c05382fb024e02c4114824d260e05d40e482bb2b0e077c05382fb067e424c0f382110bca1dacb4483cd01e246dc228818109ca1fa20f3c73d0db215bc24e8728814f1dcc19f82f125463b1c108878d286e029ca8741dfaad247da011c739004503f607e8dba83bb440c1c686310f3a107c1eb92c483b70b9c85b820f049d076637b86d6804b0aa401241d78eee1574ac740b38166195c2dc41d38d6219320d9c6b10365028632c80a08363038c1a7410d811e043208dc6df023501f625b807c828b05140d841cd8d963f520c6c01f0319072639e8a7c838f1aec0e3410d8a5204320e3c6af099506fe2788032837b0464010411b8716046cac5415784e61ac435b80bf0e4901f60ab807c832708dc0c941b181762ac20adc1b102b6055c6b041b19ae605846e84183852e2e0a07cd1cf206a4182057c6610c1d029605780a4816b1ccc1f0874a80e714d497f4053abd6011c91a80b5067e0d1a023c13d2a2a011c0c195e700a614ac29386dd1fae46c4a218615056601cc557830b146101ce32787310dde1d5c46488c7119a200c40b82cd00e629545128905148629641689131247e0f7c2b584db03a617f424484870916096c11083630f221f049b140738eae2324327821d06162b6c5768ac70ad62f92029ca75246a0c2c5094047aa2a03e491a804714de0c2c5054047a07e232443188750a4e014ca8a95e7246a14ac36e804721c619043a995c92a7601cc338845d185e207c13684b109da1f4c1fd8a11152615fc53840f981f2060e18980b481f354540d840738ea6572429590912a2a48d415495e725be073405a8eed00e613b438f8f29057a32bc7a9817d298d01ce3a995c90dba14aca2186b721c617fca8a92350552579c0298527096209b40fd80f91e92207c0c187d300e613420d8c6dd0a56510c35b92352bce014c29387532b9254ec0d887d309da01cc41484d0836306bc1ef81b103772aa41858a2e8363011c32086ef0eae0a5446488c70b56218c40186710362288456f856b1fc106c6377830b2262143c61681d11436296a0d7c4e114a106ae36a91ec835308d408c82f8834f14ec01541a584da52fc8ee41a1832e06620cdc36b07ea0dc4258406b8f420274035419996a2059e91a81671465065e39f954e8327199c14c8172831b19741d041898fa62dba0c2c91f15c9060e23081bd185e16645c04181835a0d6ca6b417f824a04ea0bdd0dd027505e6aaa85650f59026608a82290131012e094804a82ef19542b94173855200220b8c3850041017e14b8008801b003402f416f801a06ba018c00d0061026e006809a82db0034870416b801a1c820acc00d0da1054e006841a828300342e74129801a13ba090c00d09c5046e00685d4822300341c14041801a0102086c00d04550406006890281f700341b940f7801a153206ec00d056d0266006809881b300340f940bf801a1c12048c00d0bb9020e006850a80d300348fd4067801a319a02ec00d092d016e006861280a700348f44051801a22da027c00d24a9012e0068494807f00348384039801a422201bc00d07c900d600684d8804300340104033801a016a014c14b1b05008e32a85708033190402540178c2e5742006c0172bd6005c006804f00a6149c241401782e6269200ad1110a1d004e1a18ee4801b00a44d380390066019c00981a112ee004c03480190052268c01f8017011e00cc01c806703420fdc00680150045005e02780510562352400440158a3201742b2813d0f4d004e03380690032268c00a8017010600d44bb801312de18dc0484035807200cc4df8937006a14bc189875b1192218c048861b006e576c4d240919fd625ba01bc291007200dc22785ab2912267c2d58039006e241c29589a48107019c01f80190052268c39f8619161e020c4bb89370cca00d4297831303320614181810102de544c0bb8b4c810700fc39f8b0f0032268cb3a801312c1005e0338015044a00fc0348019134600e401b8033050a2c1480b95af062617fc00b8b0f0106186405f86eb210e1a844bb955d1325020e034801500ce089401b80332b5e17fc00b8039160a25bc009897e802f005c0288b2f049d019e03480190106268a01fc029007e258c03480191346003401c8033002625dc1f6946d1235004e1fb8015046e01a400c89a30c3600340198023007200dc02885190252054c1ee84610a5e33947db8067213253ec00985ab0b2624742d389110df20b140c040678c821cc444a8893111a3f6403381a9207e1d6c86481df06361fb4111401380d200e40198519006e0a44142801306be3b3a00ac0690032268c00680330046013c01c8037002a01441588091001223cc14c8b05050a23fc28c805d002604840ed40bf807200cc4b48997038241e4297845312f1017601c80331606353a01ac03900660174a364029803201a401480bf01b2013c01c8033006a0144029813d0346050407d836e805301a400c802901ba00e401980230242146400980fc81bb01a400c80d9005200e4019802301fa00e401985192cd203dc4db895b11d6156c1a080dd131503de015800d0682246a06ec921100e252206cc0dd01b2)))) (q (q (q (ReplayFast.packedGroup 6 0x57c03c407180ba2b64243852b01462b8c91a8a210c3a0a642598caf15d21bb4acc8301003223244628ab908ba218c83b95e7113206ac1d28adf00e217fc3018ac32af616ac2d68a7122ee00b462a8ae12a260fec081826d2976158c7fc92df1da23cfa003c52b14be009c0039653215a2a02003ca5f004e02ac29586dd23da438caf395c90bfe2b7c0af800710862624554400794be009c56f85b500ba2b6456183df246a288430e885b112e4c04b03952b15c22b2c53886fd000e06940158c5f00e654bc03e4143841a4a8a08bc1f1029903b633080ec819b15640b540b7957e009c5ab40ab94be009c571407d94be009c55c407b9f821da47cb4079816e4cd4055405d80f6017403c8ab880f70c0491a8a2100f30bfc185805d246a28ca03bc0692afe0474281805080eb2c6c8d2814280e301c403a859900ee0e942d5807b00fa48dc03c407d86162b2a03dc07b064a033403e88cc819b19049818c0920b101f61d285ab04b2064c33387530f1601d4192879b061621dc0e88a1b159501ee2cc807986162b8203bc32511261fd443b81d11fb241643768641260601c4185807500f201dc588407991263f64320930300e20c2c2cc8aac80ef420c5534075843a0c942b5861d0c821cc403a9523112a224c4468fd90fea1d6c217826a80eb0874192856b0c3a1904398807511921d6c212842d111a1fdc8674075843a1fe4310842704d501c61858ade80db045ca0640638df606ac36a852b09da0182013c063004e1ed417f9235061628ca031d235061608140ef8703215a27fa013d5cb246a14acb29802706162972013c7030056009c293806d0a564f1c3b490e32ca648d4031807101ea01d485b8a01028d01d6465847c80e314ac9e387612bce057c36e806080c7009c0af85270a564f1c3b095e70dba0184381802b004e01b429593c70ed2018c03887612bce594c91a80f500ea42dc15490c700f601e46ca8a0102923a9a03ac0f50e0600ac013852700da14ac9e3876900c601c4b298a03025a1d84871860300ea08fc03b946f274e55cc0bf931b05c2280407d820b03d901de38180270056149c036852b278e1da4b298a032bce4dcc27482db03d901d6af3852b2ca648d4a9d91a5236e113402b805526e613a48e881cf1b2a167a031c52b00c604ec0ce84c480db14acb2992350dba00aca1b9619024e1a040d1806321c61da406780f51196163a013c5270d9a01b409387030d9a149c0368a010a56594c86e873700ea03d40139437246a58644ba85e302be00ac099807d0346438caf39563019e13a42ff8203244e06d463f84a10a6a08045b040278a56594ca1b92352c3225d40af86dd00561bf40138fe714021a0463f81a30ec6033c0a5406d8e0601d403b806d005501de3818075246a565c0af852b21c618bc03b86e10dfa03c4013901f1b2a0b8450083750362071c5c940778bc601d401580f500ee489cb0b82e1144501de91a852b21c618bc2ff812d00ea03d43bd86032ca600aca9d82a9035a01dc9e480cd00aa4dcc2749625039e09b450094cd037101b61708a0101ea01b20afc52b000a4f1a0a3c1471bbe36040af8e9c840b1c0c8564203a46a0c2c5284201850e538c7b741ff8552017a0f1c37508ba15ec97c85ec83c356ac2e281e3296d011e08a8046834b09b40d281e10b51027e0ff809f16fa1ae45c641ff93e619e4503407780ee08f40d6403b8de200ea021c2b50d9a1ccc37480e7090e1b144009077008622820fec47f209107ee33192250d1107de2f086fd2c5107ce3058205273a09420f8c2cf06ba08520f7c66320a506c60d88e0f1c2612d470541ed847607b42d9866b02933d9c0a48e1483db37ec0a48f1e829b08541a994c4828f3f940a3814c80fb39447938d2d1e563ca403e8dfa80274e2ca33801283d7488c4258af483cf1c74a8841dfaab628ca035c6ff0e72515c89f878109da457c36c806a839719dc33f857081a71cf48b680d30c1a02ca0e4c55f166244fa0e3d2f7237d0576080949c82b72a7c04b8b8c8297056c0b1816502ba3562062d31b0395030e09980138186004a017c1150275004e0628013014e08a4ac381c90f1208a4126811525be0bec5d481cb0422074a009c02f0452093498381c90576561c05380c5038e052c0ba80b10f12077c009402f814e00bc06241dfa1ba502422b414baaaa1cf40ef814b1d8e1c4c38c84990add077e0ef814b8f12052c00441df8e7a3b1c38f8713094e1c6424d82f505f615bc1898103090a11e418c827916ca2d7490a850116e5071e50c82292b0e071c05381c90f122a820e3c0c5014e08a4ac381c90f1209cc09382fa81ab084439e80d4830b04bc02041818a261c020a5c35b1f1d031605382292b0e07243c287eb018a1adc17d8127154103163f580a7049a08a4ac381c901624c1c06290332c5217843c2814a818b08a4ac380b1260e093406290332c5103161149587260e06040e482292b0e4c1c1868594814f08a405386b705f6049c0624181830a29ea0a5c5050011031611480a70dee02c40ef86b705f61bfc6638763067e424c0629373011200aa062c0a70162077c3b18aa0814f02c4114958703921dcc3c68a19016208a412693070392561c0ef80a705f6049c98380b1039208a415d9587049a424c97d81df067e1dcc05382fb03ce52ec39e850d0b52) (ReplayFast.packedGroup 6 0x498a033c2290c5a1cf4359856501b21e82022c251032e01f40318067011208a4035862d0e7a06fc36c839d008a4b7c42c815303d20a8432c806e81130a8c8a08aa0808b011415182a12a2e0b7c139404584520112035c2a521f5019e0fd862d1582217a031c06328ae14bc033807d032e0c3456c825113a205bc561918500d62b42031c70300fa065c186807b0a2208d40158ad904a224c44978ae3155205bc30c831f15860f7c0318ad1090e1bd4b1595f301ce14d442e885b10c21a8c4188803108e1f5486082cb098242940fa835d05aa0edc3d2816908ce02e4202406382de2b8c015813114e2424c9018bdd067a4604031811902560224863957b01e201fa098cac3005614c42978557009a2b2a044c22905f204c40958089022d08d6056819680f7065c03d80adaa42094203dc25101e20c340cb816f00fa2b640158aa9063e08d456185130076004c297807b1d661fec501835d2a362052009d09308e6004c0564235955200ac01d90dd01e201ec0fdd0d7018501ee56185130a5e01ecabd855715a258acaf980e710b638743b484be80f701ec7e141eb95ae2edc579870f1569037e2ec8381196501f603e819680b311e439c80df08f601642f3803b0caa1a3c3ba833f213a41fc15395dd01e205bc21d80770aca11ec2b0803b079241820e6c69f242506ee1148633001e411ca4a41af85520622074c0e9081254845688311149903a620481ce816300ac058807281970fc45a640b1aa420c2c05b40af83f602c2044cbf5018900ee35b803b01d200aa01dc6b7007647dc128403b827a00ec26e86f704821bf437f86b50d561d8c044943701ea5874172901f1402475a044c6f70ede1d8c19e813d0dfe1adc05780f508ca022420e8a0c815f46bc12840a981ea388a01dc0a900761bdc52f82410dc202bc10280e705ae0c7c57a81eb109a1a8c97e40af848200ec29a86f714be1bf437086c9230e07ac5948b09015e289c0e685ab050902be12086f714be00ec29a91870d9207ac58486fd1652121c37088a7108a0c3c25e8a2f072602bc58840a98dfa1adc054820117620c3cabf8a5a8153032c01d86f714be090437081af015217dc56c41af8bee2c7a065c03b0dee297c12086ff0dc2032c1028b1f16221b2429f83930dce192459390f516120f7411a843f086e20d44218a010e15032e37082410dee297c01d80a90d6e080c1878ad92afe2882054c0cb1fb500ee37e802b0c765484054803b035d02a6100830f14b500ee12084870e661bdc52f802b10a254840dd856d00761aa4565403b8dfe1bdc0158a0105c2548442882410dfa1aac1c9803b0a2202a47ba826d1ef10a168818b2684db1bdc11c87630ebe1bfc35b811524960bf43028525051a13cc15389c884831bfc1208a4d2a421adc136876323ed09b637b8a5f0dfe2c5416b8241149a1bf45ca802b063e57bc3b6833d151609b40ea8b970ae60a141708f10850b567c80295ac84db28e40d2830d15a5090637f8506846b1adca974037806e107a037c06f2b5d08ce06d92c0838b08cc5eb82f90c1608d4ad1415d8caa05720c4d5630011009e0ce8027032505ce692826d206a17240e24161848205ca014c1610051035e08a85ba815719ec34280d6813f28bc0c4810501560cd40754007800e027a0adc00702b50a0e003937e81df001c07740a5800e0292046c007011909fe0038a2c84fb001c248427b800e204213cc0072b0109c600389f084d7001c88f4265800e19ca12fc0071945096e0038b9084af001c5444251800e555a127c0072ae1091600394e68487001c8ae4241800e29a211fc00722ad08f6003872c8477001c3c34239800e1e3211bc007178108c60038b34845b001c583422b800e2c8a113c007163908960038a768447001c5464221800e263a10fc007168508760038b788437001c5674219800e29aa10bc007178d08560038bb48427001c5a34211800e2af2105c007177108160038b2c8407001c5734201800e2f120f8c007179907b60038b1283bf001c59b41cf800e2e620e3c00717bd06e60038b6c836b001c5c241b1800e2a620d5c007171506960038ba6833b001c5d64193800e2e320c4c00714d9061e0038b7c82ff001c559416b800e2bf20b3c00715a9057e0038adc829b001c514414b800e2be20a4c007161904ce0038a14823f001c52b4105800e293a075c007149502de0038a608157001c53340a3800e1e2204dc07300fb047403992df013501ce003954e80e304cc86b958680c714a429084790f02159202ec1872d95014e00385411731011e00380ea804b001c3c48024804f001c54f8b370b3a2f6a003c047000e48d45268047246a014c52f80271441014e023923500a60412023c007008e01cc1808b9b00e22d4c029c6dd0a5613b48e7805d2bce018c08f805280e7001c18085070a4e1e3c37f852b2ca61b7452f807d004e579c5718b3d02be0182023c073000e14ac3a983010156028c5cb80472bce018a055d0ad00f9011e0238b4e80f31bbc91f4073800e01e403987532bce42b4031850680f3199c02380738602059a023c05d008d01c685680b6800f14ac00380a30dba12cc91a805d00e21e3c039807914c628cc5288a5d0e621bb444c81ab090e56643f386050312231c01686c1061101e6003830b00e101ce00382ff00e314ac0518ae300e2)) (q (ReplayFast.packedGroup 6 0x2466280f500562804022408984b202740c4408384b2226c22484b305c200ac50080bb0106025c6d99183234a3ff407880888107020c0da40bb8056096492b90d71b66002404b8182817309640ff406380c6080a014c163005102663168098816b1adc0d940b18d9203ba054c73901d902863798268813b00ec138408ba636524c0e283a3037901d637d84930a962c2c09185eb053901be0068216808b385c754963d027e1074730401f803e011437b87750cc222cc89f90d90116002495582a9255a0eb404e823300de01d45ba8a8b2a4203f418b8b4480eb00ac07a8074813b44fc00f804500162e5a045c01f227e01145cb801f008a1bdc4598297151501be06892c0803f01bc02286f70eea1984459913f21b2022c5e1800b013a4eb41d783ad257a007c39594b525561e0a04ed0d9011644fc5e1804500161bdc3f790d90116080489f8bc3008a002c37b87750cc201bc30485ff013a02a4a1d80a1289a2172054c04521b244fc0458bc3001601bc01583231f3612e405440a197022ec4af8851105061b64b1381dd0e4646cc1c383d7082d027686c8201227e2f0c30c86f70eea19845c0863d0bfe1ce466c8f95013a3c5c12e826304ce00243378dbd112609bc05a943b176102767df90d90dee22ccacf408b80de011437b87750cc218f490f852f116644fc86c800d042e06d40058393013a3e5405085ab115a21fc8278839112e0e9c05b80b10cde17c421b8267011502c633085ff04ba098478b8dbd101207ca050cfbf03b216b411b409d808a44fc10b800b0dee1dd433085ff116643649d683af075a4af400f80df0e5652d411b85ad0d0d022eacf8f1681070c34565406f808a1bdc3ba86610bfe487c29788b321b201bc0058a95150a0e4c04188ad10f221fc83b87971072222c541808b257a0274af88fbb0a3a2a3a04ec04500de002c37b88b30eea17fc30481b121b22a543308a85010622b443c886f0f2e487c297839310fe20e44458a830c7a186482788970cda117404e8a93227e14440ee409da3de1b3ca6092f0811706c40ec8fbf152658dc44f40838b5616b40ec8a9280df1bdc459913f152d011690f855b0056011490f855b0dee1dd433088b300ea495c093815480cb080490c8204808b487c2ad80f080070114001823b027a0c3c0588202808b1444001823b0c762144a90803b067e093c2978655145e01bc022800d023d011624380452252291a022c045001a0532022c045061a0862022c799117e216c2438733139a073405b4003826a28040459513008a0b847548083000600340f8400385c23aa408a8e610a220ba404e80651f1e14dc2998002813b0b8475481151cc20ba409e810f0fa21eec04e8f8f0322063c6d98e17107e49bcae284230966148403e409d8f521f643e887bb027a02740c58db3028a3de494f819f01fe3e1204ec7a90fb220fc0cf40838182032405d8d431f0236cc208937702b249f2001cea91cc204f4041818b094a36cc7c280ff0005019609e8191031e36cc70b80bb00ca038408587cf0fa21f0c3dd82492c1a4f32022c08b2a26436c1708a011ed20114ab68274811700ec19f912c81133aa447d80839cc23aa48838e1680fb30542af8f8e80cf019ca89822280cf06740b382270dde193c12c827d118e200c185850f020a019c0d2406f867e03a2033c1150ca646bca9081590ae61adc15c8afb204e0792022c045145d012e00681b8808b0c741908a16801f2f74849833d03de5104a3793e3022d003618680451586188c007804b008a01f40cb830d15ca018c3649189116a3f645748ad90dc649ec7fa956129422b445658a71001a00aa025c251008a065c186822900960be40818ac3001e065c01d824f0a5e0c3457286c900fa01140319189116a3ffc88d8ad88097003c5008197009646bc1598197067a0c4c18680451586003c1868ae50d9201f40228063231222ec4218803155229c437482c9265207440ea85ab29de2b82025c06f032e0c4c007830d15ca1b2403e804500c600ec081806700961a94353848701060f7c8c488bb116a200c4218fff0e1613f426e852f155255bc5684083861a0114561404b801e0c3457286c9008a012a037c00f061a2b9403e8045032e121436191af02062b64364804b89fe2b0a022c045032d003e0cb800f008b05bc128400f808a01f40cb830d001e040c08a806f00c6019c0d384fb00962b1a033c30d00fa2b62031cac30a262b62007c06f00fa0c3456c800f008a0c340d38ac300970704571400f80c601140518197061a003c12892df21b600cc004835f009605f4061404b8df62a849f187fb1db255ec5f580cd0be6012a019d0ed22a5003e0cb951300c60114051807d061a06bc8d782b30d6e019c319800f0b0e06ec0418033048e027409d4033801e4c1c045803280cf019c13581ea808b065c186804504a218b40b7809900de2b0c03e830d15b241e4565406f861a018c574406795b227445618aa9030229c2022c251032e08a403581a30089016ea879516808b18b40cb8229008a018c03e873d00ce1c7c38d806f054213e40bc80d30142016a037c19700c62164a8b8197008a019c38f822900d6018c0898117054606fa033c19700c6019c020806f030a2162037c1392919019e0cb807d00c6019c37d806f011203c40904089825a5232037d51701e2) (ReplayFast.packedGroup 6 0x1ac02b9513022a000c018951705660b2416581d501c600d404380ff250a046c0764035aa26545c35b82b30d62045496f809910861b8c398816f0016013c088805f0416052c3668fdb09ba00d407c823f2c7e019a027c2570c12066c1b684dd239210340a54049a2ca0fd4037836d01cd010e034800300ed008600681c702d605bc16d80210476010c00c8057045201240ed8f8a809304ac09b8fe3019a000c1a54043801a071c0b7816b0476008416d801900920b840018043003e2a82024c2e11029010e01581df063e08a403580570e7a02cc1a5810b02b63692010c51100d209aa00cc049061a00140f8816f037205bc02480c114be1b8c320800510f6186c10a83df00860c4c82b88c71086583c37182290e7a16ac2da85b1046e080431986df10424b641c2804f004208f407b808700320a449834043842a1b8c366800521b63f8c0158243040a040c1698337008622bc7cf91f3039e16ac2d88565246e0a0a024c00d0405006e09e87150ace006c01bc9ab141d006e09e85670e2a1cd200bc16f002e006c041808080371b6401b808f0dee012400d813f049a1e5410787288037006c294804903f21bdc04780db015e1ce401b85290c72049c0b68255206608340a1805509421064755817a803714a402481f90dee1ce40b78037011e18e409d810d02da09542ef80a92066050c00d8575094204940638419014e0174a8f4017806e2b7c01b8ae5016214a40b785b50c2e053400b81b70afa209444b80b715ca029410489c6816f05bc0478639245a0a4422780a4802f185c57285b5006e02c4294808f0c7205340db90330afa209444b801708ba479420c94e502ea02dc14894ef29a253fc566401795ca16d430b81b70afa209444b90330556005c2f6863d0c8a0a44097953f29de29ca0a6c5b5011e0934a7a8be30522078a01bc529011e18e47f6838d038600da0a2c641163230da0a0c02902a205946ad413f8c72023c2948abb226901de08e805710b201dc0644035806a05c4258413987262794592406fab7201ba002c66700090096333802480cf019c0374003800601ba055c0ab00dd02be33380ae826b0574037406b80d601ba099c17700dd04c6333816080e301c403740b98cce02e2097c66703ed048e0e4806e8243072c0374023804601ba08fc28900dd034e069806e816702cc037411b823601ba08bd49700dd026604c806e822315cc037410f8dca01ba085c15900dd0416433806e8003000403741018d5a01ba07fd58700dd03f623a806e81f7044403740f78cce09e2077d27300dd0216042806e81db040403740e993d201ba073c5a100dd03862e5806e81b3036403740dfa87201ba048c09100dd0376b33806e81a3564403740cfa66e01ba066d48d00dd0326306806e818b180403740bba8ae01ba05bc667254102b699e806e814f199c95640a3a24e01ba050d12b00dd027684e806e8117174c03740898cce08e2041c667014501fe3c0806e80f71a2c03740658cf601ba031c65500dd017e329806e80af18b403740558cce0aba00fc2a100dd0076151806e80272a7426b839f0ac9002e15c8020800b002c002400f842a08140e7805704050016002803080170cf4002803b00be04f4009801d045247dc00f80550eea1dec11c8031001615840079195053e0a3c0d4820702820782005c063000a004c081801d003e1cf401d805500161dec2978031263600e428b820315b22b0c8ff8ade80c7007c031800d0429018e002805f003a007c39e803b00aa002c3ba877b006208e48fb8229027a4c6c0068205063e0b440d48063295a158423c800f04f2081c7b094b703cd018e2ab80390a2e073c02bc6d3046d01563318031801a06c200fd65f003b004c98d81bd2636007ca978663240608e411780130e7a007409780210d6201bc0248c5f070a00c41bf8264803f0014006813306160892009cfe304a1002e98d80dc800b096402a82a92a4200ac02a825925560aa4009816f259243b4a90800528ce03c486b803b028e01fc031809d04b2007c00980550552548400280570eca43b498d91f7255608e403785570072002c81e827680c74ef404e401384b201541549521000a519c00f876921ae03c411c811d02de00ac87694d7025e004c031807b0111001602a825905525484078801f21ae4aac11c806f235e3f8c8768769000a0a04015400584960014a874057a6360464010811d00760634045856080ab01bc14b801f00be015402b8769027a07ec1284057803e01543b4805f027a096402b81ad2716029c1284057a532017a02ac05f027a019402a80f108f90156032805f027a096401d873d271603c432d8119234a46dc33093bd089a112c02b80552636031401080fb01ee0e1413282f30941019602f813d04b20194067880c80cb017c09e80f1024e163a02fc0ad0055007e01d805f23ce020c00f831300de0034032405f810601bc02f829701720024876915321da01bc0058273235d0196102820305a20ad4322820100ca16b405085ab046e294c05b405f81060964037805f003e107419f80f1198a00ac876963d25560aa401d806f02de4b24474809d0aae002cb13409daaf60034044c2d10409020e04e80890106548401580c905c2280405d80f50d7d03262b080c1823a01dca06409d80de020c01d954b10a241740eb82e1052e))) (q (q (ReplayFast.packedGroup 5 0x11c041800d0262012c30d820303620a5c004820500b243b437780032a2e0fcc0e94015802a005ea898072802b00c40068015000a00fa00ac015002e09640068083004a009c14b80330011009e0018198802f0054ade8259001a009417f831702d6086c0af80452c61005602d8017001a01740148027002a05ac10d8167066a052a013c27f0462077c11381ed0ada2e8c398832504f61b1c01388c90cd241045174015863a0c2c04f80270356064c00a9084804f096414b816f009e012c44b861b08c2413c0a2802680530964046821f005208b202ec25905d20bfc046405b802e0034002825900b20232014c2ff0196084a00bc029002d016617f8198802f016418e8259001a005c0448a0105c202e47b480030689005e02c831d052e096400686f90106009400485c721da029c89c85ab002e0b4403e8f812c0a03da00bc16b02ce005c37682450529016612c800d044e07b40bf802903be419c46488632c420bfc025822d02de009202ac2ff0459011646488632c420bfc022404f82de544c02596210061011600b804a808746bc8fb8103062607f4987404187ba0f7c0c3403f83420bfc101403b8876016201bc05701d203bc08095a08043007c39e80c5255208a40358019021e0084070811e806b1c9c0908728805b077c1158227005a0522014c00500e5008e0118141005235840a78de0804700dc39a40138452004c09680fe803713b400c401381e2007400c822900d606fc00f801d00ae1cf400c863f006a047408c807f0056008c388803b0d860ae408380d90016004c00d403b80321c4438b8065022205bc01a807f0e7a1a6424c803f008203f40304023803e006403d807f00b5008602b873d0166034c0824019804208a41708a012a4200ac01d801900c6015c011806b0e7a0034021809d1156480c9d78db3009e112408080dd088e03d402280bf1ef2385c7c284b9039d013e01581b1012e06d2021c22905c22804a90802b0032015c011806b00864ebc12f81a301e2051a021c73d2a4208a400c806b00ae424c05982e1140200ac02180f129ad010e00c9521006b08a40384021801a000e0108a5f0dc6006402180032ac200d4015824323c500d6a898030800728040108a5f0dc608a400c806b02de231c3fe8843006a05fc3668fdb181a13742d5804f2a26045400180992a2e4b7c35882b30d6e317c0b982bf01a206dc11880df0b5e2c9a027c2e114020064010802b064e013a01ac8c705c2280400c8021064200d4027c04f00aa08ec39e80c5003e2a8408280cf01860f5c9ef4055825a2162027c0cd069608ecaf7403580420c844018a0114be1b8c00c80430452) (ReplayFast.packedGroup 4 0x1c001802b000a00244638803119220dc12883270ea600640b7957f023a012c02880830a5e080c10286ef248a48fc0e780e300ea03dca1081b51556024c05e4007800e00143a98003002a094403980190aca14c2003c0030056001400488c710060094003800f002205fc08482108023491402a400f82ce0bfc1094007800600143a980150ad200ac00488c71006009400388c910c620dc12883270c8205bc07a804b007a003c0b3822704420874b3082d1056a1bbc02680952132204c44582cb05360ee400880e50f25003e193801907be002446388471006232443e86410dda121c02182b3001e171c10292452476086c09c814a802b000c01580050012231c40182510c821d4c3988017002a0094013817f044e0bfc3768487045a05bc025802d07be040c02192df10b20acc01c8665061240f45934027802e080c001802b000a00244638803248a073a012c02b064e08ac12d807902bd005e0398203000600ac0028009118e200c12883270ea600640418205056a221c8da8200802b014c0154009a07e0812002c073001a00140f840038006005400b800d0006086c1ed806d0082012c17f821f02de002200bc00d000600541ed806d07c20852004c21b061603aa001c047001a07c40238083001a005c098800302de01ca001c0172ada)) (q (ReplayFast.packedGroup 3 0x4fd4006950f01160352006c01b01ad002604c9513045201ac00c80570e7a01ec032801d0bf6543c09480d6800f436c114806b003205f4061809121da03b4278950e80030014a89951721b60064000817d018643b40ab40018006001404c90db022a015ca8995170d6e0064042928527ea02d405086c30d6208a439e8007032a048c00d82730e46118cb698ec722d2000408b4007845201ac00c80f309da03ea002c229000601ac015800501b2159400381132326068c0788022800f001400180d9005605bc114806b00ae216400f80c9019a045c0619165010e0a0402480f4800b000c8d7951700260082001c00d007e) (q (ReplayFast.packedGroup 2 0x4d2000c0190006015c0b780052a26045404c90db2a2e1b0c00080070012048c0c7801b08c6002c0179285095a028a005c6c30d6e1ac411480190e7a021c00585eb06da028c088803501563b1c801400980060014a8995170002001c00482df21da083c08b40098d86436c04c82290032015c004811704a6) (ReplayFast.packedGroup 1 0x9b00e6094400c8001000602ec031816f026608a4035873d00fe00dc01d8057015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28947 : (runProg 6 (evenMask 217) (s28947,get4 s28947 0) p28947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h74 h78 h91 h96 h106 h112
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s28947 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),Z5044,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1942,(R Z6026 u64 64),Z1942,Z1942⟩,⟨(R u117 Z2738 117),Z7234,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3792,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1174,(R (R Z5228 u48 48) u112 112),Z1174,Z1174⟩,⟨(R Z2081 u112 112),Z6430,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2897,Z7415,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4164 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5422 u91 91),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2321,Z6728,Z2321,Z2321⟩,⟨(R u121 Z3039 121),Z7567,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z743,Z4552,Z743,Z743⟩,⟨Z1741,(R (R Z5733 u48 48) u112 112),Z1741,Z1741⟩,⟨Z2598,Z6935,Z2598,Z2598⟩,⟨Z3295,(R Z7722 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3637,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u53 Z1039 53),(R (R (R Z5081 u48 48) u90 90) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1976,Z6170,Z1976,Z1976⟩,⟨(R u53 Z2760 53),Z7263,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z307,Z3835,Z307,Z307⟩,⟨Z1212,(R (R Z5313 u90 90) u91 91),Z1212,Z1212⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6492 u64 64),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 Z2917 57),Z7438,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z641,Z4240,Z641,Z641⟩,⟨(R u32 Z1560 32),(R Z5483 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6792 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3098,Z7635,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4659 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1803,Z5805,Z1803,Z1803⟩,⟨Z2660,Z6980,Z2660,Z2660⟩,⟨Z3352,(R Z7796 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3692,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u30 Z1093 30),Z5133,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2010,Z6262,Z2010,Z2010⟩,⟨(R u53 Z2808 53),Z7295,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3880,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1346,(R Z5352 u90 90),Z1346,Z1346⟩,⟨Z2215,Z6602,Z2215,Z2215⟩,⟨(R u121 Z2943 121),Z7465,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z707,(R Z4340 u91 91),Z707,Z707⟩,⟨Z1599,Z5536,Z1599,Z1599⟩,⟨Z2420,Z6837,Z2420,Z2420⟩,⟨(R u30 Z3177 30),Z7665,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨Z888,Z4724,Z888,Z888⟩,⟨(R u4 Z1836 4),(R (R Z5841 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2691,(R Z7026 u64 64),Z2691,Z2691⟩,⟨Z3424,Z7837,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3741,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,(R (R Z5176 u48 48) u112 112),Z1137,Z1137⟩,⟨Z2033,(R Z6346 u64 64),Z2033,Z2033⟩,⟨(R u117 Z2846 117),(R Z7352 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4093 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R (R Z5398 u48 48) u90 90) u112 112),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6662,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z2999,(R Z7485 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z723,Z4484,Z723,Z723⟩,⟨(R u32 Z1623 32),(R (R Z5673 u48 48) u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2449 u112 112),Z6908,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3243,Z7699,Z3243,Z3243⟩⟩,⟨⟨Z950,(R (R Z4972 u48 48) u112 112),Z950,Z950⟩,⟨(R u53 Z1885 53),Z5954,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2713,Z7193,Z2713,Z2713⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z5057 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z7240,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3799,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1178,Z5266,Z1178,Z1178⟩,⟨(R u57 Z2100 57),Z6450,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2902,(R Z7422 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z615,Z4176,Z615,Z615⟩,⟨(R u30 Z1509 30),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2344,Z6755,Z2344,Z2344⟩,⟨(R Z3074 u64 64),Z7580,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z747,Z4607,Z747,Z747⟩,⟨Z1750,Z5741,Z1750,Z1750⟩,⟨Z2608,Z6942,Z2608,Z2608⟩,⟨(R (R Z3314 u96 96) u112 112),Z7728,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R u117 Z1058 117),(R Z5086 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1982,Z6186,Z1982,Z1982⟩,⟨(R u117 Z2781 117),Z7270,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z323,Z3859,Z323,Z323⟩,⟨(R Z1230 u96 96),(R (R (R (R Z5320 u48 48) u90 90) u91 91) u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6510,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z2929 57),(R Z7443 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4260 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1564,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1564,Z1564⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6804,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3102,Z7639,Z3102,Z3102⟩⟩,⟨⟨(R u1 Z823 1),Z4676,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z5811,Z1814,Z1814⟩,⟨Z2665,Z6985,Z2665,Z2665⟩,⟨Z3359,Z7805,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3721,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,Z5142,Z1118,Z1118⟩,⟨Z2016,Z6286,Z2016,Z2016⟩,⟨(R u53 Z2818 53),Z7303,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3884,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1363,(R Z5365 u90 90),Z1363,Z1363⟩,⟨Z2225,Z6618,Z2225,Z2225⟩,⟨(R u57 Z2947 57),Z7470,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,(R Z4356 u91 91),Z711,Z711⟩,⟨(R Z1603 u96 96),(R (R Z5559 u48 48) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2426 u48 48),(R Z6862 u64 64),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3205,Z7674,Z3205,Z3205⟩⟩,⟨⟨(R Z913 u66 66),Z4909,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1851 68),(R (R Z5849 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2696,(R Z7036 u64 64),Z2696,Z2696⟩,⟨Z3430,Z7843,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3753,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,Z5188,Z1151,Z1151⟩,⟨(R Z2052 u48 48),Z6370,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2871,(R Z7394 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z514,Z4107,Z514,Z514⟩,⟨Z1447,(R (R (R Z5402 u48 48) u90 90) u112 112),Z1447,Z1447⟩,⟨(R (R Z2268 u42 42) u48 48),Z6678,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z3003 57),Z7501,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z730,Z4496,Z730,Z730⟩,⟨(R u65 Z1689 65),(R (R Z5688 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2453,Z6913,Z2453,Z2453⟩,⟨Z3247,(R Z7704 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R Z967 u91 91),Z5000,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),Z5974,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2717,Z7199,Z2717,Z2717⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),(R (R Z5066 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,Z6070,Z1965,Z1965⟩,⟨(R u117 Z2751 117),Z7244,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z277 u66 66),Z3823,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1182,Z5291,Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6470,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2906,Z7427,Z2906,Z2906⟩⟩,⟨⟨(R Z623 u14 14),(R Z4196 u91 91),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u30 Z1518 30),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2348,Z6781,Z2348,Z2348⟩,⟨Z3085,(R Z7587 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z751,Z4620,Z751,Z751⟩,⟨Z1765,Z5794,Z1765,Z1765⟩,⟨Z2613,Z6948,Z2613,Z2613⟩,⟨Z3319,(R Z7732 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5098 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1995,Z6210,Z1995,Z1995⟩,⟨(R u117 Z2785 117),(R Z7282 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z330,Z3866,Z330,Z330⟩,⟨(R Z1234 u96 96),(R (R Z5324 u90 90) u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2183 106),Z6526,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2934 121),Z7456,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4287 u48 48) u90 90) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1569,(R Z5496 u91 91),Z1569,Z1569⟩,⟨Z2412,Z6823,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7654,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4688,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R (R Z5818 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2671,Z6990,Z2671,Z2671⟩,⟨Z3376,(R Z7814 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3726,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R Z5165 u48 48) u112 112),Z1125,Z1125⟩,⟨Z2024,Z6306,Z2024,Z2024⟩,⟨(R u53 Z2822 53),Z7332,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4056,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1395 32),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2236,Z6634,Z2236,Z2236⟩,⟨(R u57 Z2953 57),Z7474,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z715,Z4376,Z715,Z715⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5570 u48 48) u112 112),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2441,Z6878,Z2441,Z2441⟩,⟨(R Z3209 u94 94),(R Z7681 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z917,(R Z4940 u90 90),Z917,Z917⟩,⟨(R u68 Z1859 68),Z5855,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2701,Z7179,Z2701,Z2701⟩,⟨Z3446,(R Z7852 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3776,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1160,Z1160⟩,⟨Z2059,Z6386,Z2059,Z2059⟩,⟨(R Z2883 u64 64),Z7399,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),Z4120,(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1485,(R Z5406 u90 90),Z1485,Z1485⟩,⟨(R u106 Z2282 106),(R Z6698 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3013 57),(R Z7511 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z735,Z4512,Z735,Z735⟩,⟨(R u65 Z1703 65),Z5696,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6920,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3257,Z7710,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5029 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),Z5994,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),Z7212,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z5073 u90 90) u91 91),Z1018,Z1018⟩,⟨Z1972,Z6086,Z1972,Z1972⟩,⟨(R u53 Z2755 53),Z7257,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z302,Z3829,Z302,Z302⟩,⟨(R u32 Z1197 32),(R (R Z5296 u48 48) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2163 106),Z6486,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2910,Z7432,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z633 78),Z4224,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1556 32),(R Z5476 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6787,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3094,(R Z7622 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z757,Z4640,Z757,Z757⟩,⟨Z1789,(R (R Z5800 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2639,Z6971,Z2639,Z2639⟩,⟨Z3337,(R Z7786 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3686,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1084 30),Z5127,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2004,Z6226,Z2004,Z2004⟩,⟨(R u117 Z2789 117),(R Z7291 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3875,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6578,Z2198,Z2198⟩,⟨(R u121 Z2939 121),(R Z7460 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R Z4316 u91 91),(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨Z1573,Z5521,Z1573,Z1573⟩,⟨Z2416,Z6831,Z2416,Z2416⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z879,Z4700,Z879,Z879⟩,⟨(R u4 Z1828 4),Z5830,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,Z7007,Z2679,Z2679⟩,⟨Z3385,Z7827,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3735,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,(R (R Z5172 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2028,Z6330,Z2028,Z2028⟩,⟨(R u117 Z2836 117),(R Z7342 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4076,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1406 32),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2240,(R Z6649 u64 64),Z2240,Z2240⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7478 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z719,(R (R Z4396 u48 48) u112 112),Z719,Z719⟩,⟨(R u32 Z1614 32),Z5586,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2445,Z6901,Z2445,Z2445⟩,⟨(R Z3234 u64 64),(R Z7686 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z940,(R Z4954 u91 91),Z940,Z940⟩,⟨(R u68 Z1864 68),Z5866,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2706,Z7188,Z2706,Z2706⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3786,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R Z5210 u91 91),Z1165,Z1165⟩,⟨(R Z2077 u112 112),Z6406,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2892,Z7404,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z554 4),Z4136,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1497 u94 94),(R Z5410 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2316,Z6719,Z2316,Z2316⟩,⟨(R u121 Z3027 121),Z7520,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z739,Z4536,Z739,Z739⟩,⟨Z1735,Z5723,Z1735,Z1735⟩,⟨Z2576,(R Z6931 u64 64),Z2576,Z2576⟩,⟨Z3261,(R Z7717 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5038 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1933,Z6010,Z1933,Z1933⟩,⟨(R u53 Z2731 53),(R Z7226 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),Z5045,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1944,Z6034,Z1944,Z1944⟩,⟨(R u117 Z2740 117),Z7235,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3793,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1175,(R (R Z5251 u48 48) u112 112),Z1175,Z1175⟩,⟨(R Z2082 u112 112),Z6438,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2898,Z7417,Z2898,Z2898⟩⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5423 u91 91),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2323,(R Z6730 u64 64),Z2323,Z2323⟩,⟨Z3052,Z7576,Z3052,Z3052⟩⟩,⟨⟨Z744,Z4592,Z744,Z744⟩,⟨(R u106 Z1743 106),(R (R Z5734 u48 48) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2599,Z6937,Z2599,Z2599⟩,⟨Z3301,Z7724,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3639,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1044,(R Z5082 u90 90),Z1044,Z1044⟩,⟨Z1977,Z6174,Z1977,Z1977⟩,⟨(R u53 Z2761 53),(R Z7264 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z315,Z3837,Z315,Z315⟩,⟨Z1221,(R (R Z5315 u90 90) u91 91),Z1221,Z1221⟩,⟨(R u106 Z2173 106),Z6498,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2918 57),Z7440,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z645,Z4244,Z645,Z645⟩,⟨(R u32 Z1561 32),(R Z5486 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u78 Z2383 78),Z6795,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3099,Z7636,Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z4660 u48 48) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1805,Z5807,Z1805,Z1805⟩,⟨Z2661,(R Z6981 u64 64),Z2661,Z2661⟩,⟨Z3353,Z7797,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3696,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1105,Z5134,Z1105,Z1105⟩,⟨Z2012,Z6270,Z2012,Z2012⟩,⟨(R u53 Z2809 53),Z7296,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3881,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1347,(R (R (R Z5356 u48 48) u90 90) u112 112),Z1347,Z1347⟩,⟨Z2220,Z6606,Z2220,Z2220⟩,⟨(R u121 Z2944 121),Z7466,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z708,(R (R (R Z4344 u48 48) u91 91) u112 112),Z708,Z708⟩,⟨(R (R Z1600 u91 91) u96 96),Z5540,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2421,(R Z6838 u64 64),Z2421,Z2421⟩,⟨(R Z3179 u64 64),(R Z7666 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z897,Z4728,Z897,Z897⟩,⟨(R u4 Z1837 4),(R (R Z5843 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2692,Z7031,Z2692,Z2692⟩,⟨Z3425,(R Z7839 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3743,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1140,(R (R Z5177 u48 48) u112 112),Z1140,Z1140⟩,⟨Z2034,Z6350,Z2034,Z2034⟩,⟨(R u117 Z2847 117),(R Z7369 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z493,(R (R Z4096 u48 48) u112 112),Z493,Z493⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z5399 u48 48) u90 90) u112 112),(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6666,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3000 57),Z7486,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z724,(R (R Z4488 u48 48) u112 112),Z724,Z724⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5680 u48 48) u112 112),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2450 u112 112),Z6909,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3244,Z7700,Z3244,Z3244⟩⟩,⟨⟨Z956,Z4975,Z956,Z956⟩,⟨(R u117 Z1900 117),Z5962,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2714,Z7194,Z2714,Z2714⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3586,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z5058 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,Z6050,Z1961,Z1961⟩,⟨(R u117 Z2745 117),Z7241,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3801,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1179,(R (R Z5278 u48 48) u112 112),Z1179,Z1179⟩,⟨(R u57 Z2102 57),Z6462,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2903,Z7423,Z2903,Z2903⟩⟩,⟨⟨(R Z620 u14 14),Z4180,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5449 u91 91),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2345,Z6761,Z2345,Z2345⟩,⟨(R Z3075 u64 64),Z7582,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z748,Z4608,Z748,Z748⟩,⟨(R u106 Z1752 106),Z5745,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2609,Z6943,Z2609,Z2609⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7729 u64 64),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3645,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5087 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,Z6190,Z1984,Z1984⟩,⟨(R u117 Z2782 117),Z7275,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z327,Z3860,Z327,Z327⟩,⟨Z1231,(R (R Z5321 u90 90) u91 91),Z1231,Z1231⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6514,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z2930 121),Z7453,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4268 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1566,(R (R (R Z5490 u48 48) u91 91) u112 112),Z1566,Z1566⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6805 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3103,Z7640,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z840 65),Z4679,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z5812,Z1815,Z1815⟩,⟨Z2666,Z6986,Z2666,Z2666⟩,⟨Z3372,Z7806,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3722,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1121,Z5146,Z1121,Z1121⟩,⟨Z2018,Z6294,Z2018,Z2018⟩,⟨(R u53 Z2819 53),Z7304,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3885,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1364,(R (R (R Z5366 u48 48) u90 90) u112 112),Z1364,Z1364⟩,⟨Z2230,Z6622,Z2230,Z2230⟩,⟨(R u57 Z2948 57),Z7471,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z712,(R Z4360 u91 91),Z712,Z712⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5566 u48 48) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2438,(R Z6868 u64 64),Z2438,Z2438⟩,⟨(R Z3206 u94 94),Z7675,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z4914 u48 48) u112 112),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u68 Z1853 68),(R (R Z5850 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2697,Z7173,Z2697,Z2697⟩,⟨Z3441,(R Z7847 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3754,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,Z5190,Z1153,Z1153⟩,⟨Z2053,Z6374,Z2053,Z2053⟩,⟨Z2878,(R Z7396 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z515,Z4108,Z515,Z515⟩,⟨(R u30 Z1450 30),(R Z5403 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u106 Z2270 106),Z6682,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3010 57),Z7506,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z732,Z4499,Z732,Z732⟩,⟨(R u65 Z1692 65),(R (R Z5689 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6914,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3254,Z7705,Z3254,Z3254⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5005 u48 48) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1909 117),Z5978,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2718,Z7200,Z2718,Z2718⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),Z5069,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,Z6074,Z1966,Z1966⟩,⟨(R u117 Z2752 117),Z7245,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z3826,Z281,Z281⟩,⟨(R u32 Z1184 32),(R (R Z5292 u48 48) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2121 121),Z6474,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2907,Z7428,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z627 78),Z4200,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1553,(R Z5462 u91 91),Z1553,Z1553⟩,⟨Z2356,Z6782,Z2356,Z2356⟩,⟨Z3088,Z7599,Z3088,Z3088⟩⟩,⟨⟨Z752,(R (R Z4624 u48 48) u112 112),Z752,Z752⟩,⟨Z1782,(R (R Z5796 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2623,Z6957,Z2623,Z2623⟩,⟨Z3323,(R Z7775 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5108 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1998,Z6214,Z1998,Z1998⟩,⟨(R u117 Z2786 117),Z7287,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z332,Z3868,Z332,Z332⟩,⟨Z1235,(R (R Z5325 u90 90) u91 91),Z1235,Z1235⟩,⟨Z2189,(R Z6530 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2936 121),Z7457,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1570,(R Z5500 u91 91),Z1570,Z1570⟩,⟨Z2413,Z6825,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7655,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4692,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R (R Z5819 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2673,(R Z6991 u64 64),Z2673,Z2673⟩,⟨Z3380,(R Z7817 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3727,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1126 u94 94),Z5167,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2025,Z6318,Z2025,Z2025⟩,⟨(R u117 Z2833 117),Z7334,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4060 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1398,(R Z5385 u90 90),Z1398,Z1398⟩,⟨Z2237,Z6638,Z2237,Z2237⟩,⟨(R u57 Z2955 57),Z7475,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z716,Z4380,Z716,Z716⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5571 u48 48) u112 112),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2442,(R Z6880 u64 64),Z2442,Z2442⟩,⟨Z3211,Z7682,Z3211,Z3211⟩⟩,⟨⟨Z928,(R (R (R Z4945 u48 48) u90 90) u112 112),Z928,Z928⟩,⟨(R u68 Z1860 68),Z5858,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2703,Z7184,Z2703,Z2703⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3778,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R Z5203 u90 90),Z1161,Z1161⟩,⟨Z2060,Z6394,Z2060,Z2060⟩,⟨(R Z2884 u64 64),Z7400,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),Z4124,(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1490,(R Z5407 u90 90),Z1490,Z1490⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6706 u64 64),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u57 Z3014 57),Z7514,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z736,Z4520,Z736,Z736⟩,⟨Z1706,Z5704,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6923,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3258,Z7712,Z3258,Z3258⟩⟩,⟨⟨(R u4 Z976 4),Z5034,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),Z5998,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z7213,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5074 u90 90),Z1023,Z1023⟩,⟨Z1973,Z6090,Z1973,Z1973⟩,⟨(R u53 Z2756 53),Z7259,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z303,Z3830,Z303,Z303⟩,⟨(R u32 Z1200 32),(R (R Z5297 u48 48) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2164 106),(R Z6489 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2911,(R Z7433 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4228 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1557 32),(R Z5478 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6789,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3095,(R Z7629 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z758,Z4648,Z758,Z758⟩,⟨Z1790,(R (R Z5801 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2649,Z6973,Z2649,Z2649⟩,⟨Z3339,(R Z7790 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3689,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u30 Z1087 30),Z5129,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2005,(R Z6230 u64 64),Z2005,Z2005⟩,⟨Z2805,(R Z7292 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z339 4),Z3876,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5334 u90 90),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨Z2207,Z6582,Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z7461,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4324 u91 91),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1593,(R (R Z5525 u48 48) u112 112),Z1593,Z1593⟩,⟨Z2417,Z6832,Z2417,Z2417⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7661,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z882,Z4704,Z882,Z882⟩,⟨(R u4 Z1831 4),Z5837,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2684,(R Z7008 u64 64),Z2684,Z2684⟩,⟨Z3386,(R Z7829 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3737,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1130,(R (R Z5173 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2029,Z6334,Z2029,Z2029⟩,⟨(R u117 Z2843 117),Z7347,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4080,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1407 32),(R Z5393 u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2241,(R Z6650 u64 64),Z2241,Z2241⟩,⟨(R u121 Z2977 121),Z7479,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z720,Z4408,Z720,Z720⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5656 u48 48) u112 112),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2446,Z6902,Z2446,Z2446⟩,⟨(R Z3235 u64 64),(R Z7687 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z941,(R (R (R Z4959 u48 48) u91 91) u112 112),Z941,Z941⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨Z2707,Z7189,Z2707,Z2707⟩,Z3471⟩⟩,⟨⟨⟨Z225,Z3787,Z225,Z225⟩,⟨Z1167,(R Z5214 u91 91),Z1167,Z1167⟩,⟨(R Z2078 u112 112),Z6418,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2894,Z7405,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z555 4),Z4143,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1498 u94 94),(R Z5412 u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2318,Z6720,Z2318,Z2318⟩,⟨(R u121 Z3028 121),Z7544,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z740,Z4539,Z740,Z740⟩,⟨(R Z1736 u42 42),(R (R Z5725 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2581,Z6932,Z2581,Z2581⟩,⟨Z3263,Z7719,Z3263,Z3263⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5040 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1935,Z6014,Z1935,Z1935⟩,⟨(R u53 Z2735 53),Z7227,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),Z5048,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1948,Z6038,Z1948,Z1948⟩,⟨(R u117 Z2741 117),(R Z7237 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3794,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1176,(R (R Z5261 u48 48) u112 112),Z1176,Z1176⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨Z2900,Z7419,Z2900,Z2900⟩⟩,⟨⟨Z611,Z4173,Z611,Z611⟩,⟨(R u30 Z1505 30),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2336,Z6749,Z2336,Z2336⟩,⟨Z3072,(R Z7577 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z745,(R (R Z4596 u48 48) u112 112),Z745,Z745⟩,⟨(R u106 Z1746 106),(R (R Z5736 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2602,Z6938,Z2602,Z2602⟩,⟨(R Z3312 u96 96),(R Z7726 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5084 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1979,Z6178,Z1979,Z1979⟩,⟨(R u53 Z2762 53),Z7266,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z317,Z3854,Z317,Z317⟩,⟨Z1224,(R (R Z5316 u90 90) u91 91),Z1224,Z1224⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6502,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u57 Z2921 57),Z7441,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z651 u73 73),Z4248,(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u32 Z1562 32),(R Z5487 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u78 Z2384 78),Z6798,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3100,Z7637,Z3100,Z3100⟩⟩,⟨⟨Z811,(R (R Z4668 u48 48) u112 112),Z811,Z811⟩,⟨Z1808,Z5808,Z1808,Z1808⟩,⟨Z2662,Z6983,Z2662,Z2662⟩,⟨Z3355,Z7801,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3716,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1108,Z5136,Z1108,Z1108⟩,⟨Z2013,Z6274,Z2013,Z2013⟩,⟨(R u53 Z2810 53),Z7298,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3882,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,(R Z5357 u90 90),Z1349,Z1349⟩,⟨Z2222,Z6610,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z7468,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z709,(R Z4352 u91 91),Z709,Z709⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5552 u48 48) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2423 u48 48),(R Z6855 u64 64),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3195,Z7667,Z3195,Z3195⟩⟩,⟨⟨Z903,Z4732,Z903,Z903⟩,⟨(R u4 Z1838 4),(R (R Z5845 u48 48) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,(R Z7033 u64 64),Z2693,Z2693⟩,⟨Z3427,(R Z7841 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3745,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1141,Z5183,Z1141,Z1141⟩,⟨Z2040,Z6354,Z2040,Z2040⟩,⟨(R u117 Z2848 117),(R Z7387 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z5400 u48 48) u90 90) u112 112),(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6669 u64 64),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z3001 57),(R Z7487 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z725,Z4491,Z725,Z725⟩,⟨Z1659,Z5683,Z1659,Z1659⟩,⟨(R Z2451 u112 112),Z6910,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3245,Z7701,Z3245,Z3245⟩⟩,⟨⟨(R Z964 u91 91),Z4977,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1903 117),Z5966,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2715,Z7196,Z2715,Z2715⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),Z5059,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1962,Z6054,Z1962,Z1962⟩,⟨(R u117 Z2747 117),Z7242,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3803,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1180,Z5283,Z1180,Z1180⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6466,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2904,Z7425,Z2904,Z2904⟩⟩,⟨⟨(R Z621 u14 14),Z4184,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5452 u91 91),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2346,Z6779,Z2346,Z2346⟩,⟨Z3083,Z7584,Z3083,Z3083⟩⟩,⟨⟨Z749,Z4612,Z749,Z749⟩,⟨(R u106 Z1755 106),Z5752,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2610,Z6944,Z2610,Z2610⟩,⟨(R (R Z3316 u96 96) u112 112),Z7730,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3647,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5090 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1986,Z6202,Z1986,Z1986⟩,⟨(R u117 Z2783 117),(R Z7277 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨(R Z1232 u96 96),(R (R Z5322 u90 90) u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6518,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u121 Z2932 121),Z7454,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R Z4284 u90 90),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1567,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1567,Z1567⟩,⟨(R u78 Z2394 78),Z6818,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3104,Z7641,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z843 65),Z4680,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z5816,Z1816,Z1816⟩,⟨Z2667,Z6988,Z2667,Z2667⟩,⟨Z3373,(R Z7807 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3724,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),(R (R Z5158 u48 48) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2021,Z6298,Z2021,Z2021⟩,⟨(R u53 Z2820 53),(R Z7306 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3886,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1367,(R Z5368 u90 90),Z1367,Z1367⟩,⟨Z2233,(R Z6626 u64 64),Z2233,Z2233⟩,⟨(R u57 Z2950 57),Z7472,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z713,(R Z4364 u91 91),Z713,Z713⟩,⟨(R Z1605 u91 91),(R (R Z5567 u48 48) u112 112),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2439,Z6871,Z2439,Z2439⟩,⟨(R Z3207 u94 94),Z7676,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z4919,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u68 Z1854 68),(R (R Z5852 u48 48) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2699,Z7176,Z2699,Z2699⟩,⟨Z3443,(R Z7850 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3756,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,Z5192,Z1155,Z1155⟩,⟨(R Z2055 u48 48),Z6378,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2880 u64 64),(R Z7397 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z517,Z4112,Z517,Z517⟩,⟨(R u30 Z1452 30),(R Z5404 u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u106 Z2271 106),(R Z6686 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3011 57),Z7508,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z733,Z4504,Z733,Z733⟩,⟨(R u65 Z1698 65),(R (R Z5691 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3255,Z7706,Z3255,Z3255⟩⟩,⟨⟨(R Z969 u91 91),Z5010,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1911 117),Z5982,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2721 53),(R Z7201 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z5071,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨Z2753,Z7246,Z2753,Z2753⟩⟩,⟨⟨Z290,Z3827,Z290,Z290⟩,⟨Z1186,(R (R Z5293 u48 48) u112 112),Z1186,Z1186⟩,⟨(R u121 Z2123 121),Z6478,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,Z7430,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z628 78),Z4208,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1554 32),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6785,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3089,(R Z7604 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z753,Z4628,Z753,Z753⟩,⟨Z1787,(R (R Z5797 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2634,Z6968,Z2634,Z2634⟩,⟨Z3325,(R Z7781 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3683,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),Z5112,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,Z6222,Z2001,Z2001⟩,⟨(R u117 Z2787 117),(R Z7289 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z333,Z3873,Z333,Z333⟩,⟨(R u57 Z1239 57),(R (R Z5326 u90 90) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z6570,Z2194,Z2194⟩,⟨(R u121 Z2937 121),Z7458,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R Z4300 u90 90),(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨Z1571,(R Z5501 u91 91),Z1571,Z1571⟩,⟨Z2414,Z6827,Z2414,Z2414⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7656,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4695,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),(R (R Z5821 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,Z7003,Z2677,Z2677⟩,⟨Z3382,Z7821,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3729,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1127 u94 94),Z5168,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2026,Z6322,Z2026,Z2026⟩,⟨(R u117 Z2834 117),Z7337,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4064 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1400 32),(R Z5388 u90 90),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2238,Z6642,Z2238,Z2238⟩,⟨(R u121 Z2973 121),Z7476,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z717,Z4388,Z717,Z717⟩,⟨(R u32 Z1611 32),Z5575,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2443,(R Z6882 u64 64),Z2443,Z2443⟩,⟨(R Z3232 u64 64),Z7683,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z935,(R Z4946 u90 90),Z935,Z935⟩,⟨(R u68 Z1862 68),Z5860,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2704,Z7185,Z2704,Z2704⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3780,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,(R Z5204 u90 90),Z1163,Z1163⟩,⟨Z2068,(R Z6398 u64 64),Z2068,Z2068⟩,⟨(R Z2885 u64 64),Z7402,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4128 u90 90),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R Z1495 u94 94),(R Z5408 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2295,(R Z6710 u64 64),Z2295,Z2295⟩,⟨(R u57 Z3015 57),Z7516,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z737,Z4524,Z737,Z737⟩,⟨Z1712,(R (R Z5718 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6928,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3259,Z7713,Z3259,Z3259⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5036 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1919,Z6002,Z1919,Z1919⟩,⟨(R u53 Z2728 53),Z7221,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5076 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,Z6094,Z1974,Z1974⟩,⟨(R u53 Z2757 53),Z7261,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z304,Z3831,Z304,Z304⟩,⟨Z1209,Z5308,Z1209,Z1209⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z6490 u64 64),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z2914 57),Z7435,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4236,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1558 32),(R Z5479 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u106 Z2379 106),Z6790,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3096,(R Z7632 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u32 Z764 32),(R (R Z4652 u48 48) u112 112),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1799,Z5802,Z1799,Z1799⟩,⟨Z2658,Z6976,Z2658,Z2658⟩,⟨Z3341,(R Z7793 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3690,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1088,Z5130,Z1088,Z1088⟩,⟨Z2007,Z6234,Z2007,Z2007⟩,⟨Z2806,Z7293,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),Z3877,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u30 Z1299 30),(R Z5338 u90 90),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2210,Z6590,Z2210,Z2210⟩,⟨(R u121 Z2941 121),Z7462,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z705,(R Z4328 u91 91),Z705,Z705⟩,⟨Z1594,Z5534,Z1594,Z1594⟩,⟨Z2418,Z6833,Z2418,Z2418⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7663,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z885,Z4708,Z885,Z885⟩,⟨(R u4 Z1833 4),(R (R Z5838 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2689,(R Z7021 u64 64),Z2689,Z2689⟩,⟨Z3390,(R Z7831 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z175,Z3738,Z175,Z175⟩,⟨Z1134,(R (R Z5174 u48 48) u112 112),Z1134,Z1134⟩,⟨Z2030,Z6338,Z2030,Z2030⟩,⟨(R u117 Z2844 117),Z7349,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4088,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1418,(R Z5395 u90 90),Z1418,Z1418⟩,⟨Z2242,Z6654,Z2242,Z2242⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7483,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z721,Z4420,Z721,Z721⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5659,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2447,Z6905,Z2447,Z2447⟩,⟨Z3237,Z7697,Z3237,Z3237⟩⟩,⟨⟨Z942,(R Z4960 u91 91),Z942,Z942⟩,⟨(R u53 Z1874 53),Z5869,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2709,Z7190,Z2709,Z2709⟩,Z3472⟩⟩,⟨⟨⟨Z228,Z3789,Z228,Z228⟩,⟨Z1169,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1169,Z1169⟩,⟨Z2079,Z6422,Z2079,Z2079⟩,⟨Z2895,Z7409,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z563 4),Z4144,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,(R Z5417 u90 90),Z1499,Z1499⟩,⟨Z2319,Z6722,Z2319,Z2319⟩,⟨(R u121 Z3036 121),(R Z7556 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z741,Z4544,Z741,Z741⟩,⟨(R Z1738 u42 42),Z5730,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2582,Z6933,Z2582,Z2582⟩,⟨Z3291,Z7720,Z3291,Z3291⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5041 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,Z6018,Z1937,Z1937⟩,⟨(R u53 Z2736 53),Z7229,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),Z5056,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1951,Z6042,Z1951,Z1951⟩,⟨(R u117 Z2742 117),Z7239,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3795,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1177,Z5263,Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R Z6446 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,Z7421,Z2901,Z2901⟩⟩,⟨⟨Z612,Z4175,Z612,Z612⟩,⟨(R u30 Z1507 30),(R Z5429 u91 91),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2342,Z6753,Z2342,Z2342⟩,⟨(R Z3073 u64 64),Z7579,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z746,Z4604,Z746,Z746⟩,⟨(R u106 Z1749 106),(R (R Z5737 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2607,Z6940,Z2607,Z2607⟩,⟨(R (R Z3313 u96 96) u112 112),Z7727,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5085 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1981,Z6182,Z1981,Z1981⟩,⟨(R u117 Z2780 117),Z7269,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z322,Z3858,Z322,Z322⟩,⟨(R Z1229 u96 96),(R (R Z5318 u90 90) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2176 106),Z6506,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2928 57),Z7442,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4252,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u32 Z1563 32),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u106 Z2391 106),Z6800,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3101,Z7638,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4672 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z5809,Z1813,Z1813⟩,⟨Z2663,Z6984,Z2663,Z2663⟩,⟨Z3357,(R Z7802 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1114,(R (R Z5141 u48 48) u112 112),Z1114,Z1114⟩,⟨Z2014,Z6278,Z2014,Z2014⟩,⟨(R u53 Z2817 53),Z7301,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3883,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1358,(R Z5359 u90 90),Z1358,Z1358⟩,⟨Z2224,Z6614,Z2224,Z2224⟩,⟨Z2946,Z7469,Z2946,Z2946⟩⟩,⟨⟨Z710,(R Z4355 u91 91),Z710,Z710⟩,⟨(R (R Z1602 u91 91) u96 96),Z5557,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2425 u48 48),Z6860,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3198,(R Z7672 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z4907,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u68 Z1848 68),(R (R Z5848 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,(R Z7035 u64 64),Z2694,Z2694⟩,⟨Z3428,(R Z7842 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3746,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1146,Z5185,Z1146,Z1146⟩,⟨Z2046,Z6358,Z2046,Z2046⟩,⟨Z2859,Z7392,Z2859,Z2859⟩⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z5401 u48 48) u90 90) u112 112),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2266 u42 42),(R Z6670 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3002 57),(R Z7488 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z728,Z4492,Z728,Z728⟩,⟨(R u1 Z1663 1),(R (R Z5687 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u112 112),Z6911,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3246,Z7703,Z3246,Z3246⟩⟩,⟨⟨Z966,(R (R Z4995 u48 48) u112 112),Z966,Z966⟩,⟨(R u117 Z1905 117),Z5970,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2716,Z7198,Z2716,Z2716⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z5061,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,Z6058,Z1963,Z1963⟩,⟨(R u117 Z2748 117),Z7243,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3806,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1181,(R (R Z5285 u48 48) u112 112),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6469,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2905,Z7426,Z2905,Z2905⟩⟩,⟨⟨(R Z622 u14 14),Z4188,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5455 u91 91),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2347,Z6780,Z2347,Z2347⟩,⟨Z3084,Z7586,Z3084,Z3084⟩⟩,⟨⟨Z750,Z4613,Z750,Z750⟩,⟨(R Z1761 u66 66),(R (R Z5789 u48 48) u112 112),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2611,(R Z6945 u64 64),Z2611,Z2611⟩,⟨Z3317,(R Z7731 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3651,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1992,Z6206,Z1992,Z1992⟩,⟨(R u117 Z2784 117),Z7280,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z329,Z3863,Z329,Z329⟩,⟨(R Z1233 u96 96),(R (R Z5323 u90 90) u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6522,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2933 121),Z7455,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨Z1568,(R Z5494 u91 91),Z1568,Z1568⟩,⟨Z2401,Z6821,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4684,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,(R (R Z5817 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2668,Z6989,Z2668,Z2668⟩,⟨Z3375,Z7812,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1124 u94 94),Z5163,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2022,Z6302,Z2022,Z2022⟩,⟨(R u53 Z2821 53),Z7309,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4052,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,(R Z5371 u90 90),Z1394,Z1394⟩,⟨Z2235,Z6630,Z2235,Z2235⟩,⟨(R u57 Z2951 57),(R Z7473 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z714,(R Z4368 u91 91),Z714,Z714⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5568 u48 48) u112 112),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2440,(R Z6873 u64 64),Z2440,Z2440⟩,⟨(R Z3208 u94 94),(R Z7677 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R Z4938 u90 90),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u68 Z1857 68),Z5854,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2700,Z7177,Z2700,Z2700⟩,⟨Z3445,(R Z7851 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3763,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R (R Z5193 u90 90) u91 91),Z1158,Z1158⟩,⟨(R Z2056 u48 48),Z6382,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2881 u64 64),Z7398,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z518,Z4116,Z518,Z518⟩,⟨Z1473,(R Z5405 u90 90),Z1473,Z1473⟩,⟨Z2276,Z6694,Z2276,Z2276⟩,⟨(R u57 Z3012 57),Z7510,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z734,Z4508,Z734,Z734⟩,⟨(R u65 Z1700 65),(R (R Z5692 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6917,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3256,Z7708,Z3256,Z3256⟩⟩,⟨⟨Z970,(R (R Z5022 u48 48) u112 112),Z970,Z970⟩,⟨(R u117 Z1913 117),Z5986,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),Z7204,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),Z5072,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,Z6082,Z1971,Z1971⟩,⟨(R u53 Z2754 53),(R Z7247 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z301,Z3828,Z301,Z301⟩,⟨(R u32 Z1191 32),(R (R Z5294 u48 48) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2126 121),Z6482,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2909,Z7431,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z629 78),Z4212,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1555 32),(R Z5475 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6786,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3091,(R Z7617 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z754,Z4632,Z754,Z754⟩,⟨Z1788,(R (R Z5798 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2635,(R Z6970 u64 64),Z2635,Z2635⟩,⟨Z3331,Z7783,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,Z5114,Z1076,Z1076⟩,⟨Z2003,Z6224,Z2003,Z2003⟩,⟨(R u117 Z2788 117),Z7290,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5331 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6574,Z2196,Z2196⟩,⟨(R u121 Z2938 121),Z7459,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4312 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1572,(R Z5508 u91 91),Z1572,Z1572⟩,⟨Z2415,(R Z6828 u64 64),Z2415,Z2415⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7658,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z864,Z4696,Z864,Z864⟩,⟨(R u4 Z1827 4),(R (R Z5822 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,Z7006,Z2678,Z2678⟩,⟨Z3384,(R Z7822 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3733,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1128 u94 94),Z5170,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2027,Z6326,Z2027,Z2027⟩,⟨(R u117 Z2835 117),Z7340,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4068,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1401 32),(R Z5389 u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2239,Z6646,Z2239,Z2239⟩,⟨(R u121 Z2974 121),Z7477,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z718,Z4392,Z718,Z718⟩,⟨(R u32 Z1612 32),Z5585,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2444,(R Z6883 u64 64),Z2444,Z2444⟩,⟨(R Z3233 u64 64),(R Z7684 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z938,(R Z4950 u90 90),Z938,Z938⟩,⟨(R u68 Z1863 68),Z5864,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2705,(R Z7187 u64 64),Z2705,Z2705⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3784,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1164,(R Z5206 u90 90),Z1164,Z1164⟩,⟨Z2072,Z6402,Z2072,Z2072⟩,⟨Z2890,Z7403,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z551 4),Z4135,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1496 u94 94),(R Z5409 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2299,Z6716,Z2299,Z2299⟩,⟨(R u121 Z3026 121),Z7518,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z738,(R (R Z4528 u48 48) u112 112),Z738,Z738⟩,⟨(R Z1734 u42 42),Z5722,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2560,Z6929,Z2560,Z2560⟩,⟨Z3260,Z7715,Z3260,Z3260⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5037 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z7224,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5077 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,(R Z6098 u64 64),Z1975,Z1975⟩,⟨(R u53 Z2758 53),Z7262,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z306,Z3833,Z306,Z306⟩,⟨Z1211,Z5312,Z1211,Z1211⟩,⟨(R u106 Z2167 106),(R Z6491 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2916 57),Z7436,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z639,Z4239,Z639,Z639⟩,⟨(R u32 Z1559 32),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u106 Z2380 106),Z6791,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3097,Z7634,Z3097,Z3097⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4656 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1802,Z5804,Z1802,Z1802⟩,⟨Z2659,Z6979,Z2659,Z2659⟩,⟨Z3351,(R Z7795 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3691,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u30 Z1090 30),(R (R Z5131 u48 48) u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2008,Z6250,Z2008,Z2008⟩,⟨(R u53 Z2807 53),Z7294,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3878,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1312 u10 10),(R Z5339 u90 90),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2212,Z6594,Z2212,Z2212⟩,⟨(R u121 Z2942 121),Z7464,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z706,(R Z4336 u91 91),Z706,Z706⟩,⟨Z1595,(R (R Z5535 u48 48) u112 112),Z1595,Z1595⟩,⟨Z2419,Z6835,Z2419,Z2419⟩,⟨Z3158,Z7664,Z3158,Z3158⟩⟩,⟨⟨Z887,Z4719,Z887,Z887⟩,⟨(R u4 Z1834 4),(R (R Z5839 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2690,Z7024,Z2690,Z2690⟩,⟨Z3422,(R Z7832 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3739,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R (R Z5175 u48 48) u112 112),Z1135,Z1135⟩,⟨Z2031,Z6342,Z2031,Z2031⟩,⟨(R u117 Z2845 117),Z7350,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4092,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R (R Z5397 u48 48) u90 90) u112 112),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2250,Z6658,Z2250,Z2250⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7484,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z722,Z4472,Z722,Z722⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5661,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2448 u112 112),Z6906,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3242,Z7698,Z3242,Z3242⟩⟩,⟨⟨Z943,Z4967,Z943,Z943⟩,⟨(R u53 Z1879 53),Z5872,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2710,Z7191,Z2710,Z2710⟩,Z3475⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3791,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1172,(R Z5220 u91 91),Z1172,Z1172⟩,⟨(R Z2080 u112 112),Z6426,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2896,Z7412,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z564 4),Z4148,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5419 u91 91),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2320,Z6725,Z2320,Z2320⟩,⟨(R u121 Z3037 121),Z7562,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z742,Z4548,Z742,Z742⟩,⟨(R u106 Z1740 106),(R (R Z5732 u48 48) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2585,Z6934,Z2585,Z2585⟩,⟨Z3292,Z7721,Z3292,Z3292⟩⟩,⟨⟨(R u4 Z987 4),Z5042,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,Z6022,Z1939,Z1939⟩,⟨(R u117 Z2737 117),Z7232,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28947 ok28947)
