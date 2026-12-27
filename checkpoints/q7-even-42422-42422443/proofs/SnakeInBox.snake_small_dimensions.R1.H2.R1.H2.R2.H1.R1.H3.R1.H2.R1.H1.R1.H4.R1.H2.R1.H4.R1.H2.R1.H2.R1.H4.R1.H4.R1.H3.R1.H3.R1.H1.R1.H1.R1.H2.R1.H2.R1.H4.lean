import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1157563659344281824) (lf 7010501419716539875348) (lf 90117)) (node (lf 10773096719422698307588) (lf 1144026464464650316) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4899528773) (lf 9298077849736501100602) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 140754333909014) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1384593) (lf 3227961) (lf 7674692296060883664922) (lf 1384593)) (node (lf 33538393350157) (lf 12482723868) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197967) (lf 125359358771296) (lf 13893197967) (lf 13893197967)) (node (lf 1663147) (lf 140752723509296) (lf 1663147) (lf 1663147))) (node (node (lf 14027071633) (lf 3457393) (lf 8560118009296671146032) (lf 14027071633)) (node (lf 132503030849681) (lf 1117018059967332380) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804250415303) (lf 1026938369496236116) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445818464106941382832) (lf 6124985642184786214924) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698111123) (lf 981880385204600878) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 1135002771931168814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101288663) (lf 124807724097604) (lf 15101288663) (lf 15101288663)) (node (lf 136905775456473) (lf 7010429358823966933006) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597573) (lf 3244301) (lf 8560136008302017871892) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 136348368306260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 9371972912422530613306) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 1022413883174158368) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624369291) (lf 3342661) (lf 6936768493214165762080) (lf 13624369291)) (node (lf 130303739076749) (lf 17046683676) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 138554572243056) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980484325) (lf 1022425979681292348) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013756563) (lf 3416479) (lf 8560226095687728234544) (lf 12013756563)) (node (lf 12416606373) (lf 8855274919476792344620) (lf 12416606373) (lf 12416606373)) (node (lf 66526963769429) (lf 1080989262411497556) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023651) (lf 6936669403027247153164) (lf 2023651) (lf 2023651))) (node (node (lf 4093878299) (lf 136348368306230) (lf 4093878299) (lf 4093878299)) (node (lf 69823216705583) (lf 13690830902) (lf 69823216705583) (lf 69823216705583)) (node (lf 1761487) (lf 140752723214348) (lf 1761487) (lf 1761487)) (node (lf 9187586568371679461560) (lf 1153009475066789902) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1220741) (lf 3211543) (lf 6936723451720333836310) (lf 1220741)) (node (lf 7046832169) (lf 1035947769988956250) (lf 7046832169) (lf 7046832169)) (node (lf 8043708269824413548682) (lf 119860592590926) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835915977) (lf 1022421580024102948) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43433863553039) (lf 3424599) (lf 1153025968949411872) (lf 43433863553039)) (node (lf 105015240155307) (lf 1080977167783411740) (lf 105015240155307) (lf 105015240155307)) (node (lf 8855446076609906933904) (lf 1135019264605585484) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194343) (lf 140754334236734) (lf 16175194343) (lf 16175194343))) (node (node (lf 118207768879251) (lf 229383) (lf 1153030368875036732) (lf 118207768879251)) (node (lf 1098981675118133396) (lf 9371954890327439704108) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1117012018962432152) (lf 9298185951520720978006) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7852564565) (lf 1153009474932572172) (lf 7852564565) (lf 7852564565))) (node (node (lf 1319063) (lf 13825515598) (lf 1319063) (lf 1319063)) (node (lf 8338874188302428700867) (lf 119852807913526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345441489) (lf 140754333843470) (lf 141302345441489) (lf 141302345441489)) (node (lf 1153060609606975724) (lf 1153029266276384782) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 204817) (lf 3260709) (lf 6125039693076896153626) (lf 204817)) (node (lf 3959775267) (lf 1144039658738401380) (lf 3959775267) (lf 3959775267)) (node (lf 1062962225558880396) (lf 17046683732) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811051) (lf 1022431475763118118) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 3375461) (lf 8560145024297365651492) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 1080981565829988380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973385237) (lf 8855473095452583051340) (lf 5973385237) (lf 5973385237)) (node (lf 132507192074449) (lf 1044959922616074328) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393367) (lf 11543814188) (lf 8560181070686570725444) (lf 12416393367)) (node (lf 16711622809) (lf 119858445107246) (lf 16711622809) (lf 16711622809)) (node (lf 8389353557) (lf 9298185957018279116896) (lf 8389353557) (lf 8389353557)) (node (lf 7986798647) (lf 1153024868095590412) (lf 7986798647) (lf 7986798647))) (node (node (lf 1297054836503805968) (lf 16644087928) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1630279) (lf 1144050653250650166) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 140754333892628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099734106302) (lf 7010456383720266088468) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 90119) (lf 3326211) (lf 7010510426915794632724) (lf 90119)) (node (lf 11611185315) (lf 981897977524863054) (lf 11611185315) (lf 11611185315)) (node (lf 5436416069) (lf 981886979388637242) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1022413882771505178) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646761) (lf 3391803) (lf 1153035864151556122) (lf 1646761)) (node (lf 97318390292621) (lf 1080966172666970140) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 138553498501216) (lf 1712209) (lf 1712209)) (node (lf 8389533805) (lf 1022421581366280248) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 3424627) (lf 7305757426680649449520) (lf 1543675923)) (node (lf 1080961229026328744) (lf 1117019159478976540) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134423) (lf 1135024762163740756) (lf 14430134423) (lf 14430134423)) (node (lf 958515) (lf 7010429357724455305228) (lf 958515) (lf 958515))) (node (node (lf 120409073868947) (lf 1144009971790233646) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064438813) (lf 8855419035764380090414) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101255887) (lf 1022401787203895308) (lf 15101255887) (lf 15101255887)) (node (lf 141303956283609) (lf 7305586271203111387150) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1204363) (lf 3211535) (lf 1153029266679037972) (lf 1204363)) (node (lf 1035920284480454790) (lf 139646903238740) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 13690896460) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738633) (lf 1130507970812559392) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 7969786161343779700768) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 981896874993221660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595473) (lf 139654889193596) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980484269) (lf 1022435875286089788) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182728842672787832836) (lf 3359103) (lf 7010609525898806263864) (lf 10182728842672787832836)) (node (lf 12013838485) (lf 117659287601196) (lf 12013838485) (lf 12013838485)) (node (lf 103971162662587912732344344) (lf 1080990361923141716) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056403) (lf 8559982881516640485388) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 12483338298) (lf 33537319477261) (lf 33537319477261)) (node (lf 140200551866543) (lf 14630469686) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843297) (lf 1022407284896333838) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 6936768483318561112078) (lf 1024123) (lf 1024123)))) (node (node (node (lf 188423) (lf 3326231) (lf 1153018271696814102) (lf 188423)) (node (lf 12416524455) (lf 1135026961791287386) (lf 12416524455) (lf 12416524455)) (node (lf 5436448781) (lf 131955220676686) (lf 5436448781) (lf 5436448781)) (node (lf 136905372803241) (lf 1022435873675477028) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593105863934074886) (lf 3227993) (lf 8560226086891635212320) (lf 9961593105863934074886)) (node (lf 131403519221927) (lf 119852807913500) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 9150548943038434689100) (lf 6107603027) (lf 6107603027)) (node (lf 17114718439) (lf 1044959921273897028) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 9060384796) (lf 1153040264479834172) (lf 1677910037)) (node (lf 31339772698647) (lf 1116988373153005614) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107586587) (lf 8855446081551400173658) (lf 6107586587) (lf 6107586587)) (node (lf 16980549861) (lf 7010510422517748121612) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403111055) (lf 1106004) (lf 10403111055) (lf 10403111055)) (node (lf 55531042086981) (lf 1008923970718318646) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214162190496) (lf 1022407285298987028) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 1139548161054703804) (lf 1153040261392826382) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598041) (lf 3260711) (lf 7674566195271317061658) (lf 598041)) (node (lf 12550774955) (lf 1144046255673950320) (lf 12550774955) (lf 12550774955)) (node (lf 43435743043599) (lf 126458199326806) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941731) (lf 140754334040102) (lf 1941731) (lf 1941731))) (node (node (lf 5435957261) (lf 3424615) (lf 8560081975002093977638) (lf 5435957261)) (node (lf 26941189365801) (lf 1026940568519524380) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 1008919572671791182) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 140754334580840) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877013) (lf 1144008872278605868) (lf 1153040265016705092) (lf 14563877013)) (node (lf 34638576050203) (lf 7600977388355065577518) (lf 34638576050203) (lf 34638576050203)) (node (lf 8389353501) (lf 9372026976508780085344) (lf 8389353501) (lf 8389353501)) (node (lf 16712130775) (lf 7674728317161321299980) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297089471455625232) (lf 16912449543) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217785703672605851654) (lf 12482936890) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644037) (lf 1022408384944848918) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304358969585) (lf 1153006176934510612) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 286731) (lf 3178761) (lf 7010555462912068419604) (lf 286731)) (node (lf 8412490009117514285188) (lf 1144027564110495822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 1144016568389894202) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 1022425977399590938) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812045835) (lf 3522875) (lf 6789140497428692369440) (lf 1812045835)) (node (lf 103915728511141) (lf 14362001436) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 136354743648356) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693645) (lf 1022431476971077688) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 3408249) (lf 1153024870511509552) (lf 1812127763)) (node (lf 1080961228892078224) (lf 1135039055815114780) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16577650839) (lf 1117012562409111636) (lf 16577650839) (lf 16577650839)) (node (lf 679987) (lf 7969660049559096819724) (lf 679987) (lf 679987))) (node (node (lf 18143888236557) (lf 1105974) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 9298276001523035996206) (lf 12685107373) (lf 12685107373)) (node (lf 1843407) (lf 1022413881831981068) (lf 1843407) (lf 1843407)) (node (lf 136905641107641) (lf 6125012664882062114830) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597587) (lf 3326223) (lf 1153049057888632852) (lf 1597587)) (node (lf 2751782949) (lf 1026938371845161046) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 125358016593996) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 1022435873407041568) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552835723) (lf 3178833) (lf 7969822190140798730272) (lf 112711552835723)) (node (lf 1433647) (lf 1080976068271767580) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 8412643151291691417676) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211023) (lf 140754334220348) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268876947) (lf 3473791) (lf 7969849224932702535736) (lf 10268876947)) (node (lf 16443187365) (lf 126455380754476) (lf 16443187365) (lf 16443187365)) (node (lf 136904298930391) (lf 1117024657037197396) (lf 136904298930391) (lf 136904298930391)) (node (lf 1728691) (lf 6789122472035066576908) (lf 1728691) (lf 1728691))) (node (node (lf 1946329101) (lf 102263507550266) (lf 1946329101) (lf 1946329101)) (node (lf 1597507) (lf 16107044918) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 1022421578547707918) (lf 53332287299617) (lf 53332287299617)) (node (lf 2072827) (lf 7674674275065304383502) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1237127) (lf 3178785) (lf 7010609507207108591638) (lf 1237127)) (node (lf 15637749925) (lf 1080987064931844192) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323589) (lf 14362001492) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 1022413883576811558) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198713999) (lf 3440987) (lf 7010510435711887654948) (lf 113811198713999)) (node (lf 96218744414351) (lf 131948912214044) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 9298140910026889052236) (lf 14698602707) (lf 14698602707)) (node (lf 16040714415) (lf 1022435875957178438) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214797333) (lf 125353386082332) (lf 8560181067388035842110) (lf 2214797333)) (node (lf 1515577) (lf 8264979110216524578862) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 9298185953719744233562) (lf 14698569883) (lf 14698569883)) (node (lf 8523817079) (lf 7231916387398939181068) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269903) (lf 15033171975) (lf 1269903) (lf 1269903)) (node (lf 97926681115943860034904068) (lf 1144034160575987766) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876195) (lf 1022421578950361108) (lf 1876195) (lf 1876195)) (node (lf 1720444884832141374) (lf 6789077440436839301140) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1253511) (lf 3178801) (lf 6494001596149522546714) (lf 1253511)) (node (lf 11745452171) (lf 1008900880973791260) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 139652339056726) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958115) (lf 1022421580829409328) (lf 1958115) (lf 1958115))) (node (node (lf 9731956877) (lf 3309929) (lf 8560118003799113007142) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1135026961187029020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788998) (lf 8486466157483194499150) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303419314385) (lf 6493893502061884063756) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269787) (lf 837765197128482862) (lf 1153040265822011472) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 9371864819434403758126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402701) (lf 9371981942711529554020) (lf 8389402701) (lf 8389402701)) (node (lf 1144050661371723990) (lf 8560226075896518934540) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1335331) (lf 927853682350473292) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 125356808634426) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229092) (lf 1022421579084578838) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224751841) (lf 6936696429023057936404) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 7674674278363839266836) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 125353251864660) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 8855446063959214129210) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 140752723329050) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476770955) (lf 3178821) (lf 7674593220167616217120) (lf 11476770955)) (node (lf 130304812916909) (lf 15435874332) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553310987325458780586000) (lf 136354877866086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177957) (lf 140754334187576) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 3187075) (lf 1153029268558086192) (lf 14161191059)) (node (lf 1466515) (lf 11543167020) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 1080987063388209236) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007267) (lf 7010438364923710062604) (lf 2007267) (lf 2007267))) (node (node (lf 33537051025429) (lf 123154362794038) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150198956) (lf 981886979388424246) (lf 138551150198956) (lf 138551150198956)) (node (lf 1794263) (lf 1022425976460066828) (lf 1794263) (lf 1794263)) (node (lf 136904835801273) (lf 6789122473134578204686) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 172037) (lf 3277077) (lf 7674566193072293806102) (lf 172037)) (node (lf 3288670245) (lf 1144031962157006934) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 138552156323916) (lf 14698537163) (lf 14698537163)) (node (lf 136904835916005) (lf 1022408385884373028) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046280383705464964) (lf 3293521) (lf 8560136014899087638560) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 981897974504865820) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855446076609906966728) (lf 1008918473160163404) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7449927727) (lf 972881979761164350) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777027746147745798) (lf 95666437472284) (lf 7674701321951836094524) (lf 10256777027746147745798)) (node (lf 846777896962130068) (lf 8265060173910305767468) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 136904298930329) (lf 8486511197877514797142) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131109) (lf 7305631306099873546252) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819112091) (lf 1026922978548154426) (lf 12819112091) (lf 12819112091)) (node (lf 14161584323) (lf 1008918473160097846) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 1022431474152505358) (lf 15101272225) (lf 15101272225)) (node (lf 2072701) (lf 1153024868229808142) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204807) (lf 3326241) (lf 1153025968278323222) (lf 204807)) (node (lf 1400875) (lf 1035953267681312868) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 15435874388) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 892971) (lf 1022421580158320678) (lf 892971) (lf 892971))) (node (node (lf 7600842263877932630150) (lf 3195229) (lf 7010591500505180471332) (lf 7600842263877932630150)) (node (lf 131404458745999) (lf 981902372551442460) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 9298167931624653324364) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992464) (lf 1022435876628267088) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959257) (lf 136348502523932) (lf 1153035866567475262) (lf 5972959257)) (node (lf 11511308765289750265880) (lf 112161863598126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510305357) (lf 9372063002007264231514) (lf 6510305357) (lf 6510305357)) (node (lf 8523800679) (lf 7010591487311040937996) (lf 8523800679) (lf 8523800679))) (node (node (lf 1564823) (lf 15436144742) (lf 1564823) (lf 1564823)) (node (lf 8412634141899923931268) (lf 1144037459110920246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1022431474555158548) (lf 1876069) (lf 1876069)) (node (lf 17249067247) (lf 5903651739295679725588) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1253509) (lf 3424567) (lf 7674638252865355120666) (lf 1253509)) (node (lf 1417261) (lf 102258474139676) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 131956025983066) (lf 16040730831) (lf 16040730831)) (node (lf 1859787) (lf 1022431476434206768) (lf 1859787) (lf 1859787))) (node (node (lf 10805715085) (lf 3285391) (lf 7969849215037097885734) (lf 10805715085)) (node (lf 97318524526761) (lf 1117015860944044060) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441748119) (lf 9298167932724164952142) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818464107210014928) (lf 5534689831825006821388) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10404368996933625331722) (lf 11678048302) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 103916399648939) (lf 963865983540953134) (lf 103916399648939) (lf 103916399648939)) (node (lf 5704884253) (lf 9372026979807314968678) (lf 5704884253) (lf 5704884253)) (node (lf 13872496543863466164280) (lf 5903624714399380570126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476983971) (lf 1026932874152804428) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 138550948364346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 1022431474689376278) (lf 57731273252903) (lf 57731273252903)) (node (lf 1157564759124410608) (lf 7969714097152671875092) (lf 1157564759124410608) (lf 1157564759124410608)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 7674584206371291693076) (lf 155653)) (node (lf 88255274378863047984037892) (lf 113258623828046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 927843783457488954) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 1022405086678351898) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646737) (lf 3277113) (lf 1153024869035114522) (lf 1646737)) (node (lf 33538124849165) (lf 918836583665713180) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714439) (lf 126458870415456) (lf 16040714439) (lf 16040714439)) (node (lf 9224444023323630321834) (lf 140749300523056) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027202705) (lf 3482023) (lf 1153022671488221232) (lf 14027202705)) (node (lf 132503030833321) (lf 1135032458745249820) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441649815) (lf 1035945568885194836) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818463007429755056) (lf 6493920523659648335884) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627467) (lf 1035923580867362862) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 1144009971320127534) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101288655) (lf 1022395190134030348) (lf 15101288655) (lf 15101288655)) (node (lf 136905775456441) (lf 7674512145478718750734) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1138823) (lf 3260685) (lf 1153024868632461332) (lf 1138823)) (node (lf 127005338427555) (lf 136347495596039) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 9298239979323086733370) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 1022418281220735008) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7010555469509138186272) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 927853678659469340) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178595529) (lf 139654083887216) (lf 132505178595529) (lf 132505178595529)) (node (lf 15906676941) (lf 1130512370738184252) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 3441021) (lf 1153035865627951152) (lf 14161240211)) (node (lf 12416606357) (lf 112161729380396) (lf 12416606357) (lf 12416606357)) (node (lf 66526426865737) (lf 1117018059967332436) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 138547525812278) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672815) (lf 13825065014) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089175) (lf 140754333827084) (lf 2089175) (lf 2089175)) (node (lf 9445854497302006923448) (lf 1153011674090078222) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1351813) (lf 3227927) (lf 7674593214670058078230) (lf 1351813)) (node (lf 7046897705) (lf 1080983766262743130) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 123159127523406) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 1022424878559035428) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961448974183116652550) (lf 3473751) (lf 7674728328156437577760) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 1117005965339246620) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609772716176) (lf 1144026463994544204) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114734831) (lf 1022425980218163268) (lf 17114734831) (lf 17114734831))) (node (node (lf 14429642899) (lf 1105948) (lf 7969930291925018607676) (lf 14429642899)) (node (lf 1098981675520786580) (lf 9298239971626505338924) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9150593986187843141784) (lf 9298194958719975735382) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980582645) (lf 7674584201973245181964) (lf 16980582645) (lf 16980582645))) (node (node (lf 12819112079) (lf 13825531982) (lf 12819112079) (lf 12819112079)) (node (lf 1613893) (lf 123151745450038) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1022399588717477908) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445872513900345131196) (lf 1153030365788028942) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 335889) (lf 3162407) (lf 6493974574551758274586) (lf 335889)) (node (lf 3959775243) (lf 1080990363332509798) (lf 3959775243) (lf 3959775243)) (node (lf 1062963875027648652) (lf 119861129461846) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 614443) (lf 1022435873809694758) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 3391845) (lf 1153025969217847332) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 1117010363385823260) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 9150621000632472748108) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 140752723837016) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563877015) (lf 11543830572) (lf 8560226106682844512324) (lf 14563877015)) (node (lf 136351858360472) (lf 123156980039726) (lf 136351858360472) (lf 136351858360472)) (node (lf 6107602973) (lf 8855473106447699329120) (lf 6107602973) (lf 6107602973)) (node (lf 7986667575) (lf 7674701295563557027852) (lf 7986667575) (lf 7986667575))) (node (node (lf 10625756950164750401552) (lf 16643981319) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 47834058006599) (lf 1144052852273938486) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280612) (lf 1022401787874983958) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002361) (lf 7674539170375017906196) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 155655) (lf 3416479) (lf 7674593213570546450452) (lf 155655)) (node (lf 15369281699) (lf 1008919575289135182) (lf 15369281699) (lf 15369281699)) (node (lf 5973286981) (lf 1008908577555513402) (lf 5973286981) (lf 5973286981)) (node (lf 135805726941351) (lf 1022418280818081818) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7379454317793767374980) (lf 3440955) (lf 1153040262198132762) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 13690830876) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412365) (lf 139653010145376) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194637) (lf 1130507972423172152) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 3539315) (lf 7674692308155511570480) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 1135033558256893980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118211661586583) (lf 1008926169741606996) (lf 118211661586583) (lf 118211661586583)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947))) (node (node (lf 120409073868939) (lf 1144009971924451374) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860077) (lf 8855446057362144362542) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114603735) (lf 1022405085738827788) (lf 17114603735) (lf 17114603735)) (node (lf 141303956283577) (lf 7674521152677973508110) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1335435) (lf 3244303) (lf 7969930269934786052116) (lf 1335435)) (node (lf 1035923583082487942) (lf 139647037456468) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107537483) (lf 117661435084876) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738601) (lf 1022424878290599968) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000833945388945089052676) (lf 3293511) (lf 8560081971703559094304) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 1008918473160097820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556937) (lf 927853679062138956) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906480301) (lf 1044959920737026108) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 7674692312553558081592) (lf 83418980732527781374738436)) (node (lf 12685090981) (lf 119858310889516) (lf 12685090981) (lf 12685090981)) (node (lf 103972048106303450790821912) (lf 1117019159478976596) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056371) (lf 1153006176397639692) (lf 2056371) (lf 2056371))) (node (node (lf 2214830093) (lf 12483354682) (lf 2214830093) (lf 2214830093)) (node (lf 17114325179) (lf 15033172022) (lf 17114325179) (lf 17114325179)) (node (lf 6510288977) (lf 1022408384407977998) (lf 6510288977) (lf 6510288977)) (node (lf 1040507) (lf 7674638246268285353998) (lf 1040507) (lf 1040507)))) (node (node (node (lf 319495) (lf 3162395) (lf 6936804516513626652694) (lf 319495)) (node (lf 15637749927) (lf 1135026961925505114) (lf 15637749927) (lf 15637749927)) (node (lf 5167947789) (lf 136353267253326) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052579048063176) (lf 1044959919126413348) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9961593105863866925062) (lf 3277145) (lf 1153035864554209312) (lf 9961593105863866925062)) (node (lf 105015240155279) (lf 123151745450012) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704933443) (lf 8265123241897275113548) (lf 5704933443) (lf 5704933443)) (node (lf 16040911055) (lf 140752723673156) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 117653515763717) (lf 1153049060572987452) (lf 2214797335)) (node (lf 30239992635415) (lf 1135002771930923054) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107521051) (lf 9298167939321234718810) (lf 6107521051) (lf 6107521051)) (node (lf 2072821) (lf 6789194529629104635916) (lf 2072821) (lf 2072821))) (node (node (lf 12819062935) (lf 14362386518) (lf 12819062935) (lf 12819062935)) (node (lf 97926090784102505085681668) (lf 1117010363385823286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 1022408384810631188) (lf 1859683) (lf 1859683)) (node (lf 2089087) (lf 1153049057485979662) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598057) (lf 3309863) (lf 7969714100451206758426) (lf 598057)) (node (lf 11611234443) (lf 1144050653720461432) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758551622) (lf 131955757547606) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056429) (lf 1022418282294476848) (lf 2056429) (lf 2056429))) (node (node (lf 3288604689) (lf 3457383) (lf 1153018272770555942) (lf 3288604689)) (node (lf 62125695688749) (lf 1035947767908483100) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587159) (lf 1117005965339295822) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303419347177) (lf 5460875833932270125068) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12416458905) (lf 95661135872005) (lf 1153049061109858372) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 8265060175009817395246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510256205) (lf 9372081019704308629600) (lf 6510256205) (lf 6510256205)) (node (lf 17114783975) (lf 8560172032700990390284) (lf 17114783975) (lf 17114783975))) (node (node (lf 10625756950164750401552) (lf 16912539772) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217821732469624815622) (lf 117660227125306) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644005) (lf 1022413882503069718) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358969569) (lf 6125039689778361270292) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 7674638249566820237332) (lf 548875)) (node (lf 1368103) (lf 117656670355540) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 8265123232001670463546) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 1022431474957811738) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812062219) (lf 3309887) (lf 7010501426313609642016) (lf 1812062219)) (node (lf 97318390243469) (lf 14630469660) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 138553766936676) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315693613) (lf 1022435875017654328) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 3424633) (lf 7969849220534656024624) (lf 10134659219)) (node (lf 3959873587) (lf 1135043453861691420) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 1135026961187029076) (lf 135804116066455) (lf 135804116066455)) (node (lf 111830139851395718072385586) (lf 8559955859918876213260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477275) (lf 113258757996598) (lf 33537319477275) (lf 33537319477275)) (node (lf 16980091067) (lf 9372062977818008420398) (lf 16980091067) (lf 16980091067)) (node (lf 2089185) (lf 1022418279878557708) (lf 2089185) (lf 2089185)) (node (lf 141303956185305) (lf 6493947546356924235790) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597603) (lf 3178773) (lf 7010456384819777716246) (lf 1597603)) (node (lf 3288670247) (lf 1117010363385823239) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 126457528238156) (lf 14698520779) (lf 14698520779)) (node (lf 108807751488355205487591464) (lf 1044959918857977888) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552868493) (lf 3211601) (lf 8560118000500578123808) (lf 112711552868493)) (node (lf 34637904994343) (lf 1117004865827602460) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579089) (lf 9298086866831360507980) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584210991) (lf 1022424880303865918) (lf 7584210991) (lf 7584210991))) (node (node (lf 83572884127876) (lf 3506559) (lf 1153025970560024632) (lf 83572884127876)) (node (lf 16443187349) (lf 131952938975276) (lf 16443187349) (lf 16443187349)) (node (lf 136903762043081) (lf 1144050653250650196) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056518695862450) (lf 6936696424625011425292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093878293) (lf 102263641767994) (lf 4093878293) (lf 4093878293)) (node (lf 4765294659) (lf 16643981366) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 1130507969604599822) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089211) (lf 1153022669206519822) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1368199) (lf 3211553) (lf 7674692293861860409366) (lf 1368199)) (node (lf 12416589993) (lf 1117015860944044039) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 14630469716) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 1022418281623388198) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11745222795) (lf 3473755) (lf 6936768495413189017636) (lf 11745222795)) (node (lf 105015105904783) (lf 136347495596060) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 8412724216084984234060) (lf 14430134467) (lf 14430134467)) (node (lf 9372026984762097385646) (lf 1044959921408114758) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825410069) (lf 126452763508764) (lf 1153030369009254462) (lf 3825410069)) (node (lf 66524279136297) (lf 9150422825756193669166) (lf 66524279136297) (lf 66524279136297)) (node (lf 14698504347) (lf 9298194960918998990938) (lf 14698504347) (lf 14698504347)) (node (lf 8121147495) (lf 7674638245168773726220) (lf 8121147495) (lf 8121147495))) (node (node (lf 1564827) (lf 15301910628) (lf 1564827) (lf 1564827)) (node (lf 125907840311491) (lf 1026943867054456886) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 1130507970007253012) (lf 1892579) (lf 1892579)) (node (lf 1720444884832075838) (lf 7010438369321756573716) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1384583) (lf 3211569) (lf 7010510430214329516058) (lf 1384583)) (node (lf 12550758563) (lf 1080958476085461020) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 123159932829786) (lf 14027448519) (lf 14027448519)) (node (lf 2056431) (lf 1130507971886301232) (lf 2056431) (lf 2056431))) (node (node (lf 10805715087) (lf 3342697) (lf 1153022670817132582) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 1026943867054456860) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104419557713788950) (lf 9150548944137946316878) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303419314353) (lf 7010402336126691033100) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 50031738724379) (lf 11677319173) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124557991190806554) (lf 8265069182209072152622) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510190621) (lf 9372026978707803340900) (lf 6510190621) (lf 6510190621)) (node (lf 2039929) (lf 1153035863212032012) (lf 2039929) (lf 2039929))) (node (node (lf 2617548835) (lf 112159112200268) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 126456320278586) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 1130507970141470742) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304224686305) (lf 7010483405318030360596) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 8560117993903508357140) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 125351037140999) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 9298167921729048674362) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 140754333941786) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3195205) (lf 7969741125347505913888) (lf 13624254603)) (node (lf 130304007577741) (lf 16107044892) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 138553901154406) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980517101) (lf 1022421581634715708) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403111059) (lf 3219847) (lf 7674737344151785357360) (lf 10403111059)) (node (lf 12550824099) (lf 1008900880973873196) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 1135030259721961556) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007251) (lf 5903651734897633214476) (lf 2007251) (lf 2007251))) (node (node (lf 1946378261) (lf 125353251864630) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 1008908577555300406) (lf 1564735) (lf 1564735)) (node (lf 17114554575) (lf 1022431474018287628) (lf 17114554575) (lf 17114554575)) (node (lf 9445854497302812360920) (lf 7010483402019495477262) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 303109) (lf 3293461) (lf 7969714098252183502870) (lf 303109)) (node (lf 3825541157) (lf 1008926172358901850) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 139651667968076) (lf 13893197963) (lf 13893197963)) (node (lf 128108608659625) (lf 1022413883442593828) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 918828891447050372) (lf 3342673) (lf 1153024869437767712) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 1008919572671741980) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8265082710607389065360) (lf 1026932871938080844) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523735119) (lf 1022435875420307518) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517546404981246148614) (lf 8925921308) (lf 1153025970828460092) (lf 84023517546404981246148614)) (node (lf 1098981675520901284) (lf 981879282807242796) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1117015867454570696) (lf 9298167937122211463254) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131093) (lf 7674566187574735667212) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319067) (lf 1135009369739460666) (lf 1319067) (lf 1319067)) (node (lf 13624729795) (lf 1026932871938015286) (lf 13624729795) (lf 13624729795)) (node (lf 17248821457) (lf 1022435872199081998) (lf 17248821457) (lf 17248821457)) (node (lf 14020088513050675347516) (lf 7674701296663068655630) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335879) (lf 3178789) (lf 1153035863883120662) (lf 335879)) (node (lf 3154485291) (lf 1117018060839911524) (lf 3154485291) (lf 3154485291)) (node (lf 936861435992506508) (lf 16107044948) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 909411) (lf 1130507971215212582) (lf 909411) (lf 909411))) (node (node (lf 1187857) (lf 3318163) (lf 7674692301558441803812) (lf 1187857)) (node (lf 7010555477762724118670) (lf 1008923970718318620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 981902380672499858) (lf 8486529206778466173004) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510992432) (lf 1044959922079203408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5973155865) (lf 139646903238684) (lf 1153040264614051902) (lf 5973155865)) (node (lf 11511308765289750265880) (lf 113261375242286) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8389402715) (lf 9372081016405773746266) (lf 8389402715) (lf 8389402715)) (node (lf 8523800663) (lf 7969822179145682452492) (lf 8523800663) (lf 8523800663))) (node (node (lf 1564815) (lf 16107217008) (lf 1564815) (lf 1564815)) (node (lf 1026930679425286276) (lf 1035953265466703926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 64328477483045) (lf 1022435872601735188) (lf 64328477483045) (lf 64328477483045)) (node (lf 17249067199) (lf 6125012668180596998164) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1384581) (lf 3473719) (lf 1153018271965249562) (lf 1384581)) (node (lf 26941055131685) (lf 442396) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448463) (lf 136354072559706) (lf 14027448463) (lf 14027448463)) (node (lf 1859755) (lf 1022435874480783408) (lf 1859755) (lf 1859755))) (node (node (lf 11879456909) (lf 3375473) (lf 1153025969352065062) (lf 11879456909)) (node (lf 97318524526737) (lf 1135030259721961500) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564384967) (lf 9371981930616901648462) (lf 14564384967) (lf 14564384967)) (node (lf 9445818464107210014896) (lf 5682263784414951669772) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10404369013426366930962) (lf 918829990421299246) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916399648923) (lf 981880382318870574) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389304349) (lf 9372063008604333998182) (lf 8389304349) (lf 8389304349)) (node (lf 141303956300009) (lf 6051198666989325418510) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013854883) (lf 1035940073407561804) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 139650460008506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 1022435872735952918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 1157564759124410592) (lf 8560009907512451268628) (lf 1157564759124410592) (lf 1157564759124410592)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 6494001592850987663380) (lf 286725)) (node (lf 10773348921001831055364) (lf 963883579015348302) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 8043708259921224646714) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 1022407285701640218) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1384601) (lf 3309881) (lf 7674701303260138422298) (lf 1384601)) (node (lf 97318390292645) (lf 102260219002908) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893165199) (lf 131956428636256) (lf 13893165199) (lf 13893165199)) (node (lf 1941613) (lf 140754334122032) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 3359091) (lf 7010609521500759752752) (lf 7674638256168252850316)) (node (lf 132503030833297) (lf 1144039658134208540) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415255) (lf 1080981565829988436) (lf 135804250415255) (lf 135804250415255)) (node (lf 974965) (lf 6789068428839538032652) (lf 974965) (lf 974965))) (node (node (lf 14698111115) (lf 1080959575597105157) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 9150548926545760272430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603739) (lf 1022398488668962828) (lf 17114603739) (lf 17114603739)) (node (lf 136905775325369) (lf 1153002877996924942) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1204359) (lf 3326221) (lf 7674701299961603538964) (lf 1204359)) (node (lf 783718705347707014) (lf 138547391594580) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 9372062984415078187066) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 1022420480244023328) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3211591) (lf 7231916398394055458848) (lf 1155085)) (node (lf 6936768500368374268044) (lf 112155823800348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353743) (lf 138555109113976) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906676909) (lf 1022431477239513148) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 1153040263674527792) (lf 7748434236364146507923)) (node (lf 12685041829) (lf 113261241024556) (lf 12685041829) (lf 12685041829)) (node (lf 66526426865689) (lf 1135032458745249876) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023603) (lf 7674539165976971395084) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477269) (lf 139646903238710) (lf 33537319477269) (lf 33537319477269)) (node (lf 1432179320012849198) (lf 688182) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 2089167) (lf 1022399588314824718) (lf 2089167) (lf 2089167)) (node (lf 9445854496202495295672) (lf 6936723447322287325198) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1613957) (lf 3277079) (lf 1153012774138593302) (lf 1613957)) (node (lf 11342766245) (lf 1080983766396960858) (lf 11342766245) (lf 11342766245)) (node (lf 5436448837) (lf 125358150811726) (lf 5436448837) (lf 5436448837)) (node (lf 132506789388489) (lf 1022425978070679588) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593089371192508422) (lf 3178841) (lf 8560172043696106668064) (lf 9961593089371192508422)) (node (lf 105015240155303) (lf 1135020364117164060) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 1022431477776384068) (lf 16175194319) (lf 16175194319))) (node (node (lf 963853893275631750) (lf 112159246352412) (lf 8560226102284798001212) (lf 963853893275631750)) (node (lf 34638441930791) (lf 11677384750) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117015867454455960) (lf 8412724223781565628506) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114405) (lf 1153011673955860492) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319055) (lf 688133) (lf 1319055) (lf 1319055)) (node (lf 55530505183301) (lf 138546787287094) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345441441) (lf 1022401787740766228) (lf 141302345441441) (lf 141302345441441)) (node (lf 1153060609606975676) (lf 7969930266636251168782) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 598033) (lf 3211559) (lf 6936696432321592819738) (lf 598033)) (node (lf 11745468587) (lf 1135033558995271782) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 123159664394326) (lf 1695823) (lf 1695823)) (node (lf 109412288176133264657432618) (lf 1044959919260631078) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731789) (lf 3424613) (lf 6789194543922755797030) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 1135024762163740700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704818709) (lf 9372081008709192351820) (lf 5704818709) (lf 5704818709)) (node (lf 141303419363537) (lf 140754334449752) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805780629) (lf 1026915281966759980) (lf 1153035866970128452) (lf 10805780629)) (node (lf 1531963) (lf 138550143057966) (lf 1531963) (lf 1531963)) (node (lf 8389353549) (lf 9298194964217533874272) (lf 8389353549) (lf 8389353549)) (node (lf 17114800375) (lf 7969849200743446724620) (lf 17114800375) (lf 17114800375))) (node (node (lf 1297089471455658008) (lf 16912449541) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 56630687948871) (lf 112162668904506) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132933) (lf 1022405086409916438) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304359002353) (lf 7969687075554907602964) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 6789194534027151147028) (lf 548871)) (node (lf 11611218085) (lf 1026933973798649934) (lf 11611218085) (lf 11611218085)) (node (lf 7047028805) (lf 1116994970223018042) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 1022420479841370138) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 3473723) (lf 1153049058291286042) (lf 1138699)) (node (lf 95119232770189) (lf 13825064988) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 126459138850916) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194605) (lf 1022424879901212728) (lf 7584194605) (lf 7584194605))) (node (node (lf 3422724115) (lf 3252619) (lf 7969840213335401267248) (lf 3422724115)) (node (lf 1080961229026328720) (lf 1144040757645852700) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16577650887) (lf 1026940568519524436) (lf 16577650887) (lf 16577650887)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899))) (node (node (lf 981886983751221386) (lf 102263507337270) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860061) (lf 9298167915131978907694) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843415) (lf 1022407284762116108) (lf 1843415) (lf 1843415)) (node (lf 136905641238745) (lf 1153003977508569102) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597579) (lf 3260687) (lf 1153035863748902932) (lf 1597579)) (node (lf 1035923583015338118) (lf 981902375437156438) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 119860458373196) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642281) (lf 1022425977802244128) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 1153018272367902752) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 1026932871938015260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579145) (lf 8043708269816829296716) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211047) (lf 1130531062436134972) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981044251920580612) (lf 3408255) (lf 1153024871048380472) (lf 10182981044251920580612)) (node (lf 12685090965) (lf 123156845821996) (lf 12685090965) (lf 12685090965)) (node (lf 103972048137830297584074776) (lf 1135033558256894036) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 6125039685380314759180) (lf 1859795) (lf 1859795))) (node (node (lf 4093911069) (lf 918836587491065914) (lf 4093911069) (lf 4093911069)) (node (lf 17114325167) (lf 15301640246) (lf 17114325167) (lf 17114325167)) (node (lf 6510288929) (lf 1022413881966198798) (lf 6510288929) (lf 6510288929)) (node (lf 1007707) (lf 1153018271159943182) (lf 1007707) (lf 1007707)))) (node (node (node (lf 581639) (lf 3195163) (lf 7674674279463350894614) (lf 581639)) (node (lf 11879653541) (lf 1144034161180262490) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 138552290541646) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 140752723410980) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96216999387275) (lf 3342681) (lf 1153040262600785952) (lf 96216999387275)) (node (lf 131404458762415) (lf 125351037141020) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704933395) (lf 8412697194487219961932) (lf 5704933395) (lf 5704933395)) (node (lf 16040911023) (lf 140754334285892) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 117656804573212) (lf 7674728344649111994430) (lf 3825410071)) (node (lf 34638307581975) (lf 1144009971319881774) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 9371954915616207143002) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2007269) (lf 6936768482219049484300) (lf 2007269) (lf 2007269))) (node (node (lf 1269911) (lf 14630821978) (lf 1269911) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 1008926169741606966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 1022413882368851988) (lf 827491) (lf 827491)) (node (lf 1720444884832141422) (lf 5903633724897170210836) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 79791760605869320014184452) (lf 3440943) (lf 8560009910810986151962) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 1144052852877934716) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300615) (lf 136353804124246) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941707) (lf 1022420481317765168) (lf 1941707) (lf 1941707))) (node (node (lf 5436088337) (lf 3211625) (lf 6936804525309719674918) (lf 5436088337)) (node (lf 62125695672361) (lf 1080983764853276700) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 1135020364117213262) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347153) (lf 5903597691702104670220) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14563942553) (lf 95666437537838) (lf 8560226107782356140102) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 8855355985369596788782) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402709) (lf 9150621013826612281444) (lf 8389402709) (lf 8389402709)) (node (lf 17114783959) (lf 1153029266142167052) (lf 17114783959) (lf 17114783959))) (node (node (lf 15100813457) (lf 17046741118) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768226848774) (lf 119859250413626) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474179749) (lf 1022418280549646358) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304358904033) (lf 6493974571253223391252) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 1153018271562596372) (lf 286739)) (node (lf 30239724216359) (lf 119855693643860) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 9298140900131284402234) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 1022435873004388378) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9597722763) (lf 3350935) (lf 1153011675298037792) (lf 9597722763)) (node (lf 130304007577765) (lf 15033171996) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 139653278580836) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389500973) (lf 1044959920468590648) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403094675) (lf 3449251) (lf 1153025970023153712) (lf 10403094675)) (node (lf 1532083) (lf 1144050653250650140) (lf 1532083) (lf 1532083)) (node (lf 9076770979996205891734) (lf 1026943867054456916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023669) (lf 1153002877862707212) (lf 2023669) (lf 2023669))) (node (node (lf 2214830107) (lf 117656804573238) (lf 2214830107) (lf 2214830107)) (node (lf 139100906021037) (lf 9372080992216517935150) (lf 139100906021037) (lf 139100906021037)) (node (lf 14698602703) (lf 1022420478901846028) (lf 14698602703) (lf 14698602703)) (node (lf 141303956185273) (lf 7010456380421731205134) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 6493974572352735019030) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1135024762163740677) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 131955086458956) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 140752723378208) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 774698310208405636) (lf 3244369) (lf 1153022670414479392) (lf 774698310208405636)) (node (lf 26941189316623) (lf 1144026463994478620) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 963882476215369804) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735143) (lf 1022425979815510078) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 3539327) (lf 1153035866164822072) (lf 1237015)) (node (lf 12684927125) (lf 138550008840236) (lf 12684927125) (lf 12684927125)) (node (lf 136903762043033) (lf 1144052852273938516) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007157) (lf 7010483400919983849484) (lf 2007157) (lf 2007157))) (node (node (lf 4093878285) (lf 981886982408585274) (lf 4093878285) (lf 4093878285)) (node (lf 13356277955) (lf 16912449590) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 1022424877082640398) (lf 15101272273) (lf 15101272273)) (node (lf 2056411) (lf 7010609502809062080526) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1630343) (lf 3244321) (lf 1153024868766679062) (lf 1630343)) (node (lf 15637815465) (lf 1135030260460388448) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 15033172052) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 1022420480646676518) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198697611) (lf 3490139) (lf 7010555471708161441828) (lf 113811198697611)) (node (lf 105015105872015) (lf 138546787287068) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 8486511192379956658252) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 140752723689542) (lf 1974385) (lf 1974385))) (node (node (lf 5972893717) (lf 126452897726492) (lf 7969930293024530235454) (lf 5972893717)) (node (lf 66524279136281) (lf 9297996778346138517550) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020317460381850) (lf 9298239996915272777818) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8121147479) (lf 7969786150348663422988) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819030159) (lf 15301927012) (lf 12819030159) (lf 12819030159)) (node (lf 125907840344261) (lf 1080987063388209206) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 1022424877485293588) (lf 1859779) (lf 1859779)) (node (lf 14093884496544902529086) (lf 7674521155976508391444) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1646727) (lf 3244337) (lf 6936768489915630878746) (lf 1646727)) (node (lf 12550758539) (lf 11677319196) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 125358956118106) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958091) (lf 1022424879364341808) (lf 1958091) (lf 1958091))) (node (node (lf 11879456911) (lf 3359083) (lf 7010609516003201613862) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 1035951066443415580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419007622332438) (lf 9298140911126400680014) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132506789224625) (lf 7674485122781442850828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738707979) (lf 11678031918) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559979) (lf 9298086850338686091310) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389402653) (lf 9372063007504822370404) (lf 8389402653) (lf 8389402653)) (node (lf 66527500640313) (lf 1153049057351761932) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11208532131) (lf 963882479369502796) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 131953878499386) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 1022424877619511318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141303956250849) (lf 7305631310497920057364) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 7010609506107596963860) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 126452763508820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 9371954898024021098554) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243941) (lf 1022407286104293408) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403045515) (lf 3227973) (lf 8560036935707285307424) (lf 10403045515)) (node (lf 103915460010125) (lf 16643981340) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461164236816) (lf 139653412798566) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177933) (lf 1130507972691607612) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 3375485) (lf 1153030368069730352) (lf 12013723795)) (node (lf 12550824083) (lf 102266124582956) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1144037459110920276) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007219) (lf 6125012663782550487052) (lf 2007219) (lf 2007219))) (node (node (lf 33537051025421) (lf 126452897726518) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576148527) (lf 1116994970222805046) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794255) (lf 1022435872064864268) (lf 1794255) (lf 1794255)) (node (lf 9445854497302812360888) (lf 7674566188674247294990) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 565253) (lf 3326229) (lf 8560009908611962896406) (lf 565253)) (node (lf 7046766629) (lf 1026940570734198874) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 13825114190) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803303) (lf 1022418281489170468) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891648401540) (lf 3424597) (lf 7674701306558673305632) (lf 918828891648401540)) (node (lf 91277957943849737030778894) (lf 1026933971449659420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855378520966094717072) (lf 1035940071327039564) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523735087) (lf 1044959920871243838) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777044238889312262) (lf 229381) (lf 7674728343549600366652) (lf 10256777044238889312262)) (node (lf 1098981675520901268) (lf 1008900880974118956) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1008925627905540248) (lf 8486529212276024311894) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566565) (lf 7969714092754625363980) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805764239) (lf 13690830853) (lf 10805764239) (lf 10805764239)) (node (lf 14161600707) (lf 1144026463994478646) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 1044959917650018318) (lf 15101206689) (lf 15101206689)) (node (lf 141304224719037) (lf 7969849201842958352398) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 598023) (lf 3195173) (lf 1153040261929697302) (lf 598023)) (node (lf 3959791659) (lf 1117018059967332359) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 16643981396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 1022424878693253158) (lf 909387) (lf 909387))) (node (node (lf 1140973581) (lf 3375457) (lf 1153024869706203172) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 1026938369496236060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369477) (lf 8855464088253328293964) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510795824) (lf 140752723771472) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893333) (lf 94566925910060) (lf 1153049060707205182) (lf 10268893333)) (node (lf 1405189058262794264) (lf 11677630510) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6510305309) (lf 8486529217773582450784) (lf 6510305309) (lf 6510305309)) (node (lf 8523800631) (lf 7010609501709550452748) (lf 8523800631) (lf 8523800631))) (node (node (lf 855771900466610318) (lf 16107233392) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026932878448541828) (lf 1135032458745249846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 1044959918052671508) (lf 57731139018789) (lf 57731139018789)) (node (lf 17114783983) (lf 6493947549655459119124) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1646725) (lf 3178809) (lf 7010591495007622332442) (lf 1646725)) (node (lf 33538393350181) (lf 112155286749212) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967695) (lf 138553095848026) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056395) (lf 1044959919931719728) (lf 2056395) (lf 2056395))) (node (node (lf 14026940557) (lf 3408241) (lf 7969930279830390702118) (lf 14026940557)) (node (lf 132503030849709) (lf 1144037459110920220) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577667287) (lf 981902372551442516) (lf 16577667287) (lf 16577667287)) (node (lf 8892402629997261095088) (lf 5903624713299868942348) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10404369013426366930954) (lf 95666437783598) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9224227824150620029098) (lf 1008901980485746734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389238813) (lf 124805710831654) (lf 8389238813) (lf 8389238813)) (node (lf 141303956299993) (lf 6124985643284297842702) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8338730055520019054755) (lf 1080976069681348684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 7600977394952135344186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 1044959918186889238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1157564759124345056) (lf 1153009475469443092) (lf 1157564759124345056) (lf 1157564759124345056)))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 6789149498030877360148) (lf 548869)) (node (lf 10773348923201055662084) (lf 981897977390645326) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 7047028807) (lf 8265069188806141919290) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 1022408385213284378) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1646745) (lf 3359035) (lf 1153025968546758682) (lf 1646745)) (node (lf 103915728511147) (lf 1008908577555300380) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781587041621250719886) (lf 136354475212896) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194661) (lf 1022420481854636088) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 3391859) (lf 7231970450385677025328) (lf 1204243)) (node (lf 797232803100295312) (lf 1080990361923141660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134471) (lf 1117010363385823316) (lf 14430134471) (lf 14430134471)) (node (lf 958547) (lf 6936642381429482881036) (lf 958547) (lf 958547))) (node (node (lf 14698373275) (lf 1135002772669693998) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 8265123225404600696878) (lf 1548349) (lf 1548349)) (node (lf 1843419) (lf 1022399588180606988) (lf 1843419) (lf 1843419)) (node (lf 141303956283625) (lf 6124994650483552600078) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597575) (lf 3162383) (lf 1153025968144105492) (lf 1597575)) (node (lf 8486285992611741450374) (lf 138547525812308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 113263388508236) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227497) (lf 1022421579755667488) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 42334217805837) (lf 3227975) (lf 7674638256163890004000) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 963882476215304220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573265) (lf 139654620758136) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980484301) (lf 1130517868296405052) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220629) (lf 3539325) (lf 1153049059767681072) (lf 1220629)) (node (lf 12685041813) (lf 11543412780) (lf 12685041813) (lf 12685041813)) (node (lf 66526963769417) (lf 1144039658134208596) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056419) (lf 7969687071156861091852) (lf 2056419) (lf 2056419))) (node (node (lf 2214830101) (lf 139647037456438) (lf 2214830101) (lf 2214830101)) (node (lf 12819325103) (lf 14362001462) (lf 12819325103) (lf 12819325103)) (node (lf 1144037465285902542) (lf 1022405085873045518) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 2056315) (lf 1153012773601722382) (lf 2056315) (lf 2056315)))) (node (node (node (lf 122887) (lf 3293463) (lf 6936768487716607623190) (lf 122887)) (node (lf 11879653543) (lf 1117012563281772634) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 126457662455886) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 1022431475628900388) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81605370723237347941498886) (lf 3211609) (lf 7969930276531855818784) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 117653516222492) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 8486466156383682871372) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 1022435875822960708) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 113258757996572) (lf 1153035866433257532) (lf 1253401)) (node (lf 34638441930775) (lf 1008901980485500974) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 8486511200076538052698) (lf 1794139) (lf 1794139)) (node (lf 2040053) (lf 6494001588452941152268) (lf 2040053) (lf 2040053))) (node (node (lf 1564833) (lf 1089620) (lf 1564833) (lf 1564833)) (node (lf 55531042054213) (lf 139646433132598) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 1022405086275698708) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153060609606910140) (lf 1153035863346249742) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 335897) (lf 3227943) (lf 7010483408616565243930) (lf 335897)) (node (lf 11611234467) (lf 1144040758250029158) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 125358687682646) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 140752723427366) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 3457381) (lf 6936768496512700645414) (lf 3288473613)) (node (lf 1450033) (lf 1008926169741606940) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 981897974504915022) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363505) (lf 140753059471464) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416393365) (lf 1080958476085460999) (lf 8560262135479863541828) (lf 12416393365)) (node (lf 34638710399003) (lf 139649654702126) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107537437) (lf 9298240000213807661152) (lf 6107537437) (lf 6107537437)) (node (lf 16712130791) (lf 1153025967607234572) (lf 16712130791) (lf 16712130791))) (node (node (lf 1297089471455658000) (lf 16912523388) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98530627489893313900199942) (lf 113262180548666) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132901) (lf 1022407285433204758) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304359002337) (lf 8559982885914686996500) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 6936768486617095995412) (lf 155659)) (node (lf 15369347237) (lf 1135020364855738446) (lf 15369347237) (lf 15369347237)) (node (lf 5973352521) (lf 1135009369000935482) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 1022424877887946778) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1006739467) (lf 3506491) (lf 6493992592248802672672) (lf 1006739467)) (node (lf 103915460059277) (lf 688156) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 131956697071716) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389501029) (lf 1022425979412856888) (lf 8389501029) (lf 8389501029))) (node (node (lf 5570207763) (lf 3375481) (lf 8560136023695180660784) (lf 5570207763)) (node (lf 1080961229026295952) (lf 1117024657037197340) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430036119) (lf 1035947767908483156) (lf 14430036119) (lf 14430036119)) (node (lf 811059) (lf 7674512144379207122956) (lf 811059) (lf 811059))) (node (node (lf 18143888236565) (lf 1089590) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570745373) (lf 9371954891426951331886) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114603727) (lf 1022408384273760268) (lf 17114603727) (lf 17114603727)) (node (lf 136905641238713) (lf 5903651735997144842254) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335443) (lf 3293455) (lf 1153040261795479572) (lf 1335443)) (node (lf 1384489) (lf 1026938369496236039) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 123158993305676) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 1022431475360464928) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017453136398098436) (lf 3440975) (lf 7010591498306157215776) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 1035940071326973980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353741) (lf 8265069198701746569292) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523751535) (lf 140752723607612) (lf 8523751535) (lf 8523751535))) (node (node (lf 10182981046451145187332) (lf 3441023) (lf 7674701319752812838968) (lf 10182981046451145187332)) (node (lf 12416491669) (lf 125355869110316) (lf 12416491669) (lf 12416491669)) (node (lf 103972048137830297449857048) (lf 1144040757645852756) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1859763) (lf 6493974566855176880140) (lf 1859763) (lf 1859763))) (node (node (lf 33537050976269) (lf 927843783054671877) (lf 33537050976269) (lf 33537050976269)) (node (lf 139650796044462) (lf 15435874358) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510223393) (lf 1022418280012775438) (lf 6510223393) (lf 6510223393)) (node (lf 1007675) (lf 7010591488410552565774) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1171591) (lf 3244315) (lf 1153022669743390742) (lf 1171591)) (node (lf 12416524453) (lf 1035951068658057312) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 139651802185806) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 140754334023716) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745239183) (lf 3391835) (lf 1153049058693939232) (lf 11745239183)) (node (lf 131403519221903) (lf 126450682986524) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 8855419052257054507084) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 1022431477910601798) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 123154362794012) (lf 1153029269497610302) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 102266258800686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569931) (lf 8486529214475047567450) (lf 14698569931) (lf 14698569931)) (node (lf 2023543) (lf 7010555458514021908492) (lf 2023543) (lf 2023543))) (node (node (lf 12819062927) (lf 15033475168) (lf 12819062927) (lf 12819062927)) (node (lf 97926681115941660810297348) (lf 1135026961187029046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843875) (lf 1022420479438716948) (lf 843875) (lf 843875)) (node (lf 14093884496544902529086) (lf 6124994653782087483412) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187975) (lf 3457327) (lf 1153009475872096282) (lf 1187975)) (node (lf 12550791339) (lf 11543085084) (lf 12550791339) (lf 12550791339)) (node (lf 14027448523) (lf 138552827412566) (lf 14027448523) (lf 14027448523)) (node (lf 1941675) (lf 1130506872374657072) (lf 1941675) (lf 1941675))) (node (node (lf 5436219409) (lf 3228009) (lf 7674674288259443916838) (lf 5436219409)) (node (lf 62125695672337) (lf 1117012562409111580) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254295) (lf 8412679181188222074958) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057660081) (lf 6124958620587021942796) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139161) (lf 95666571755566) (lf 1153035867104346182) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 9298077843139431333934) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510256157) (lf 9298194966416557129828) (lf 6510256157) (lf 6510256157)) (node (lf 16577781975) (lf 7969930265536739541004) (lf 16577781975) (lf 16577781975))) (node (node (lf 123156108083344) (lf 17046757502) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023060679) (lf 123157785346106) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 1022420479572934678) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304224751857) (lf 6789122476433113088020) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 548899) (lf 3260681) (lf 7010591491709087449108) (lf 548899)) (node (lf 30239724199971) (lf 123154362794068) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027399367) (lf 9371927876426256826426) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 1044959918455324698) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403029131) (lf 3547567) (lf 7010510433512864399392) (lf 10403029131)) (node (lf 103915728511117) (lf 15301640220) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192777) (lf 131956831289446) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315497005) (lf 140752723574840) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 3473785) (lf 7674728336952530599984) (lf 12013707411)) (node (lf 1466531) (lf 1144052852273938460) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 1035951066443415636) (lf 1777753) (lf 1777753)) (node (lf 2056437) (lf 5903633720499123699724) (lf 2056437) (lf 2056437))) (node (node (lf 15944730714125) (lf 119855827861558) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091053) (lf 12482723894) (lf 16980091053) (lf 16980091053)) (node (lf 17114554583) (lf 1022424876948422668) (lf 17114554583) (lf 17114554583)) (node (lf 141303956054201) (lf 6493974567954688507918) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 106501) (lf 3227925) (lf 6789122477532624715798) (lf 106501)) (node (lf 7046766631) (lf 1135024762902249558) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 136353133035596) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404901) (lf 140754333990944) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 918813498284261508) (lf 3260753) (lf 7010609512704666730528) (lf 918813498284261508)) (node (lf 34637904994319) (lf 113255335444508) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353681) (lf 981896874993287244) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927759) (lf 1022431477373730878) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256632912558071889926) (lf 136348368306183) (lf 1153040264211398712) (lf 10256632912558071889926)) (node (lf 16443023509) (lf 139649520484396) (lf 16443023509) (lf 16443023509)) (node (lf 136904298930377) (lf 9298140915524447191126) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389599349) (lf 7231844329804901122060) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797007) (lf 1008908580172857402) (lf 10805797007) (lf 10805797007)) (node (lf 13624713411) (lf 17046683702) (lf 13624713411) (lf 13624713411)) (node (lf 17248821465) (lf 1022425976594284558) (lf 17248821465) (lf 17248821465)) (node (lf 2056379) (lf 7674692289463813898254) (lf 2056379) (lf 2056379)))) (node (node (node (lf 139271) (lf 3277089) (lf 7969849206241004863510) (lf 139271)) (node (lf 15637881001) (lf 1035953267547095140) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 15301640276) (lf 130305886822541) (lf 130305886822541)) (node (lf 909421) (lf 1130506871703568422) (lf 909421) (lf 909421))) (node (node (lf 13892968591) (lf 3539291) (lf 1153018272636338212) (lf 13892968591)) (node (lf 131403384938639) (lf 139646433132572) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569923) (lf 8855446073854818779212) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 140754334302278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825475609) (lf 136348368306204) (lf 8560226103384309628990) (lf 3825475609)) (node (lf 1405154423445192728) (lf 9371783754641110941742) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510305365) (lf 9298276025712291807322) (lf 6510305365) (lf 6510305365)) (node (lf 8121147447) (lf 1153018271025725452) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237135) (lf 15436128358) (lf 1237135) (lf 1237135)) (node (lf 918844288368394372) (lf 1135030259721961526) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859747) (lf 1022425976996937748) (lf 1859747) (lf 1859747)) (node (lf 17249067255) (lf 7969669061156398088212) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1187973) (lf 3309873) (lf 7010555466210603302938) (lf 1187973)) (node (lf 6862972516324592599178) (lf 1080959575597105180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858267791) (lf 126458467762266) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958059) (lf 1022425978875985968) (lf 1958059) (lf 1958059))) (node (node (lf 14026940559) (lf 3457387) (lf 1153024869840420902) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 1080987063388209180) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384979) (lf 8412724217184495861838) (lf 14564384979) (lf 14564384979)) (node (lf 141303419117745) (lf 1152999579327774732) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404224881745549475850) (lf 11677319175) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105016045559963) (lf 9371873826633658515502) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389304397) (lf 9372081021903331885156) (lf 8389304397) (lf 8389304397)) (node (lf 13872496543863466164312) (lf 5682263785514463297550) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476967587) (lf 981896877879017548) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 136351925076026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1022425977131155478) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171700960) (lf 7674566191972782178324) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 7674692292762348781588) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 131950321729620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 9298185936127558189114) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 1022408385615937568) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476885643) (lf 3260741) (lf 6789194540624220913696) (lf 11476885643)) (node (lf 130304812884133) (lf 16912449564) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085573325) (lf 136355548954736) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177901) (lf 1022424880169648188) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 3391869) (lf 7969930285327948841008) (lf 14161207443)) (node (lf 12685090995) (lf 8264979109117012951084) (lf 12685090995) (lf 12685090995)) (node (lf 66526963769431) (lf 1035953265466703956) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 6493947545257412608012) (lf 2056439) (lf 2056439))) (node (node (lf 1946378253) (lf 131950321729590) (lf 1946378253) (lf 1946378253)) (node (lf 69823216705591) (lf 1135009369000722486) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089179) (lf 1044959917515800588) (lf 2089179) (lf 2089179)) (node (lf 9445854497302812229816) (lf 7969714093854136991758) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1155205) (lf 3162391) (lf 1153009475603660822) (lf 1155205)) (node (lf 3825606697) (lf 1026940570868416602) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 117661569302606) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404841) (lf 1022420480512458788) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3408215) (lf 7969849211738563002400) (lf 1171471)) (node (lf 97318524510375) (lf 1035941170838618140) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609906966672) (lf 1117004865827668044) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7449731119) (lf 140752723623998) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893331) (lf 1089564) (lf 1153029269363392572) (lf 10268893331)) (node (lf 1098979476094877844) (lf 9298167914032467279916) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1117015867454570648) (lf 9150611998930776129622) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389566549) (lf 8560009903114404757516) (lf 8389566549) (lf 8389566549))) (node (node (lf 12819112087) (lf 13691297868) (lf 12819112087) (lf 12819112087)) (node (lf 14161633475) (lf 113255335444534) (lf 14161633475) (lf 14161633475)) (node (lf 17248821409) (lf 140752723230734) (lf 17248821409) (lf 17248821409)) (node (lf 141304224653501) (lf 1153025967741452302) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 335877) (lf 3227941) (lf 1153049058022850582) (lf 335877)) (node (lf 3959808043) (lf 1144039658604183652) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697804) (lf 16912449620) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909355) (lf 1022425978204897318) (lf 909355) (lf 909355))) (node (node (lf 2214731791) (lf 3490145) (lf 7674701308757696561188) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 1035945568885194780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5973385285) (lf 9150611993433217990732) (lf 5973385285) (lf 5973385285)) (node (lf 141303419363561) (lf 140754334384208) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805780631) (lf 837764097616855084) (lf 7674737355146901635140) (lf 10805780631)) (node (lf 16711622825) (lf 117659421818926) (lf 16711622825) (lf 16711622825)) (node (lf 6107603021) (lf 8855464099248444571744) (lf 6107603021) (lf 6107603021)) (node (lf 7986798679) (lf 7674692288364302270476) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 16643981317) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 1117019159478976566) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 64328745918533) (lf 140752723279892) (lf 64328745918533) (lf 64328745918533)) (node (lf 17114718399) (lf 6936669407425293664276) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1253521) (lf 3211577) (lf 7010609509406131847194) (lf 1253521)) (node (lf 26941055082509) (lf 123151745204252) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 139652607492186) (lf 13893198023) (lf 13893198023)) (node (lf 2056363) (lf 140749300326448) (lf 2056363) (lf 2056363))) (node (node (lf 11879587985) (lf 3441009) (lf 6936804530807277813808) (lf 11879587985)) (node (lf 132503030849705) (lf 1080989262411497500) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384919) (lf 1008923970718318676) (lf 14564384919) (lf 14564384919)) (node (lf 9445818464107209818288) (lf 6051198665889813790732) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550627475) (lf 963865986829303854) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 1116988373153251374) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366270349736509468) (lf 124806381920304) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 141303956299961) (lf 6493920524759159963662) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1351717) (lf 1135019265209892940) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8265060181606887161914) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 140752723296278) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 1157564758855909600) (lf 6493992585651732906004) (lf 1157564758855909600) (lf 1157564758855909600)))))))
set_option maxRecDepth 524288 in
private def p38981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81c7588a0d0f6e2fc2506cc93071a2a5a4fcc2070e561c7c38b83610f3e05a419e485d8e3e1c5c3cd816f0f39081e38f8717040e1e7c518885d02da38da42eca310e2e1c7c103879d0c8e19249338bdd1c6e27e433e86730dfe3b7c42e80ff011646dc0278ed7090e37042338a0c94631c5c38f82070f3a18f432386490f3e499c5ee87b50ce64a0c51f86ff1dbe28c429892809463217433e8673199a022c8db804f14b228c476b848707ca2832666c0fb1b463b7c3da867d08be11246668561197549ee2d78ede947f191c32489f98f6a27e43da85610ada49ec51f52838e2e1c7c103879d0c8e1e7c9338bdd0f6a01e429c853502d23784941928509420f7c76684e513f327e42ad8d0ca50b1ed43d985a6a5071ed476f92818b5e35142b08d14947f28fc51e808aa4fb08643d987b7075e49f293fd1a5102549f61158e5aa4f71ed425984b719a615946a24207a4ce2f7433982070dfe49ec3da927d0ab627e293ec7b51a1949ee3da857b24f3158457452778a5e205e0368817119527e66868d150aca12bc65d42078f6e49a493382070dea2174323867d13f2117c1ef5275902a243445a49f99b463b7c33e845d1d9a111c618485d9dbe19f4022803f08ba3b346d1844713f1081e38f86730e2e1b543b986fb0df21e6c1298103084605bc774927304f20a5c1488da31c9e00dc11e92750c6a23b448d885d040d49d6203840d1dae3b3402a8045011549ce3db8398a4e319fc33991c7011649be02782e494c320ac42fc90d10bd297e52f8a61011549b607b808aa4d724c4928923e983f05bc0454bdd8f6a35443db8c1f160605cc70d81d317ba3b02900c6bd0eb648026bbc4a10b4d2f763db8c1f0f6635dc1cf8bdca4d30a5c1cc52678e4e1c7c3a386430f3a0cac2f8526585fa498e36382e0a4c30dbc92d854ca4bf49042aa868309b2135c13582670069497618e831b244948ae3d986cf2455496e448889711ad49663d9876b0d921f82406c7af073e203248fc91f0fc1230648a88c0a4af040c0455255912e2242929c87b24a3240c47551ff8f5e0e7c8ff492987e618423e7c929110e1c363d587cf0e1a0daa927d1931239493617382dca497040c261924981120c42923c3e51da9481e2e79206a48b0a0c7a752438eb21ad43e652418cf21cb42aa523f87ca17ea91ec195034e3f82913c421011545de3db9175070645dc18d831d244d48ee34d87fe90972464425523990ae48de40b806ca2eb1edc340827304ea45d2440c90d1101221646d8884a46b1824328491f8e4a0df247bc6af0f99199647b86649017202c48f5233891a1b72407c80f123a1eea46fc26f0d051f4e3d587d2901b1d743e8453f901a237a29dc6af0eba1f32279c51909e50c3629d80870a7d0c261868081061148c635e87ab0eba0e8c3e7522f8d8a1a0a21bc43b086e00d22ffc5cf0bfd48b63f287e0a4570ea43f052298ba6175c11348f58cca247449588f491ab203446a48cf9242233a913c43f087a00d2912c435086200d225fc4bf119d488e1ca86a9054d488630e85fca417482c497521f8baa175c01a521d8eb61f3290dc91f124223f286cc243047a436290cd17911f5485e35591caa42b1abc909c7ab0f9d48462e887490d4217c2907c0d704de0e9c170520da3f624a2905c91511d1482612f82baa40f0f942ff520591d6240c461520381f60c3a900c7ad04be0e840b9918da31a1f528ffc31306d547f612f831306e51f363d587cca3f724ac48e486f920621ba8fcc2250d9a08a28fbc053044a1b348d1481791f2205a8fac3b507ed0d0e02986030592089a19cc3390e3a0d0a8f9c0ff03dd02d601f8297016947c641a817d9236214a0bdc17d001e05ea8f7c0e503c147b608c81170e6547ae18a837ca3d31b1c05e80b50d3a026c1388682a3cf16fc2de86fea3cb13dc27e8732a16742cc84f8243215542ce11f82412165478e091855109b547860208167011546ee304841b2375477e0fa82110e9a0cf28eec1f50421476e19e83390e8e1d341288650a3b301541dd842f07e9475e2e885d507b147561238245054d474e8e990c50812432223fc47f07760fd28e9c411081a430a8e8d1cd239e0fec1fc8473076a11628e7c415082e11628e6c47f22e5472e3db82690d0547260b78427238d42761198241213946ee02991baa38f014c124808aa38b08fc1ab51c38aa61a0a8e0c2650d5646fe2198682a37b020c040806f237708a401983f88a0f14342838732a373105c23984c0a36f015420d808aa36b433c36b90caa3670a5c18851b1853a469a8d7c3630e8e0d028d6d1a7016e1aac15351ab8f2a1bcc1b180870ca546a621287950de2194a8d3c03f0169469648d885ca343014c8d051a3848a014c0fa8228a34308a400f808aa33f014c123822a9147246445144ab8956022a8cec0fb016d466e212808aa33301fc29e5197898e146427851958302061401a51939256221a8c8d17f0f9d12fe405892c897312e404184bea31f1eac1d086bd04be1f4c8c6d17f06dd462e18a8340a31317442f751879086243441551858f6a10cc2aa51838f621a9c21987c90e3615528c0c41f0f3545fe4968889924222228bec31306e145ee1da84150e8a0f6a8bcc92b125145de2aa8731070545d62aa84d709b200d28b9c3bb07f9193603f80850621192e32580890c99) (ReplayFast.packedGroup 6 0x22ec0f1889510b1126e24d927500d9081e4cc87170e3e2f742f786490ce620bc37f82070faa25fc734863d0c361e9c39586d51c6e23243cc8ccd011605a46f04e0180da49fc1004de18e7a1a3c2e6833f067a07fc1c385e30f76239448a8922999b3a640ab8edf01da03ec07a8da31b82023c02380c5104e2464428927b03d1232676f87170e3e39a471b80ed0ee61e7c772840f02b216c424d88b51162243448c88c9104e14bc29684e9199a0fe401883b51d9a138c6f081670265333676b804d09da38040b0808b01f603d46d18dc1011e03124ccc7170e3e2f742f786490ce620bc37f82070faa25fc734863d0daa1dcc2328edf1c6e03b4942879f1dca103c0ac85b1233a0fec4cc8ed701ea013404591e102c237846668e00a33b3b7c772840f08ca1ca438f84e90a5a232448688b5093a46744cc851501ea0584045519d88860fdc8fa802d1d9a111c8ce8da2a50b4a1429a808b01ea13ec4cc528588ca1ed43d983fb133203d404585390b4d4a0e16282269cd3393c4c9879e999b0424276852d02722816462883f923220fa4cec5390115265692888d2932705ac666497f8ce618f430d85cd0cfa013c02a848712fe1e644c989991329241e49089070e25266676f8ed708ce37024cac72900a2015438f8515140a3b942768ed693270144700497f8cfa013c3398055090e01443da87b30e3e1c5c3cf897f1c02264c1a48e989327014c734497f8a2e269c4cb899d13261ad44bf8531132a133c1f2919092ff156c4cc485d88ce13b4502482f840e17bc5ee885d0e3e1c5c417879f0dea19244bf836101154a060368815121a21d417a527d83c626ee4dd8842a4e30d341598b4492ff3b9474287290e3e19fc3398051009e014c02a8e011b8239a416f8ed70a2a0ad4276897ea4d7499c09588c7918e20d648d883490bb2f7410385ef105e03f408084b709662172933c40b0a5d21762ec8ee51c6e21746d14ec19d5a204a6bbc85503d521761ef8ecd09be112c2d68cb8905f1bd431e86490daa1e6442e806f01b603f425b80f709524a1441784fb1dad20be0268e991d0a368c6e0823f011e20bc15882b5045639a2660c55b1aed20be17a80c310ee236c417485d8f321bd432485b50bb21dcc42e83df1d323a147668cc1047e00f4045814702da058c0b48e371c02378408481a709ca04ac41a891b10fe0d72665cd0b0aee332a6bbc5650ac232e242ec4a110ba3306339804f0cfe014c16f80511d323a147008dc11cd20d2415a896e91d7042409c485d8f6a1ecc04585350b4d1f562f7863d0c92186c1038bdd0f6a1ecc3d3871f0cfe19cc38b885d0dfe23ac3cf8ec10faa268c933808b0a6a35dc6605267896633063da8a6d94da2f8e5f18cd90abe346a5f1c5570ab23302536cd4b19a215ac689481f910221d20bec17d103d268e29c8987896e022a3eac5cd009e014c5368a6505be1ad43ac8987134608643ea85fc91d73b0447549f993f22f8c5ca4ec18f661edc5068ca890f3245443c48eb8bde19245ee88eb06c2499a475c67310ba1bfc25480f7096e01bc2f787990c7a19245ee8ec10cfe19cc47582df045200cc1fb87b50f661ca438f81d90a2a169a933c9eb0115242648a89090e25395e72b8c7ca40b24344644ee990a23a8e48c8826946f078c507c8c91377243442a48eb8f661edc51b485d8bde18f4324861b040e2f743d9871f0f6e1c5c37a885d0f3e26ec507807f02c2283447582fd146f0ebc76048eb8f6e283418388eb193528365068bf891d73b0416585cd0f4e1ca438f867d0ce628dc75188eb18dd28de3ac86b5146e14523ead20b0fa93a8e3ac86b5090e28de1f087d5241617ea475c7590d6a1f54498890311d648fc6264a0f8c9218f438f87170f3e26ec37a861b0b9a1e9c394867d0ce63a8c1809271011646dc1cd82cb00a2299428a84870d6a1d645078a369d47192431e89bb0f6e2fe44f58ea319362ed41d0927c93771ecc654485d90ba26ec7744be3873a2f8a8c8c75f09e248142fd4ee98f661ed46ad8d350aae35aa4ddcbdd0bde19243d9885d14da1bd429c808b1a6a03ec3d987b51ab619f422f855f19c921762f786f50c7a192430d82070bb217345ee867d0daa21742d485390a6231bc774875b0f4e19f433987b7009e01544dd8a65141a121c35a8a0f8faa49ac5074ee99c9e022c06d80fb01ea117c1ef8edf1c6e368c6e08ecd006e112404781ab0812127405588b391663ab648d881e9caf317c2af8c3890bb1ed442e8d4b1496395a42ecc8910ba395a751c08b06022d9272bcbdd0bde1bd43248e4f1dbe16bc71b4e4f82da333607f808a941b0e7c5da49f9873e0e845a5485d8aae289a2f7c20717ba1c9c38f86730e2e1bec37c879d10ba094c08185ef141a022c8e380550c2627e453245ef8bde283602180451dd2393c2ee8ecc8bdf040c38b871f0f3a21742f749f99dd239a42fc8ed68bdf19cc393871f238e184c129808b0f661e9c3db89ef1356276435a87590bde0bf49388963073609741c58991232247fa2f7c7b313de1edc4d5897907420ebc4c882191cb5081e5ee87270e3e19cc3db8717040e27e450686430df61be42f7879d0be2094c08180450116471c02a861313d626ac4ec8ccd0716083c4b14ccd9d5a395c2fc8ea297bb1c7c33987170c8e1be451fc4230f3528c6080808a941b)) (q (ReplayFast.packedGroup 6 0x469a966c209054d4b2e1dc83d6a593186c1f08610a58f48343dd52c58d9a1842961c3b507e94b063dd924f06d94afe364876b0832109c30846418a6e19043cd40cd84e2033417052bd914a218c1e652bb8496089295cc3cb112a01b295bc6a10e921f021eac6a307aa462295ac90712594ace13782e4a5630d4419d52af8e86478c213879ea55b095c327528385c20b8c1368228a4c321dc409525f84de0df291fc805105148b609d883f101147f635387c0a3d31a9c3e151e38e861e728efc2550c9d474639d85210eed0bde409887705ed46ce28f8776a35b095432948af915e230427851ab876a0fe28c8c51b0eed02be01b80aea31b1ed492f517d8f5e49824d1c5cf2321264e25a89a2925700fc8f449218086477a48fc03f2359246e3af923e92331ecc48f491580aa4742489c2532355239e3db88e6910f069444348eb809223aa486c0532505242e1298992920b1ecc9164903873a47f2480c4f723c523e607d91b286df1ebc1b745e18b9a1782094c039025117ee2e785fa840700ec101420580760812100c03b04010f3601e83cc879700f41e543cf807a0f3a056c037015902a601b80a8815700dc055413b809204ea09cc049027104f6024813c826f012409b412d807204b2061c0470185031e02380c6818b011c06240cb808e032a064c04701910876025821c843f012c10f421b8096086a097c039025d0f4601e83d08443012c110412b807204aa479c7af22f90fa602683e887d701341f543e7809a0f9a1f6c04d07d91f463d587d08bfb173c2fe48e39242238a40cc92b1031201e47c8806913f23e444f486991f221a2430c8f910c1208e47c8822905b23e441648b791f222da454c8f9115123be48688ee913b243444e4867921a219a421c90d108520de4868836914f2434453466592061992478c9031201239648a8912917b245445e48a1922a239244ac8951141236e44a88f2919b225446648bb912a22ea456c8951159236646d88f09127236c449487791b621da435c8db10d5201648d88049137246c46c48639236226a426c91b1099200e48c880290372464431471392161c4a40cc9050e2501b640d806c902720640364811902601b2404c81100d900664048018900f201c00c4805900a006244bc3a10d7a1eac0b9825f231922464488897126a484a910c6ad0b9e48821b5c7af06d50dce3d7837286db1ebc1b643718f5e0dc22a6c7ad0a99178e2e685e2877701541dd44a98d3e12a2949c5d5252549fe3d9927e91931ecc46448278ba6209a945c69d251549d634e9274840f1ec4103526584ca49921a1c247068547de12291f6a3f3014c8fc40b581f602d28fac05523e9488e1349222a41f1b4490752ab8d7648728f5c7b723d5473602a91cc88ff015423f51dd848a47728ddc24b237546a612b91a8a553025c8d8422580a60892113c053044d08a60298228845b014c11643f980aa0fe21fec05507f90fde02a83f687eb01541fa43fb80aa0fea8b9c05522e51f863d987e08457014c1154211808608421c2c7b7070915563da85548f8b1ec43e240bb807e02ea05bc03f016d07f62eb81fc878317541e04133808204ca06cc04f01b118662e98618828b01440a240b9807e02e205ec03f017917c62e885f08be717442f946178ba6185a30ac5d30c29184e2e986128c23174c30843d9808a0f621ebc04507ad0f7602283dc87b701141ed43df808a0f7a1bec7b706f90dfe3db837e87031edc1c043838f6e0e0a2fac5d10be91f263d887c88f8f1ec43e347c38f621f0a3e0c7b10f81285634f8a14a4831ed4920522980a648a28ebc04523ad45ee022917a9e8b0a0413e8f449007200c00c52a799422d941758b34877b0fe42ea83bd0e654a96399812525394a8e33d827504e61ccc950c4d309aa00d294fd0bb228e16c48a4529d8cf64a72524c155007a292294ec6790146487a236d0e721fe0d2482343bb88da0eec1fb529b8e321c843cd5299809e014c16f49298ed21b142e9863d125112a618284a8a52f3efc15a90fa8f4b41ec0c88f568f471e8c38a87a4933b26742e4529582da07ba949c419083e0f024cec53713394a460b181610f3d4a3e79a81b11fe54a360dd85c8a5171b1425086fe89531b1425486fe901f1ea44075289a2f22382943c5cf0d721d8494349b1874226c2943c2190bf926c635e87cf8f521f3a4d6c9ad0aee26c2942c73d0d1e1eee3d487ba9d9b174c766527f8eca23228d0d1a103a20b9293dc765245549d601f8045095e118a935c9bf23f715dc4e3519d832e380a796c6c50df53b9602080430e8e462a76fd0631fda065c7974ccd93ce24fc6668575139d3b5e8308f2d032e3faa766c63d0ece209a760c2870d05129636284a50dfd3a6631e8de18d821bea666cccd0afa12bc4df47cf8f7647ec3e74ccd807e01142be8463137d2f764438f33032e4192443c18f03463c82407c80f110d2926271926a944b1ebc12f839d06d5285601f804305fa099415449ff8cee1bfa4ccc86f111925fe1188e6491d33b0403648e785860b2c1c240af80da3b0405748c98d861f8242cc6770551209e3608612902b23a448a88ae840f081c01f80450cfa11843da8827102a29242af8a24902b1ed42bb8814905f240c473482793fe27dc2b0881593e6159450a47d5808e246441380c48f4f243440a806c8bdf) (q (ReplayFast.packedGroup 6 0x18c42ec83da94bb05849ed4a2f9f92012c7d3804d1f8646ac7e09435234646ec7d185f31f96177450d8a2f0a362972a1ad1bb286a05843d15435828a46ec01787a3286709241145431822605740a2542f8c12183c3cd460d80963e9c0268fc31b8236fc2d485b11f8e105c23993690a1e11fc1fd8031006618243068145010a01fc11291b909761a7437d82bf0ddd50b607d91a69f4b3e9415b82b921cd3e967d282b3285707447d44fa583a23e92a14c31b04e60df295dc619257618425b4c49509222da2a13c6ab05594fc639c93f0a84b03ec081845ca5cb040497254238d3a12cca10c0f908bd1bbe37786e90d05507e07f9294a83b1d74909541b8d8218f437c541983a60e0aa0bc69b282b0e4c3e3541391aa24cc9554703a58e1f32380c7030cce1c02a08c69d095e1be248dc5cf1235503e398855122ea0e12a06c55122ed502e3d38d76a81318943bb54078fca1f0aa02c31923da0d02a01d2130cbe0daaa00c8e511fd4ffe09184daa3030f7c2109180a7fb10841ef53fb8fe647f29fcc6af0d16125436c53f78c360b9c36d52b1926224bc41788e50bc61de40ff92b0a7df4fbc49853f58af62d729f9c31523160cec0b38132858b0b1449748e38c4a178c4718778a7e318942f048e391c624429f7c8f10db54fb639187a0a7d70e3453a5219a4321f32978c6a525e14a8e3db92a2a7d3486436c53e78c92333404553e5823a047c9f1537ba6f60f5a9f1c78d0f021cca9b0c19f26c14f868f693c6a7bf0ae410d53dd81be07829edc14527b3047c08e8732a7af10bc3689300906322b441853d581c602ac41088a708ce0f9a9e9d3c110114f4627193cf821204b2231c6670cea117222dc4630cda116a2f7c0ed0bde12629e6c12906ae4f2e442883aa79310041d9812b273a0f2a9e3c16502654f1616b9300a78717e410e53c1907e04da2f2c03701d22022228c5e508a20f62280c6050a020fe29dec0e5006e01240848811106a4ef29dfc66f0d02117a9dec1a302554eee085818f02554ee634c8650a76f1d342fa53b5915a21229d9c4e307660f2a43bc81310ee0bca9d8c3cb112a20929d7c4250846022404383630e8e1e6a9d6c10309854eae03f8542a75303f4260530f810a4c3a9d3c137002a086a9d2c16b03dd4e8e20d83faa73705b49cd93a1810607ba9cfc6670cea117a980c6ab26014e7644a883ca73705b42a15399907e23aa9cbc089010213029cac61d07991f5604987d4a72703fc187808503dd4e4607c9294a71f04cc2a2938d8e8e47b29c5c4070f4d4e26354874b0f914e1e22684550d054e1611d803b0092053491b538382aa0424276813aa70311dc06c537f8242025c1bd818ca6fb20dc415537b8a7a127c1fa537982421cca9bbc10902550cde19b91eca6eb091411253738252003c05453718a0605129b7c11502654db62f683daa6d7042c0cb812aa6d311cc28783f4a6cf025c05b53659036216a9b1c34903e6087a9b0c08f018a02ac7568828a6234c44055535f82524c7409c535d825220e441188610156004410240c7811e031a427c11102f204e4421884ea6b713ec1fa53598bd20f6a9abc84b10391c368bc91930e194d56332888d12621c32385c70b0e1e4d4e9099351a2fe0daa9a7c09901fa02da9a6c24f04214d0e0a59347022220ac4218138a65b07cc102821f0bb217dc3285227808a489a993c0d7075d351e6a38d170ab6343a6a3c56d0ac2351a162c8e50ef10b060ed84a10d8a1a7499686fd0fb64c9c21782c1058a10bc24385a112290b161298ecd058a08941d781f90f6e1a0a160c4a10d8a1a7499686fd04a61f6c993842f06c601fc16087b10b221fea996c42f0d3a128436281db090e106c99684a1085e1b140ed84870fb60fc431b859126854d2e0888136a693038406f90a6a68f024c062534581da038c7cb5343885e1b1434e93270f2a1fec3d886830942121c20d825707b6117404c934306c60ebc03f826512554d0e8e5836300fe469a993c1db094210bc36284870d3a174c8e7932691b3103c76d48b991b222e29a0c16706814cfe7688e630bf23b8299ec4e102554cee043808906c54cde0409336a673049401a532d885e1684996533780fe0d8a99ac08706c546ae20a91aaa667239449742c18d060b041d791cb060d4cc60f98200a65f0a4c108532da3561162995c2cb01ea0c1a994c045007e1172993c5d50b420fe2992cc3509163122991c7b7062a1d1c1c1867b0e654c8638e8382a63f03e405e531d906a210298dc0f101794c6635e9212a62f1d2c1c983150f8619bc1c15315847a48da915c3a904de48ac3928384a6270dfc1c087250cee1f82988c82310714c3e03f830ea61b2814295530b8e861e6a984c07f02654c1e3a0890687e71b2c3b783f30c21198e3318372a60b0994155530384ca0b82980c2650d054a8e18a92a323d54bfe1bd8732a5fb10dc34152fb90ea22041ae52f98ede1cca97bc74d23114bd604a8034a5e70c541c152f1841e17c2977d20b250d494e929834ea5db0c541bf5239a4720782975c28506714ba63d3882aa5cf0224042854489e7131c279436d86260db2972c0f908b94b8e3518210a5c305ac1b152df80fe130a96ec31506790a7e14f8682a5b7083c35285f4a5b31a8c1ed52d787261f2296ac6d10d054b4e18a8732a5a309a48f552cf8132) (ReplayFast.packedGroup 6 0xffc04188992766110c05b553989da04e2a9bc0fd089a026c05c5535821604a2a99c07f010e130434e84baa9d708d4a7555318b5a069c2708a0f83c6283c294552f90d6087a98ac03b029e01242099314aa5b052c088927d026d54ae085819b02aa1384a94c12b118e14a2a93c23b068e0d5aa92c1690265548e24283f4a333020c8cc5521846207cc102551fa63a04aa02dc0eb00b5547626084bb2a371a742305519834e545e0f191f10255545620a84852585466e081919aaa2700f42059236aa23024c0614887910e3bec0c98f06aa1f1aa438c83970f9136566ca81a903263622a86c4ed1bf9542e27f853caa13320430e8c82aa0f166429e550582d21e82a81c09d243d48d691a8af2aa03037c9a14f8da94a3e32a7fc467188553f6027806f05ca0c3aa7dcbef073e2eaaa7cc0df1b7153de36b8e2ea9eb53146f254f39b8e05547184d1f8c46347aa78c153025153be0a494ed821204daa75c34506ad53a62e885d31922323ca5cc6231919338e30e8ce2a96b52d476484091db525fea5c897f1c95539e00a8200a9cb1bcc32554e382b205446ed54e1a46e20e409554df90a607826cace0d03223652a6ed3991011536e021803f0559536633d872f0e320aac7d1833ca9af00a409954d59d0e064c70554d381ca534604880a8a99f05a42a254cd82660cf29d0c0872741532e07780e11b71532609c8df8a98f107c1ed54c582ba044c09954c381fe53060b281eea97f071417254bd82ca52ee07c81eea66b174c2e88257266a19429a0d34106c552e611e82371c7152de01e803b1c8552d6208840d1d8938060f98e00a96752cc0d281931b8952ce6e7818f1c1952c60b3936ea95f17442ea83dca95b03940768d9aa9571e9c408882126e720d49b94aad955e187c55654a9a8c6341aa53c039007a3752a4dd49b1b2a068c6e7549b834a526aa52c02300de02daa51caff1c2d52861298362a93f012c0238daaa93b025406c51d5a3aa08a2a4dc1a91b095266a4c8e7d04663992a4cc241046e3942a26c4192899525e715818f1c1d525637a92ac9b87375c2768dc2a927063c524c10b149152467328e7d291f0ad46de4d2b8b8e1f02606cad31a2205cc6064d238c3a327a65ecd230c3a34aa65dccbf197a187c65d548d827228142944c998c3a3262a45c7f30f8150ee06e923695ff2bfca1d548995162a3c1e48a96a90f3a8c061417d82fa078aa42d3c110a15206a408c82a9071074a2754818c3e3202a3fc5d10ba651f657a861f15e5358ea3e8d5d0c4a358aa3ec61f0c46357aa3dd371152951e601480b6a8ef17747154aff8ba62bfc3118a98a8eb052c09c547381b20ebc0ee5471809a01246fb546f81d60bdaa34d46928db15bca35c55d18a551a654785571525519e2728ddaa8cb2b3c30f8acca8c717442e98d030c3e3402a30c5ad1c45517e390872d0ba6175428a945d88e60fda583cee71dc61dd474b4aff8ba2174c583861f15fd516e2e985d7045151663ed87fea883515ca208e30a8af16bc2d68ed8a8ab3b2c2718ee2a8a738ac2718e30a8a30c1437f544f8ba217541ed544d8ba6175427d83f8a8970ad443b54499dc63b742d88e34a88f10741ec43038606095c37d544583a61f82a21c3491bc951062d58e2e9f4701047d1543f80ee01e40f7543b8ba2174c5808b0f0c3a2c22568c5d10ba650ec568543d80da22541e8543b959e18745665439883a03f422984c2a7d34fa492154378ba2174c03a80730c9d50d67d98e32a6e330bc2bc8c54a5e3069c0d58d84a4c338f42ee8e8ca46b2bd430e8af69f6706547d9405b8f4e016a8ded26105e13f2e07e84ba947f1c8438c8425147d3f260c28181243d3f0e17e83ae9f830bf437d4fb39c2e069c0d58ddd1b3e3e8e08a8f8d812e487a7c2c5d10ba6021c042864e9b8302040f74a5d884a1bd4529c103098128ce3a487c8945f1abc3a8921294471d34978460d8836183202cc04900b23e3240bc8170a51278e333866f05c124de0b193708c1b092c91a450b876a0f6a02cc04d1f86143c02c43ef913e232a02cc05900963e9c0268fc323763f2c1f78fc90a16021c0448415028a3f040898f850e8e138c511877506c63eca285c3ef1f9201347e1804b1f4e46ec7e5850b028a05740b08f851f661e8c3ba8a231466138c28c8fc114a61644961450b80b200c40898f850e8e1d341ed8fc109c6288c50d87750bba3ecc1988fa287df01347e1805902c610643a3854080b3012c7d3804d1f8637046df805902c6140c20c814500624f6430783f880b3012c7d380590492092c3d18fb31f92278c7e540599b7e37040268fc300963e9c02c8fa102be0fbc7d9850b028a00bc9ec85138c1e08a2285c04b1f4e057c0268fc31b8236fc28581fb045250bc1b143ef80b23e840af804b1f4e01347e18dc11b7e0fbc2878145237a183c9ec43ef80b23e840af804b1f4e01347e18dc11b7e0fbc114802f03f6142c0a243ef9f92012c7d3804d1f8601446e08dbf0c12183ca178fcb27b21dd40a2893707de022a285c50b0a261cca02cc60d00b1278e3ba89e28c1b01342878fc280bb214c41a812880b33f240258fa7009a3f0c51785f70c12183ca1780591f95016e42a81e880b336fc6e093d90c1a01347e1805700b2017402d8a5d1f661dd45118145010e05747c281e909c621547e088ef076a)))) (q (q (ReplayFast.packedGroup 6 0x144c88684270f1e441c1d995c700da2254ad085d909ca0f3aae3c025003a036c045816d2142039407680df1e9a442c7d485b508f63f2c0e884432a7641d2ad0c319201e144c886878f220e0ecc2138149020e00bc7368e6f04220cc419e91db0e8e17dc32a869f0d824e0c274830d0b6a16dc37f5383827622669da83ea86630c642138029004a007401787992b420cc432892a125f11e3e018936c8a2700c42898603a6da441a289d383108220d419bc14927a103460a4804900ce00a421284212216441c2f288991e99019e301904701a243fc121910f00ce106c21384212212443488383370a26403a19bc0d121fe090c887823b21a608d4873822f005e39b4737833680cf034487f8243221e08ec869823521ce08bc0178e6d1cde019c19bc78f066d56de0b6847c80cf00c406890ff0476434c121910f26da441c807823521ce180c823806b00ce041c18c833d23b61d1c2fb860922120ecc289910d2ade13a41f588a5106a1394096556f8a820c340b690a109ca069c9e484450b6a442a190c5ed0ca103463019047045e00c4068910906320c84ab7900f2b6e0d049b691070a2644340b795c18f320d8a289c3b300d6019c28993d109c6176441c889f079d56deab7900f06420c6406891090c06411c1178031066256daaddc5f7045156de3a695b3220e144c886816f235d55be1908319045e00bc7368e6f02320cccab7873321ce1e3e30382288a2713b4035806727a2138c4198839107a228c44f88cd0a5214ac3b995b686430344884802f0642443c11e90d3045e08dc873832f201e08a43b395bb221a4b848508603208e13b4035806700c654c2283c029234d0fbe1f78528864308bc887823721ce08a48fc861081a3141c3a38507045e00bc190910f046e439c11487671cda39bc8f6900f0a0e08bc0178321221e08dc87382290ece089411e90d30a261dcc7368e6f2ac61354091907501a256b488640d18562180c823806b00ce018c0688415082e441c88584e327a220cc41e8ea3119a14bc2d890a1038a54447d440d180ce018c1178107006255a41fa846501a23ea49a3882b106e138409643218a0e1dcc301904700d6019c117802f006239b4737878308361e3c3cc95bd23da4434873900f0462434c9b6910709c60c849e88833107a3a8c46695c10a5557163ca9110ab7b1824114451386c2141e11795bd0a26403c97085072141017602e81e2ab83018c0188e6d1cde13a4ad883f50c0a1194a9187331f52048c9a390748a2708bc0178e6d1cde47b4ab7851321cd141eadd910d2b8256f47368e6f0632141aae0c603208e019c03180312b8607a44288853107e20d4ae0841527a2441aae1c5b12216105c23983f4ab8300c41fa84650c06411c0338063045e041c017952308e63ea488585b1026e07a44288ea301920ac410a95bf844a439aadec71b0e2a39b473795630e9a434c118823d21ce183488755bb845e56e60b78362ab6f01ac11783b307ce0fac1e585f709161944212910aab6b065cac655b388420f6aad8c41b07f156be0b784272af755ec2a155ad8f2e4442ad5c9211e9956860b78799084e1502a42d48503c1180e30195a121fd28c6012801d083a28c2490c44301f202da301c243221e08bc017823521ce08a411d90d3044a0d44089811d1242180c0ec81d7260556a60c790a0ab4b1e449ec55a3825247c68f881e0ab430584ad0811f045e39b473795a521ce08c4ad190d2ab4b0584ad2910f2b42044c08e822f1cda39bc303959d235d560eac18fa8ab4f03e48d355a5ab42047c1178e6d1cde08f412190d321fe0584ad1d5630ece0d8aad0c22f005e568488782372b355686089900f00d6019c1178107005239b473795a327b21d343a395a10ca1568e089811d045e1c5419e81610f060d8aad0c0830836109421384212212442c886910709c604b441c889f2766110c223959f816e3d32acec11f2ac5566e11490e6ab33138cacbc3d7220d56561da841507ad564e22984baab23107c29e558f81d2111c055558d812202aa93ec14b24fa04e2ac5c257011556260a6824306b704dc1ad951f910a211aa76c1492a3e53b2ac3c41f0115561604780dd0189560e16a9104ab03190cabfc6990df549fe3f4927eaafb10641fa557b8b6e4442a8cc1092a3155e604a80f1016d55de12891b6aaeb044c49b55719d5a218cab855738b8a4442ab8c44b03560f2c00980aaaadf08d411890ff065e434aab6c097123d55ae08a9524a71701349c55569803a009404555678036008c045538da71a04caab2d1ed0265558e19883210e654dce7569372a7974f2c0975561889602aaaafc07f01061512aaec0492471556e1db83d8a6b7108c239935aaab31da43b383f8aaaf01341d992b8aaab1934132930eaaa7095c328555186460ccc39953bb82a24eeaaa7c09901361a0aa85c42302c6542a9b6c42126d9553615c80c2aa97119c0625549856a030aa70c03929c1551e01c8155081e5382aa2c3b30bf20fa2056c08f088e02b2a28c69f28a1550e07891a688fb00fc07c808a88e311c423e8682aa7b108c2e084c2a7130e5c9c44ccb87720f72536d53d14da332c2b68571196d54f66608a6c9caf395ca9e953f2a8315ec2bb8aa8aa7f54f4564857d196d54f62b482cf8ac2159455242c385860b3c341553b8216066c27293c89133) (q (ReplayFast.packedGroup 6 0x20fc40d8861110a476ca939109220a18349509583044a48dc15882d51f5203241f188eaa543041c3c6c129278220ca306d0e708da4cb210fc5eb0bd2180c068900f00ce041c00e84e1025620cc41c881b113e4a8498884430f1a441c205951327660f441e591090bb2005c20d91b70c1a194487385f7043a087c15893bd2142037c0768fa9221611dca4e53bd82be05ac2365311a01e034430185e909c251e4950c067020e036c07e954722151e3608384e1025620f4466860300ce0094229910b2a8e103c07185ab01b603b47d48529244e4284274815f208e1e1e2769515221117ae19895c5067117a698885e90f0e44422f4d00f01a2180c7a692a1262217ac8868155277a041c095883900ce00c43c6956f29c2551ca8984052216441c88485e907ea195425083d8a77b019c08383ff084a5724a70478d89d23d3495080d1020e403c98885eb221a05540958833107e1e34ab481410272411a3c6c10702aa04ac41c860300ce00c406d95472a26442c88385e90caa12cc1ec45eb8c06019c0838025003a00c4213878d26b2441c2f59047029204ac419883f277a022cabd80db29c2100427d9108a77b0524033816d2b8e42848848401277917ae213860300ce041c012801d02c6022c06d85eb29c2100488493d58a0655ea2f5c11b20ea024400e8427004a058c045806902a2054c85090ff2ac617ac07995af22163ea4274850322120ecc9ea5311a01e39b47379311029205540a99047221a43fc9f295a127b14c467a693112adf039406e90a126bb07147d453119e9a4a840688107201e180c19890d300ce00c4a7083ff2622110c9ae840b2b2d4d76807833121a603447a692a12622110c301810700ce53841ff8031221a565c01884010812572c88443c588860ffc2ec83c507b2441a988c603020e019ca7083ff025620ec44288391046009400e80311cda39bc0558091011e41d47d4811b0246048482387332622443428091090806442c07b808b02de43fca9381cf22094c46083806729c20ffc09580312a8e55bc885910908ee18141fb52a1a01e5674068833121a6403c0338107006239b4737842709ca441c9ac83db07ae176422192a10ee64f943cc904721fe052409488391076208c4308885040a0d64008958301554a86221842701a20cc4869900f00ce041c7368e6f2b52411c0a492a102da4284072935ca543403c7378e6d084e56a48238149088603440148025003a00bcab4854101b64a8427e8733024241d404893112a6956a60b193d90a0a150226ac88506b9034680780d109aa0abc012878f2b3b1384886478f884e56da068d00f01a213560d390a081a3403c06884a7208e0cc426a82af83623d32152c2a50cde0aba26ac14921a6019c0838029005e03e48d3891f04f20994096883910c24cc4adf44a7804a046c83a818f032e42847a6815f08f9034604183ff0836109421384212212442c886910702aa0344823811b094e56a483a40d1884e44340aa841b22120ffc083851301a1129e01c80670052046c83a81971e9a06f405b8fa908861e3a198d00f0662411c08d907509aa066c253478f81c6555a26ac03126da139488344a7a01e0cc4823959d0c061354850815f094e019c0838029004a00743c794e1220e036c04591b7084a442488593c901d2110cacf559d9cda39bc0aa8153221a43fc9f2959d2b431414ad74603805e573a26ac0310c060cc48238025003a568426a910b084a04fe09f808aab9f013402591092b7a439a26ac331208e046c83a900f2b9a44340b1842709a95736076818f02a2041c27185b12a2d56868078331208e046c83a818f02a2129c03381070062020c03f80db09aa443427194e1009a011c8848fa90a1e548a26ac331208e39b473793e509fe1502253c331208e00c41ff95a122121e3c883840b0812443488581630a0655a41fa84a70a790cc6018833122121e3c88384d50816102488695cba6b6442aab1c16d020255a226ac3312212106c8078149009200e4033803109aa1404ae580db101220fc8ed8029004a00740178e6d1cde1e64ad792a12ac5572e20d8149009200e4033801d236e05bc87f95c7108e211444292372b060d5aae3c16f23b7106c09a8107006213ecae383f889ab135488645eb80fe11f40808f4d088e442a26ac4d50bd61764807833122121e3c88384e30292012401c80670052007418c820f27a20cf441c889f246e0f4406d8443236e02e40b58f4d01ca428226ac33122121e3c883841b201e052402481350072019c083831927a220cc41c883f246e13548ed95c78c1211b409b44d5803a036c8db841b006239b4737816b06c2428432880ed01be18148858fa92ac611dc26a83f48663403c0188331221a571c30155c981d2442aae3c1492b834f44ab7c1071066144e41f953886635684289900f0292012401c8067020e39b473784270f1e441c1d995831012570445183190662476c19e85f70e8e0fac274956eab0704d4012801d005e036c045816f02da43fc23690a1068e089406f9582ab8317641d98149009204d401c8067005e202403688a3112a0f3422195c72b9208a4ae0846cab93109c2fb863907d613a42a055c7884e04d403f816f21fe11b41a38229044a44142fb863705aa0fa47d4846508ce12f488555a188021e3c8834513a01e0524024803900ce) (ReplayFast.packedGroup 6 0x1a2068c7850f2247b2063c0c72ae64432063c3ff0192442c0348113208e012408a907500ce00bc018814f018e442420a9107007a034427485e910123a8c0e281c71f524414a8882b1044a024caa690e681a300f40899047029e01240338107027221143c69236818f01a40899047029e03248858107018e001c2898113208e053c1ff80d0818f01a4064910b0282441c210910f0226411c276814f07fe059406388c50b560fb429641418226411c0a783ff020e144c01e8113208e053c068c04900ce1e3440440c980d205940899047020e009400e802f0c060404518910d0116441c0a783ff084a105c887910909da0ecca9c884511524d72063c02f11464d72034c067020e00a4012801d201e00e4068910f00d207ac8868413018e046c83a932d0192057c0a0910b020228c40459107082e138c884804d2aae538422181972b3d050680781eb221a1384063811b20ea403c0cd80c70192057c99680d1221e07ac886841300d2403c03381070052009400e94e1025601340238009001a20e48848fa91046227c079808b082a441cac795ab0795032699680c7023641d4068910f03d64434034900f2142032488581412b9a441a1f6c7730eea0d8c87f4141823641d40c7841300ce041c27094e1009a011c8848fa90a1e545209fd38b1aed032680780c7023641d4850818f265a034488781eb221a104c034803900ce041c018813f1e9a02441f6841d02822044a708ead019256620a0c025003a00c4026804722123ea423b80f707ea050404543eda65a031c068910f03d644342098069201e019c0838031220e138ca70804d2212105c9b4413fa01e031c08d90752142063c99680d1221e07ac886841300d2019c0838025003a03f41f6910709c653840269109082e04fa1f6c0fd07d94d7615783eaa65b031c988c1d71f52037c0e090a0a543105c23b83f4918f143c2f440c781a2443c0f5910d082601a48078067020e00c48238049018e231c88384e329c24c4427484ed221217a62f484172542442a463c0c7208e034488781eb221a104c034900f020e231c270931182564e6441948c7809200e40338107006213a42769109082a0fd42f4846508e61e9ca70910b116a1464acc84430931183609588c70a550fb601491da855f17dc2fc959a8193110c05540c7a08e0124068910f03d644342098069201e00e4033802f0192442427681a72142183488382af01b603e40798101271620247a68fa9221620ac4518467018e0fb415885f92b7d18360f5910d00d2570480742afa01e00a4306910b055e476e22980b68c1b034488781eb221a01a4807841300ce138430640c9a08e032420b84152216441c8ed92a181da1e3485051db83d64434807804901a2443c20980690072019c91b883927a1183602480390c1a476c850460d81da18328edc049007253743c6c0e326b9032680781a701924282306c5b1102d032606484e9208e0124068910f03d644342098069201e00e40338107004a007409c8845109248dc46680db011605ac87f877509c214aa064d047019200c402480d1221e07ac886841300d2403c01c8067108a48dc2f4c3f508e6548c88580e31f51032601883f508ca411c02480d1221e07ac886841300d2403c01c8067020e00bc09b84732a46442c7d480e310123a8c9a380c920ea0ac411290e7069a129e0e9910483d701a4068910f201e00e40338107005e00c42f490a103d6442420c860d221603b4208878d094e411c02488091d4620fc09c813709d20fd41fc84650d96476c11282b10192035c7d451db88da184c0b787852af51e36068910f0c1a442c20885e9214203b40f59109083201a4807803900ce00c427d83f508ca1e34823811b20ea12147d2cfa9008e4ba49a3478d81da00e40338107009248dc41c81288c1b07ac884803126b517ae36a84b883d701a4068910f201e00e4033860d2216108c2f5904702c655a406d938b10aa07aca8545eba01e17a4850860d2216069c2118069020e17acac1878c8bd717a4850900f034e17aa490d111114b1e243be93d88c1b0344887900f007201a403385e9214203b49c5882b005e17ac0c7907503a2074c7d4910508ce032415882251f4917ae026806701a2443c2038069201e00e42f49239214107ae2d485e9214201a480784a703d517a603480d1221e403c01c80670c06442c16a91090376071483a8fa901c6024c233938b1056031216ac41902da13ec2dc853c843f4e2c415934680d3403c0a3806902a205240aa81532142411c88690ff023641d410f8f4d032e02442f491070bd644241d982d52216180e21195628bd739b473784190a060cc4ad2957a8bd300c47368e6f083e0cc49ec874d07b50cc63c285052af50b56223958f10422274198421fa01e05248238155221a05448508069028e03448878029004a00bc23e8419083e108c884910722160ecc10f892105aa2294431833189ca0f2a16ac3b32a8a0fa4add90e6843f119c0eb8fa881a3403c01285e901a205440aa90a10f1e4432068c5e90c06034419890d3201e00e40338025003a17ac10f910d084e1e3c85082d5011655ec06d80f101fa13a47d4910b0c1a23ac823811b0a0641d4884809308064ba4aa5460d907e21440f185a90a890b5621386030072019c083802f02c605bc82390ff025220cc41c883b1d46))) (q (ReplayFast.packedGroup 6 0x4434abd879d0b6e14f22f4c0c709d2001c0448085094e4434ad6957a8bcb048c9bc44a7818e13a40038089006213b488483f509060fe42f29075024204542538249049e095c309871506810b4e04782d2894f43fc06384ed221200c4003808909d20fd4239910b081e019c02485e90bca41d408a900f007248dc4228107026e0d1c25345e5818e13b48848031000e022427483f508e6442c20795231f5211942f48049026a019c08393471056210c3d381370076434c127824508d9045e2e381ee818f045c06390a10bca171c88845e5800e14060428dc085a703740554117818e42848858117029205340a7900f21fe44340038089010a39bc73680d12ae61512157c6a30be1045e02480070102019c083802900620b4c8078117023203241578139108a20fc91b85e500763d348d3820d21a50a361468682802f005c10142d380720124003806700620b4c43082af03d648dc8838411221e092c12890e721a607cc10285d92b650abe0718fa9018e071485040c78092019c018814b018e41d40918121022a403c01c82af221603b406494dc85a7211447542af818e41d408a900f0296001c04481070062069ca3a88411d5a20d409584e5220e0f5c22184531e9a0394055808f2855031e0839475108e20fc4358851018e3ea40ca82af2216140423d80e51e9a052c16981e48f1b07cc10d4787a70e02da169c5a9000e02040448067005200c47368e6f01b24e5c25d82b10d8e1a74226868305a20b4c2d690e7220a4434888834d26b61bc411091090bf2443a280c2af221601240a5810728ea21140ca80c71f52210475680070112019c018927d0b521404883803d246e10042069109221e11dc1fb863f272d14062d480070102022423d84bb0886114cac68f4c855f041c0ca80ed0b5e49f20f5c03d081248da063c19501be4d0c2328093020e51d4422882d1082218c756814b000e0224018884f24fa031c88483f509f616b488640c78b52024c04080890a26442c25d844301563d34229910707661004034c5570795001e0838069022a044c83a9047018e42840a5800722160abc7d480df012607ac886801d01fa3d340c8850128ea213c93e88411d5a1564055450189d216d48cc41eb8a02031c85082af1f5201a40899047022a41d40f5910901be052c0838031032a16b40f1927d10a213a475183f50c0711949a341eb818e42841578fa901be001c88580690226411c0a5804900ce041ca9c8405108a48dca898037220e3d3407e81ea8a03031c85082af1f52037c003910b00d2044c823814b0092019c083841708461074884910d220e54e4a898844855f001c88580691cda39bc07b81eb220e007488682af1e9a140442088630c0644241d995790816110c26f83ca8c0703dc0148031082e11dcabc83f7293a11343669301234d14060348007221603dc00e910d0226411c06390a10296041c01881392a7213a49509108855f01a4003910b003a44340f591070226411c06390a10296045483a804900ce041c01880e503220abc0f19513108a04e4a9c84e92b86442200ec025003a05a4211808a855f07ac883803d00d2044c82380c72142052c024806710aa215c3d3951307fe44340b4956883d7001c88580690226411c06390a10296045483a8029006210740f5910d032a16b41eb91db08863d34072809102fb05f40554007818e42840348113208e045483a8119022e019c083803101da03241f68f4d0c0600f4883800701e207ac88685b1032a49f4274878683d7009400e81692b0d001e30180070a02443c0188069022e046406480c7214203b408a9075005e3ea40f591090a26119c41588a7055e0fa20f5c603007a441c018841507ae180c01e9107082a041c034811520ea044c82380c7214200c408b8119019203b40a58443032a16bc2f781eb24f9180e0188069022e046406480c7214203b408990470296045483a804900ce041c0178e6d1cde2024751883f026e04e4274860322121e347d493472a22119415883f507fa0894043846d06c61d9c9c6478d80d2044c82380c72142052c0248031022e046406480ed00ce20243019109022a41d41f68f4d004a0074078878d221a05a4518c41901151e360338069022a41d40899047018e42840188117023203240a5804901da48dc42b85b1032a078a301c0690226411c08380c72142052c08a9075107e04dc751850101da00bc1f09539221a05a42898fa903b644141a3834d21fe439c8fc82290c221e141b145138126552a280c03100d2045c08c80c9018e42840768113208e052c0248067020e39b47378513101220fc2808139221213a4a9c910d02d2109c9f1957a8a2700c401e803b220e4db486945018836041c0338069022a41d40899047018e42840188117023203241f68f4d01da052c012802f1d4620fc09b813909d256f41fa846d08ca47849a380f11f5103261ff84110806443c064910887db064401b80ed02965572064ce6d1cde102420791070a024432063c0690232045c01280311cda39bc0b280c92216031cab4847d1e9a0fb42088409081e100c8879107221a4424280d3590a021cca1f6c11520ea03cc7d480db07da4424233814087db045483a8113208e00dc0248067020e00c416a910d029e2024751883f268e04e40f5c46509d20fd20a0c44926c1031e06380832982) (q (ReplayFast.packedGroup 6 0xcfaae3c085049204cc19f55c581ea0c42ae1c7510eb6341aae0c26f074e0e12a66c09701754fce18a93f3022a462c9a6833ca7e70c549f98211010a093ca6655bf8d3e1bfa43dc34f057621bc43d52cd84ce4b329fbc6cd05ba4fdc30955bd8c361b6aad7c26f23d556b6347873d0bc556ae2199216ab53010c03d804100f246bc19c55a5a6820cea258c20903f912ae25884aaab430b14517559f8d36241438a87c2a7df1abc3438a2f0c4a4fbaacec2650d3e1a0a963c41b07e9261e9639212896b12d44c352538ec20864929861d250d347e3128d1ea7cf191c9f355638d12558a1f7c40b07dd545e0a89516aa630564a98551982965462306c1550c19555e200955686b705341ad54fd80e653f2a6cc66929b14f360a993cc877b01541de48918eba22429c5c413271549f6088927caa4f052ca934d778ea235da0a0c0e3028155c60729570aa93024caa4470b82ae4f7232dc65b0e1555ce1899572aadf1b24ab7541d8d5e5072acdc153025d54d60a995348a27038c289554b81c6552aaa2c40d2a8954e60a79538815b038c05648c78aea231a7c6c03f1f190c0e34f8302a76710149d953c3846e4f0a320c7670c81537607d94dc864309441904451884a114223ac41b08e94d0e2129342a1cf0e4c87349a3886a268aa85c5b52a15566612595bca66308c499853f18d0e4fc2a69c19129a5246e35b891aa65f0934997534981c64d229a2c0ef268923ae0a488ea921b091c48649058d862412481c7af120524061dc890091f3094c47c548781c20bd4a438870ab2f1fc48845543812a550aac3c16526dd016602380588a171054285549d81e25272ac1c41f289d4b6e3a692daa587105496143bb882e0eea103c66b040d47de0fa91f6a3eb10548fa51dd80864772abdc6d101ae0b92448c39f112247faab9c25d073e0daaab7c76b25754cb618c932caac74b1ca0e552982aa54a2982c2fd2609191632283d4aabb0e5c3e346598cae19649a954ed884e151260fc253183d5376126829306210cce0b383332ac90abe1eb82af07b550ae20780ef10114f9607e80bca7b31a9c3e453d590c623b29e8c41708e60fea190c42106414ef6024814f0f4d4bde97b8210a757022404183070d8e0c42101c2370bba07cc10147458e8a17c29ccc6d1090d4cf6085815503364cf29c5c24326f7056c3d353798d3e1bf29bbc133005255a410691a6801b00f444e87a7001a0f2a9bac0fb1f494da6000800302f14d8608081eea6bb3ab4169535b82d200740994af1823a2b9c564856d15e14d660809294a33709548cd40a18142027c34144758c0211d41fb53438dea46b2996c31700694c461da935aa5b307d49ba52d388f647b607b84baa3b71b14217869d0d050fbe1f783caa21f1edc969510d8d9e0eb43f04437862e0c6421b51098e8647f2883c71b0e461e7a87fc41707ed0b8e04193aa85b70b8c33b82da94671a8451950e7a3d61d2c869c66f0f910db6496888906d9411e3da8455012e4904aa745e98bd21162807d2d908bd3ea60b2813326de04642aa4fa5812e469a08ec11d0aae15742ad8ad49cdf2b9c6858dc18af6352a6bbc7370e05268e058826b014524864638acb0aee2aaa463c57d0af632e22f4c6ab234e116a253c3e50c3a268a236c723078b06ec2aa433187ca187c4d1411f821253b208ec11d15f61584565411d8ad2158c68d40c782924dda033d237119614b2003ce6d1cde001c0448085018e411c08e84e900ce4434490957a819303b4a054067818e411c089900f0192138403340c9880a032488440678662031c8238113201e019c083811f22120134236931129c1047e08e84e90662031c8238113201e00e408d9075000e0224033803107ea119408f8fa50062001c044811d09d2548a08fc031018e231c823411d8662031c8238113201e00e40038067020e00c4253910901920474887824b21ce012c1e2812d023e20e21e2c11d221e129c88485e9221a031c823811309c2403a08ec11d221a031c8238113201e1384236811d221a129c88480c90662031c8238113201e00e40038067020e00c4095860d10721dd487f824921ce012c08fc8c7246d04762539109018e411c0038085011200c47368e6f0a0655ecaac874727b103260639047023a047c0038085011200c4064910b078a443c209840d221a441c281937a878b00c40639047023e0474064910b00ca0cc4089900f023641d4003808100ce041c014824b04a2439c86985e9221a1384096883910462184998952104f20f14ada840b1e9a441c22980b88bd3031c823811d023e001c04280891cda39bc9f193d4894f031c823811d023e001c0428089006239b473784a7080a1004203910d220e443c9f193592af614149ec44a7818e411c089900f023641d40cd80c7208e044c807803900ce0134198811b20ea54d441c9311246d11b606390470226403c08d819b20e90cc606390470226403c0038085011239b4737815502a6443487f833127b21e4427f957a818f001c04280891cda39bc06384e908da05240a6814f201e43fc88680d12af511b60638007011213a404284a7221a55ec236877d222111b62f490ff018e13a40038089010a129c886957b0ee604d403381071aee092c236835a9aef001c06384e901120214253910d2af61d1c06385e909d2001c0448085094e) (ReplayFast.packedGroup 6 0x2cac631877704ba186c44883f30d6a31da3e8c59d098b0e5c39d8387073e1d5c189865b098a132426387d118825a5c59547d1872e1d2c3d883872d3a2c944e089c3187e097444887d10d6a19e421f843d25f2311ab4ec6bb112209742cc8b28ad371d2c34d87c0a9171a6ca4556998cbe484ab4bc25d0d762242b3ac25d2ce95a563ab91feab431aec9094b758d7a2dd28ffc313073e19643dd91ff2b4159d63578890850b0a1414a868296eb1aec5ba52f9a65a4be2b39cff3035a4072b1fcbab0ea71d4cb1f83ab2ce658fc1c996730ee659d2b49c7db0ff558fe54a963f0ac631cab1fc59f17de59ccb498c8b0eae1d4c1cd873b2c7e31cc1cb8a952d2a2cb2b49d6732c7e5a4c639569586265a52b49c7532d2630bc2bc8a94ad2b0e2432d84c70b323192b49c1d32305568632c8986a3ff247432f919323fd22f621788bc8e271cec389542b8d3e1bea401c4251f950d5630d88032b421ddc36c86db06aa0d4ca1544e78e9a139a994c69d2651594e36092c8a653011401f965326514e7e333939f08c21074260569180a2013c0ee568f8e62155297cc4d125f149361c495728fa30e7c189855502e249343e844dd89ba28bab46c25d1121079e04080cf250507960f2806103cd4fde13693f6ad1755e4154568982c20512b43c42509751d4eb3990e70ea559de1c991eb0cde5052af9cc730ac62a5275cc4292be51d4e3b987532cee31cc5f78bab19160e7c18987af0eae1cec406892f0b320c3463284c70a363ae44845677ace62fbc3a9963f89922eac64587570e761dcc1cf83130cb60e1cb3b524da2fe0dca3a9cbef0ea6167c63948d1849608aa3a9c4c917560c4c468925919061d4c45f8bab0eae168c2d28c652c7e310a468c4c917560c4c3d787d70b4616943ec8c651886493421688d10a9a05cc54a5673ace63222b42c75111ed5a0e25f921ca5471d2c1c992a2ad031abc90e567f814206321b8c38904ba1a341b8567d873628bab3dd17f145d58a62e9864b1dcd22f636284a127e2142c22c44e78a36131c39d88bd11ca58a4273535387421af412f9352ac5358a48c844dd8c4a17343a887ab0e7624c4497882f11ca137448456798d020b82b3bc7cb2ceb1d2c91d524d898e1cec964924d190558862169620ace715ec54a56718cee0aaa8c4c69923110f4e1e983c0acdf1aec3e649b18716097434a89b0a5931d5428d84c71182239427892c9232159b68a4914b0eea44b2b35c7490be159a605d94cd01361552b33caab07922bcab32c69b0fca1f02b31c3250e652bee2bc8afaa4771f1491d87c8acc303e49d255d384ca1a7c17e95d2ac6f061cae0465b8f56196ab0bc19b1ff1500e92096170aa94fc625096372bf5222e12282268e2718949f884df0eed198644586608cb7196c389890924aa198649794028cb7198432d525ba4b6153246fc6c711bd597e8a4913f09c6408aacec6c72b39370608e8dc115e1597620f8544a7574eac380565b8f661b3c46f418b8316062490f56598f661b3c8e056578e9647f2b2ac4ad07b545f60b9917cac2f135c26c96170d054ca603e8045007e01dca8e9328abf71a7425095faaca71284b28c42f08b90f7e20e83dea23f16bc88f564f8fb60772b26d33703dd59061c99640ac7f146cb1f564b8142581ab24c1af1e35591e99b93a4ac0b53b42139604a4bf0ea492f46118d921842b22c41f07bd590e02280430be959061d495ae80bb063c02e563f87ca13c2b1ec43308bd58ee2bb857b156958e63bb84df0bc158deaa184868a4b148c292940aac6b03a4a55470f8826019a1b8c70f06e158ce9968732ac631cfc3d484c724994fde11193f6ac5f0c541c2562d8bba0f32b15c41128154fb638d93ecac53186c1e19188ac4f0c54ae056258ece1842b11c71d0e4a1e82b10c6bf0cc913763bb84dd27e1186602980550c31587e34082a8ac3b086c434c86910892b862c08ae0ac3715842bd8aec916722cc24c56199dd2078a0bec09101ca06440be405d8216054402e524d8b9e4932b0bc27104da00d2b0ac43f087a4cb401a8209067519163a68644ac271a4c2f0561189a21cca8c8c73b23211d4e39d8752ac1f025c0c6560d87b6116ab05c5bb08b146463aa9190ac1303b493e56078bca0632b02c0850ca9580e34386250db1572eabc81dca49b1d7c48445fd8db649342fe47538b9e1d4cae544b1862e12c2309c6c90ed6184ab00c41f07ad12c613384b083fb09b411181fcabff010c01f82a4abfb4edc2f8842107ad57ee217845e8e1f1c3c33251bf8d3a46fa413c76f104d57e6042807f060d57de07d80b8abeb404483b81971e9d57ce34b8664abe3094c18355ef84d20c541c88382a5a30e4496855ed885a1532919c6b12465115e22784570d05238e34388e2abd7553c05b55e981f602f2af1c6670cea1162869d0d307055786af081a72bc5579e35986daa1431d9c3094f4d9e9a4282af2c3b707ad41d61d395aea0c7418c0ce8f2e9e9b3d340c89074abc757840cd9062a51f4a3c0d381ab1e1157867ee81951fd9577e1248226a49b084c92655dd81fa3e92ae2d1dd05ba0b9412695c4abb7122422d55d984aa0c426b8c6231ae1575e1df8732abab0aacabc82daaba70aacabc9302aba3040c18843bf877e136aae7c73106f61552ae6c45b08be011491255cb8f5a132448355c986c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae65ba8eb90aee2e8275ccba516eb4ccc75c8b752a7d4cce5a98eb92d4a2dd4130871d17d22724b1b8187266624748bc923116b94cce94283872b5245da75cd33316eb1d2caa08b751872157c63e4b75aa822d4c130874b17f255045a987512d4a17343a5871d2c6e061caf7859d16ea5aac90989310f5630e45b28b351d723132b55c3a316c955065a995410ada5aaaaa0c5612a813ae612d8eb8977f09845df56f78a4258fa698cd312d0958e634787510c3e490c498892f105e2394b1c56f3871a2a3a999c74b18bd23563a8968526662352b09c57515092d4eb798b530aea5bda5a9c74716a6321a8ffc38b23fd2d4eb7987470b0e584cb7e4b4996920e7c5a956fd8e8e31eab7dcc5d0aae321ab09c56118b94a269449612a6ab1eac35d842926a95be64308882adef1d1c54e56f58eba2eca3e9c6af0fa55bce3a3874b19495bc630e9162ab470544ad156a58e8e1d34b528c90addf1d748ff56a5ad4a1d3462b56e58ada58fab52d6a52dca58fa964d2ab259224bab52d6a50e9a15842c38c74addb061caf756eba2f259bab72c56d2d4b1d343a58c929a6324c4497882f11ca5b92162c751058a5a125bbc6b10d662dda694c7ed2c365a92690cd211a62187c6944cbd9a3e32f2b74cc5b18ae189462e56e7987e5a9e62f8a8f0ad2314a61fcc3f2d4d5b963a88712adc710641fc56e18ed21e82b6fc0ff0621562e212958aadbb1d443e656db8fde1f02b6cc02b005e0632b6bc0d7090d5b5637e87010d361fea8c8d19126664872700c2311c014e9e4218867274d5b4e04780c2ada30a5c9ba56cf8e861f02b66c41f008a013c07a8c1ead97449480a84e322315b2641c812cad8f1a7437e86fb095e1fea798cf3103623fbab62c42f2d7f128422c56b1ad8a5afc6548c6115421d2c9ec96b0ad8b5af45fd96bf072632a2b61c0bb299a09d41c1525d8432327246fc69d2b821cbc92e88dead7f5afc55052d584de4b52b60d2d103a657bab5fc57b18c15af6130875318c15a2e2c38c7ea9a71b1c13282fd2d1523a647494d2ad175a2c16f56ad8d3a5ab2b5dc10929c158b62158664ac531744b1448df8f6e237aad0c40d2c5947063da91c0a37f1ed48df554981c25522385c1930e154ca63ad95a0a4eb49d4994559f8fca567ab5cc5c5283d4f4e02593d2a5631ce495856b78d3a1beab5ac15129c15ace30f8d72ad5f108c25d46118ed61842b56c4af0dfd1d4e13087532d665abcb4e96acad672a84b58c57918755abe3a9935f1516157c549535f8ac615e461647538ea615b4b1f8c3f0b0a1d4c2bd935e987f15ec2b08a928ea730fcb2b96af0ea615bc54f56afad621614b5756b1987e595cb534ae59a6e158c57256af84c230fcb2b8ca8987f098461f85610af615b45508a932d5b1614b1f4c3f987e167c61f8261154215bcb55c5872c7d30fe61f96a70fce1d4cb54c5570ade2a4ab53cc7d0ac62a7ab52c7e70fda3282b51c56d18715a5eb4b857b0aee2a2ab4ec56f0ad62a2ab4bcc390af22a7a350c6a12c85580e03d8043008201e41b18338a053137c814540180fe12ea9afc261154148ce31288d52802474635884910db130fe1308c7f04c2158c550484f8126213a512c313144921e6084935e904f097c1b5468b8d1648ca406c6b10922580a3e8c2fd05bd198643c866084c3098440644dd85fa4de2262c2df075d0986262874b187e474441384c5125a2224130839f062628cc3e287f30fa2493426e51d1898a1d2c13087cb0ee648ea26ecb3309ba2cba61fc827125a2224547924d164d209e9c484c48fa32a5c26e8a9a898b1f442628c3f071a29bc3e884c5071a1cdc49788e50eae0c4c3d78a8f0ac22a4c8e8861b14462a5c2e689090ada131c41351d1a3a24644413d63f0b022a423e8c92d111224bc472839f0f961d5c18987af153e493459a8c5f0e76158c63e87d11926173426e89091942131c63785810d3e1ed462f88e50ee632243fd91d12d2e186c30f8c9b0ba61b0441394090df646fc123826784ce08923e8cc5f0eae288c30d91d123221f44b4e56a1876a0f62331c889119e198ab4fca231ac15a763a98d1aad2f317cb4ac56b187152fe0e394bea16b44d42d790b49f831a7c3638fc0aae71b14243555d89221b72a46c6af0db13ae635d8eb8a8131ed42e986cd23814bf636292fca6a7053ca4652f9915a0fa2658c7710e65198e331854c9387469447646918b9a1a444e14c3f871613124f4c67508c1270e3d786bd04be199249ac74b0f89235639c9408911f124424a8cb08cbb1aa4aae44cb89962a7a32cc6d12605133620987a6899705cc63e4355a4aa24d444788d5099e484c32e854c84c30d54130838718be13163ab873723fd0fce311891a86ab0d541308397164d0d561c38263aae6495449a880c84c30fcc1c3873b2d2a0e7c3ab831313ca27a432d86610cb2133426588e5098a270c65086af145e137444889311926098c13088f106aa288a4e1c3870e765a541f98757073e0c4c262866111ca4d4c5b287cb0ee61b1c4e187530ff614843bb861b0d3e3f024e1c3f3070e1cecb4a875706260e7c32d84c918fa131c3e8c58118dd13161b2839887e71f441f9873b070e0e7c3ab83130cb6132463c83970d5e5a3459543f3870e1d2c1cb84c50fa21cec1cf87570626522c3a985210cb6198426484c711ca) (q (ReplayFast.packedGroup 6 0x19a437f84b70ba6175c1148799094a58e4948949523c2515469757598ba2175499a86470f2a2dc433896ad07b2095c33486ff096e174c2eb82290f321294b1c9291292a4784bac57559cc639746e5974989c63182a4ac5d300a2269c533898b28be086451c8e631bd213b472f5291a66a1e545b8867104ae19a437f867b25324a444f684b4a523175499a86470f2a2dc4338872d04ae19a437f84b70cf64a648f085d30bae08a416e82df0e421cbc38c80792522073c0699338a89319c433d866906020b7c07b86fe96e32dc46454e698ba2174ca4a4b7196e24cd43ca87990ba6175c12b8229289239a2a4ac425292939a6338867b05ba55ec52e8e68a8932dc42e985d704ae08a4338867b2e92512437a81db05bd512699a87950f32071ca24574996e24cd43ca87990ba6175c12b82290e4219c433d85d1255a4ebc734d4bf28912ef65fd839d176d2dc6645933506c21e543cc85d30bae095c11485d116e239a4a248e67084a4ab4baa89a7134a2f1c04584b30ad62ef2734d3350f2a19c42e886690ba65d249568e690dfe4f9e08093a49cd317442e992ad266a0d84334970b01fe543c4f793e696e34cd41b087950f3226245c1898b16e25124734974981064e92734c79504ae1c842e885d30e324ab4734974896e3262c4c485d104ae174c21292ad011612cc2b58b70aeb351545c15757a8aa2f1abaac5d324b92c165828ad707922ad28ced19d034606446e2575384ae2c52ba8c5d10bae5c72ba7cd9708923b12a1ac9ed13de2a84b5c9434ae9b27bc33d872f1f460e0caa08bfaae97020c25680b6ae9319c433486fd0f2a1bfaa2ad4551bbd5d1e6c58e2104fe3872113c24b044d46768ce8dc6ae8b109c3e7574380f601dc1834e3d810602043e74d939cd638f413f8d929c7708ec11f8e3aae831c8438c87a10de21e7a106c0430cf619a4155820d01fa022ab9fc2a907315cf622983d8ae77174c2ea850307f158ee71c85dd1cb9231e463963b15ad5ce6697861f1a6551dea3b8e1cae6f12148fa4cfb8d5a1ac467d5735aa860b7ab99ce4d1d0209fc6d057319dba16bc71a572f8ba2174c04180810c9d582e33c866918c215dcb058c3aac73174c2ea96389ae3174c6b8572d8ba2174c64a861d193935ee5b382eb166d35c66b886250c3a35ea6b8c5d10ba635c46ba572b8dae3a02b94c7210e321e743d085b70ff95c9e2e885d705225c761268210a9ef38cca7b8e209ae717446b985d31af21c8438c971cae4b171494a57238cf2174433485d5083a5c8622f83dc91d338ac6cb8e0f01ca0544474571f8f3e109c8ef55038236540ab8ec79d193e187c773571b884e193aa47d48f1cc95c66aaf971788461302b88d711190d2c5621287ce961b2c54582861f16194c2e298930aae2b19bc33b86faae2703940a881a303c15c46b1f8d1cae1f5c3c837819f1e815c3e0ca81ab1e555c1eb838ffd03563c52b83c1a72e0d5c36215842d184d5c2e07f95f0a4db108c25a85449a27108c9364c3f987e0474578856f1a255c26b1f8c86ae0f06c47a056a9abe62a3ca35d46b18a957ceb5495f2ae0b2d841758b2aae071e448f257018d4a18e43a256ff8b5e16b48b856fd8c8e192404556f39ee642240cb902caaef18f4b1249c9808655da4e3c9c71392022ab72c0b7017a1a7caa74a3180aa28c2b55c42f08a60ed424356998d521f2297cd2f900d90aee35c82baa6431af438246638d520e5413493210f910dce0d18f5c86ab133c1aa866306e624b4b4c55ed899e57b2587cab3092a2c3ab35c6372cd5594e20b83f8ac671c243dd480f8ebe203a9a8c3310f6a19e421f96328d2310a43488930a427131c3ad865a91eb173434788f525091f3e2e985d10ca11c163e787050e124d42382d2130e0a1f3aa0ec39f2839266634487ba85770e74512821913320aeab08c25104210c6e18d827307095726aa780b4a40f0cc41a0833d049e4b82407c6b7240d1c4621e83c08e0f025c01a465f8f6a584232bc7110e0e197c32b880f06d5571e198804300820cfa5bac33100f6010c02080792b912d4e198833b06660d023a5c2452b8d0cc63a58b7506622d4c2b696528e972d4c1988b750e96594e2c9963e8e972dd42ab874b2ca631f2b53c6250c3e325a314cbf90ea62ed21e3c3c70c521782b52c5a318a1493e927928496eb2dd4b29c59f066146ce3aa91b2ac73106c1fb53058d3e4c12b09c1f704ed56a6144942caa830e345504bd18ea62f42a9fc68108b14cce88c85dd21ad0cc61988b5325935ac45db4d0b87420e8c5cb4c15981609845e14331982a0cc42c38b758e965a9a198cb5306625a9468586bb0d1e35dc60a8b752de6584c6054b75982a2dd43a5871b2d4e3ae60c391849a1730541988d0b0ab630f42ce8c529a171d2c674859d023a342a61fc57515e130565a996a51a623ae42c38c3f06622d4c3a885610e6a5a94b1c8715182a1f344978c7718f2594c6314c159d72161c198856118293ae65a996e5066130fe5a983310b1a5b9260ac6bb0b2231025e7cc1504c22f3a198c74b16a6317c61f8c6f2d4a4b2463e8eb90e2a0cc42c88c4c8663146c46a8ca1098e0cc2964c74b2d4a2d4c62f8c3f18de146c46a8ca1098e1c542ce8c4d06631aec19892c9193530fe2cc874b187e317a75cc55719112dd63a58b751d722ed2964c6c12591) (ReplayFast.packedGroup 6 0x1ae465385d1192a0ac42eb822d1ca235f43388669166e34cc12d87ef19524a1447a892510de494415e92870bfe186c23486fd189e16742508c7f085630ea693cca70ba617442eb82b1045a394406487210ce21cbc33487190f3a1e7c56b8b371a66584437f86491c7209fc19f8d8f01fa007256bc6790e5a543c6548aa10ad212de2aa8c7e830719ec39785d70baa0e0c0c1817f13de27b401a420d9f4601bc7d240c9896e08340648ad69a3b34747734ad78e421c64ac1944f0f364cea064cd270fa212dc56b897f041a0114ac1944f00ea021c04483ff083a0d8c3fa94951cca392c7708edb009600ec2d485bf1c6605647d980c89a6735ec6514d27841a349c697c5d10a15349e10687d1096e174c6938d2f083a107c64e8bc7267e16c46454d2fa89e0832693c20d289e270ca87820d0fa212dc39085d30e32020c0438089083a107c1b1879b0fde0c449d28b1729ee35e25e3cbc71d9d2c5e58b8e2c9a3b35c42e885d3193e5acc6bc48d991b2104c2088ed891b323647704c118ba632725e3cedb0bf239825c1c16b23e52c5e70f85f91c652c1622183dc860b0c147734ad7841a560c56b824f041a12dc39087190f362c5a56bc24f041a2b5c58287f5162f0d8c586c087289d2c16106944f049e0ab4197820d0fa212dc2e98415193a328c99f972d1bba13846304ad7849e175c2e882112a1e270a106c5d1041a3252463c40d08263b1a156c16f0f2e0d8a106c2ad065a08323e8c5d30bae50ca106c5d3193a491c3e88e010fa2083430f88c7138528ae2e985d507f216541fb49c393862b5c58b856d15f9270e4e18d1d0af635aa4e1c5750ade34d2463c20d248e17442e987ef0fe63044643856f16191f46156820d248e12dc39086710ba219a42e985d70df21bec9d7825302065c9c11487d102de297cb1d8c9d0bf2231c4f68a308fa312dc10694550fa1231e76185dd1c891f4639087190f363042156c20d248e12dc39086710cd21c643e88d27118e0cbc9238ca70fde1dcc10686d5096e174c2eb835f045225fc1568e9f1c7e395420685dd2a42270c31a48c78e5e1c6446383409423177472484e31b91231e3e89247041a12dc33c85d10cd2174c2eb91a3049e084446386f7265e0bf4a5a845d142234bc5e38b831986086492e8e60942319e4334845d0ba628ac5088a391b9528465088279294e06bc5828e5d1d8e3b14025823702aa58d2582c5d1160928ae6cb8d9d09c63612463c7d1248e329c3f785d70ba2093c1088361008634cc25b86710cf61cbc33486fd055603f44638a1113de373c0458383012e5d2a463ca2b011612b44638d349a67491c6998e018fea329a699c7d1041a491c25b87210ce219a438c8d278df61e6ca50816728aa30462e885d32e72349a3e8d247096e19c433487d1182216d437c4c1182de19c433487970b82299ea5086fc8fa305bc3e8879713170d8c04485448fa305bc1069247096e1c8433886690ba6175c2ea87190df21bec3e193af04a6040c11495692ace333401a8a3114ce0c1673385f91da9083692384b70ce219a4773820d0f2e05bc1b194a101121bf42e08544841b12dc7648ee1060a0832153ceaf2b8108363e884b71dc23b24923820d054e0cbc69942a7896e174c2eb82291cca19ec33482a705fa28e2106c4b71d561f44106808700ea304433d872f0ba2175c1088e4b235e2cdc1418d9f1f463aa23e8c4b70cf619a412782531c9639f43e88eab054e09f459b47d1896e3b8476484b7060b5d241968ddc841b12dc7648ee1081600f492385d30bae08a4732804b27e609e4182820d0fa20cb41958ddd1c9605542718e011452036c04547d1896e059c699420d8ba6175c11484b71cca0c14755820d02d6059c7198ddd034a138c56b43058ce219ec2e9804f0fa2262a106c6690cf6536c338808b060a4de410682a6a7e7304425b9541065a3aac6e7867b0e5e17442eb871927e5550625b8ee11d9234ceba48ddc982312dc7708ee7248e1fbc3f992e11c6616b4b8849a798222f1cb5e8d329317269c53382191315491e9239495ae5a328a923c5d70ba2491c12782112a1e0cbc25b8ec91bba3b9c3fc87972e923b82a29c2532ba1491e651972d248d4cd6a298dc6a48f491c25b8ec9266a3182a49d50f166d4cd625b949326694fce9f98382a9270cb42728ddca66b12dc33d872f1d564cd43fc8dcf0f2e0e0c77094b109c6377299ac6690e321f22964c5dd1c9139367738ecb0bba3932948d4771c65491e25b85d11dce3b2c72685dd19293abe0bf8183243d329e9648ca694732dc45b344b7a66a1e5425b9495065e28e2754c3831b9f2fecaa08ca894731c6433487c31d5e0ab633d866919525d3455082ad071e2cda508cea91d3e138c6e744b7896e50dcb9782571f0a489c99a832d0f2a1e649484647a926382225bd3350f2a1e6425b8e690c8e1c8433886790e5a174c028804f00aa299c24385151422491c51c4647a66a1e542e985d704ae08a43238e66a4bb39742238d8e8c8f497432394958ba24cd43ca87990baa56cc948d45518c1191e25b93350c8e095c8f0830116cd49762e98b71a4ba2eda25bd3350c8e2dc43ca87990ba6175c12b82290ce2174433485d50dfe5ab425284b707b258e4948949523c25d54bac975b04325d5abadc5d10baa4cd4323879516e219c4b5683d904ae))) (q (ReplayFast.packedGroup 6 0x2fee6be8d79008208d402586790cf617442eb8349068a37d475980510226487c5fd81d50396028c7158db51c1e4cbc0ab8d7b1b975444a5b92e89b2707647594d7d8ba2174c1ff8ecb124a3b24a5a88c7080e040c37b85c123723b0a6bdc0df03aa36d26bcc351192a35ce3978719067d348e2e885d307fe34744928ec89a3b0ffc4638407193b5cec7614c958e5e1c64b93833c98431dcc2e885d329ca3b2a5fdc349068a37d40df8eb2976f0a74aa14b71812a50b210dc21b069208d41ab4993812a02d210dc34910fa20fc40d821b002a04da492c2550de6193a491c151025123ceb9397511d3e09e40d480a890df029443781d311e524761de8ec291e7041c707810b022237546fa804100a24a7210dc2350692086a437c6710cf621bc1728d3305c121be6da8eb30cae023c06e86b91056219c00a85d30bae08b472e886f1bea04241a68dd5043608d41188e8d065e390a437c107014a01440e68e0f253a042c0208dd48ec30e7c5a746578ba6175c15882b90cad1ae62e985d7018655341588657845a397225bc0df01d636b2234c24b16290be630f8d22830719c433d804f00a60b92064cbb703060e6c064867b0e5e571c17c839d17f627bc757838485f32d9c25b8183073619c433d85d308d2468c16e82e52ea20bf417c82fb009e34746b987fd1f0a489cb058ca888d311a438c80c90e5e0cec1c384b70ba232a464a868f0e7a1ae417382fd1946195c90d89988d73060c1cd80c90e5e27bcae384b70ce219ec16e8a391ae6264c4e1446981921cbc38c833f067612dc0c1839b0ce219ec23480531a660b846b88385073111a6064872f0e320cfc19d84b703060e6c338867b05ba0b940278468896f2edc0c1839b01921c84338867b0e5e17442eb87192a1e12dc3b08bfb073a571c4f78ca716ce1e7451c961105ba0b9419f8b7101ea1ae23b0c183073612dcb3b46ad869a37b225bc4b70d5a0e4c5fd46ad83060e6c33d872f06fa2fea2fece95068a399225bc183176e0e74a87839b019219c433d872f0ba2174c38c8c9d192a2d9c59b8ca70ec21a4c12e87ef19465714b9686ad06760e1c55084b711e6223492888f10bf912de33c872d02e205cc25b46b98e421c643ce879f02d25bf2234cd7111ce0e620c1cbb703062d9c23489ed054d195e2e98c9d2e5a21ba234c5d3193a1d842e88c9508d232a439e868f0f52308417386b9070e172c5fd8313250a2494491891d11e224248c9865706d6097459b82fd19465cb436d4d1d819217442e98d350c96347269ac7210ba2174c38c971f0f3934ce2e985d71a4f091c11442a7854e014c69342bd857a388a693c6710cf60e9c93782a6984330846998d271af211a435c8387030619c433d85d10ba6175c64a8bfb0d1e1cf41898d3505be08a451c822f1cfa36f46b992c10daa024ca434d739ae6329a69acc211a66076c69a4d7381925ca2693cc210e5e0324ae3867b0ce24a6415349938daa329c06487210ce219a438c8d271ae61e7c37f864913250a9e39782a69a6735e46998c8b0aea2a826bcc469195135d633d867125321cb439785d30bae17548d1833505be0b7406981d5039e4ce26b9c0c90e4219c433487190f3a1bec68e4d279a4e329a6b8c0410bae175404e8115006934d6338867b05ba28e475e4d338c3603243908719194e5cb43ce8d278fea328a610c18316cd11a635c950f0726349c23483af1a660c247384469994e349c61086b90726543c1c380c90e4217442e98719193a325459b8aa117f6328c3b0861d04ba0c4c1b5888d24a24884109834908d22dc48f194350f4111a606486710cf60b7416f9543039e07540e18d8708d206446f24d279a6a1ae41c9950f01921c8439785d10bae1c64653879d255e1e7c324961114720cfc0b495252ad251241d78ebe98431ae41c980c90e4219c42e886691d12349c69a8d711d2a1bec8f186f92e4e520c9308c212d7a35d26b8c7191a6a0e4c1d7950f01921c8439785d10bae584451c833f2892329c957879f0c9205a4ab495249a6b1fbc6534d278192349ca4a8e949a4f1ae41c980c91d120ebca498d270ba2174c3258f852e5e1e4c3f88e9303de51846454d27819234d451c8d269a6b03243908e951ae6478c6b84d27aa1e1c84338867b0ba2174c2eb96110c964abc8ef97351b2530460ea812496e35cbcaec4a398ba6175c12582288d731ae474d8a3903b237ba56bc85103c128e60648e870e5e174c38c83491caa468c19d46b99822060c064867b0e5e174433485d70e320cec19e81ff16ce325435c861b2c22543c654868f2e9a56b4155930511420b9c65188ff10df1ab436d46b981921cbc38c833d15421c8465380c90e321e840b4867b0e5e1ae45fd936f07051ae61b283892926373a2ffcde91bfa17e46fb44699c0e378c1a48e0a857b510c70f41838ba6175c158822d03060ebc51c8e5883070ac415e81830ba6175c11680c90e421c644f789ed194e2dc47038aa1032a387c07f8ad72bf20c24b7e81ef0f3a17143d042bd93de27b475741838562174c51c89ed13de174c2eb82b1045a3964728818306ee0e1c06487210ce21cbc2e886690baa1c646538469006a2b5c59b8d33057a1bec37f879f084e58443248e3904fe363c19f80fd02d2559a234c5d30bae0ac41168e5903060ddc1c38d2715ae0af62e98c9d0ec2) (q (ReplayFast.packedGroup 6 0x54c094883b110a049c3978719067e04342e993cd23463974a7583491d6607546fa400b801638ac0978d97021e0584746815303a236d40dc8eb30cae086a097c00b1c5604040b081270e5e1c6419f92a90679043e06e88f28017002c06f892280170584746815300160782086c5d10ba608bc121823f1d9239d437a84250c9d002e0b08e8d024e172c6c082011c86325473a823f10aa2204429883502a600e4094812f06ba0d5c0058109021e04343ab873b0f4e37d448385231a3a24443bb420190aa220442991a5106a054c01c823b2b3604a41ae835700160054087810d0eae1cec3d38201040a206434988e1078d05867658c211c56069c54785d1152e174c54c82ad235205847648a950c3a187c2b68a9b153a1fbc54f41618b52058473a8c211c5603ac0d381510d720ab401c85d3235217047648ec70482231c27096bb102e53846fa84e9020e5a22610c2ad020230820b0c2ad020605840d38e2b184305ac0f788e98b8e3b2a0b0c8e9024e1cbc2e885d70e3205846cb932f18235b441a0416191d2058407280dd1c5623ce0db8db482c323a40b08ead11e602a4047892383a236d2292c52500cd23ce156827911e523a60b08e0f11d2365c0cb810b055a20d4094815502923b1ca858df491e7094c08183110dee3b2a474ce0f0216058441a88e91c56525c49146b980961ae2474c2ad01fa058441a93a50b864cf476346b98fa23972156c161234a049c01c872d0e5e175c2ea8ec5055a1f4472e804b162a1ae473a82331af638ac0a88d931d66308415a8db5009e372c474803f012a304401a48e99b9635ec3e88e5d0d7239d4119804b055a00e46cb88f311d1372e35c8e750fa2397401c804b02c2469458a82331af638ac0a88ec5055a364c7598c21056a073c6da4c219d8a308415692809b2708cc02582b3250230866108eca9af735ec35c8e750fa239740e38eb3056619c433d82dd0cf219a422c8a751afb066c0d88e0f26ce365a6bdc6b91cea1f4472e8161234a2c5475680f901e6365c6da88f3011e02a40cb81bb1c1d23ce2e885d704f209fc9a68e428d73058475686b91b6a35ec6cb88f31c5635f46c9974f05a5364e0cb81b91c1d35f64798e2b0d7236d46bd8d97011e05848d287d11cba2c5475686710cf60b94b858279036202a2479c6b91b6a35ec6cb808f02c246943e88e5d162a012c1568ec51d5a00e40a888f30346390c16982310f4e215441580c50916078a6bdc6b91b6a094c0b091a50fa2397458a804b055a00e4338867b0ba2175c38c932f01f6390c1188d7b052e23e4b6883071c1e0ac417280931afa38ac0a887a71056030a6bec16b03de4c7c1d393fb073135ee2eb85d1265e049c691c72f0e320d025b8c10b12451ae60b091a50fa2397458a8835009e2dc435c8e2b02a2348c01f8095243e041c4c98e9f034a04a2691c0390fa239740b091a5162a2dc47218231055a012c35c8e2b02a21e9c42a8d97034647ba5b8c04f04a6058475685d10bae010c108932f065609e46cb8e9f035e4dcca6881491c1e540c6fa46b984a605848d287d11cba2c541568e4304621ae49958eb3007206dc0de8e0f1bea042c0a4834d27a51ae635c8e5c962b3b142e885d701de038c0748e751b6a365c9978b710d73390c13c9330855b0ffc15641618fa2049c01c8e5d009605846fa81490d722c544088d231d8a03a46be8d969a4705846fa81091a46210421184171af63b1a6bec72f0ba2175c07780e301da39d46da8e2b04a64cbc4c9816b235d348e0b08df510820424390872f0e4e174c38c8d231d8e517c1de8d7baa723b0a691c1611bea21040b788eb09d216d429e4b158ba617541ff82ad12262474764840728ba3b0a48ec2570f322c52489c3ff0e421cbc39385d30e323b1c202945f12390ab62e885d3055a3b12439c0dd2da50ab620794b51d8e1e64aa941619b26058472e839b055a0ac432b82b31b6a39d407a887301920ac41cd95f125a2342a439c253294249fc18742ad9cba21cc1568e750466244c76280ef1d960bd4610c5d10ba61b5436b8ec90f2a192a489cecb1cba0ab473a8233009600e42e991a91d923474489881101d60384610491382a238ac2e393e6855b0e6c0b08e5d009600e439086710cf6174c1298d7b01921f844898d231d920d8c15682370fd23b1c0aa881101b60c3c0eb82e49af73b2c129839b1cba012c43280390ba6244c6918ec9055a08dc76381551022036c6bc8ec50dee514c1878d7b25a23b0c2fc8221073e2fca6bdc67b0ba6175420b957b07ed35e607680e3184338ac0de8db497f703b40f1486f890a143c1fe46b9846608dc73a8ec90ba2174c765879529c9086e6da886f2da606fe9be812881a7034c10d8349037e37d210dc6b918423b247658775043506fe0df81bd1d66195c6da46b99d961ae41a887210e322eccb5c87a092d70d64b7c82008d7303fc06982b104aa3b2c379830e81a73b2c069815702b638ac10dd6b91d8d034e069821b1be9034e0288d790082044c90f8bfb1afa08d4109804b0ce219ec6bd80d30d720b945a246b9812a06f46cb80e51c55034e02880410226487c046823500961ae46b8809501a606f47078d9712d638ac0c892388d733acc109804b0ce219ec6da82e50d7225ac9744d7b80a217442eb81d5037e072c6da929d1c56383c06f932f1b95) (ReplayFast.packedGroup 6 0x365c01b923893931bdc9d6494f80163754097872d0cf215544d780410bae17544a79194935f04bc33c872d0aaa248c1e28e2a9247002c6ea81ad03563a7c6cb832d1f463a3402880531bea39741a489909223174c2ea84e909da56c47614905856e521a479c8f3190e1354715812f120a3b142d88ec70b320c32482c4d51c5623cc64389050b5a3b1a482c00b0b963752479c4d51c5604bc2cc830d1d8e5bdc763800b1baa010433c872d0bae17542aa85ad142e465235cc1690caf108c2a145cb8846533a26ac12f078f1cb433c83c4825f002c6ea88f3078e3b2c35c812f0b96135464387e302391356765812f0b9617442e9855d0ab616b476384d50fc61fa43c98b031616195c58844d5825e3b2c3ed86b90b961c842e885d309aa2c24580890505f2192c76448f391e63b1435c812f0b9619e433489111d961f8c64384590aba2c3a479c12f0e32599448846b9825e17442e987731d961ae432586f10fca244235ccecb025e172c0058dd51d92248c76388c70eea3a3435c832f1c8652dc11e89af11e61f6c759800b1baa1b5437b82ad1cea38ac075815928de4a0413c827f056e365caa18db4935f002c6ea8ec912463b1c3ba8e8d02ce1dcc33886691d8a299c0058dd50eea3a340b38773041a16c4b268e2a924704bc76587db0b961c8449184231222241447949118b9619e433489109247002c6ea8773299d244622c881691e71dcc57f855d041904be0978eca841b17442e98d62825f04bc3b9820d0ffd23a6089921e841b083409780c90b9623a42ae8567023a186c33c85d10cd2174c38c950f0f821bc422c8cd319aa2ce439c9289248523a633c86690e3223a43e086f108b22a542ac8a8a91d319e4334881708b21bc4765420d825e172c2e885d31d920834474947f0ab62c0c30f8b0a91d317442e9855d0ad2359430f8d60902f33045f1420d9d9204bc2e5800b1baa19e42e886690ba608346cb8461102e0ab471581ab10de1564a3e486f8ba2174c55648179b2e002c6ea86710cd23b14ba786fd0eae530c71547578b5e06ac555420daa1e04bc3b98671041a57a49f296d4841b543caa18db5008e002c6ea820d1c1e19a438c87c10f923b2409786790ba6175422c8817095a1bdc2d383f71cea3b0c12080e1080e0cb474687571d8e13fc9ac8df51c560cd40a68195296e48e241dd4d7234d04be0978eca902f19e433496be89ab321c2ad855d162504be09784d50fde04742e544d5adf6172a097c12f0ffe3b2a097cecb025e1354064477786ce0d3453c44d58ba2174c54a8a99152e2a6c35a92430d0e18744988ec911e25cbc7c287930db207bc76385b11c5504be0978ec90b9617442e9855d1902320c30e8c84825f3b2c7c2972f286e19c433c85d10ba61e4c3ca8ec71d1a056c3bb8ec5081e205c73a91df08364e847618e2b0b6204bc6da848729fd04be76280ed025e002c6ea8d711076383c26a819304763a7cb938e42902f3b142e585d30baa08fc07788171b6a20ec26a804d00923b0c4378df4907719e433480371b2e206622c9578902f3b14077823f0016375433886790ba2175c05f804709aa00dca5b8d972c2227247d18ec3090e57bc707846702e626ba3bbc15b1f0a5cbca1b800b1baa01042e885d3084a46e48cd810d0982193c7618e7508f6094402684051b6a52dc07084d589aa204a3abc5d10ba61dcc3ba8ec90e771bc432546578c3a3b222e5c00b1baa195c573873b2a1e172c71581950356383c1068d968e77195c73747078ae615d46684657987e002c6ea950f0b9638ac32b8d97041a383c0ca8a928caf172c71581ab1525172e334800b1baa19e40b281bb03de383c07c810125ca365cba7819f15510f1e71582ad82ca4d8210dc04f1ae1058676180d38ba61754b2940a98a525bdc296400b8152002c06981a71c55034e06981611b2e03e4054800b0cf219a447484591af9034e0698e75038e3acc0b08d9701f219c433d85d30bae07bc042815f045237d472e82dd24e10586054800b032e068c7078e2b03720584054800b01a6065c70781a31c56086c72e8e751d1a19c433d8eb305ba0acc1a28b44843719c433d85d30bae06e40db82e10459034e054800b02c23a342e985d70436365c0d180d31c55086e0b08e8d0ba6175c10d80d381a6349c72e421b8152002c7159497034a5b4474f412f8096011c10d40a982c23a34093823f047639d464a8e428017002c76281611d1a054c0548df5021204a441c812f10c20ab2097c10900923b140b08e8d02a600e42e985d5106620e441f923707fe52d42018ec307f213a409d834914723972054c161024e1cbc38c80a9067d043e2eb85d5007e1c1a054c00b1d8a35e401c810f02c23a340a983c71b6a011c4088ead025e20e402881270ce219ec2e886690bae17540218c951cea04a4083800f021600d470780971b2e02a413c961123ba3b2437e8e5d05be1b5c15a8a76878f04bc41c81611d1a54d40e48e0e825f002c7628861025e0ab607780e3162a39d410dcdb51cba080612382c72451075637e86d7193d04be01c800b1d8a043c0b08e8d02a648dc0258e5d02c2049c39785d30e32468c19f410f87fe103c2018c9d1d8d002e0b08e8d02a6049c39785d30e32002c707810b067e04a464a88331cea3a8c0878db52346552472e410f8016383c08581611d1a)))) (q (q (ReplayFast.packedGroup 6 0x142ca628b1726c63792052ce330822387411e8e1f009600ec4a5881310d602940f9867b04a6478420a8e2d278652bc158832d284e0c1a4a5d5831c62053ca7a40af9c6638bc2088dc71296362c07480af12ce054c0aa8e232d9a38c24b3c3dd1c3a080470f804b1c6608f401d80450ba217544088ead12ce380c58295b492cf080470f804f0bae175404e9503006a379408393d3069a073c71340af9c5e252c6c580e91b8e38cc20883dd1c3a08f402780450ce219ec33494f70dfa5d1c154896714f2540c6f281b1029217442ea8b05015d29e66c5919d14e5252e6e38a7902aa252a53cce2f07ba29e40778ac31c412afe396872f0e322afa561c04f0baa175c0228095006a1cb4397871903ae2afe608812494f355e471983dd1c3a08f401d8e2f082229e491b88cb0f4e22d422195831b8e10442e885d31c6216ac270849d1a3e14ba53cc5d1009a142c716494bab0638c2458ce231c661c8438c85170eea1e844a543dd9c6622c47118243290638bc20887210ba2175c2ea87192b0638c43d0815b0eea252c64a932f2e4e5d4410d8d8b1c4a09e41ee850b1c0603a42218e2d033a0134057494b8ce219a4a7b86fd193d22c6a4185d10bae093c197821106563894ac18e311b8e38cc33886790ba219a42eb94af09c206cc22f8ad1265e4de20eac12f03aa38d21f0c25723c106f61ec86790cd20404a1041b78bae17540278095006a1cb439781bd036e0492106c20d190d07560e28dbe825f002c33885d10ba6175409781d508ca47d41f0944f07ba56ccac1841d1162252c2df941125362bfa4a5c00b2742513a458cedb08ce3b4a43cc14910f1126e0b2894a87c3174c23291f51c5a119c58741d5825e002c0ea83e11a5e38b21f0c00b290617442ea800b2b6602fc33886790ba219a42e983e102ca34bc2438ed3157e2af430e861f15822b0c37c8a790df90f8605f86710cf234bc2438ed307c203e433885d10cd2174c5868abf157a187430f8ac1158622c437c43e1817e34bc6eb80391da619e4338848707c2038c02385d10baa30841ec841f1da2055420885d10ba62afc55e861d0c424e842d4849a9843366401c83e1082219e433880bf090e038c02385d10ba6110c1699583157e2af44108ed10c4205543d343e18ba2142c76741d5825e02fc00580450e4219c433c85d10cd2174c38c83e103aa2c3c42e9483090e3b6cac18abf157a251c30e861f15822b0c37c87a10fea1bf49d0890a97c70524b5d4b098ba2174c5844b15880a4dea587d4831c5d2c2637a91de94f303fc458c7f503dd0756097867907c219c405f8489090e2a32097c00b0cf21cb409781d51c062ab44898e2f01c61554ac18e310b56103c53c8443161238b4233849911623a8c2894b0981c6174c8fa84650fab12643ea88b094f3244c71780bf0ce219e42e885d507b2020c20a80bd090e38b4a878a78955b380c0cf8d8a83ab002c0ea8aac96033b9cb958edc95cf01c40f74aadae46513a53cc46714f1252e2de936083ab002c2e981d523ea16848d541d5801604bc489894b03aa3b3a4a5c12f1296002a553c6b50e05252e07c894b0b724a5253bd18711d5252e4a580f9295e110c53b80e30806070458681ef0b52126445a88b110863a8c289954b1c2a378c007953894f329e46598569195929e62b3857d19e9252e4a58a779226384c0cd8dd902ca52ec533c5bf1db9252e2e9846523ea119c0eace110342066c7508dd702ca513cac18ed112261c8433886690e3210847698133065a00a43d08e8f016a1dd40ea8e7692470d1cac449138ba2175420e973c8b87170c9ac491180a2046c087412f8016520c0dd800b2b0604ba0b0c7930c9504be05f800b0ce219e42e8812f0a16121a097ce2f1c6204bc00587210e5a17442e9871923ea38b42338161021e046c28a8de509da33bc678885d1c662c5c30f8cf30fa21e8242ec5d10baa56ca0b0c1610a4b371c0d88d8a82c3002c08a810c825f38bc71880bf0ce219e40288055135e3794243885d1c590436a2780870265002e097800b0b6e3b2a005c12f00163754488810d022a383c0b0819512450586763800b1baa53146fa891102c2043408a8e0f020e00a4489812f0a4a248e2de8e2a82c313a427681608a4b053c09785a90ba604e493e884901b603ac07288cd1cea365c29680b70ee612bc9a18a76821b1cb40058dd5298a24444898df51d8e04bc2d48679278e04cc715808728be034c76184ed021a383c2aa8111032a2b649a9855f0ac22a9c57285bb2cad0436763800b1baa53146fa89110266021ca2f80d31d8613b40b38e8d021a4f1c7158913029e012409785a90436248c6da8ac71296037c29249119d8e002c6ea94c51bea053c09785a90cf219a4762845914ce38ac0768911022a086c4918f8d1b6a078c6cb974f26ba214a488cec50e5a299c71580ed025e1724334867908b2002c6ea94c51bea3b1c2d48e0f0aaa065472b927d0fe21fcc4888a7795fe3b22533c6690cf21164097800b1baa1c647d48e570b7e1f024d7c7210e5a014402a851492df351c6b28d2d0aae354a4a7c34d12dd23ce02792f489ab108c29e412f935e23cc097800b1baa19e439685d30aaa086c6da804709aa38ac06f894f0b5a3b1c765944d039a1e4c3cb8ec31bea3b24746814b080e090c5338fa300a625542fc8e5c94cf) (q (ReplayFast.packedGroup 6 0x2b342a588f49587075c6f541618ba2174c0b0473b8ba2174c39d41618de2058251ad44d1da5252e6998d8e9227100c91b400b880e48da002c00b2b06001246cc5d10bae5264997897e90bf1f44a4c485d9dc208f4724458390223ab409fc1912b1904363e88b0e800b002ca41800480cf17442e980670f9d02961208239047e392c1978e9480cf5d043274005801617442ea8669000a19e4b904005814a002c39785d10bae1c64489800501da03ac4b38e79012a4cbc05a8ea5035a21741a089132a86543c10086790e5a17442e9821b0aaa142c5e38ac6800b0294005891328ae17442e9885f11b20014a578443289e142c03a8067021a3b8476d8ed31bba1384567813f0d5a0f9448884991c2e22d441b93ba827f1384a94952b020e043c70b410d80ce1744005872d000a142ca2794af014a244c42f945703be19e42e98a350aaa04fc09a8ac30b92252c55e8ac70c3e187456c8d290192490c3ac892f118204342c184c709e92b6656887f515a5160e2c187f515de15845894ac796162b3c2b08aea821b515c39686790aaa0434561c5d10cd2174c38c8af128fe2be4b6d9234821b515c0ef858d02192af656692791605252e38c87f127f62bfa086c5c90ba22b74086861f0fe22b8a09fc72d0cf20294005891310be0014a578719289e17442858067146a1554044807529c6515c02287210ce21cbc33485d30bae17540928515006a025405884870422252c5618ac715b204fc4588adb157a1f0256cc72d0cf21554052945703be174c38c8af515d617242b08b0b157b1fc49fd8c68827f02942e883e5157a188409f4ac7958e2b3c1f28ab695873b446eb8df709c2546251ac08300ea1cb4a2b81df0e4217442e98911021e3e9428a9471020e543c0868a351da23b3c6eb84e1159e2b343109546946b020c7d2950f29c6236433885d10cd2175c51a86fd265e0bf44a58ac3281528d62e885d315a248d454c858387ca28d430e8b03157a15842c18ae8946b2c4456085832c3504362e885d3158e22c456f8add15b6187430f85c915c21fd4571406780160014a27808300ea1744285885f122602940228fb300ce06540d38dc480cf222ca71872d11b2515c39085d10ba624447d2851528e2543c56c810d0af635046a18a350c42187c0334ad99116069c6e14925834e3762445c1a71bb5043639085d10ba61c646818d0128c6341c67f861d0f361fd46824005961a4dbc08680a5065a00140dec19519390016334810d065e002c489885f11b20294a2b8671000a1bf444581bd298a30420dec6710cd2002c48986fd065a1c643e4832f0e5a19e42aa80a515b224944bf81bd2a860bf4a4e859115e106f66d481bd1b552496129945a9117094c2e985d71c2e38547028159047a06f41148e06837b00ec0de4005821a0cbc005891310be236405294570ba6175c0028e171c2a381457f8159007608f41af82291c0e06f6025940a800b0434196832f161a002c489885f11b20294a2b80450cf617442e985d7037a2bfc91a835f045225fc44588e91822513c285808328e2247c18782b103c6214442a881b0f4e00ec0028e45278638e2474c05111d1222e4bf800b122602940148095293e222c608858d0289222e46c80a515b236a401d940a837b002c48988d9014a01142eb85d51dc224940ac805102262b6401a80951b790436005891310be23640529457008a1c842e885d30bae175438c87a1160a06f40868c6915fe01440898e17006a02546de8a7915b20ac49978e7d1116523a086c00b122619c439785d10cd2175c38c810c837b217c00589130ce21cbc2e886690bae1c640de810d8dfa4cbc086833a837b02940ca80a50e42217c38c87a10016244c70b8e13037a06b464f8e0d0dae3824086c0b50052043264ec1ad1c1931a6a518aff124b029400585d31bfa249493e84e923552c36586800a984303ac0728d90982305640a58dfa961f01340258e5e960b0564572c1571d252b6602380a50016174c53c81e30562214442b8ea3268e11948fa8ac3246e00ec72385131c892b0e117922912fd29e6b0c951092cf03b4a7c494b807200ec6e449259c2e3b6c6fe96090d5b3b84a868ed28b8f394c3568e8883ab171c37b8800837b385470b87751c15029600581d5037a02921eec347023d06f60de8b0d07b922c6572857b0ac22b620dec5d10baa020c0de485f90ba002a1eec5bf03dd04be0889352814b0754097800b0ba217546d395b3014902be2e885d312490296a418e3307ba387411e803b009e01142e985d71c5e104405795831c62029471094f7116203bc4a5885f277a3794089921f012a5d1ca1993311c3d252e07788b52b0638c42d5849d08861124abc8d8a814b02bcac18e311c5e38cc02780450e42174c2eb85d50e32080470f80a501d2362c04a8035022637944a58e230f421dd41a48bdf2e6e2c5a4a5c0af009e17542eb80451c5e02940748d8b012a00d40898de52b0638c410080f50e421cb42e9825323c210547168b170a2a13b463440a587ba38741008e1f01ea02bcac18e31043638cc7178411047a00ec02780450cf61cbc2eb85d5014a362c04a8035020e044c6f2814f27a60d341a48e271c460b2c1298167065a5284a4e830f07061fa499340a59c3e012c7198e2f0822387411e803b1296204c43580a51c46387c719823d0ba2) (ReplayFast.packedGroup 6 0x13541aa80d30596037400e80db000a0f0c2e885d31126070c00a8d330b8e37946d38e311c66387c58b8e2d069a13b47138d3d28ee073c197919d15bd00560e183690596037400e80db002a08049d28da6802b070c44c889309aa0d54069801d00c2019403180db000a07542e38e311c3e2c5c71683b309da0fac9c188ab002a54ba2e3c89302d6171c94d94a08b8f094c338867b0dee52fc18741d58596037400e8de5038a36920e1c899112613541aa80d306d20b2c06e801d0e42174c38c87a11a66070c40d81d51bf637f46f685ff0b8d206e39087190f42206c71141d583aa0ab46b9481b8ba638c47198b170b8f1dd45ef41d5aea2543c699872111261c643d0835501a6174c0ea8b0717be2f2c99f84ed038a36da0e1cd330e42224c38c87a106aa034c15e81c30b8e5d44a8781d51bfe0d2473345c78e421c643d085d10ba6171c6fd8dfd0bfe206c49145c78e421c643d088c51145070e6998daf0386171a462c005078617441a48e5f1cca58ec27687751a7d0d56390872d06aa1452451ce930692398a44cc2cb01ba03a400e8e2f038a36e226ac2cb01d2135476e80e9003a38bc07396b91cf1135606d8369252a135240dc00507861774b1d92610692379a294c47b272d135621183690596039c06e801d01b6369c710847b09821bdc71a436985960da42da80e9003a38bc2e28edc86d30b2c074801d0e421cb41b485150b12206c5338e2e86d30b2c00e836909aa226445185290b7a3792451c5bd1c61226600283c30eef19e433484608a5316a407380dd003a018403280050ba2174c2de8da71c4238b44498201076613b458b83eb198e34f445183c9118a14a226ac369059603a400283c30cf219a422e8df91d9e3b642768ed9000a112c26f8cb486d30b2c06e80e90ba6175406983fd090a36e2165c2cb1b3200746c5944d038a360c0718d9b01a60d5620b945e859700746c582cb038a360a165c2cb003a362c06d80e301c2366c6c885bd03de1cbc38c816b11310b2e6c3801d1b1605941aa84e909da36742dc82cb1b06038c26a8d9a86ab0d546cd80e30596360a1aac01d1b1600141d98d8700c201941658d8301c236444498d9f037636240888139108a22a41f585f912950b2e00e81c51b150076032800501ca037c1b4801d295a360c44982011b3e363c1aa8d99076617e43bb8d8703a2362408882cb11ce0fac9da947491cf0d546cc84e909da36742da842310c305a429e42cb803a03943bb8d8700ca52b406f8d8306d208046c788931b3e0d546cc85f9059600141d9804f01b61cbc38c8d8510c213b46ce8423183e226664a833e90c3226447542cb800a17442e980430596295a3bbc01d01ca037c0eb8d82859717746c6401d86d203b400e896704023984165886103ae1dda430c5d70ba24cbc723933104f24dd23bbc0ed003a37e41b48967040239844c98ea50cf61cbc70983830326076c3bb8eb6859703b400e836912ce0804730804f007e025490f81071326018406d867b0e5e216c430883911ce37e43188eb70596073c06c85a507064c9a473c03f122223a4a5981291bb118c6030834d278100761b48d3301be007447385fd1b6e00141b488931b7a175c2e8932f1b52177403280630e42174c38c8dab0bf22b0c5638d6d0c621e6c47686f7234a514c13c8202958f094c2eb85d1265e1cbc38c87731b7e1bdc47c9340958736ec6de87210ba2174c38c87a11b5e248e3ba8d6c91cf037c00e85fd1b6e00141b488931b7a175c2e8932f1b52177401f80db0ba6108ca858da51a6636ac2fc8a59183e36bc1a48bda8bfb11cc40d435588ee206a00ec1d1003905d63ae831306a90076027803f012a487c1b482011126175c2e8932f00ae036c397801d08f6036415888e70bfa206c0eb8107000a19e439685d31bc6379c6f48df70bfe07cc1d993c317e615540ba88649037174c2ea90fe8bfb0da404a80db08f6036416582b1003a013c01f921f020e080444985d70ba24cbc03080631bfa399470b8e4b1d7a23a46ee818f1dce1bdc09488331072206c430878d266217f413c945282eb001401e85d10ba607cc2ee880502ea353a449c4251611007604a80db003a11ec06c43a587660f9a00ec5d706d217449978095009e00fc90f872d0e5e04d4092820100c60ac4165801d108e0e944358e071c0a224c3c6401d820e0da4100804f00c2036ca3a813709d2034c00e834d06923ad4744953904a6059c6898eba803b041c72c8e5f068e54e47298e6304a600721d2c19506d20b2c1588095016a013c01f921f020e08042eb85d1265e01940318005108e210441f886b109a218c42883a51126396472a836703ca05ec0bb85590aae004c1e548938bae1744997803f00c6036c1a683491c823a240f982531cd2059c10e808b1d7a105c2fc8eb4874b224c4358923074a39043c68e58924739543c68e3e874b0d9c1d244b7ac3a04da1b4c0eb096e03b473c847b01d603b473c800506d2137c73d842309ca37340b48c21096e013c06d8ac3007e025490f81070ce219ec06c85b503b613042a28e7105ba5bf43b987d11cfa248c735436981d6308425b804f150a03b41b48e78950b069c0ca8dcd1f4638221b4cd7f0cf21cb433d872f0ba607440ed847b1c120e147388acf2a862adc542950f0d6e0da41b38ac70aaa2b22563cad50ba2))) (q (ReplayFast.packedGroup 6 0x114b2185f30d0a56f2402c449222d1f0e49f856f138d0b9e3e1838705cd1f0e2fe88050d7a21943e1839313525a344c74805900a0b9e17387c313cd1cd634d87430e692016173880513cd219617389e6900b0e1c2fe86bd072e0e4c4af825f112225723e1c69b0662580c39ac7ef0f850f1e1c0807700f60e5c18795fe85cf49ac39a83c7118a0b9c40289b105d621944c6480585ce23149358735070220144b842e787020b9c4be857b12710b9e46283c70d120b9c4c68899071a24ea173d26b0e6a0f1c357803f00860e8c432956305ce0e1c1528960918b49ac1e386d5118a239c4b047358e6a1cfc39e85f51431239e1e385fd05d6263c432d26b078e1a24357803f008a48c44328930918b0e0403b803f008601ec3558269061e0aa244cc3a111312016402896c916748c44c748ab8746263a451c6c12aed226612f93208e0b0e2c38243c7878e0e1232dc2b71dd50f1e1e389da8bfb0e044ba43c7914615dc4df843324e90ea634e8ccc87030f1c1d4865b0bfa285413283850702263c4ed89a913ce50749068898878f196c1cb83c69133226401f8043133215dc1c39427137d196e1c2838112c2263c44c865b13ce20144d483152c6e228e2b089cc900b1d748ff465b92c20ea424089a90cb60e2449f465b8752263c24089a906260e041cf838511321d744b0865b2d1a484c26486af0d76272c40289db1252270244cc7410e7e274c1f089e6900b0e0435a8385148220144fd857912a517d602180450d4617d2434c6af0db5171e34d85c690cb23c4aed86dc90b701245f148058d4e00fc022880490370f844e94805886611821d4c9e1070a20141d44819809248b2402c31516e91ee68bc96848e93188c52b46319486189451e45ff8bfe11821c0c38113da01e403b807b00fa271c2c98765221a1f8c4e7856d13cd029e1e480a71ea117fe21784c089030e4c77244419e0e3fc40c88fde870327841c08385075326a43a9898e870b01e403b807b00fa271a1c0c07900ee01ec03e89c7070215ec49f43818bfe1b3c1d4826f00ee00fc00d8021008a01f43188381070a48ac39789e70fca1f9c3df87492cb60b84240859f0982116c220474980ee01ec3f28395062118c613785ff07521d244f38631072a0f1a3a4c6cf00f201dc03d807d24b24682350c68f0d2a2592318c6cf00ee01ec3f2831103a20b822ffc9a52d6229aa2fec3911dc9171e3f796ce89ab1234b7843e18e921a821e3c2650d52536a1b4c053009e1a0433a82e485a70b4c23388b2802f177400b95a0859703dc1654367882a5a8218ec17f063a5702165c41708ee12f20f5c037008e50ea0e1c0850102045a0dbd1f926060892092c0e303d50306198956480c3052ca4240579376078200cd7091595005603081c3003a00646f28015007e036c3908719274a07bc94a8087010a05947c287cf00ce06dc3cf86f300ad018600c8015000a0f0c33c86690182070c00e80191bca036c94a80191bfa070c00e8de5002a018406d80050e421c646fd835509be034c15e8df72a1e04949f28fa50f42110c6f194a9055a54ec6e141c3803a00646f28015000a0f0c33c86690b7a03066fc80e31032369200cc019018216f400a82cb01b6469c01481c3003217442eb93c703de02141088d728597543c00c82bd878e075661f811d823a39ba0e1c019018216f406d93a4824b19a438c8d2b2749030600c801501b600141e186790e5a19a422c931f26ce543c2aa8e5680af532c6d680e31cf1006600a801d0ba2175c1b38e030222006471780e301de369c7109543265e09e41654019803a0d9c701811103aa005406d86790e5a1cbc00c8025005204948d385550182015c21283e1003a00540ea83671c06044400c872d01b600a48d386790aaa030470e80571472387c13c8061057a4f0442d933080af007400283c32522015a060c7b9053a38940d08e350b762bc202bc72d0cf215542e880570af615a468640578f72174455e4019803a380c00a85d10bae070c6d380e10126388499788931c3a34cc2fe8005003a38b41d98e3300ae018c01e8e1f162e07cc00c8805115a2194aa280c104390d9e00a801d000a0f0c2e885d30bae0d9c7178369021e070c02980551b4e0384710932f11264a4458b8a5886d300741b38e2f002a17442eb811503a2369c0708e21265e00146e384e507861744b6888931c4a4a440d98acc86cf005400e85d10bae0da20eac015003a17442eb81d506ce38bc1b4c0e301de369c71081c304364cbc55f4367802a036c0ea8fa52a1e007400283c30e5e174438c8367022a371c27283691a4a2b540d98e25053a4a4448e833e86cf00742e9810f038601d4029805514ca369c58b80e1161238820eac015003a018403180db000a0f0c2e886690bae1c64701811106ce13540e18da701c2388499788931c3a4a440ea950f0f921f0437b88f906120c4415882471c3e0af409b88690f19075644985fd03a9135600a80db0cf21cb401491a72a1e1554b734369800a38c41aa84df01a634242768e2c86cf007470180150cf61cbc71780e301de369c71082012a86264c70f950f1c4a0e0c0ed8e27069a0d9c5cf42cb803a38741008e1f2662216c31881db1c4d07562e885d30bae35bc0ee890d162d070e01f85d70baa23ca00ac2cb002a039c06e8dad003a071471040159132) (q (ReplayFast.packedGroup 6 0x4bf24d4c01b2329269600d92a29343006ca01499f80365852255c01b095512d600d84b4886f006c21b499d80364cb24cdc01b183d264e00d919a931f006c7d9498d80363f224c4c01b281d260600d940c92fb006c952497b803626724bac01b1c9d242e00d890a92e3006c8ba496d803646324b4c01b22ed259e00d922492cb006c8e34961803647224adc01b236d00d600d80348117006c045480592b6112c402495b9ea611147a842818aca2a4a10cc21912b509f6140827d1e85257e7b0827f21b925765a483a307422e724adc80f24164ca24abc01b0846495a4a9c14d026d2236026888c80c304440304017847a005a4a5c04d162923d650880048eaf11243ab47a98f5223d249fd63f182924ee357919092731a7ca6948f38d8a23ca3a5c3310e95134eac184d28e531ca406049378f6e4b52092c0470249019e21280668e0f1574383478d8ada5a52006c14900190e9620083a48877063c5b8407b887601ea020c419008108c6118878c9253037ca8849278d5e2dda491c33125b92476198910e86770cc419d434186620d0219ec33106791c5638b87190e361c54aa8491386624ac21b8c7af06e1243613295d491fb19d49cf48f3885e4fc245ec69d117923b63d6962091c71ce4471474d8e9a57f2474c03d2aad231602994fc82530cc4a02401f8036109c12a8e4e801b04240944009888e003441080ab0012004c00f48b3877256ca455c29326e92236076891290cb111c09f418b8036062c92048278aea255240dc7430f912056272810902924f223e1c7150e3614523ddc39314651e2e3b485148ed705a4a67876b0ed214f23b5c169271d1d561cc837b067f0cc419f4749946e02a2384c63f1bc11b2600d958a8b0700dc2c146bd81be29e21f3c82d1152031400983e68d43054c1ab4655876610041e744d382d2107c2a2853d0f221e143cc9551065e134c157464f82da16e42a2853d0f0a13dcaa84631a7ca02dc14d954e8bf717ec40a846a8bfb006c8cd86f50c9917d606b86d1074e4aca2c5c77f0f16179226ac423139104fe072813e87f310242089160818305a406043c78d0e1d5428f9232875300b4018818c870b03dc9c0438188160f2a15dd33114c2552212cc6ab04d602c415440d5834a53c2053c93d247101f60a7813880f709c406a80a280f312542468c0680ef006c0458c1f04aa1e72022c01b0206466c60f879c80871a6432187448083140c49b803107f100fe0cb953480430d1ca77401f807a111c20492b88037007c12c838100360ea44f68975131e0c4c1ce803f06a2494c4eb85a5004100fe00d838112ea263c053801f0082010c19c8387249e289200dc01b1351007e00d801f13720cc42fa89ad014d007e022801f25b6274a00fc043008a007c9db89d2803f25841e380a707160aec053838b0bfa0e0400f807b044a135447e807700f20e745129255124e1eec39b803f14b501e64cd8699133d01de198825900f201dc03d807d0daa1acc17586db118a186c52f8a5b0c260e1226ac0a71112202c51287bb0e6e268215dc01b0662010c02289d30be61a6431c82bb13b5129e2c98800878f029c02180450d0a4edc35040218702007c010807d078e55ba01fc043008a0cc42f9861b276e1a6405387090e6e209c64f888d0c7249444cf928714c5006e12c89ed06620104021918b07220c541c08b7500360eac93f8975094e258200dc31516ea01ec1c0801f044a0cc4020804323160e44ba18077007e006c03e85a50756036493f8593287e13044e789751382276c49f849109923d4c0d190a689933dfc80282b92021129e17589da87530ea44ed40a7814e279a1d4c0a713ce47ec05383a9137d12068888f570506435a15dc38112ea258417582ba87c3068c0c78f1e878f168c1fa42bb870225d44eb89a9131e097c15d438590ca1d22053c07b00f2029c03b807d0f86273a053c3850fe2029c34d96ce814f206c1c287f12b2e0f8412c8077004201ec03e80a7145227cc50f87650b1e120450184bd143a0fdc327848d0c3a4c2c8b683e51425029e12c8381078e2624534881b070a565c50087f10e8601dc03d87c10d5225a418582eb014e256a1e3c3852b2e0e042c2858f094e0f1c4bd855f1301129e4f8855f140d0f1e03d83e100fa0e142c287650902193c03b95970b1e12f440d80450d7e0f1c4fb8a4314820f2426a44818b1e0e0400f802100fa1b2424043c789920e143b2881b0fe2565c3a183e100f601f4327879b2616145c2af89fd13ea129c4fd438590360e144ab825914d6161452385631441029e01f8045014d0e161c2825913da0f1cb2b858b079226fa2c5c3c700f622ac03e83e10caa595c2c28079008a162c2a086bd0c621dac51646bd80fa01e42a086bd0a36157c4fa46bd80f601f41f08655008a459c35e886491570cc4b3248658c4a187c531476b8a36459a35ec381003e008403e858f0d921dac240c58b07ea4aea1e3c2590fce27b2173c25f22f909662fe88ab0bfa0b9c43283c713b60e0403b807b061e1af43e5803f008609644b082eb090226a44c783af2d1a491486a42598bfa0b9c432838100ee01ec18786bd007e010c35495ff24460aa41c389a904b222444c743c793c222cc49888f105ce21941f085fd0d7a276c4e986870c4a1b6c17583c712c122ce45985fc91cf065c83d48c58086) (ReplayFast.packedGroup 6 0x4484005911a982b429c85590350822216a608c15702963f42603c211067d2ffe02780f101152ff62d7915897c74d249a28faa97bf16b488f4253849a094c19f4bdd81ca037c7784bdb8b5e448a2b2cc2f0aca31ca2ffc5ff09852c8e335867d08bd27d64fa8b22943f25e4175896285e308fc178814d143d2f2e11f8b9e82ab05440aa4b9f82a64f2c1ae4b6b891a310a5b4c23f05e34bec1784b47a0322d1c7ea4a038daa2da45018b6a973b03847ce4b9b97362c8c2468b2497371b5417589f5091a2d6a5c7c055082a022a5c5c15103c12dde0238f8896eb03840738eec96e303ac5b8415582aa052481d4ad7818a3a8c56b4b73829605647eb4b7181c23e825a8c5d70cd21cbc97b833e914b22940a2400b809a002a5a4cb2d05d62d8a5a3cfe31396409258ac2b3056e3df24e5c11113952c4e3b08b66961f3fec42d903c961b1a74b624b0b82a2063c8f893ba961320fc29e84e911d5031e475931d018d150e20c850302c6150a583c03d25712c160b6959095ff05b457cc0f303dd2bc63d986730cd61ec43fd87fd0f261bf2577d6b90df92bae334867908b920c6233851310620e92571c0e910121e9c75188212b0a122c055432986620ca43994293852657da570cae115c6090411990f095c72b84872823722012b8611a8243047e43a2061c1e11dd2030a32ad39d0ca92b7e0b189b090ff0b1c123822490fb08ec1a3952710fa21fc41f91a529ce04da56ec149068e008456cd51f06ad221e22081a9110d0e8e5ea83a317152b560cc819d1df911065ee844080230ad40084ac9a3324a52563cef11efe065c7c94ac389ca112c0d88aa48577402c80990031e1e3e0c7f1827f05752afe55f8449088a3db2560c7e30eca1d0c3e0866715792afe8b2844b1ee52af60e387e0956b3eb4233911c92bf08ec11f90d6890312047a2895e94f327f45008a8a91cf239c7ab4a6b951615645494753862a2a0453587250ea629e42c9910d0fc62a0e54a8a7d951e15b454f4a7994f60e7453a475394f62a743a98a8e94d729ec1cf8aa08e230634388803494d306d47a0493783363ff21b5c38b04ba1a54b19836a854f0a9c49b46198ece1862533c967242d1b260b581010d911c1612e87048f5310b435887a894c70cc4b31489184ba0e2c4484a61a5de48c2296c14f09da14b24e4c04f13910f1e088840f025e5bdc1e34a5f8cf219c424343e988ce144c41883e8813b027404f82e094b700e4a554a5781fa1074ac94a0f82b2283a210c1030dea109425e434383ea0d0c02984210bda477414289672ab5291e27681090c19290e0b6853c94830cc496b4a3d8da25b5a3c3c6d10f0d28de7f0906703463c8a518c1fb045128b653e8ab5073e2a0a514d0c308963cea512cf9d21320ad48534a218cd21f0250fc15302ae3f3250ec1dd01ae169a50cc19703223fca50ac40f0a5d284e07a808a9423039c07580e11e76071477a4a078a2a1684b1c4a059e2a4f9481649778c3a33523c3c0d7250509f613e897686e70dcc79a90b7035e3fca1b9c373034a1e1a501cb8b091a2dca500c49509162b024fecaf71556123455d428385061774597407980f22ffc2488bfc937341ec84486d7211925de86d827f1ebd25ce7e388731ee524ee49d8c1d17b20e745c7493b92762d441d18b9a92770e841cf8b46869f1d741a748e5856a4a02450d5672ad20632417c089010a14f2406c331062a0e4c869437386e640723f3c31704210dbe12f83a106dd1ee621e89b88ef31d0c3f191e886db0db4a0e45e38fe6505a0ffc739114223942f1877903fe0d4419d47879fe606a47844637810e4b7a2c7d1dd0b1e468a2f0c25104ae0cfa2c7c6372311099e13282668b0b03940c880608a37553c3c344938b5a05641f743c7829e14b4502807c858b03a4ada427b8c4a1a1c39c85cd12ee25cc2c786b10b0a2d9c3d58751078e2d84216966f12622354162882f11e219940ad85e10bc65234434840b047209ec24991bc878f2d742c28b67078e160428d4585878e1f9c2c289fd16c1163e1e38b5b0f72163c5b347b996b60f1c3128b5d127616245af43c796c628045ad880d078e23ec3dc8b6694032d8c5008a0316c128062ca859b16be2d9c28f88d4878f2d8c1e38b5f16ba28042cb8b6094072d74500c55716c527f64fe965716b127f62af8b5c8a372d7c28d88d48ec3342c3b08b4493f7563c22393b093ef04440bc49f5986a0bac5ac474591a6235c352d25506e112de3528744802308cc9d3882b0186003c00884b693e705a4ac8413d868e04f24f8c3a1263127b620b847723d918663a1863d1d32506c30c91e30f36108c0b7804493cf1ec4360869b0d05279621284c28c0f181c8d149e185d6579a3d6c7ad2c59277e21883c093b70d2403049d7817602f4014930893a71df406049cf8eca1e7a4e2c643144526f620e84bc927b26f44e2857b127926f64f289df138a565c4de85791279246e3b2910c89eb246c90592aa869723042639631069613d210cc3a30431273601981f708ae0f624e5c14d068e254ca8f91c4915f04440bb4817845608b4044803307ed11ae3af83e50d6e10b426788af08d51c1e40b87071a95006e00d8d749393006c68949c78036540a153c01b054d270600d8eae937f006c93649bb80365bf24dcc01b26a126c600d8a3091bf006c46f49ad8036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5453685510316298a283c9d12815028e21a80a287ab16dc18687e30f121e4c36a91992e2e1f6c16787b3188e0f540b489f313a604cc2838aea87ab0f54aa19199252a1b54b8b93bf2c5e11061cc844115050f568cc92950daa20bc18897170a2e167c0ee816315be14f43088a83083e0f5455187eb199a58bc3d44c478b6e35fa622c3152d85308615b9156966306b46bd4a8d834206d478d4a31a34628c2533d0c903563dc24a0cd2b0356069c78143e19afa0f840c88f02910f19a433c84588f53311430e8bf31662311c64d87a918ed1f9e3f3833c8fd7578436b8aa288d72a645498a8d08d62a423f3c7e7067118a6b828805155112de53782eb14e90b3e1678d8c877f18a462f42cf859e250405987b30fd620bc1df89f326b6274c33c8d2e877f0efc3f587e30daa30821dfc4b70fb61b5416789410f2e1df43c487eb105e296c3ec8a6701664a543f187930f661c1c1df8611110e2b7c9808cd12c9d299e0e88a670cf6516ca6c82e52405299e35587b314021794a148a66877f1c1c1df8cd12cb207521dfc0b3252a1b54b8b8a5b105e0efa383c72f06790efe36a87b30e0e0a2490182e51a66358c114930123820efc399470795061c1c6c88c151b27066c8344d91950602c43d994b306720a342188d8f933a0cf24a0c9411b1b16dc18649418fd646644a081690fb60b3c94a936f298a572a2b8c571185e5a8c61445718ae232242bb8c548ae315ac2b88c5e94b701d4038853c92830b3c3f59199016e026c3cb84b70f661f64462c33d06721cbc146401186920042053c941014d0b3e25b86d50b6e1f6c3ec830d105e1e5c3f18a5b0cd21cbc33d86792b06354c462833d02d2255c22e816923324a549b78d7524820b3a52dc5b7061a1ecc4e985b7061a12dc3f19199252a194e6088a82896f1b5425b85d30ca6296cac186790b6e466418687971b1e36340b481330052351a6c7c5b72a1e108c9d4859b03a9363614e8d728ca71e4c3294a5b896e560c33c86690b6e296c0b4853d08461174ab5950f1b0f49045364a5b896e543cac186790cd2296ca8581cd08ba361252dc4b70ba61754b7194710b6e20bc186879728b646643ed95830cf21cbc33486d5252a1184a9e94b514b6353e148833e94b7054c00a8005007a19c433d827929320b74a7b8391246e4bc46a78a5b107200346c34d85a482395a25bc5b7096d2dde0248b769a0f0fe4692940a911b305444684e5218a429436b90c299e70c5c19f48a5807a00dc6794653884e194c0428540896f4664186877d0f12229425b828f0546341c9b34d83883e0ee41574d078f6617943ec8a010d0656ac1bd95d68c274afc3098610914b1f6418687b3114a1f6c8cc84b7051e1ecc1518683061a4a543c9829d052e20bc3be8797110e341c16e80c1146328c419f4d0799a20772452c163114912de3ec84b723321b546bf86ab1a0d0efe01783be9a0f341c22d4d8185323b026bfc30d0fc630fe2cf8a6c910f4afc61f44b7861a1e4c3c4841f0f6612dc44382af08621b548cc8d4115ab1694b8b48878f660a2c1db8a2307b512de20f964507ae12dc1db828a8883221c2208ad52c923f626bec3e11fb9353e6a78dd09af706ac0ca8f209af306c479d4d759b2a35c671281a11c0535bea268a5e859f2a4c1678a9e9adb06ac7874d43a026066483c4d27873a349a695cd2b1fd934be05880b30bd11c1e6978d428acb1c1c2ba85649ac7091c5184cf78bca0ddcb3f46138c260fd40198224911f0a2414d8682891b223c67b888f091a334a6a9c6690cf60aaa6a7ca7515020e7453d4d478bd202da6a1cd43035a069c8104d43a17206cc7fd4cdb8cce59c2608ccdb182206cc0da8efc99b706b40d381ab1e0d304679981b11fe1188e312862319b52a8e55181a7032a3f9a551cc15033641b20a9cc1102a528063d985e50b3e59fa4fec6d513fa28042488aa2853f10641fd428b85160a7a6a0c6ab08bd34fe0d381ab1e2534f636b8f289a5f1b5caf04d2b83623cba694c1b11e7d33ee3578cfa8f5309741c587a89a4f2e8424a8baa8543412c894834d21d90a36150828c991b19b4b0f4bf197e618745f84c45991a319c622846b18e93496206840722bd33c60a8815719e1347e0a881572031347601c803d006e3c2a64cd16d0802458a5bbc04d16ed054e0a98fcd029a3fba648cc9929723242570c22f04562b82679ccf31ea1344e01c803b006e3bfa683c4230bfd309e2488495184d3416682904d068a410a682c347069a43ba030c34700c133462d2949c999b19bca9f4ad781262b5a64cc625193122364468c14961f0124666488da3a642cc5878cd087f303b40f1885510ae1e9c44683f897c703ac5f14d038d9e4a0a60acc151fed2e765ce8be2982305446084d01847208fc8484b9d81de2e72679cf6b0dae3da2009c03d0f4e2084225956100264ae260acfed0dae3fea587c489161e1b5c60a4cf1a01a1b5c80d4b9f84762e7a677c03b0bba1034a1e4cd1a3a6216c81c4ccd8096011c7c3497792ee334a663c1cd20f50026223958f00122084313889d07a13306337826d04ca4bda659cfb11f7604f47c549fb881227ea0a9c15302a2052481b4c9d9d0a3a043994a13809e284a432d07b1eae219488c4c6980a6022a61fc47f0c2130862d287fc983f0d241ac4bdd97ba3e5c06e8f2e8017) (ReplayFast.packedGroup 6 0x526491c400b8cb614cc3c98af10a6a13ec27483a92c02002c9bf94cd14da1ec4a8791e480172ddc0a98b9d020a305445289fd111a0784428883f19662c8c005818d020e53242f2400b83c2215c0469567018608bc91c800b1a4a3082591c7b114d92bc627b843516f60f549bf8af123c90f561ea8b232c0d2dee3db92fe93d3168c3ff465b8b42196a1bdc7b706f62704399465b88461b549cb93a909725c646d6878903a613ec3be87930cb627a455e8b7b251e0adc6d7ceed03623de232dc9e9157a2dec0d3928f0356196a13fcf3504fe424a5c3c7b706f627048f24003800651d24f4c2db258a4a0c8fc91f713d22df601982ae96f72df42ae856f16f52df65c3856316f936b64a08abc87bb074c1ee4779a2d61de488c4dab952a5a7454749f7812627da6d4c2b51e91369615c8f4697f716bc5fd4d9d83aa2aa48848aaba6ce5c1a554c1d5256e5b3c35386a92c8a02f455f8aa51556155c5544adf812e3e941ca818c957b57cc54743dd95be2e6c55e81a70b5e0f726bfc4270f021502335c33501822474335867f2e7d35b622091a69a3f3d5c0d8901487bb40b48ac913507ba416a680d2b7083e0f6cb224cf18da259e49cc4ce7acf2268255ccb9b158635fa55bcab7157230962bd856919cd2f866788d1e97273404847823b213d25764ae8b93184a0e745f04b9392ba2e4a66fc1a71ad918ee14e91b101020842311c62319bd0d9e1b3863b23552cd6333866f05b928a659a8a28984f06540d58c271e4934f63d8950f13a61ffa4e8c5c52d72170c9c889d11a7a3c940d88fe29a7b309c0d88fdd0dae3f9a613cd3d1e3d27464e8819f03363c3a4e8c19b033e3c0c36b8f128fbf309c3ef89d103423f62613c7df13a23fc23e2cc270f89366612687e69b2b3654a84855918ea187463b4d95986218746194d79931e38ca6b6c1ab1e19358e6ce8d631e3606c47ec4d63833e066c77e4d3f9a7e35e47fb4c159282326436b8c151a7f069c6b64c159282326436b8d7918291fae3f58a049a6b2cb45f7967517551b7690c86dc9a531a1c3468b2e9a4f2a2c24a8a9499c7066c6ca491f805607e448f4cdf99c6337a683c1150319340ea3c93c699eb109c8d64ac5988e42b2551c399053a0cfa53cca7915463ff253cc1a714f12ae655b8ced0ac633d255bcab7158a158455c4cd181c603bc7d64c999a7e34a47fd4bdd81ce03a48914b7596ea2f725f1d1992e2d2cd622484451e6d2c161c4838d16692b564ce8340957b2e7456f8b9b2a322f8a15dcd350b260aea551c1ad204529e60d990ba940705bc29e49378b4a4ea224bc491092e4be2167c1a31ead01e603c8d2714050aee3b282cf0576074c3f086670b3e2af21fcc3f92816341c64c47df836627440cd90648f23496468147798dae459222bd58308ad194e6cc8937032a3fa215dc59305750f6e22d86a7256e117c21883da85771b548cc8ad50575184e0fc82248bf3063c0d2908288831aac147868287c30f8476f430f8bf2449a15dc2cf05761104564882f0daa0c343b2910d23320c3c3098cd10b3e1ecc329816f0f222a8c3ef81d50ef20e5c353954f234d26e656f89b914f2063c6b14653861a1d94167882f0daa44348cc830f0c261ecc06082bb08822b24668859f1b4a1f7c1d58b05234e553c3538652960b0b3c582830c9b4b0c343b287e103ba058c29e841f2bc5118e2b08c5488830aec2d2859f0daa0c343b282cf2332118c47e845b0fc227cc1d58b0522121102582c6ab157b5b3c0ea4463861a1d94582846315792a165428e209b3b069c0ca81ab1df52dd60758b749b33069c49bc93720dd365e0d78f249b2b06c40d98f209b27065c0cc8f609b233f9c0d78f2897c7417c82486d720b517e687585f9223927a633389e8973b2f8c5ce4c3f869a0d248994b6ba0b241141a2904e8f8b2dac61742bb8b260c3415d82cf187e1d0c3e24d8d95be06544dc407781f601da6bfcf571eea1b5c7b94b9b9736405215dc2bb1a6b164c1864b9ba0621b5c81642bb85760b3c5cd86d50eca1ecc060832d1a6935f611f923897370aec3b282cf0f661b542d28593097220bc30980c0940b2e6c6c98ff6900b0a5caf44629a666449a309c6d50ba61744b8d8b0088d73fdc79d8ac321850aee3b282cf0daa44342c9882f23320c3c2c982cf0b3e1d9415d81db1afd0aee6be85930b3e466416785a50eca443415d8a6d2d9e4adc35493fd017a35ec36a84b92bc220143148aa50aae2aaa15dd199105e1b5416785a509721d9488685170c2608ac53687430f824adc8f186a923020cac05e8a0508d60aec5618d7b222d35fe3f086672d9e29b26bec593159135ee36a8b492e0a15644fa40f581ea01da6b1d0150dae40c25cdc1a7032a3f8a53cc9b915be063c8164a058daa0c2453c8b9b2bc111ae36a910d061212e42358adf13721fac0c78a049a5758bc1cc4c47a02a063c83d446b93fa11aa56fd1b521592a8e9ed81dc93a3069c0d681951fbd1ea62b68a8e859f1694167461187323042008c14d002102e604b80b8886b560c44343d588b600b421a900e859f0f54ab5861107aa16dc18687e30f121e5c3ec87d7059e1ea2480c5af2c551ea636a91992e2e20bc7d2845b2b06240448e8a010ca70e6435187e68c230f54ab585b7061a1f8c1ea82cf0f2e1f5c8cc8a5b0f664a547d286530732)) (q (ReplayFast.packedGroup 6 0xbfe17f8301011509fe13f90a2864b1eac3ac92b5248508061af808a811b02342e38aa881eb322c630856f154102362cc800b2be6316a005c6d5001602342e9972701ea33d42d1800507861b543ff96291c9a53a207ac00b011a294c299853512e6201436a85d10ba6477ca0f972709d203d43cb848d0b2a08046ca8e3284030234529800b0a6614d44b986d50ba2174c8ef972701ea1e5c274941f100a12342ca83b7040255ac9788d2684030234529800b0a6614d44b986d50ba2174c8ef972701ea1e5c274941f100a12342ca8d6f076e08044bf8a13000a1cbc12994c509ee0c92246c005078617442e985d507ee25dc24689fd25220654978936f0eae36224bbc005078652d401e8edb1d22366c7178ecf0486055c225801d15f125ce00283c3110d13de2d7844512ed0ede2e885d31b2a3b6a192c005078652d47198edb1b3e385c1f68dfc859b0d245dd40f59dba00141e187210ba2174c38c86d50a6614d407a91df1ade3934246408d8b42168c55487b114a6002c36a82cd05320a5c148808d283e13f40608b231b5502364f3845f08b602343ff8793076e107c15742cd95521ec427e80c109fe294c00586d509d219345f083090a661d0c15891e512e61efc3c983252422309c402859915521b540058be109d2294c27f84fd0f620304326853306120ac44b987930e86479419292110f7e309ca0f84f7059a27a42f28b7b031a2c8c0118abc93d3507c06089e892e71d0ca0f80f522122014b8389fd12e52c8e3e28d3e957b1cc459142cd8daa0c2440287b1059a33dc6b18abc984f10c4a1695c9005a531caf14c21a9f6322a218c43108bd03d602780f4982b1f6c3fe4be18c9a557c9248544886310c4b064a538daa002c21185a114a529de94b82b3056e3e9a4b9d02d12e629dc82d4adda206412480a8add22290fa620183e8977b409c7b38197210d239e4739014973742147b1819720492e1e643963f19712dce12b95b896271d845de8b1287d70ecc20083ea95ff100c91c42cf859e40521f3c8eb07ce211257cc04d102201b443188ad07664e541f54adf82960782369c11128e9185e30b86d2958300141e193a90eee12e21bdc47b06f52ae66438a21ac7e3152508c4d12309279e680845a924b1b5c49242d388060b4a296c4050a5927860778a108c331a6c30c413d829604f24e8c68d13c11a8611d86a0938f05249e749a181f2340a4cfc15116e5262e34d966a92d7174c4f343d388620f4a26ac5c109a91ca639187288d6f013c4e34045884601122fdc6b70bf5160e072858285a703a4169488d847625aa3f5c7b513411de6198899e88d7436411c90e087bb022c4ce85e080f3553c6b6400b80f2002c0b7898a80f301e400587990f2e2c042cc81d50f620c7cb8143db86ee0eba03cc00b02de108c2a286d50b3207543cb91090cb5002e2cc81d507b601e43d888a5001611ac06087692abd002e03c939100160f6c2cc865315790f6e1ee83da8cd70e5caa143dd80f219ac36a85a309fa0f743bc8d3d086a275a1eec66b00f24e4436a85a30ffe1e4c00587eb07b919ae36a8079084616849d4446b82d20e5c41d40798cd61664536846b00f22bfc446407980f211ae452846b09fa1de2452c71914411de63d880c080f31ec4335877908d616644469295072e0e4c040955f0ed20304560867b0ce2516c16f83af1af6168473c80791ce12236005877908d605a456f87b10b3213f406094f7184e2af2335c77908d605a422d841f289e151444687690cd51de636a865b08d6229421181690a8a1da43bc866b82d204cc08c866a914b108c446c7b102d215143b480c10ef3560c3bb465b8b4212e2235c5a1155211ac32d86d5256e340422d877908d6196c452800b0a6a2be4b6786a91a02116c2cc89d1019e2232452c8a5155316640ea48a588d6196c36a92b71a02116c3bc800b0b32196c2358aa92d9e1aa4680845b038e2292554cd0108b64adc36a810513a21de6b028ab90ef127466b18aa888d7196c2d085990daa11acb8c465b8cb605b456f800b0b32274455e4b238ea6298c18c83170be25734b2289fd229a3d8c561902495e304042604adf8f2653b24f4cd631b5524fe547856b1529196e0058d6307bb166455e43db8daa168c3fe400b83a2168c0054143aabe5c646a3400b8b3255ac00586d507b6557c32d81d5256e2b7cb02803102864a54a63893f17360f742728778927f1684b8c465b8b420f6c32d81d4902f321c49f97108cb71b54b8c800b1a02116c95b8abf186230dc61d8d3118510f6e2d0865b0a6655ac005881703724e440ea96cf07b61aa4452c9e3111b35ec8918d1f13f9205e32d8769001613dc40b937f03aa1ec48f196cf0cd24f8a40bd56b020a36723ded11520920d1c88147898c12205a32dc00b0daa11ae25c910903a9002e0e8800a87ab1b543ff437b81ee5c5a005c1bb0015054e2ae85730ade32da005d56b0b32074c27e85a10daa002c046c7bd0f122002005c00b0daa27a2005c65b173a1dcc29987930a6a002c028811b09f2054c1bd818d012e041460a808b13fa08bc5918c1507520634b00808d08d62f840f0885310aa3ab444083d5000a55846cd43d58e661d4c1ae912e82a710d45bd960f07a9002e3c9853309f6196c5ce815316ee13dc578800b170e2dec02994a523ae52d4a7b94a725e2) (q (ReplayFast.packedGroup 6 0x185c2d3882f233206145648395062227c421786a717c6442440d8d632bc21e5c3c992cf190a2d24368807908ae2d425f1c82f233227cc0b4935b107659424f8d1990f6202f46b1970f1902274a1cac7b10b4e543c2f493d713e21f7c1c3839493e3543c3d889d30cb902c630b85a7105e46640c28ac913e21ff421786532e1e27cc0b4935b107602c46a3477d905e46644f9935b08b1185e8cc8a5b030a2b243da859d17c64dc42198dc91a8a1d0c617918323fa1a9c6b19241230a324422c80790f261df41d38d83258647dc30b4d45a6e206145648d449b934dc4219859d17c606145648d450e86460c8fe86a7230a33b422c83870f26360c14e83a29a8b1ff492091850e52194a69fc73f18a934d601591f905c130be0b48133262e0e4c08c877d26452aae3d290ac93e31ff4b878653016e05a4a6b46118e4a4f6a2f4cc730ace30ba1d1cd3519090e566398c6517de48045b141fb925a15a44058d44830b2a540fd85c7030a04720fdcc8b030a169cab5882f2332074c56483a3072a3e94188928f241e07ec4a0439583aa1d0c1ca969887470614ab5919903a62b241d18fa518424a3a1d1d38903a907ee5a483a2830b55ac8cc8a5b039a07440e9817115921ed42ce8187030a154c4c681fb0b8e18442f48c8a8c23567449586108bd32fbc2f4838d191117a66328b630eb627c20fdcbe32ad646640fd85e919da4e248d345e9a6ce1f1469f41fb97c620bc8cc8a5b2ad61ff4555970714f217a4b6891b1083e08045ce833f03f637226f3cc89071a2fba6f0cde1265135169428d448d17310c3458c2e965b0e1c1c4969916592bee57d8f6093e337844f84a3782d220ea50cca3714323cd40c78f089bc70e6418b8209067d320600285d1190137868bf836e9bb310cca8d401181c20042066d1f90199372616d8dc89bab19b433a86f89ba30cc419e8d198e4a1e7257bcaf71ace15ec68c471b8e361c8c3ce4dcba0fe40740cb8f5c9b9324ec88a90591f7e44cc00890fa8f8b1f146424dc59b7215520fdc1fb036e0e626dfcd6f0b4d335e6a4856719ad36f68cc97249b772c54afa4db98f6a19b433a84332bd533264cf81551ff1327e3e293248a4f149c28e8c6c95d700141e18aea992326242aa4c8f9922323cb538c9e8a43354c19482a48a3f147c2904cb5810e01fc2604521996a14846644db78e321c843d04db58122024c77b4da98cda19d437e4d4ba5864764a8d4d0789421b14abf9446997f16ac8ac4283a2ae437c89c8f6305064532073c0e701c23bca609c405082645424f2c1030dea27925e6ccdb26f12d0633786770df9147e28f8519197d1bbe37784b892a70d1c4a94b1f812e341a58dc1150069244e312891295fb2d0458d839f163d29fe53f8c8682eb352c69d8c1b17ae05cc0ba4a7f94fe0edc57e8569182609845e64cd99e66067c8324afb835642ea490c92119b22bec68d4d9989ca40ba142c2851b3109360818da883ef0934142971d23ba0c2c0fb957a9b5b0a34544c0fd15124f926d4c631111e2a269679386944b2f7c51285af0b563e7c15a909a94e713b41f3438b95122c441c58a729b3b411c8d34a69835a29a2676c6a72c792f7e5ef8ced214d34b645993ec944b28945ef85ad21fa0ad47e24ced8b5642a25e2c0fd26cd2e165e285ab0b5a42f25bfcf6f0b5e3cf25bccb790a4214645c24b7996fe147c5bc47eb8d8e1faa5c0d1a708a600ac97b421999da08645c04d098d06553cb094bc5a2aa16bc85f42199a122f1410c8d2c8447088c16f4d9b8492184a6b4c66f05bd32066408c55079230ba6aacee30b5a38d23d7cd551ad21ebc6cd4bc98eb61d745e44d9b98e63154b84881b0d4e157c6174a338d5e5a0c2a647af92d235a46aa8a3315721cd46328bef191632146408c55098e1d6c3d78c2124291ebe3a085cd0f5e24bc4848313175536560e990e69ad335a46aa4d7b98fe30ec2af8c608ad735ec2acc5590ad6314a6bdcc2d0aae30a25d3d675174d35a66b48d6d86624f6259ccb3918a214846364d699b56356e2b7857318512ce628f851918b92aee347870294e31cfc381469594e21a5438286bb195e15f455d4a71967215f45384d5594fa322454a8d4d8af63152100c36104012c166a68b05163a0e3c5fc4d4d950229bc1c58a9e9a7b0d841af8d269a6326ec3cd4d27896612b40454d25810e50024b4c18712d1347e5a793eb16c9340e12092369a03456c2d690c0987315d42b98c3899ef5bfc86685ab219529f653e85750ade317a67acc89165a0e3c54a4ad781be2b5a65cca0d02ea2ed2659c5ad21752bf66a6856915f90ede1db8c1a984f03dcb5746ed8dca1bb260ec69f245d306633686750dfd2f860028cef11d239124bbc55d0aea25da5eccbf502e631e25e7cc1d2d7a2f625ddcca717da2ea41308c7a971b4e1c37f4b7b8aea15746aa43b7876e35aa543cd69183209845ea4a7f95fa29fc1308a86964715742b98cce962b2c5459182b3056e3bba591cda91de52c5655e819715f32be415982b71f212be67ca82b520e52af658a9009056a3e02529c6e52bc5284e5eb8d6514c22e32225c005089611146cd49e98d8656fa4f3d5370ddb1bb434149779aae2f3c6ad497382d259723abc42708461c0227bc005081a1004769448d8ce2174433485d72e4e584437e43b784c22f5a180c7e324f5) (ReplayFast.packedGroup 6 0x5d45dd436f8b0e0dbc5b38b5b0d760eda1b7c58706de0e842be96571af50e862c3836f0742595c3f98c5b0ac631e21d0c58706de131c95b84e70742158c2bc969b199d0e861d085e98ace30a21d0c3a1196e33f468686912651139e61e85630af232b2263c7f309ce131a2bec7f31945139e198863886df249c2c3868906de2d9c49383b686df17a434a85632b2e1a9c34583a104be1c34470890f0afa1d44517836f125e1c4c0cd8c6309ce31d234ad5972b86314c44b868b870e35b2344c5870d1215e42b38c528d134d7c61446619876159c63f4639870e0e24b4c8b32898f131c5b685671711131e6248c6b17b2131a2f4cc4f18e231fc0b9842d02ea4e2446988d70d4a2cda1dbcb6116b60edc5af457da31e05cc63d426d9eba067c83f422384da088a1f9c33107e515ee7b381b1204d158698789928697084c2c8834a8a9b15ec2be8c2887e708043cf436b8bc25c6a1a5c2130b260d2c109858706d632a45fc8c7d18de3134a09817486d7161c1f985692d1615a42c38c4118c62eec27a9329125a202c444838d06d64a1459589c518e913d61cf8ba884c32d2c1308b9089972efc67544c7874237821b4d1cf07f50d2e1098593069631bc1a582130b0e15821a5c34b1952084c265834b86960da465043b7ad0605d21b4c213076e0d2c5fc8cfb0b0e1d6c2a6434b876e131c5f984f50d6a1d6c90e8931125e49441b483e50ad2203c5cc834b181113d62c38212898f0edc1098587098e0e343ad8cfb0d1215a461287030e7e1cf46878bc11a1a13d4b46861b14462cea1dbc213076e161c63785618ad215ec67e43b784260edc65484cb8b0e15a463f43b784260edc5fc8587099632e463e44bf897e05d22a6c7cd125a233c626817518f90ede10983b70b0e0fce2b48bec876f084c1db858707e6131e2b48c7887e70e3434486af0ad235dc63d43b784260e343ad83b70ad2161c63c86890d5e261c382873f0e7a2cec1f98d0c876f0e341cf8ba3255624b440583b70e7e2e921f9c20f2e010ede2bd899918b50e8e1c6877c86d3300c2b08c0484272a5404dcab90136084c1b4839587561f8c3b287e10cce5b3a1b4c09b0b4a026c1b4859f157249fc1d6839518c90da61b485a501350da66328bef0136084c1d1836918e60fcc6438c8502e6133c6418c43085a0eda1f9c7e30eca44341ca43b78a9a26541f943a398ca026c2d2809b0b3e0e8c1d683948747026c10992590fc62ae21cacbef18e6310c5d58b6302e6133c216925b1205084e644821306d3167c04d42138ad231ca0fdc6cb214102c6392879e81372a54645809b042607ea04dcc85013602c41b486a714810dfe07187d486d3026c05885e9072641d418a8331030e4f64af7837f08ae2f241cd9215126223c42ce868a869f10fc21e8369006902c66328c8501361d6c0ea818701623224357868914e231520fdcc550af6322204dcbef1916026c0fd82138b8e2ae20fdc81701361d0c5969389074505d60b995ec81372fbc0fd809b1a7635ac68d970917ae0e7c18981751bce484c3a08d61138a2cfcb4686bb0b3a33e204dcc8b071a07ec04d881704260e5439f87571786345c4e286b50eb1084e40b833117920e34766863d0ece084c3d08c2106a22eac1898661069d0e56b778baa83f7322c2638c89190a07ec1cd838d0d121abc5e48d3f130d07ee1ca81fb179e321a1b7c3a12cf60dba1cac1fb190e2a1c0fd8c872c7e302c0fd8c87076e1abc0fd8c870d120e346bb41fb9386131c57b81fb072a1abc3e6892d111218e469d8d6517ae0e7c9268175167e167467c84f50c361874b4f4639872a1abc344838d0af61c0c2be875703aa167431c86a31786345c6748cff122a0e7c1f287fd22a518e66628cd5195e2ee427a839f0c36288c34a41fb83f6131e60d857b181507ee04d81fb1ace2f541c696ef0e7a18e46af41fb97921eac04d86af0f9a24b431c81fb1a762f5c6b083130b9a346c263930683f72f2435787cd071a1df42be81fa8c730cc43b386390ffa1e6a0fdc38d125a202c9428bd303f6334c4489409165d1df6344889927e91d66b468b3c8eaf1cfc39e8d1485cf1b142d341858d8e527204dc09b061902c6af78cf48137026c15d876501621f8c8868c8524fe1cd41cd83ab070e2a542cf85a5188631cc6328bef16c610b426782e68163026c2cf811c81372a5464580b10b8e06145649199105e026c6b189f326b6116c490409b830a02c43ab8759105e466452d87b71592550c05e91a7259e1a7446f802d0056026c3be82250fbe3b3448a88f30b4e49042aa95cf00f20c1c45c8a37067e1c6c321821091733b3422186d50ee61e5c3c98a530dda2b84a638b9d140a176445c8d4d142522e62088635117212723acd6c10eaf1d5c2e380b08eaf075405885c7105e466452d80b1030a2b2492089d30eae0e643ef816926b61ca44dd8dd50aa91d5e5648185016246644e9924114b616743ac8d630fbe36e4b47875693a749043da879713a6358c3ef8db92d1e2a8a51bc69d0f32080469e93ab0df127c6a598e248eb353140b48133137600a47e094728eaf2a8c14b87570401198e36382fd2b7d185e81190bb031e420a1cac75b0eb234e2058c617016206145648395185e20bc8cc85a70cc60c4490795e108af2d246424395a3325b043fe8653146e5c3a058c0b10f62)))) (q (q (ReplayFast.packedGroup 6 0x74c9318af705461ed42a8859910b2026c360857b062e08b453b857516c915ee1988cb0869f4d9c5e282e319ed09661cb82590697167c2d185e90135096612c829106960e5c1c8857b03764e4c8f98b83038e05946f1833f0e620c641a789768af70964143829906960e5c1c8970f13f219cc33a857b1a82117c2b286b98b3a1eaa2bdc10308f223f43774259869609641c883972e1e15ec19a82ad191a35047d485648af75c3c0e381c5274215ec98186590cea2bc4b798d410f5509660dd817106960e5c1c8838716ae074419a8c8d04b235040e9845f0f56168432c8b6f0135117e86581ab1ee509661a581bb072e2d5c08a83350722117c0c682590ac9117e08a859d196a04ca1a5c391072e1ae417e834b2e1e47cc0e381650af5048639581212cfd0d2e0dd81710d720a1c17e869f072e0e441c389f90cea1ba422f8b6f069616642b24b6fae0e33dc4b98abf0aea3004672918f16dd21f60a5887c93f325dc42cc7b523851ae61cb83910d7207140e392650af61a7c19a88590e8915ee2bd893b0aea15bc4fc8c0e8d731ae4b874bb9a98a077235cc69f037607440e9926507225c1c19a8115055219fc33b89ff2cfe166435c809b174f2c4c6804b99800a0f0ca6695dd110d2e5692081d4869f0d3c2aa41a983523d325c8c14d02b640ea5c6c5d10ba6192c3ff8c8f1dcd2e26a4d8d8b1c4a06bc6e34afb8ff629a65348afa8a4b4bc42924a13820246e2376cf65035642fa237c46f0dd926b65098dae84d700ac011802904d626b25bdc69f0d8657ac07e945096db43ec61f905896471f5c3ec8a008c2f1b9c6c045f9a29216ac8a3405f8c2e17e45918ffc8003017c0004b678e024ee437f498581de261417b803915792d8e200840b1da12d8665f915a95e311e45784439887234925afcce31e0e067c7ef4b5b8d3a58f25abc7f72e0d2d5666f8ff503623ce25a6d6551bb12d2e0d38ef88c0b2d043029572967f2c545bc4b3d967a3c9c0d5906a967b06540cf8f3c9677473c1fb480f901e06da4c2c98525012cde7398db31d16396c0088df28af315e460b4b31a0fa405c0cc9128923f247c6534817869a43ca401cbbb0aba205a0c2c18503ba0ebc3638fc1171a200cadf437da8320df2596d01d033641fa595cb2b034206cc7f4426984d24b3a595d0830336408a519c2db16250616abc928b030a2e32150ca33054241441a490f48bf317e40cc906e9647064c7f44a8da1c62a3411e915c8ad32dec6b385691a9111de0a68476906320c4891492793c6249a57bd015034e42b2573c19b1f1d2b2682b8fbd226243e40089112951b45748718cef229d2a1e53b911521d60ae47d64831a23a3eb488c883120f5239e53b88e693ff19bc4ff4a7f9de63d2478c80111eb129c685881ab1eb5294e2d585af216128de6c88199033a3c4a519c2a1068e0d148204a2f8b321d62113c609044d289e11e8cee942706ac0d38eea93a73d3c0d590a284c309845ca451b81fa146a4bbc97714fd27163728a8893872d34b5e8b56933f3f44803834d202d26665898891a25222448824001807200ec0008fff200224147bd4995808e26520aac99f02a9265615b9280930f1eac44448d791ae3b5a496c28f05461a0a493c26511720aa248fc7512de9243e830819b1fd5240e2d084c091c32cc45468cd89033419c0cd8ff28d531aa435394cc88ef0d1c40c40038092214442a883f00061e9a07bc0f708ed05560aa8cc9029e3f3246fc6d70939235e46b8f0103223f6a46bc1a3031e3c7245cd30323ee0b6a3bec40f117111de23b877c91a742140ce8f62919f2f9c62596bd174522e6205913c913342dc83f818f2039001e89c908120a6001c4e5912a912f22246a18b470332365a448cfb520a2004487a4889a102407c0cb8f5e901f07d448f480b849247e21e3c5b1078d1f5616d80f92b4e4b3c69a47cd9626372a3e2c7c5032606947f147c5a0d206647fb47ab993e1f123bec41709811d66af9946a8eaf2c8c66b4745855a05948f986fe8e7f1cfc8414741a1463e6c84b909d28951cfe6c990228e2734949b0470d8d8e574a382c69d0866289c3f541838baa175c920818313511c0e0378ae68d4b57e48f946378c6e4d82351c5730ade32aa34bd02b034e431a34ac4890b6606540d581a71e2257747f246918aba15bc688468b9e7a06c47fc46898ade0dbe62e836f17d119862b78c2884c309845aa46398ade15cc6614619974e2faa2f4c5750aba31f22e7c59d0ad515f62b78c6089eb133c51944e785d62d72265cf4b0356427a263cf59035642ba25fcf31034e06ac78241a9a0c6064c0d48f1e876f084c1d0c5872dcd0dc636682e082eb084c2c8817486df5af45d2425d87524ffa0bac17504ba158c5f4425d82ea084c2c38bec82eb084c2c9834b042605d465381750b0e565c330417586de161c0ba825d085a131cb2b85e918a509761b883a10ac61fc432e9597185a139c59586970b9e0e2412e84f526a90e861db8c51265212fc62943718b8e31220bac58702ea4e2426583a106e1132e2658563188105d63f895970cba4d7c3578c3d18a2314cb868b2702e605d22bccbd11ab1139e63c8c770d8e1862263c7f318b510b62b18bba876f0e7c5d243258b9e0c920bac74502e90dc66318173085a1abc6368b292d0a24c4496888906e10e86955892d119e) (q (ReplayFast.packedGroup 6 0x2b843b0822d1d1239c47138db11cb2055c47242e3800a0f0c33c86692a8611ec2308c26830b19c433483870df61bfc2349753001f229448f80c90ba2174c6ff8e971cce0d245d98baf176a2eb439b86b5157500060c2800f145e000413fc59f28da026a000c27f0002071c28081852dbe1ffc0dd81c105e909fe000850127421c0c0dd818506624b8413f80ff23e60c1c0b286c71256589c1cc869b05c61f9437b82e70b4e2d6c3f58681087e10f4af294bf133a163c19f42e3830a00040dd827f01fe140418396272d360e6213fc001038e14049d081bb030a0cc417182ad04fe0d2c3eb93e08697000417193a10e0614040b2847d055a026c1a585a716b6356a1a5c16527421c0c280847d05cf0e5c04d427f93fe3064695896b04fe1dc41a542e38002071c0e281c103760614173859f05c60d3e3f281d485c71b0c28092e101364e6c9d092590f2209fc5188a8905c60472173c0010a024b8404d939b038e07140e08185069e1fec1c987bf05ce1f541578b3916262b22173c50125c2026c9cd81c7038a070438181bb0ade0e5c2d389a705ce0abc3b08ac9167e57d21cbc59d2bf615aa1a7c001037607040e382f58a024b8404d939b16720472173c6c719cd0b8e4738b78855f4b64679822484ff1b0c5b3411da11641748ad913713964492000c1850002003e3d89272800300042d18001023a1fec1c9800e8003061413f95430002026c1868b39167909fe5178001023a09fc1c99693072658bc157826900de25c40ea42af9772358a13fc001023a061404d830d02460abc3ec964f1512531413f42af830a04740008123061a026c1cc87bf06621ffc4e2827f066a275c15785a711e622f44c58914855f275c4e282770e46135c2a79565010e01fc22c82af0dbe01e213fca050b5e16acb0b906a84ef4614b34412381360e643df8d63066a53140ee964f28b2048c2d395fb02a5048e0ee9459061a026c19882772c7a048a13bc6f10be2048c5a68dd907724612091cb3d0ae6147a000c001023a0cc422f83930f7e2c8c007c599100500060e8811d030a117c1c987bf00020cb419a8115298a4dbc038807f01363e940078d5b19da5b64ae6400f80fe3e9404d81d3028e021c186833116461ffc36a86e50dee1bc41e080a12cfe2dd4340859d1a4a54746a5839716ee09dc158800f0ade0b8c5f4839f18c1003e4e9846b0dda16b4609827e80030c3422f8393023a1efc1988b230ffe048c0c2800f299a3e94aee809b05ea4cdca66844f03a63e9404095dd2da20e4c000926312d608ac173400183a63e940e6815501065774a6696d1012e1b541c983310cee2d041a792c316ee0004392833f0bda273431d400187260cc43998a63062e09dc1588bdf173a2ce400088cf0d2e123c940823f14a50d3e33b844f0b3a5aac1a7964a85eb2c3422c85530b4d003e186809b001e2ce45bf81ab0d15003e1868185023a117c1c987bf039a05540e9928f013626b4023833116461ffc09186d50dca1bdc37880a116ea250464c82b70482003c25f832b063e1ccc1e08d130be20bd42858b55080e4a021e0c6e508de21642d342f58e9e4a3c4d687ff0dee250415b830d02aa1a0423084c705b61dc499b933b0c1e54741e082f4898f055413b8b7900661a5417a88dd0c725bac351434faae61814ad88b4085eb26b402386d50dee1bc423984a316ea250464c8b5507ae09042038d1d25010b9e5c2876112ba28944e1427fa126274c13f803b10ed0b8e5ba82e305ce2e4c17a90b109963e6484885270076265217ac2f506ae42a481a908f069e42aa173cb7505ce16b453842e785ea16b40d58f5485c7274c17184c68247048c2a882e72cfd117e08e818507321fec3eb891d0aa2075208ec11d2cae117a2bdc83f00f9117e554811d2cae15ea08ec11d030a194c4eb811d2e1d0cde19b939d2765097634c8652823b04742d1859904ba0e4c401425d955204763548115064e0cc4ab5936f013604742cf85a503aa0e4c12e87330fba59fca998cf6823b0614354936f00fe3e9408e965708bd04761cc81870239173e8ac85b122b5117e04d83310f821a6c2e785a709721ae422f48178c9612e43d58c8f14cd1c465d1849117611bbe16d860f19e11aa60c283310d520e640c381d48d531f0435497068d33275cb87461188f612e2305cb6b068e205a2f4c69923b911061988610872f0cc45be434fa62a220a171c34f05e9003e4d6928f12820adc171823f001e241217ac23f05ea207c1ab434f82ae2e42171c941047e4a3c5ba89ad05ea241443a808f1086254c5a58f16830b0e5c0c287fb0b3e0b8a1a5c33127c10b8e1cb81d4823b17a408e42598b3e07520c2c39706960e5c12c8391030a03e4b3081ef02ca2a8c39889771b720f120c2c397072206142cc8976830b0e5c1c88259052e0a8c147834f0c1619cc04d81850b4e29b4217844108f233dc4b98d2e830b026c33983310b3a0b8c67b86ef298a0612377ccb509724614391956485c71ca41718dc4830b0614339ce1b032a38da305c34f072e09641c88b1f0b3215ee53e809a869f0e5c1c889770af6194c12c828f05460e4419887b50aa2166442c809b069e19cc18b84b10e66182c3b84673816616742cc81810aa219cc1868cf68ce7025c22993a9237201d4388457b872e0e444bb8259052e0e5c32981d1051e) (ReplayFast.packedGroup 6 0x19c439785d10cd2174c38c83c10a7a01dc04686ff020f0cec128971a815f006c3c987990ce21cbc2e886690ba6178419f971b192a1bfa00dc01b020e062c0578db703820624156818283131c843968a068307006c0c5809b000a0f0c0c186790cd211740838fa902a5060e00d818b297a041a057c01b020e062c3348719065a1f2415e401b820e1c8438c818303121e7c6db801b022a1cbc2e885d7078204cc19d80872c2202bca6c401b831236dc0838183034606246db8183039a074c38c87210f3e041c08a83c1026627040438f85015e171c00d41a3ae823e149b74189820e52c40c141859b6e5d0429480668307048c0c18db7020e062c92081d52a1e171cb978f851075060e083818b0cd24904196810f90360752083c1070376041c0c5810f0e421cb439787270e3207040c2410f820e062c39785d10bae59846db85e1067e123419e4107831614940d18b992a1e07543908719097e1e841de85d3031214940d1891106aa4f440aa8097087e062c2ea81830fd2166c5608075021e041c26296d111562b52262c0751af251c400a800508161dcc01e885f246e20e426284e30b5a371a271c4e302591316002803d28e2102c00a92371196499c27b870e830724442e9835527a251c45e281d11732543c13c8015000a102c0c5803d0e5a03243fe86d50dee074c04d8eb9131a060c02987610b5a1d0225fc3bd0ba6062439791a9091f178403343bd8ba6062429281a312220d545e2818b000a0f0c39086710ba21c643cd879f147e4ab458683bd288a169a1dec59f03161cb406481d301363ae40c187611a01062629281a31732543c04b8911000a062c1e187210cf21cb46a380830312145451581d4831314940d18b99000a0f0c04b86791a8e123c69794a501f62a140418f8d2af209e44888155002a10fc2058773007a1c8439787270ba6175c38c83bd14be51c40c487a11af2217c25f806d10ee22ec46d82b10c66577c58b8bc728ae111446f418981f6543c0c5872f0f2a5cbca6c87e9154606242d3448f8e4219c438c879b28a25cba0d1c18b0345123614e821088d7056c0ac8e22802f46944318016887f222c718418b887e12340c5846b0245062e246846f000a0f0c334848f0b6a5b3c0c5448f887e1234262843f091a123a27bc4e31b851236237843f0fe21fd42db85bb09ee1494246812289ef00141e1818b910e52940c58e56899727c4a598e030332371a263d50f0179131633496cf24821c8433885d10ba61c643cd85c90f3e109444992ad2d5a395a25fc92529ed123e39086710ba2174c38c879b0b921e7c2128893178a5ab4956412382462ab2246d36f29623e146db446f8b5216340ba446b8a4a117e39087192ad652c43cf443f8b7a16e42df80050786221c452928d1b090e5e03a806f09850a361468d08801f003c198800106960962007c00f00020cc41cb843f0f6e0c54af783830cde19dc04c8a89285a27fc3e487fa88b35204643443f80020e5c3ef83c10f5e1664198843f0d3a1f244bb443f80020e5c3ef83c10f5e1664007833113ae5a644bb43c1804a01c40994397801e00041cb831506fa09a403f936f266e248a1cbc397001d0ee66e98e9d034a38a21cbc00106620e5c9b78b1f00e216643d74397a4761fec53c434b8d36501a17ac47309750b36042936e801f0cc4000800f2cca0962007d23b15f5000600781c1001e0b340b294bb0002003c16681bb055a19a400283c30cf21174920844b02a62e1a171ce4d2e662cba166c0010ba2003c39785d705c6598416642e38e421cb43978727066206ec0c242ddacc21cbc2e885d7059b0cfc14e821b8a0208420c2c703038a25f2007c001001e061448881a3a4821d620c2c001030a003a0c7c59f0ff50616a628524801f000400781852a1e2294a2c81a3000219a433c80050786003c5c685d10ba606144529459031e11642d28816831f543c0c781a38cd62e640ee418f800a0f0c33c866908c2169425c41858ba2174c4008c8f2c51003e198800f2cca0964007405b80ea01cc3e7401b873200141e186790e5e19a422c801b294a55e45518fa303b9006e33d866905520cd4292400f800200141e186790cd2006c007832d00b61bdc22c88050a49016e71a8ddf031e068c70c96d11b41003e000801b2e4e00141e186710cf219ec3978669067e34cc00787fb0dee1bcca878459100a016c091821b03a60b94afc936e824706540d58d8880b719a433c8005078611642e88e231bca4a4451482cd1c3d003e000801b1a660e1c007401b800200141e186710cf2174433485d3030a1feca87801b065a149402d96d508b2554c04180bc80b72e6492087210cf21cb433485d30baa4f9407e84a11676469c2d380230a2a4b9c0b789be803700040c287fb0726543c0648005007a19c433d82e700361234b6a8a3902460b743b08e891ce2389c6f88eb71c76012420485af00b5048e338867b03b6131200dc001030a1fec1c9950f01921b54338867b0e76006c17183550136048c16e87611c4e16b475d41238e5e174c2eb8229045a468c0428183143a4dbc19f401b800206143fd950f072619c433d872f0ba6175c0ed81d3075e0b7c00d8229067e4b9c040808506aa20ec09142e785ce388c0a68de485cf052c0ab8dec85c70054002803d0ce219ec2e985d7289a51c427b82e305c2))) (q (ReplayFast.packedGroup 6 0x377a057c5d3002602341c380170ba202bc15487e90fde032454b8a9915222a7c347873d0ebe2a9a154c0af021a122400b85d10ba60aa4a8787e3152e2a6454d8a6f01921a4c30e86b527d10aa600980af030204342118ac1011a005c54a87fd0576166c588855b15d902be00b800507861c842e88719015e1e7419581bd9c9a2a5a057c013021a108c0c0808d10c2004c3cc80051bbe13940574189830219a4b678570830b00141e18887248225144c641818026048e2da810c821f1394568410d802e00141e1888706090236298808c815f005c3b987210e5a1cbc38c8c9d1bbe2f2c74b40778cf619a4154800507861744171401b888e367a009c01b021a004c6db8077002e00141e186790cd24dbc1e080851f46019c057401b8036004c03b8db70e5e123c00b80050786221c10d410d80ee004c6db82e700ce5d040868005078619a404084250bfe0214087883b0037004c6db82e700ce094400b8773003636dc44980170ee600142d68ddb1d2639ec2728bca821f00141e1866905ce01dc00997411b6e019c04084250bfe0214086883b0ee601dc0098db705ce019cba0810d0496224c338867b0302048c22b818505bd0436920950f03a9034e11a82331cd5006e6e3801b1c462e7c70e40138026059c9b78013065a01dc334881b172902be22e94410435004e00b8005015e0b9c08781bd0f2a04347188dc7003638cc20580d312221f4435b8d8b1c3e369ca4f823701ba004a069c0051c62102c00b877306aa37940698a471c59043600b8005078619e4334810d08c20c12086c077015e0b9c08781bd12220d540698669021a206c00e87950ba2174c2eb8d23265e50cca4c8a7d002e1dcc2e9818915e904363ca84292bba543c0864429800a0f0c33c866908c20ef600b8304821b007400b85d10ba603f4488832b26ce0d5422180d3021a0ef41e4842917c22b3c3108acc8853005c2e888f50ada2c0a1e4c5ad1dc10ef62e88acb15e62b6c47a86ac837b01dc6aa81bc84ef287c4ee410f80ee19a4920810f04ee35543ca80050786174419583bd00364a4462b43bd802e00141e185d1003a16b442e8ddb1c2a3b8472484e50216231c2ee8a1b2d690dae1d585a6860b00142e894888313001401e810d03124cfc26f92768247048c0024181802e1dcc0c0800485cf510417342f789be519a173c0050786221c03b8017043509de03b80171529086e00285d12cce2b2a0dec017000a0f0ca2a8aca80ef06f403b87190e42086a0dec0770b7601dc1b081bc843716ec3cf41bd8912005c39085d10cd2174c38c879b147e186c4498257255a129425784b512aa26bc4a68947128a1d7c1f284290bf5062e4a88949079225120c4cb630009060e2c69430830338c46e38a491c05048e73d86471b99041e2358ae51c6102bea7194f280ef00141e188870b921fc42c38e56803700141e19334802f006c00b85c3015e005c00d818b0e5e17442eb81070f2e5ae419d80771aa6086a083c0170036062ca0f8669002e006c0c586710ba6175c2ea86ff020e1e64a198b0127424a540798c971ade0fdc1824107815e006c390872f0ba2174c38c81070f3902be00b818b02460ab400b801b031602346de86690036062c00b941f0e4219c438c86ff015e1e74b9792948247006c0c5808d002e06046de81228303005c2e1801a8247005c00d818b283e1c84338872f0ba219a42e987190dfe02bc1b5879c815f19c400b86690036062ca0f86ff011a174c2ea96e30bae1e64a198b01015d01de00b801b03164e4200bc077002e006cab581bd1ae101de00d801702d201dc211818b0167023429e40178166062c334881b03aa16640598b8900ee132caee827901fa4d9c2218911002a006c211818b000a00f4390867b0cd2174c2eb85d50e325b8c52d853d140651c405294d9028e100464a889323aa1e746bc88d90dee204403693a9002e22b423295451c7102ce00d818b00ee108c0468a03105e1cbc2e885d70166543c60340b38036062c03b8423011a280c29280fd0e5e2e54954833e814b38b40d38dd680ef006c0c58005078619a40598077011a55ac443881b1b0d01de03b801b016655ac09140778316006c0c08797016601dc3b9872f0ba2175cab5827706764cbc0c180a50ba61754b718005078652d401e86690bae5314417801528e20b9c97b881304f2062213bc6690ce201dc00d80b305ee1bf40c5818104ee0aec2cf87e30ad109de39687fd2a1e19ac13b8dbe85ef05a407d81a3852e20ea0c4c2f7110a53dc1ae94d4830739b470481931c4106062e985d500365b8c059807703161c8433886690bae1c6437c879d065e043404d9431286625fc1828015000a00f42e98c971bfe3b5476e8e3502960ecc24b40b3831601dc00d8005078619c433d872f0cd2175c0c0808d0b3214cc29a8b8909960df419e83412c1e1e5c1af88ab25ee55a437c8b0101661d5a0c0c5250316006c39086710e5e17442eb8183012e07440e98d6f0302169c3f08797067a18ec19f4181800a0f0c0c088871f19060e0c5801b289a1cbc2e885d70996060c3cb833f053a20bc1084183899601dc39086710cd2174c2eb87190df21e7447c9433137202be1828c9680ef02bc00d8793031601dc0c1808d08be35d20c1c01b015e05a4213818b0a7901de00d81690f26109c3cc818b0e42) (q (ReplayFast.packedGroup 6 0x60636384dc82c32a7454096bd14f5050e119823921a1048e2d483b6819b02f4af480810199045e4938760821f139c593410d800a1e0c1994107849628c2066d579017602f416d802b0199034eaf78c4481631c7405840c997422d645308c32818745cc1b440a59a0e1c0203bc5bd15e1016e37a85608027053400940458d9a088a00ec5b506f5006e0238ae280131024004401982b21d2200bc0df0185005659a890c802708d460f400b89be124a002c019002a170c002801700320054338866915de1be2002c019021a00540098005078619e439686690e32006c3e493910b864e6c230844b078a002c3ab8ab08037043415e8014802f043400b8019821a005400986710ba219a42e993a10a02194400d8019055a530c37e4019821a005415e87190cd21f2400283c300320b743bb4019821a005415e93a10ba2004c2e985010ca2543c00e80191bb9006e0868015057a4e842e880130ba6140432888a52a1e1ffc022801d0c6e4c7c7708edb0b56006a022c0050786221c49b877680330054002931f1586367a00bc01501924a5200ac013000a0f0c2e885d30bae043400a807300a6015402d8017162e38cc5278a5928ee0844a87882714c9005e00a83c1002a01c403a810d002615140698045087e16b450b4015800a0f0c08388870032108c0868013299e001403b810f1c66103400c83c3020e221c2118443021a004c33c86690ba617546e3854509ca051c0b78163002e388c00a8de5161a090c4748b3b014a216a087c077000a0f0c08388870032058471a4077820e00141e18013021a01dc00c85cb110d01de00283c3020e221c00c8423021a004c397854502de0cf400c8013000a0f0c0838887084604342a2816f00ee4b9c30d8117021e075208bc013061a00141e188870c361ddc07e86710cf249048238d9d0b2e1654b6881432a1e1feca154077800a0f0c08388870032108c221810d0026533c009800525ce151403b8163131e37746fe88151469041e086801d00320434009800507860c34aaf92e700ee38cc0838edb08465abc2a2859502d205bc536810faa1e2d42083c013000a11142d78b8680ef004cba24019821a004c00283c30ba219a42e987190032116403b8777020e15bc2b6855709be01147d19241021e1f2419a92c915d1043e00985d10ba6355c4b7861f1aa1041e00283c300ee1ddc08680130ba6174400c84592882041ca8795dd2482043c08b85d10ba6519208bc10d0eb1043e009869115a5041e08680130ba6174400c8a7d08b101de0868019003b004c2e985d108b200742b98daa803b043c2b7886f00262aca00cc01d021a004c6bc8e330792006200ec10d002600141e185d10ba6175432581170886221c2568b0d0e76224cba9846907ee35540838077190e58fc68b8ce91daa0ecc47483e5003a0fbc7184117821a004c08b873b114a35544904117821a004ca208b870896248406484c6821b0e8445285bb074222942db80050786221c1d080130ba6174438c948b0c9604347708edb09be1114614410d800a0f0c4438017022e137c08641178026174c2e8862319ba0be4670410f802617442e98cba821b111476c41038212545a069c9af0026016c02a80510ba2174c4a6895912a2255430f86ac8037004c002820d00362e1a064c0131c7902be0818423133501de0698e51047e394a00dc01b1db5005e00985d10ba632f400b4067a9420cea00bc0130ba2174c690401380ce004c00b8005078601dc2de8887021d01de03387030025019e03b8067031101de08685bd0025019e00980770b86019a03bc067015e01dc00987210e321e742e2939115d6174c2ea808d2dc6005c33886692e4a507c28080f30dfa516c6b7844b155e2ac44fe8bc680ef02bc03387970656004c0919391283e01da057c0670f2619a4b6780050786221c00986790e5a048c1e28a6c80cf004c3908719021a040403387a1253605ac08b40678026043439087190d921e7c0e18066808b0bdc0024013830a011439780af0676004c06481690ba2175c9978669103606049b78005078619e433484611b0d032602280af0e0d01160098045065e1e5c3cc8017000a0f0c2e881bc808b02bc334871900261e5c3cc816f030a005c00283c30e4219c433c872f0ba2175c1a0932f08c2043c02286f901925cc410d40c9830a004c00b8537019106160578013000a0f0c39783bd110e1ddc21180fd030a0cf419d816926ed0626334881b002e2a0a0c2c3bd000a0f0c443877701fa004c21186710cf6174433485d30f2e05bc3cc87d10df60d7c10089dd13aa27644e492990c3a52444bc40af802600141e186790cd202bc0c58169030a1ddca1281a2830b174c2ea8013011a5b8c0578679100a062426a82a90896061416f950f0b8e1f8c1848a3d0b4d061600b818485bf29b4154c0130b6e06220c5c0af0026023400283c30e4219e43348719031610d43bb942511260a5c154879d0dee170441783108553108c50184af11f1062e00980af03161e5cb938d72831702bc009808d002e1c8433487192d9e062c52d82df0f3a05bc02282a885bf062c33496cf015e005c44982a9843620143c6844b1549062e00980af0a6e14e43349727002e1c84338872f0e32043c022818b0df21e6419f418b802e0322087c0050ba2062a064c0050ba2174c8ef8ee7021e) (ReplayFast.packedGroup 6 0x7040e280150f5600445c191f302ca0ce4a6e807b9842234a008c7030a024e84976801101f211f49d281650672350c45c8b13036a2d1a008ccdb11a64c0c49d40078402063c0e381bb25da11bc31b87030a024e840e081c5000e005409487ab02a61964008816b08fa2c4c03d40118cb24bb4064847d054a4b6458980108193196413c92ed028e05940b68339067a1cac21b92d916262c3c564851f16620044207823f118a261436586d7092a032461d41538e060672094c6370e064e841988129283e2e0c8f9939302ca555419c833d041e537439587250632054c16482850ef215aa0a9c8d305ca34143668bad23be2ebc3d082f9146d04a6381850127424bb4094815301f211f40b28d43101e2d1c51981b5833242120a9d2ed054a234c10481b7146504a6381850127424bb40b5847d19b6234c9818b12802b08040c781c703764bb423786370e0614049d081c1038a054c0da801502d611f4152832f130d00560948265002a278c1b892cd045106d631b8b8323e6059419c94dd130d054e10081c703764bb42378703038207140c78153033b2e0c8f9939301fe05943688339067a083c395843703ed054e381850127424bb432c812902d611f4152832f0f9904a629083170969043689590812216272c8294007a63e063c0e381bb25da11bc31b800704da01ee237810d11a5001e0c781c703764bb423785012dbe08040e28007160a0cc43e489e31625001e03d818f038e06ec976846f0a025b7c98f86370382001c086c7ab0b3a054a003c897000e4f1a03dc18f038e06ec976846f0a025b7c98f82010c6e4e840e081c502d64e9406d82ab00f604a458987ab0562278c0ce8ea721023edc7af910b20a622241f7810d2a2200dc099834b22864514415803107b21df412093bc833b0cc43e48b0482534bb41988129065e0674099803107ae04342f987ab050506763d88b051d3904a63d58b9a80f7071c15581bb25da11bc0c785012dbe4c7c10086370e06071403d87fd0efe1ec40ce8b1302520b9c6e5419d8662278c3e44129834206d4791407ba5da067489d8eb10e7e2c4c197832319e21e1c0fe807b0dde0fc40948034833b2c141aa89e316263d9c0ce90868557071c0dd92ed08de591a100c1c703764bb4237859f0b4615ac04d418f89c613740e381bb038a0704100818f0a360aac2cf959f0ac90aae292869f0a4e4b3428093a10e1a4bb49708b13044a2cdc00880f927220dec05b847d15921b14360802d02ca0fdc19e87250e62145459c8ab880230aac273819d20ee40cc7ca801120e5149e38692ed170647cc0b28339041e08249978b13177a4e243fd45258e1a4bb42928b8323e6059419c820f04124cbc3e645258a021c3434f92ed259a4b84290c2251331147e808819920ed146e26e84e30e05063e26e84e3031e05ac100964c86970cbc09980310e99063e26e931f0402071c0dd92ed0382138c1a58b050a3605948f98565031e420c89d9055225a272c888451b89ba06ec5af44f7908a0adc416951086970cc4100834b09c648ea273cf4f1e323bcc0088f4885573d640ce907c840313740e281bb038e138c9d085010e06139c34f84f70a360d84100847d02020aac5e6879513fd146e27184dd09ee071c0dd81c509ce146c28f833d2c46170c9c88bcc8a3f1c0c28093a1055a059423e8bcc8a3713740e3927f03764bb40e084e3038a139c3868b130a0213dc34f92cd036e2cdc38193a10662146c19e82ad02ca11f415589ff0ef6086a28dc4dd038e49fc0dd92ed0382138c0e284e70e1a2c4c28084f70d3e4b340db8b370e064e8439287310a36059423e85208a37138c26e850109ee071c0dd81c50382139c34f92cd036e49fc976870d13322c4c13c870327421cd4598851b08fa57d458a8d1e8a37071c0e281c1166e1dcc0dd807f028e05b405886f10dbe0decafa89e1162a2da227bd41f170647cc0b2833d2c461bcc05844e78a02139ca0f8b8323e605943f3833d0c86588a273d2ed0e6a2c1498f927f09ce2c4c13644e78a021b1c93192830c7a228c5a084730e251376271800f09ba1cd42b244e388de178c1d044dd8b0e166404d800f0e6a30e226ac1d924b1132e1c98174898f20340ba44c5866256920dec69f0379019eafc971d00cd12fe058833c896b082419d44ada8620cf21aac3870f8d09ae3b483310f3e0c7c1aa4005800a09aa252c0050a3504860028120892f00145bd4441800a1102249c0050c2d003e002800e891f00144964329800a0ca20fbc00503ed0936002824c891b00144474471800a2a22235c005183911a60028dac851b00141464285800a0a12230c00513cd01e6002807888bf0014af5445d800a3602145c00505151166002964a889700145004343800a0d0a21fc0052cfd10d6002858a8853001431843ef800a193a1e4c0050e510ef6002876a81830014060437b800a5b921b4c0052b910d56002865e866700145a940a1800a0282195c00527ad0c1600291be85ef0014ace42e7800a0cca171c00523b50b7e002891c85bb0014aa742c3800a11c215ec00505850aa600285e484970014ab24239800a5542068c00501a1088e002938c82530014094421b800a4f82108c00527890836002930083ab00149c341c3800a47920dec0052395068e00286828317001439941898ed20fca0c2c38d17ed))))) (q (q (q (ReplayFast.packedGroup 6 0x224042896521d607cc12b822f222a01047d6808f03ae4122047c22f01020224042896504ae093c86b90eb03e600ec08990ad1eae44540208fad01ca449c0a5808f224a4c54422819d024b074483d408f82963d5c0728257224e0204044808512ca43ac127822f0012023c80a82cf02ce0782047d0d70076012c0048e8509a644642068811234a080c196848080830394875804b224e023c15c954d1056219c9ef821d069a17dc1879049008244940ac84cc82271404004c00920920494089912502b207048564113824a00248248e850b7242b40ab81512206405409381250b7242b4004904902a2405408981470289049e28284f90471003600690ac824b04d48568281024e44942da8135215a06ac0939125001241242d4912301da2fec27f885110a6215c7518863116e060c23281d903ae44547d68ab52a2255f496182b1057200cc1d8911921d611140928409079a089c24e8627224d060e09a90ad0356448c5fd88511d4603b40049049268e0b22093c0092092049c0c19014824f002482485a9024e138409a90ad15ee0b94a8b810b198d04d600481c1209102ae07280df1eae4c6c7d64009801204d2036c32f21ad00262de91230012071466840098b5216f40dd85b9224a072c80a800900da4464891840f02ca41ec0f4911d04fa16341428c2b058a3d5c01b819f01220b4c0558fad1042209402780f3240a4ef445d852d045e12743169227224d0b160b280f91076113c32e8fa911610a16221844913423d5a13ec40f025e41ea0fbc19f015507a62d485bd037616e489281cb202a00240369119224610541da9125081e41ec2d4858d2b2a548c1fa84431f5a11941bf406da246103c83d811109be4d4a004d123081e053c83d84e909da44740368f5717ba067c0488449015620744128ea3117607a424c849d2232119426f89fb00120ec4963912680db13b488e907b01f207147d68cd100da110c2229595223101b6276911d09de13a4207814f02ca01241bf84652586446426f81f712b6449c51390d700da090c197910280db01240a78a27007a103c9de806d24ee22d444a8775093a238c1e841f7811208bc1fa83b1160d072e0e581bb20f6066c0a481110b7a448c2d4812b106620e475188230b724494207952909d213b488e81e9223211141628f5701f20714668828504f907a6a8a92c31f5a334430141cb89c216e4892417b8552583a09ad0ad026a16d40bd9125223216341914135826a17220bdc03d215a052c0d580490b5216d489284df081605ec7d680df0206078c507940b202a214c42a84ed045e072c902911d1eae499c02a841701fa00348f0907b22060d4ca96417b8b6a449485685a91d0a074423d907b03d204bc7ab84e909da527488e93d1082e1b3423f9579041a550a09ad0ad050242b40a581ab224603b42d4817103ee54b40bd8f570a9615241aa81351f590d56076927d2a5a1d8c274811102962fec429886310a2212c75185171d0639fc28980930d7a4d1c88e84f102ee1afc12f846508324b0c1fa88c3117e0c4c88c83b10cca241c22284090bbe0f3209ac135009e03c40ed91150f7a0d340b790eb049225ec1b1417ba15a052c0d585b522462fec429889b10a2212c2d4907b01da54b40fb8f5710ae01244fb936902f63eb41b2804f01e20be491b822f12f655e42c3859303b6110c88a857f073e15e21a5d5791f59092e198824a864710742d683231eae114c006907b03be447420284ed025e30ac2bb855f259657941ef8555256e34da191c1e90503003483d41e982b216b40d580e503c6214c0e59119106a214441f933d202a060c824811124fa54e4274911d03bf11cc96141cb8816137cab8416796122142006c00d17b6059c21185a903d205bc0d58e850662074c88a8753038614f2006c16703d206ac0e581cd0b6a4124891814b17f6214c41a800d2ad640520e5ce8504260cc427494b1202a21e482481cb09f2141488a87530315059e0e69049224a16b40ac81e90356077c0e88fad01be078c4298857106a003480a8167065a0cbc49a90d712862a5454f93150b92161c8938257050212ac54541e983a607340d581cf8f7a29ea0d5c19520f606ac0e690488357077c57b819520f606b4888832d22060cd44af90d703563d5c0e78fad01be074c09a910302ae1ef488a835710fa220413c88552bba2f6c0f441cf976e550c0e481cf21ae09e4824887d22290be620784030812449488e9119090a13ec96142e581be0b260eb8fac85573a1407e845306f5001634f8004850b0a142de9122850b16a40af816d02ca05ac0a39125202a13842078cd10072440c8248059138e20cc41c883d107e48dc4668a1506a653ba141c109270a5b2213ec1490212216c095822f107220f44ad8b8f113e2334893911907a218ac933426d8d3a10bc362928b05ba1234a16420fac220cfa100d597074107f604696e083ef11240be41b990a620d400641b5a34607d48fc9624833b04441a681368037023c02380e5006e006ca054153856e005a094c47321fd04362d182128193131c1db407b872641d200ac1b92bdd0046000818e800f063c0e381bb03824bb423785010c6e080400382130b42004498f96df002a1eac976913922162224086832f04fa2bf200ad2ed0f5601ea008c1c703764bb4237800704261684100818f0c6e) (q (ReplayFast.packedGroup 6 0x70482484ed223a002427480030426147428c814f038e071400d89e305623eb40dd907b009208a40db91f92b320dc437d912704e2284cad391231eae334401b8873105620dc9c593bd26d6440c11e804180da4052016c01b0562002c0e09049037641ec0e28fad038e012400183ff005a4494276911d082e106c20a9123224e4464668803d2a2220ac9c593bd220608f440590d719820b82016c1c5000606ec83d8fad0846107c20c9123223244741d995bb07d1006e00182250376071c18d801a8053024c211841f2246446428983b3247d006e0e39115000608ac92c8b12801706ec83d81c51f5a024c0e090490222071c88a801b224a01f4422882d0016448c66885132a9a5444062911d21d60ac42328789037641ec0e090490222006c892807d108a20b40e28fad0016448c66881c7222a024caa690eb2a220ac4893931525b2435a005c1bb20f6006c00591248037070482481bb038e44540e28fad000605b401680290202006a014c16d0006002401489b109f64662014c1c5224633440e09049037641ec08881c7222a3eb40048e85223a20c4020840300520f9c422901512a6012e2699102805b108c20f8419106100a641688a92b0a144c1d28f572246029488c401b98d2022c87582db0572253a005c1c12092044403e8841106a0024156933d2029000e00d8029000641ec0058351045e073456e402980060b3483d401b8006074c83d400380ca006c001804b01020224004802908aa01a42d6912508e646e427d870907f500a60148fad009600240169123001216c489284fb105d01a60148fad00960024016c213035613a406f927d015500a600581570036000c025822f00123a14aa18029224601a40168485293900b68918663005901a60768009089e06ac88c85af007a1024283402d81ae002c0048e85041a084416c90eb222a0d143888baa8053025422680f705ee0e1200dc003088605c40058f57022642b45558157027e3ab442991ee8007012c00580810112002403480591f5a044c17a90ad01be055c0b8822f010a02040449123011e006c05b8003005211949a3882b0f4e00e40999014803742b47ab8aab0035000e85680bd016e00b41fa84e9000602ae28790488007037c0ab811128ea000c422870b270a444414e90d6811f1044204840f224e446489284fb06cd01a60428081001201a40f790ac80d3012c00489ed224655e47ab822f03ae412417c83ec8097012c032c1132159012e025911d009a002c117815700d23d5c3d2803701ca019457f912280cb02240398081010a08bc005911d00ca012c83d80691eae1e940478fad00124b4a047c0e5006e055c00480ab224612ec0478465043e449a055c4030035023e02680090976130c23289bb268e20ac3d3894b08024494b2e911880d301940408069011e197405e408f801229b2034c1ab0016055c025907b00ca4474026822f011200242a3859d1f96448c5ed840301da02e4a05885110964da2025c1cd223a012c0dd90ac8097412400481d30096002c824814d06a208bc88a87bd15b204f2032d11d00ca331c0e090ad0356002c0ab8443045e01a404785ad17b6542c892408f838242b40be81e31eae2144751808f2232029489185130591023e026803d0802502a034c1c105ca42b2032d11d0226002c1a884432092053485681ab001a41ec0478fad02220204039800903b644543de806112a6161403280ed108220fc7ab912310c6214404a845308aa113423d81e501b244649cb87eb076601a45d4408fa09208bc00480df011e1b4ca80884f24fa21042328bdb0aae3ab4474813f2232295c7ab408fa0920024025c4e909da20bc8924041838a2ad2005c22f010a0204044910312ca093c12b8113215a0104047800b01564474093830f224603b486b803b21d6012c0048e8503562f6ca05815902a2449480a84d30e2a18a4af185f30c2a3572093d12304ae023c12790d701020224042896521d608bc040936720f6049c0a581512092531480a412781da00ec02588091d46144c1a540aba206044c856800b224602ac12790d7007608bc12b8041011e0204044808512ca43ac02580ed246e215c05cc1ab17f502ae0a5815902a2412489295752029002e88182570082023c08990ad049e435c01d8081011202144b290eb009608bc00480a5223218a40558fcb2752110c22a86d52d6e1c24363949d1f5a037c05c90ff01860ec427483cd0016218c89288110a06052c82440b9a24e447418783b30c5e4f541e640aba206093c12b8041014a18a488c808f022642b48938081011202144b290eb0012119405584c3088602e488e83b3257a551205cd103008202940408009022642b48dc80ab88ca093c12b86292232023c86b803b01020224042896521d6012c893822f00121b5494586c5060602e4055931b20f63eb49a3882b114e23bc3d395450c6a052c0ac911d0ee641242a19124814b002452b94390d8a0aaa047d1270012104420684072246446488e8a5728720ed40524041a206044c856824f21ae00ec0408089010a2594875804b04ae449c7ab8041011e07640e981db209241ec7d681270822104c20684072246449488c93112239049e072822f01020224004880907da160c75191230886561423284ba811f42b40a581d92091010608990ad1eae093c86b803b0102) (ReplayFast.packedGroup 6 0x26a047c1d3011e16f4381808f811e250c1e080a9014a194a054c08f074102960558c14811f0294055894300de01d4198846f09820e5c2d2859d0b421a9c0ba93890f920e1c05489ef011e26aa052c3ab074e5b04055848913de27744c88963143e1d7434680a4817311e425240b7aad629e2055c94309c602ac4a185751a9902ce4a183c11ac502ae4f5894306621a6c2e387c929160002054c9430aba265a052c6af0db9023e4b1967513b9022651d849114890196358955c80c72a740c28ca480c32e5c1c68a7a80af00bc3a5404b866226740c5404791563042022c5cf218101060008160805b02341354029885613d2010c19524f9006e9538002801b1954095400ba4b20a7a004c60109064e8a001c02d1f5a04940168fad001a448c00590ad00063d5c07280291d5a008489280452092052c0048111032204fc22189ed223a015ca9c400d800600a47568021224a0114824802d1f5a002c8568009001a41ec43283c709d213b4a8a911c80070084892800b215a000c89185b10035000e0168fad000613a40109125008a4124276911d2a2a44640148863001227b495084430762137c1c0401b80120104001c003109223340109125001642b4022904902960024006907b078e448c0529119081616b40544003805a3eb407880452092002c8568003008e006c47586d3222a1ef41a6901520f643ac196832f2ada099caa14029808a41240168fad001642b442080290da60492014c841008e4454022904900360d34875802910a60084892800b215a052c0168fad00123a1427484ed223a1214a4e82d105ae012c89180ed0b62026c0f1404b83aa27b200dc00b215a0114824802d1f5a006c092402990a6002c856802d1f5a3d5c072802903a22aaa014c00b215a01140314021801642b40229049029600b47d681d10052214c0108f57155647ba010c02d1f5a002c85680212246076c022904903a241ec088814b0052210409b87bd02de44540ce90eb05f203b4024800301e22ffc4d88961083e449c88c803d102208f486b81b52b7100a60168fad03a241ec0ed804500060024742886300ca05a402580f117fe26c420f84272af25494060911d2232449c22184fd0766568418690d701a200a40e7404b80ca3ab40168fad001642b4010912303b644540e8907b01da011482480091d0a2aac43280610095019641a802d1f5a002c85681d120f610ec80a4021801642b40229049005a3eb400189c902d205bc80a91030212011c88a87bd0042211c420883f110a20d442886a101aa5c4c86b9111176e3d5a023c02d03b63eb2022c2c9005b00b483d800d80160032020c4e9042500b600590ad0006002401682b1008a023c8248111066201040c9802900ca444486b9103000208ec3b9835b069243ac112822b005e1d9ca92879e8083023c824800b215a052c06f80ab0016023c82490ad0296037c0f0802d011e4124088809302ee097c4fb800b215a052c044839b008a037c023885110a6215442b8ea3107e469444080c50da6006c35f8763099e0c4c05987630d7e440c43d832f008200ec86b40b3801642b40a582b100063a0c73f89db21d6482411292d910da07c486b895f1212081439c835c81572134a6f408f83b20226005804502e202fc0ee802d222a0ae487582b1000650c42d1822506362c4a022c171001642b406f9015158a0114036c83510a62e2a022d015001642b40a88171158a011456b406981661512022c00b215a40540b88ac501be2e2c2329015001642b49dd8171158a0114824810b012602fc428884b02f2151c0348ab52246542c99e912480d3002428785a72586135414f96ca808b40540058171158a06e480a800b215a05c456280df171501062748465042a085c91b880707fe0f8c1d883f5223900b60b8800b215a037c4948ea310a2010400590ad125220ac421804520921b4c2748111029600b4751885101be011c0048e8500da440c3859111066a435c4af803b0f4e0ffc044809b00020ef419880688113002c85689291d462144022904902964f72036c00b215a24a4022904902963a8c42880df00ca0782034c00b215a4494a9c911d0b62448ca1793d080cb002c8568193065a4442022d4c5001642b44948ea310a205c406f8040805b002c85689291d4621440b880df008202fc01682db21d6002c85689291d46214406f804503b2018e56f9048808b002c85689291056219c0c980292222435c1968063046100b6875800b215a24a406f802d008a29d40c99111065a018e8818349298a4122022cea310a205c400590ad008340545628b8a805b43ac00590ad125220ac433823121ae29d4014c171001642b46238193066a444200dc14b2695002e0e09049037607140e3907b1f5a4454088801b21d60ae41a6800b1056210c433895329de08c402091028017070482481c5037641ec0e391150016006c8758029224a05b47d682b905b613a404980030012544443980cb01b633447ab84651362448c88e84230982195c1f295b71d9a260a014c34d1f5a0ae4274814f09da067488e8847108a21ac416951100c6334411091230bee4f4200dc00b09d2070482481bb20f604440e381c51f5a01240018009003600b401981f1008a07d43c390d707fa00ec88e84ed224a00a4521402d801613a4004802d00ca290c89240658016))) (q (ReplayFast.packedGroup 6 0x3d847dc9579293a113422a82bc802f070485d804d002e16b48a4401783ae073484190bb00be3ee40498019228201c481181510216005c0ec913b02a644440579147037e144a00bc019228207348418fb902c6017c00b81d9227500660b1804d0b52006420c853c809b07348418071204642ec026805c80e30064a184017812642ec896815715ae005c0a98467057244448a380a521ed00ee896823b02fe437200cc019204613fc8a4850f2282101485d84e9009a54c200cc5110a1242ec0268eb1007608e400c403b9d6200ec19490dc809b037c0eb8fb88033057489684ff2292143c8a08405009a42ec0ac84e900be163400c8d7d253e444403892390486452a02fd4c5039a017a04ad31b04f202540788eb105260a2414d90dd0586527421082b105fa0b1c8a589bd059643dc89f914103e6080c9b293c283233ac407680eb01be451c8888fb92af2550c355844d05120b0c15e949c82ff44b47588235047e090c87b911102fe452a051c19526de420a02dc05b014627941958a5c83130a542f39610830b10142059141076a44fa0c1c6d5272d05fe9b68031068505f63b3876f0a8105e62dc8a4282ef1664109416faa724ed40b741738a7a1da42a2416f89da0faa0b3c3b508ea1144acc860903f20eec0d1406f848e01ba052c24701490536b3981a7036642da089c113032606947f0414783a62e120a2c4b7153504fe49f8a8f0abe161c549413d8efe0b9a09bc0ed120100d626c8034826b508c0f7408b8116316c098c33107261a6c3e4408ba7121eec62b808b18c204c42c98c54821f1b54184810f000504c60458c530bb21b545938c61026223c409a8c5d2dd22744b20827a826b1a1c2e687e306022d74359825b0f5a30a435394148263245c2ec86d5072a3174b74873923665a92045c08b126204da045c13518a604c40458b270c3a31643b3861b0d5e1a1c2ec85cd0f6223c42ac8c290d4e04fc5ae825b11da30f40fd91dd027904fe137831d074e1b349fb8053034504de29d8ba481171a1c09b88fb22f223dc3e996810e9e0e6c045413d8f620e4c18a83328117022c62841378d5e4fe436d91d118521a9c5938c3d05d610bc1538b5c826304c462e41358d0e315409a8c5d0ea2189409b886911fe0e4c18a81fe826f31743a88687164e0bac13d8393062a56bc489967c826b1fc41c9893482631a1c35796dd0c4a235449888f10b561b62062c0d5010e0312093c28f03a9049691e88188227419c0cc8ff281ef157c61a40d993fe0344b8a404b8fc6246a011c023009502be01180ae81af008c0c440d580460fca068c0230d91016e011805a8197008c4b440c9804634f2062c0231a6102fe01187ae817b008c69340b380460bfa055c02307b902a60118d8e814b008c4ab401f8046007a051c0230bf9028601189ba813f008c3dc408f804626a2045c02313490226011899c80eb008c23e407380461e3a038c023132501be011897480cf008c4854055804625b2029c02312cd00d6011803480a3008c04540278046009c3f687db0fae0b7c4c4834e809f09a49df4027804e12bca0b8258804f009c1c886c30d3a1bfc37c8255009e03fc18381bb2455013e18a83310f6601440e18051004e164c027927f061901462e48cf70219013e36187b306ea0c14171836a804f013c2d18026809f168c01186c32d5a4a2c34e86fb0dfe1094259804f0f660eac4649259262650a439193a301420744028955307a605fc01a40518046109418a869d067a0cec12883211a4e194496d89df0262082c01a8471014209d4051404f80460c5419887b30eca49fc16f83f3038626041b5402787561b0c48c9313013e2324391942924b24b4493f831524be169401180672bf21914a5083fb067a0f4c58d4023809e008c4a18089014a026c0478a5b19ed00965fe90c0804702940448053004a009c18a804f004617d4b1b85a6809f029438140239286009cb608073015601bc1858023234e0094052804f03a61ff405483930351013e0138315004a0294044808f015601540279691030e169c3fe839306fa19dc3408486804f00944a180a5015601bc0118073004e469c381831100a202a41d78b1313a5014605280ab004e01bc03983110e06008c8d38053009e0b6c0e980b2804f009405280ab27121ff2012c0a500e201bc0f787d70b3e0224038806f004a009c027805100e601d4b2788a109b60b7a054c0ab04ed02964a180a50742365423740a58b52022406489428113163438183c1011202ac03780530046013c03996c1234e0c4405281d305b609dc055806f00e60c444a18023234e2502052cd63128502262d187030156250c0128023009e01442d08599031a0774052808914a2157452240a59286282c2ae8a0881130e6c0128023128606341e0808f01560294054817301122812052c0a5015326dc4da8557136502960128023128606341e0808f01560294526899701121f141b640a5928602942b18c54814b15744a1408f81560294047806f00ea240a052c08f0b760294055806f00aa014403a85b50b121f0c8fe84bc811f029404780ab128601c403780750152130405e81ef00e201bc027805100e601d40ee859d114102f604790e7014902a62d490e702e902961d080ab00de01d42608943014a29542ae859d149502960378075015613044a185750b42) (q (ReplayFast.packedGroup 6 0x103c41c9237003213b48a084e9005e4a7c2d48b8300060904119804e8033004c8a4801720aa002c8118109003215ec4194019802e415400589c72045003600b90550016408c08481490032003401090ba801b00bc2d4805f003200348a084170026452400b90550016408c0848149020212ec221803309d2147496183f5227e0ec41e58895107a04b2019c019002e41540059023018e06ec01e400d80be00bc2d480132292005c82a800b204604240a48049080a13b400c803700ce0404019913f001a01ac221833680d7063c25c400d8026452400b905509da101400590230212052430693c9001a110c31596872295019e0059023002e415453c80c680bf00c47dc80132292005c82a800b2046119402f847314e6450202fc01322921014239914080671074117803b02d60142018c02f002645240e28cb2805f00bc02f8013006213a4017800b013616f49468b2a806300bc0099149002e41540059023021200c400c93528063004c8a4801720aa002c8118109029201ac207840b082610148a3913f2296450453c80d1225a00c409d88471082221441a89c70a460d62018c01720aa3ac41a4816721ed00be01980132292005c82a800b204604240a4804909d213b48a08019025620e401895472a2600bc8a34031802e415400590230212052400c812b107a2334009914900d614bc01890bb023e1dcc117835325c244b2018c019002e41540058103204500660099149001613848114013802e415400590230292004c2d480312176006403381b903c5019e018805f801629e2018c5b90027017c0098031228e002c811908300ce42ec0768b0a80cf004c018914700162cac841801720aa002c8118109029204ac08f88331d46212c0e281c71f7244ec0498067073a22ba033c0e32a21017e0dd805e804329e40104037807248dcb6440138016408c009841f006d004e0189147002e415400590230212052401c804900be05b4521854509d21dcc09c8847108a2214033912d002643dc037800301de08fc91b840305aa4502033c01720aa002c81181490072012403387990006452c07784111a05017e0058a790062451c85d85af152901760e3913a807b002c595403789ca44fa019c00b2046005c43c90548063002c01985c3006100ce9ac8a78806342ec026801720aa002c81181092b450086036812a80170084005849b228d002e01e8021002e415402f90830016036c07f80f301f2000c7dc8f61006e00c48a4814f081e01c4232846722824b0c89f803310822114756882d03d602b41749510806700f402f90830016036c01080ff000603cc7dc80f91ec200dc0189149081e01c4232808308ce45041fa8033002e4154040811100fa0174a8895490562089487b405d8042002c07c8f61007a017c84180db01fe000c0798fb9006e00c48a4840f00e211942339141258644fc223808307ea0ec46da882b10522274756838100ba563c28c809a80e3005c82a8111268e20ac42193bd2a7209041199141009f452c8dd90f6806300840058083007a05e2005c04f1f72038c02f9083012600c401e8021002e41542dc89f3227e002c0388f61033e55849ab89f680e300c401085b92721002e01880210b72013c7dc805f2106151c005814127223d82005c021006216e40278fb9007a119423385a72282071c005404f838a0082018c0312292103c7b080e9089212242fc805f2106067cac6882511761264232801720aa20844218111007a54e48a092c3227e116c26f8c28806312242fc805f007a00840b28213134220ec1988935009e1aac02f8021278e04648c280312292420c01e8591038a2adc7dc846722824b0c06183f5258e44fc320933b2cda137c606404f81a60c54027838280bf561c010403d8042561c01e913f014a4524205805f0b52137c04a405f80be4504286802102ca3ac4125405fa10600f489f80a52292137c01e913f0766005c82a8111014a4524205814f09d2008403e935302de2104422884910c622a44668381079e0e9429584430c3e1194245914b228e0404b43403d804200f42dc8eb1004200f420f816500e100f601e8f61229213a4010805f002e4154088809100fa2114416802102ca07140e38fb922760374439954d056e43dc88880ff048e31a45c7841d2282552c8a3405d812216f48a3844901d207da01ed149004200f402e80952b0e268449a8a110b1a370204ac4e90042005c82a812f00bf06ec841405d8b5217e42d08a56807b008407c816507fe103c2098405030a01448a3914b228204a42de863f287100be0ef913e804300bc0109149217600f42d68a94805f00bc01ec935074100be017936f00fe021c0109149217616b45108c8701ae026a017d0bb032a420a010d0bb02d2028c0b490bb1d6202bc2da9147005e44fcab580c12106107c00c85a9002e415401084e90a821dcc0a580491afe1e148a5893d007604da017ceb1012a02bc2da9147088a102401e83c3217600642d48169002e41540a580491d6204cc0608031005e35fc02f914b07f245042f78241046e119c02e40af952a3ac40b490bb0b5e451c2118070814b3ac404ac4fd018101c60b980c080bf10640be96e280bb3ee4888887f21ed00660768019228d013607281911ec1006607580e501be00648888f611f72127c04a40199d6203ac07280df2222) (ReplayFast.packedGroup 6 0xe62072c00d1769038e0068b6481c3003454f40df801a326a06ec00d17f1036e0068ca881a7003465040b58b3202fa04cc00d016a0a5c04c8d2a819b003458240cb93fe0264ad440b38166069c57340b39ef206547bb40ab801a317a053c00d18f902060408fe903623caa04ace1b033e368a049d17b0f41022e006809480f700345f5838d18dd01960068a7c803700343fe801a808307f42d3402980fe020c1cd8b130d8e02cc0f3400d80520034b54401d8656169a006c599003a0034548401d8116007400683310b32010461586a727b24e2452083870c322ca2020c5730195007600680930b3231aa006c09300822a6c0458065003a029c9c4807b012601043a1800d0d762ccc5fa968d1761029e0208093019615cc61a407b830e2032032c041012616746244041803a1d0c02093d90156022c065875b11ee24c4478859d07262f9c9c48b1d0d1a019417782ed014e2fa2020c0cb015601042b9809317ca03341c9807b01a657bc18489f5000e06a2055c0ab0082356c06540ab81b602ac2ce93891649036e055801d0e864f641c3808b0b3a098c5d140ab8156032c9c48a6f0ade2c9a055c0cb092200743a193d9070e022c3ad88f7126223c4131868d00ca523412082ef174a029e248875b11ee24cc29f892f1182146427991970b6615bc1f1814b014d0076049808b0f960072049c5c701560d94065808b0f96024a055c131150204c4065856f17d1022e014808b021a02aa065c02902ed02ae0148c8b0117022c2cf8aa0814b0c7c058408b8b3e15f2028c0510156094c7964079a69e129200ec0290ffe007203bc0a500f101be0378d9922d100a600e87f301b600a4198839327b230d454d80cb0ace31e2014c07701b61fc42c9891f194e0cc49c48393101a439c18a87bb27b234a40b8839b242a022c4898c3718da00a40658c7a811705c46338c310052032c63a40778b02036c3f9833107264f6403b80df011501de3f88593123e1fcc06d90e70736329c90a839301ba16045208685062a01dc19893d92712022c2af9075186230dc4fa93ee81bf03dc63c40dd8f76036e06d85930fe216a40b081750b0210b206dc7f10b260dba068c4a70ff102565828094819b061c5f240c7884a040402840c594fe3d3a061c3170962082419d8249098902be18a92068057569c98f802b25c60b7203ec6c70dfa4de42f4807c815b0cc418f818a814b2be483882b91f2500e601c84ac81471b7c37581a2813b1fa44e7409587320022049c68902c1024619887a10ece28c2040c19f03363c5203ec6671ad101e657c907680e70944039407798f6244c63a403788aa00da038c58d0b52048c265873480db01b410080710a9a2a3a038c06d0b8e317a037c4e1205101b610085c72d2d01ae3fb800880cf2d7cad387de801b0e1c9ec800c80bf081c136404b804e0e6200dc30900350076025801d126a0e4c237404bacae010609f8a8a803b0074b2b93890082071c0e9825c8083010419887c10d364e2402f804b06621f0434d8a9b126a0e4c1c39389154229bc53d96751501010649a8393008224d4000801d27120cc43e0869b075a017e1848145000500769c483310f821a6c02f864d003a47cc49a9657100a5c3c9b7970680bf007419887c10d36595c9c4800300be115c2b989f480bf007419887c10cde199c49a83932cae4e2406682e100be0714b879707013a04540bb818c80bf007403381d12e1d007600e93892cae24d41c983310f82199c337869b00be2a54033806d00d6058495b87b10612492c40295c5004a28b43a98abf199627cc0c58785067d00769c49657126a0e4c19887c10cce19bc34d805f152a019c03692b70006051406682e1003a00945169645157d01b667b924b0c220b845d3406b926a595c1c983310f821a6c02f8a9500ce0584046865b19ed019e9c483310f821a6cb2b92b700ce18dc98f866d0ad60f146658abf0cc1019e9c483310f821a6c28096df2742595c31b805f0cde199c49a839300ce0584046806b01ad019e02f83310f8219b449a839302c2019c236938906621f0434d85012dbe4e84b2b863700be19bc33389350726290c06a806b81e60b845898b6080cf595c535405facae167c2b5810c80bb1c7468c404f86620312026c7b3092d01260898898801b00341c5403d8dca118201dc593021900e63958440806f03f45c0403380f2117a018c48f118900be3f386431ba100863058b6c803f02c438e8725003e1e7200cc99f003240241a48fd280330d1c1a28fce802f421c0cc902680273d9c0d79026801b00341c6838916850036590838f1845002e3b4808d0f3d0026004800b009a42ea005c00901b63ac40e28fb901c6037407091471ec244442de800b001a4e8403b400d88e210a414481d480171ba41bd844d0499002600c912d005e004c8a480090a32003494f80311f7216a400b90550016408c0848b83000606ec0e3807d210613dc89d40198016004c004965f005e452428c800d228e103c94f801720aa408c084803906a200ec23b805c8013005c82a800b204604240a4812d0026452400b9055003213b48a084e9001a451c207800b2046052401c80491d6220e491b8021225a0a0c11a823f0486437487b9111229607d43048227001206248e682bf0345008600b90550092002c81180390292004c8a4800d228e)))) (q (q (ReplayFast.packedGroup 6 0x462012c03b000603b43294021807603b200ac007064e1c94395803b000603b410f865327220202005c501274201d40b2822e8007001c01680030f0a1d643da80ac80075aa400a87cb01da001c005802103765c1cb68821303a6000c0e88b71039a1dcc0c3859d01d2047c13c814503e2009485a8d0b05e100b60dd80150f9603b400380a50042084c0058cf72e0e07340e981d12bba5b445e281d701fa08740aa80590722000c221806f016a0cfc5b88783151a15d40784021802a1f2c0768007005a5aa200ac0150b46001c00a80ed01b600b40a88c7e802b005413f80da802b15d404d400b800e002c1bb92d1001600842ba855d00290086003832d2ad600ec076910702821da404d4015830e029a005d56b000e0cb43b98331066a03a413c800b007603b41ed8b13298a1e7c3d1915b2266438c3b3815b11a2008487d81f31119002e00380e900161b3c3b287b304ca0cc42cf83ad03a2116414c82e08017001c19683312ad603b400587a301a606ec07480ed042633dc02d81d1084a074c4938171019d004ea62850b11661e2a003c007002a004ca58822725d9004e00380150026045c0f04013802a001c00980ed0f6604f2009c1ad019a0054003832f0026425405587650ed21d9c3c28783021250c403d90cd1446433c81f84eb01ba0e345f840dd81ba039418980df064a176c07540ab9c6e0b9a00ac7590076078400a8599042615bc055838d024d0056003803b01da531483a814b25b2005401096c10035005601d81e101ca0e3c58c96ed0eb1004e0038165002a088c009800702ca07bc07991f301da53140e3802105b62a1c5a242238026001c0b281ef01e64e84280807523e60cbc11182a501da006c54382db01c5004e9d0800702ca140403a91f300260cbc152801b0446078406691eb20ea366a111c007022f1ecc3b282e68027001c0b28013002b1ecc3b2822280274e8400381650a0201d43a380ed0026020c3b49587012a088a009c0b10f3e1e8c303833a800f08c411c82370466005411c96a904624e84280800703de47cc03a80f30b3e03b408481c7022e004a003c361067a001c3989184847306ec1194237803608d697680cc846700ec0768a78846300ec0f0422facc2047a114c1ff0f2607e2113d5ef00350896066822183be0eba02ac4330d56015210fc331014a062a070c0e1026e1ea454a421d853a577210cc0d114d1078607680088347078421c81a2842f05fc3b2844a842b06ac0074017802e00220a7c14f2a721014276930c82e703a419e41718cb20cac17d9366825b168c15d410f8f020302069c7170e3e1e7a067c1f102e6033c493401b8076006c069813702e203b40018b490ada043a069c3a70076034a093cbef0ada2fa200dc12700360e9c06e401b8076006c2d4812d0b1a006a093c03b06ca034e045813701d901e63ef8d63024e0a8c03c4093876a556404940118022034a00dc6d50035012e02580d280a3014406941818302034a014c02901a5032e06580d280fb01f406940d981b2034a036c06d01a501c603880d2801b003406940a38146034a04ec09d01a501ae36a806a80bf017c069402f805e034a027c04f01a504d609a80d2837b06f4069418f831e034a108c66301a5001600280d2841b2d6c069404d809a034a105cfc301a5082624980d2801f003c06941318262034a103c9ff01a508163a280d2840737640694201aae6034a0ffcda901a507ee5a080d283f3306406940c98192034a0fbc46b01a502f605e80d2807b00f406941f593d2034a0f8c6d5275107ae58680d28087010c06941e986f6034a050c0a101a5040e08180d283cb24e406941e3abf6034a0f0c30501a5077e17b80d283b74de406941d9ab02034a0ebc6d52871075616080d2839f12a406941cba4fe034a0e1cecd01a506fe10380d28373499406941b5a3ce034a0d8c64301a5034636a80d081db1b5407641af8c7a034a0d5c7e901a506a63fa80d2834b1bd4069419f8de6034a0cec6f101a5066e37580d283331b9c06941958dc6034a0c9c6e101a5064636f80d283131b1c06941858d8a034a0bfc6c301a505f636080d282f31a7c06941778d3a034a0bac64901a505ce36a84c082e31b54184416f85fa034a0b5c6f701a5059e25980d282c7128c06941618942034a0afc6ff01a5057637c80d2804f1c040694011804e0042071ca7527ea038a0accd5b28f500d62c3803482af2af42644011826e004204cd6d10131054e1cd8a32806f00dc9f241518ab6118a069cc5b01a615b409b8c8482970c5419d404b80960eac4644019803206cc15041498f322dca0a2c0b1084e01720a0c2df01d100e60af8038807700ec2cf946881af021c03f853501ad04fe0d081ad20dd012e2c9876d0095005600a92d0810704fc0418178827f16e4a60413b81de002206ac7b30eca030205ac33101aa4ebc3cf40358b3e02d2011c7b5006a008a056c551015901962c3859900970194109400d801a012a035c00d00d504e6006926880c700340314137801a0e82098c00d0e0904be0068260825b00341db412b801a378a094c00d0431048e0068d1e823f00345514119801a34aa089c00d077d04360068564821700343aa4109801a373a081c00d2d8d03de0068e5681e3003450640ef801a1fea068c00d01a103b600687fc81d7003464940e9801a) (q (ReplayFast.packedGroup 6 0x246b187df053a57bc00181ab0cfa19d403c81ff0f2a06bc083811f02560c6402981e903ca00a4009400d801a001c00495ef0fbe04e46b14011800e0024001820b002e2c4c04c8048801b000c0078011037e001c004800d2bde00565898013875e0492008c003037e001c004818900f20842006c0070012000c0bf807903e9001e004800d1ac6001c0008010801b001c0008011001a001c00480fb02720c54ae0801c801b000c00680710026001c0008003001a046407480710136005400c801b00ca0dac0ea810c8037000c67b8149004d006600180c927c90056001800d00e2026c003801501d20c543db82b100125784aa1833f25b200645028009016616bc15a890e8033000c006807100024f94226803d08d2064c00c4015802a001a00cc037105e1e8a00ac0e92c4e038a006c00700020034008c1c70231003600380e9001a000c008400d801204dc0778652800f00243ef81370012000c2808007001a03e49c893a5067a1f9c0d89622801b000497980cd00122d7a003c1370a02000497980cd0012000c09d96470f6605fc19c802b16bd000600480070fbe005400380010012000c00c80e904e60c540068d630cee19fc337800308e20da40fd4019802a19dc33f8003003211c40654019800e5c3a00ac007001200541478d62802f00241d78b131431005600380090fbd00363ca81b1041d001e004800d002e001c06680e916bd001e00680170006000400480070352071c0e2850104de038c30986a5162a01dc0ab8dbb158e065c6d2400d8006000400480070352071c0e281c10a0206ac34086770cfe09e40de81df04ce2c4c006828f05160a1cafa8dbb01ce050c179887510e220dc7518015018a21cc7c08f95007e3eba00ac00303524e943ca810103b5003600180010012001c3408677037a06ac33f81df162606a42808267038e07140e0818f001a0054064879503b5005633f86810006077c33b81bd001200c44488dbb024500365c192ea800f0034003801500322e0c00f833c8033000c10380d90b8612fa00ac0030d0219dc33f828b050e081c06c85c3014a0cfa006c007001a03a433b800304e609bc18a85010d4a076406c8c06801b000c003800d17060362006c0030a0200ba003c00300d9000634086770cfe00240018015000e003400d96c103be2c4c2c996470a02168c0188267000200e45af801900c6018408940018b26000200dc00d0cee19bc0018017003603a4012802101fe06d2012c0090006004407780808043002400d80e906f209bc00e800d0cee19bc00181b4803b094c183401b801a005c00a8009046a2d7a00bc0f9259d003600487df002e005433b867f0012000c074837904e609d400d833f003a02ec23880990c76003408185ed199900760048d628037005c074826f002a001c34086770cfe19bc00493372be2366c01988d707c20acc0714017802a001c340867f00065b040ef8b130b26003a00ac003002a071c00740158012164c00a8017003602bc3ef401b8006164c00a86810cfe00241d7822504e2019a00bc6810cfe000cb608220802b0dd41d7826501d1001e0048015000e16fc09240078002002400340158012005c0008009000e049434086770cfe19bc0f680330101002e115805704590026004800b02ca03e409b81ee801704dc00480030016004ca1880150036077403285a702b205dc02f81eb02c210bc4f9820103aa245420a81af0125006e00495790026000c10985750ade1d642ce813129390056001800e80271664b54400b8016000c0bf87b30012012c007801305ba05e40bb80e9031d004e3b2800302fe1ecc009804d0175004e00181770026059c07d815e8027000c060804e8017000c10a400986620054470832d026e0024005800080130054b87813701de04dc00a88e1065a0cd419880030012078c02180130b4e461410183c91a59004e001808d03fa004c0ce845a802b04dc004816523e6000c00a82ad026a07e40b291f30006078c156813501de08340ff845b0452169c0d88012802b0cc400181770f6600543eb821a802b000c0bf82048017000c06a809c801303dc2c38158800f2cb40d081b31fc1000e09b803b0012001c0dd81c700060004976806b038a0f54280808b018604240db82db150e2d3c1d1812e8013000c00381bb00020f548f981651655001e004800700060054005801b2d8200ecaee83d519ed006e0018001006a00241988007163e29e41ea87b30fae05ea00ac0070006000405b812d07a9002e0018ab88013000c00080030431001e001800701a204fc00440078002000e005803b0006001c0768731002a1c6c88383c90ca60204039833e802b0cb432996610101002e00a833100361da40c5803b0006002c076867280170054198801b0ed2062c16f803b0006001c076800b0129006e012801b003a1674b54401d8662001c01d80ed065a020c3cf87670f4650c410993a302ca001c01d80ed065a1e8c00e80030ee600848b7905b211245c42b78111029d00860b291f3000e00ec076832d000616ac0e3811c803b060c063401b8076001c1098025004250c4001970f005a006c1c8828f05460a5c1d78673003a016405c85ea80b333dc0878d8c803b461400e402d83ba55e48c28758804b00ec076802500060202012c0150006001c01280f92cc20cfc14e801b259e) (ReplayFast.packedGroup 5 0x3400480110efe1da404d85a7008a073c002816300a10046007800103a6074400180e903722c4c03281bb066205ec947400780ca003c09b800b00120cc400080030f2e1e140df82a9031a001c074808d000a169a003c00100ca000c004800f026e002c3cb81bf06621e140bd81bb000d003e00480010006074c0e5400b8012000c007800b002202c40cf96228023004c0b9400b80020744007800b0022026c00c801700020034004800302a60054050928f01fa051a00ac00f0016005c0a980190012588c00a401983a6000200bc0090006005c0ba82452c460cfa00bc009000628c40d780908023003400483310002000cb7081af014200a40e9800306620024b7087690f3e06740cf8191035e041c00680a1033600040f3801102360724082960f0f6a134404f828d0062042c19c401180060cc400496e10ed21e7c0ce819f001a028400081d100121da41988001020a2cdc2cc817a801f00040dd800f000200340088097023e4dfc39287310112027c94980688023003c07480010006074c0e8928f03722c4a007c001001e06ec608400f867a0c64398800d0002025cb0780a90aa64a4ca83400d80120004001808500fe0d8400680e91f4a003c3f3833d0362588c0b68c10801f021c0048361001a03a40b483310006027409b800f000201fc7d280bf01ae5b840ce81b10862063a007c00302ee063a006c137000605e4007800d02de2c4c105800906c20cc40008011033e06540df801702da05a43c0801308b21cc404f803108ba0dca00bc00302f200240068011033e000406b81a5001e05bc58983610162005a008c00302f2003c006816f162600241b0833100020044b1196e10f4605ac00bc01302ca051c04d4013867e0a4419e4011801a000c0b78011233e12c4004836102da05a4009805d1a9e3742009c00302f2003c0b78b13041600040cc8013024200560a6811f251d004e001819900021ed4047843d041200c41b9401180120d8404283310006070c0d787672a0a0aba006c00302f2003c0048085026e00340e181af02fa099c0ed96a90f6a068a007c009066200040018216801b000400181d303a206e4b5480f50b3a166404d85750ade04a2004c009001706ec0004009800604dc0074007800252c46084001826e05640048001000e000cb548055230a05f40e287310e46135c00589a30962008a000c0090002000c0c4800702de07140e382e08013001c001800f001a06acaf7800902de0042004c003001e003403280072bde06ac00080090fbe358c0098017023e0d7c1b08795002a060405e810c802b002400a4017866206ac395831f014607dc0204013800e))) (q (ReplayFast.packedGroup 2 0x4600483310002000c21f8459086a1e0c0ae400780060024007813700160d7c0068005031e02f400081d103a606ec39581bf07720d043ca8b13008e01f2002c00f000207440e981bb000603a40dc8b13000a374c0d38e28800b003c09b800103a6074400180e903722c4c0bc800b063e001c03283a90376) (q (ReplayFast.packedGroup 1 0xe0008003022a003409940038012003c09b800b06be00341988001000606ec0e98065000a063c0bb80bd000e00440c481851626169c1b9876902f5) (ReplayFast.packedGroup 0 0xe1000604dc00081872d51)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38981 : (runProg 6 (evenMask 217) (s38981,get4 s38981 0) p38981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h111
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3316 u96 96),Z7086,(R u1 Z4 1)⟩,⟨(R Z885 u26 26),Z4510,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1822 4),Z5530,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R Z6232 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z169 68),Z3583,Z7356,(R u68 Z169 68)⟩,⟨Z1090,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨(R u111 Z2018 111),(R (R Z5632 u32 32) u96 96),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2751 117),(R Z6490 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3829,Z7641,(R u68 Z378 68)⟩,⟨Z1218,(R Z4891 u78 78),Z1218,Z1218⟩,⟨Z2223,(R Z5755 u106 106),Z2223,Z2223⟩,⟨Z2910,Z6735,Z2910,Z2910⟩⟩,⟨⟨(R u79 Z638 79),Z4222,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1497,(R Z5275 u106 106),Z1497,Z1497⟩,⟨(R u111 Z2428 111),Z5923,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3086,Z6892,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3375,Z7135,(R u65 Z23 65)⟩,⟨Z942,(R Z4578 u106 106),Z942,Z942⟩,⟨(R u68 Z1860 68),Z5576,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z6302,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z219 65),Z3641,Z7424,(R u65 Z219 65)⟩,⟨Z1121,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1121,Z1121⟩,⟨Z2059,(R (R Z5648 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u117 Z2784 117),Z6542,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3875,Z7676,(R u65 Z430 65)⟩,⟨(R u90 Z1316 90),Z5111,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2254,(R Z5775 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2936 121),Z6769,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4358 u91 91),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1568,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1568,Z1568⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6026 u64 64),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3102,(R Z6945 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,Z7217,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z4630,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1919,(R (R Z5600 u32 32) u96 96),Z1919,Z1919⟩,⟨Z2700,Z6366,Z2700,Z2700⟩⟩,⟨⟨Z291,Z3719,(R Z7460 u64 64),Z291⟩,⟨Z1157,(R Z4855 u78 78),Z1157,Z1157⟩,⟨Z2081,(R Z5670 u106 106),Z2081,Z2081⟩,⟨(R u117 Z2833 117),(R Z6600 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z523,(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7753 u64 64),Z523⟩,⟨(R u90 Z1339 90),Z5177,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2292 u106 106),Z5805,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2954 57),(R Z6792 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4426 u32 32) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1706,(R (R Z5465 u91 91) u106 106),Z1706,Z1706⟩,⟨Z2497,(R Z6100 u64 64),Z2497,Z2497⟩,⟨(R Z3205 u110 110),(R Z7015 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3493,Z7294,(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),Z4692,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1975 u110 110),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2732 53),Z6426,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3775,Z7537,(R u4 Z340 4)⟩,⟨Z1179,(R Z4872 u78 78),Z1179,Z1179⟩,⟨(R u46 Z2149 46),Z5698,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2891,Z6682,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4138 u32 32) u96 96),Z7801,(R u68 Z580 68)⟩,⟨(R u90 Z1436 90),(R (R Z5239 u32 32) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u46 Z2354 46),Z5841,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z3014 57),(R Z6847 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4458 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1765,(R Z5507 u91 91),Z1765,Z1765⟩,⟨Z2581,(R Z6168 u64 64),Z2581,Z2581⟩,⟨Z3259,Z7059,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3327,Z7098,(R u1 Z8 1)⟩,⟨(R u90 Z895 90),Z4524,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1831 4),(R Z5543 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6246,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z173 68),Z3591,(R Z7387 u64 64),(R u68 Z173 68)⟩,⟨Z1105,(R Z4822 u78 78),Z1105,Z1105⟩,⟨Z2030,(R (R Z5636 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u53 Z2755 53),Z6498,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3837,Z7645,(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),(R Z4895 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2228 111),(R Z5759 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2918 57),Z6739,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z644,Z4250,Z644,Z644⟩,⟨Z1508,Z5288,Z1508,Z1508⟩,⟨(R u111 Z2432 111),Z5966,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3090,Z6910,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3384,(R Z7151 u64 64),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R Z4586 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2680,Z6316,Z2680,Z2680⟩⟩,⟨⟨Z249,Z3647,Z7429,Z249⟩,⟨Z1125,(R Z4841 u78 78),Z1125,Z1125⟩,⟨Z2066,(R (R Z5652 u32 32) u96 96),Z2066,Z2066⟩,⟨(R u117 Z2788 117),Z6550,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z461 u26 26),Z3880,Z7688,(R Z461 u26 26)⟩,⟨(R u90 Z1322 90),(R (R Z5118 u32 32) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2264,(R Z5779 u106 106),Z2264,Z2264⟩,⟨(R u121 Z2940 121),Z6777,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z666,(R (R Z4370 u32 32) u96 96),Z666,Z666⟩,⟨Z1594,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1594,Z1594⟩,⟨Z2454,Z6046,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6972,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3430,(R Z7237 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z4642,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u46 Z1939 46),(R (R Z5604 u32 32) u96 96),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2710,Z6382,Z2710,Z2710⟩⟩,⟨⟨(R Z306 u15 15),Z3727,Z7477,(R Z306 u15 15)⟩,⟨Z1162,(R (R Z4860 u78 78) u106 106),Z1162,Z1162⟩,⟨(R u57 Z2089 57),Z5677,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2843 117),Z6622,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4012 u78 78) u106 106),(R Z7762 u64 64),(R u4 Z548 4)⟩,⟨Z1349,(R Z5219 u91 91),Z1349,Z1349⟩,⟨(R u46 Z2302 46),Z5819,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z2977 121),Z6809,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1729,(R Z5474 u91 91),Z1729,Z1729⟩,⟨(R Z2506 u110 110),Z6114,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨(R Z3209 u110 110),(R Z7030 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3503,Z7301,(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),Z4718,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1990,(R (R Z5620 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u117 Z2738 117),(R Z6448 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3787,Z7576,(R u4 Z347 4)⟩,⟨Z1183,(R Z4877 u78 78),Z1183,Z1183⟩,⟨Z2189,(R Z5710 u106 106),Z2189,Z2189⟩,⟨Z2895,(R Z6712 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z587 68),Z4186,(R Z7811 u64 64),(R u68 Z587 68)⟩,⟨Z1461,Z5247,Z1461,Z1461⟩,⟨(R u46 Z2358 46),Z5849,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u121 Z3028 121),Z6857,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4463 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1788,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1788,Z1788⟩,⟨Z2600,Z6182,Z2600,Z2600⟩,⟨Z3295,(R Z7067 u64 64),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,Z7109,(R u1 Z13 1)⟩,⟨Z913,Z4552,Z913,Z913⟩,⟨(R u4 Z1837 4),(R Z5550 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,Z6266,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z180 1),Z3596,Z7400,(R u1 Z180 1)⟩,⟨Z1113,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨Z2038,(R (R Z5640 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u53 Z2759 53),Z6510,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R Z7651 u64 64),(R u1 Z398 1)⟩,⟨(R Z1234 u96 96),(R Z4899 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2234 111),(R Z5765 u106 106),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z2928 57),Z6743,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z654,(R (R (R Z4320 u32 32) u91 91) u96 96),Z654,Z654⟩,⟨(R u90 Z1531 90),Z5310,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z5982,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3094,Z6919,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R Z7172 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z4600,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),(R (R Z5592 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,Z6330,Z2690,Z2690⟩⟩,⟨⟨Z264,Z3689,Z7439,Z264⟩,⟨Z1129,(R Z4845 u78 78),Z1129,Z1129⟩,⟨Z2071,Z5657,Z2071,Z2071⟩,⟨(R u53 Z2809 53),(R Z6568 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u90 Z469 90),Z3884,Z7700,(R u90 Z469 90)⟩,⟨(R u90 Z1329 90),(R (R Z5122 u32 32) u96 96),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2274,(R Z5783 u106 106),Z2274,Z2274⟩,⟨(R u121 Z2944 121),Z6782,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4382 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1659,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1659,Z1659⟩,⟨Z2472,Z6066,Z2472,Z2472⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6986,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3469,Z7248,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z4660,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1962,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1962,Z1962⟩,⟨Z2716,Z6402,Z2716,Z2716⟩⟩,⟨⟨Z317,Z3737,Z7492,Z317⟩,⟨Z1167,(R (R Z4864 u78 78) u106 106),Z1167,Z1167⟩,⟨(R u121 Z2121 121),Z5685,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2848 117),Z6634,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4028 u78 78),Z7780,(R u4 Z557 4)⟩,⟨Z1394,Z5228,Z1394,Z1394⟩,⟨(R u111 Z2334 111),Z5826,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u57 Z3000 57),Z6821,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4443 u32 32) u96 96),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1738,(R Z5487 u91 91),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6134,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7042,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3545,Z7320,(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),(R Z4761 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,(R (R Z5624 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u117 Z2742 117),Z6458,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3799,Z7586,(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z4881 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2210 u47 47),Z5720,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2902,Z6719,Z2902,Z2902⟩⟩,⟨⟨Z599,Z4198,(R Z7836 u64 64),Z599⟩,⟨Z1472,Z5257,Z1472,Z1472⟩,⟨(R u46 Z2362 46),Z5856,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3050 u91 91),Z6872,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z811,Z4470,Z811,Z811⟩,⟨Z1803,(R (R Z5515 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2608,Z6198,Z2608,Z2608⟩,⟨Z3302,Z7072,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7122,(R u1 Z18 1)⟩,⟨Z935,(R Z4566 u106 106),Z935,Z935⟩,⟨(R u68 Z1853 68),Z5568,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,(R Z6290 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z207 65),Z3632,Z7417,(R u65 Z207 65)⟩,⟨Z1117,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨Z2052,(R (R Z5644 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u117 Z2780 117),(R Z6532 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3866,(R Z7666 u64 64),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2243,(R Z5770 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2932 121),Z6755,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z658,(R Z4344 u91 91),Z658,Z658⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5423 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6002,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3098,Z6935,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,Z7196,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z4620,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2694,Z6350,Z2694,Z2694⟩⟩,⟨⟨Z277,Z3694,Z7451,Z277⟩,⟨Z1146,(R Z4851 u78 78),Z1146,Z1146⟩,⟨Z2077,(R Z5665 u106 106),Z2077,Z2077⟩,⟨(R u53 Z2819 53),Z6581,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z3982 u78 78),Z7735,(R Z515 u15 15)⟩,⟨(R u90 Z1335 90),Z5131,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2287,Z5797,Z2287,Z2287⟩,⟨(R u57 Z2948 57),Z6786,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4398,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1694 65),(R Z5447 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2487 111),Z6078,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3158,(R Z7000 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3475,(R Z7264 u64 64),(R u4 Z145 4)⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨(R Z1971 u110 110),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2725 53),Z6414,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z330,Z3743,Z7513,Z330⟩,⟨Z1175,(R Z4868 u78 78),Z1175,Z1175⟩,⟨(R u121 Z2128 121),Z5691,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2880 u64 64),Z6654,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4040 u78 78),(R Z7786 u64 64),(R u4 Z564 4)⟩,⟨(R Z1418 u26 26),(R (R Z5235 u32 32) u96 96),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u46 Z2350 46),Z5836,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z3010 57),Z6830,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4452 u32 32) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1761,(R Z5493 u91 91),Z1761,Z1761⟩,⟨Z2560,Z6146,Z2560,Z2560⟩,⟨(R u111 Z3245 111),Z7053,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3575,Z7337,(R u68 Z165 68)⟩,⟨Z1076,(R (R Z4799 u78 78) u91 91),Z1076,Z1076⟩,⟨(R u111 Z2011 111),(R (R Z5628 u32 32) u96 96),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2747 117),Z6470,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3823,Z7600,(R u68 Z371 68)⟩,⟨Z1209,(R Z4886 u78 78),Z1209,Z1209⟩,⟨Z2219,Z5736,Z2219,Z2219⟩,⟨Z2906,Z6731,Z2906,Z2906⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4204 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1478,(R Z5268 u106 106),Z1478,Z1478⟩,⟨(R u46 Z2366 46),Z5865,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R Z3074 u64 64),Z6886,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4490,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R (R Z5519 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2623,Z6210,Z2623,Z2623⟩,⟨(R Z3312 u96 96),Z7077,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7089,(R u1 Z5 1)⟩,⟨Z887,(R Z4514 u106 106),Z887,Z887⟩,⟨(R u4 Z1825 4),(R Z5532 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,Z6234,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z170 68),Z3585,(R Z7361 u64 64),(R u68 Z170 68)⟩,⟨Z1093,(R Z4814 u78 78),Z1093,Z1093⟩,⟨(R u111 Z2020 111),(R (R Z5633 u32 32) u96 96),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2752 117),(R Z6491 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3830,(R Z7642 u64 64),(R u68 Z379 68)⟩,⟨Z1221,(R Z4892 u78 78),Z1221,Z1221⟩,⟨Z2224,(R Z5756 u106 106),Z2224,Z2224⟩,⟨Z2911,Z6736,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z639 79),Z4236,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1498,(R Z5276 u106 106),Z1498,Z1498⟩,⟨(R u111 Z2429 111),Z5954,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3087,Z6895,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3376,(R Z7136 u64 64),(R u65 Z24 65)⟩,⟨Z956,(R Z4579 u106 106),Z956,Z956⟩,⟨(R u68 Z1862 68),Z5582,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,Z6306,Z2671,Z2671⟩⟩,⟨⟨Z225,Z3642,Z7425,Z225⟩,⟨Z1122,(R Z4838 u78 78),Z1122,Z1122⟩,⟨Z2062,(R (R Z5649 u32 32) u96 96),Z2062,Z2062⟩,⟨(R u117 Z2785 117),Z6544,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3876,(R Z7677 u64 64),(R u65 Z431 65)⟩,⟨(R u90 Z1317 90),(R (R Z5115 u32 32) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2256,(R Z5776 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2937 121),Z6770,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z663,(R Z4364 u91 91),Z663,Z663⟩,⟨Z1571,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1571,Z1571⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6028 u64 64),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3103,(R Z6958 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,Z7221,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z4634,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R (R Z5601 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2703,Z6370,Z2703,Z2703⟩⟩,⟨⟨(R Z302 u15 15),Z3721,Z7462,(R Z302 u15 15)⟩,⟨Z1158,(R Z4856 u78 78),Z1158,Z1158⟩,⟨Z2082,(R Z5671 u106 106),Z2082,Z2082⟩,⟨(R u117 Z2834 117),Z6602,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7754,(R u79 Z532 79)⟩,⟨(R u90 Z1340 90),Z5188,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2293,Z5809,Z2293,Z2293⟩,⟨(R u121 Z2973 121),Z6800,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4428 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1712,(R (R Z5466 u91 91) u106 106),Z1712,Z1712⟩,⟨Z2498,Z6102,Z2498,Z2498⟩,⟨Z3206,(R Z7021 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3498,Z7295,(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),Z4694,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1976 u110 110),(R (R Z5617 u32 32) u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2735 53),Z6430,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3776,(R Z7538 u64 64),(R u4 Z341 4)⟩,⟨Z1180,(R Z4873 u78 78),Z1180,Z1180⟩,⟨Z2151,Z5699,Z2151,Z2151⟩,⟨Z2892,(R Z6686 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4140 u32 32) u96 96),Z7806,(R u68 Z581 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5240 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u46 Z2355 46),Z5843,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u57 Z3015 57),Z6850,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4459 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1770,(R Z5508 u91 91),Z1770,Z1770⟩,⟨Z2582,Z6170,Z2582,Z2582⟩,⟨Z3291,Z7062,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3331,Z7101,(R u1 Z9 1)⟩,⟨(R u90 Z899 90),Z4528,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1833 4),(R Z5544 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2657,Z6250,Z2657,Z2657⟩⟩,⟨⟨(R u68 Z174 68),Z3593,(R Z7391 u64 64),(R u68 Z174 68)⟩,⟨Z1107,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨Z2032,(R (R Z5637 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u53 Z2756 53),Z6500,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3841,Z7646,(R u1 Z392 1)⟩,⟨Z1231,(R Z4896 u78 78),Z1231,Z1231⟩,⟨Z2230,(R Z5761 u106 106),Z2230,Z2230⟩,⟨(R u57 Z2920 57),Z6740,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z645,Z4252,Z645,Z645⟩,⟨Z1509,Z5294,Z1509,Z1509⟩,⟨(R u111 Z2433 111),Z5970,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3091,Z6911,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,Z7158,(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R Z4588 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z5589 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2681,Z6318,Z2681,Z2681⟩⟩,⟨⟨Z250,Z3649,Z7432,Z250⟩,⟨Z1126,(R Z4842 u78 78),Z1126,Z1126⟩,⟨Z2067,(R Z5653 u106 106),Z2067,Z2067⟩,⟨(R u117 Z2789 117),Z6562,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z462,Z3881,Z7691,Z462⟩,⟨(R u90 Z1325 90),(R (R Z5119 u32 32) u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2266,(R Z5780 u106 106),Z2266,Z2266⟩,⟨(R u121 Z2941 121),(R Z6778 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4372 u32 32) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u79 Z1595 79),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u46 Z2465 46),Z6050,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6976,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3441,Z7238,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),Z4644,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u46 Z1942 46),(R (R Z5605 u32 32) u96 96),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2713,Z6394,Z2713,Z2713⟩⟩,⟨⟨(R Z307 u15 15),Z3729,(R Z7478 u64 64),(R Z307 u15 15)⟩,⟨Z1163,(R (R Z4861 u78 78) u106 106),Z1163,Z1163⟩,⟨(R u57 Z2091 57),Z5680,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2844 117),(R Z6626 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4013 u78 78),(R Z7768 u64 64),(R u4 Z551 4)⟩,⟨Z1355,(R Z5220 u91 91),Z1355,Z1355⟩,⟨(R u46 Z2304 46),Z5821,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6818,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4434 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1734,(R Z5478 u91 91),Z1734,Z1734⟩,⟨Z2507,Z6118,Z2507,Z2507⟩,⟨Z3211,(R Z7036 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3505,Z7302,(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),Z4726,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1998 u47 47),(R (R Z5621 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2739 117),Z6450,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3789,(R Z7577 u64 64),(R u4 Z351 4)⟩,⟨Z1186,(R Z4878 u78 78),Z1186,Z1186⟩,⟨Z2193,(R Z5714 u106 106),Z2193,Z2193⟩,⟨Z2896,Z6713,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z589 68),(R Z4193 u91 91),(R Z7817 u64 64),(R u68 Z589 68)⟩,⟨Z1469,Z5251,Z1469,Z1469⟩,⟨(R u46 Z2359 46),Z5852,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 Z3036 121),Z6861,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4464 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1789,(R (R Z5512 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2601,Z6186,Z2601,Z2601⟩,⟨Z3296,Z7069,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,Z7112,(R u1 Z14 1)⟩,⟨Z917,(R Z4554 u106 106),Z917,Z917⟩,⟨(R u4 Z1838 4),Z5559,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,Z6270,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z186 1),Z3611,Z7402,(R u1 Z186 1)⟩,⟨Z1114,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨Z2040,(R (R Z5641 u32 32) u96 96),Z2040,Z2040⟩,⟨(R u53 Z2760 53),Z6514,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3860,Z7655,(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z4901 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,(R Z5766 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2929 57),Z6746,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z655,(R Z4328 u91 91),Z655,Z655⟩,⟨(R u90 Z1533 90),Z5311,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z5986,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3095,Z6920,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,Z7179,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z4611,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),(R (R Z5593 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2691,Z6342,Z2691,Z2691⟩⟩,⟨⟨Z270,Z3690,Z7442,Z270⟩,⟨Z1134,(R Z4846 u78 78),Z1134,Z1134⟩,⟨Z2072,Z5661,Z2072,Z2072⟩,⟨(R u53 Z2810 53),Z6570,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3885,(R Z7704 u64 64),(R (R Z488 u78 78) u106 106)⟩,⟨(R u90 Z1330 90),(R (R Z5123 u32 32) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2276,(R Z5787 u106 106),Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6783,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4384 u106 106),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u1 Z1663 1),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6068,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3470,Z7251,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z4663,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1963,Z1963⟩,⟨Z2717,Z6406,Z2717,Z2717⟩⟩,⟨⟨(R u79 Z321 79),Z3738,Z7502,(R u79 Z321 79)⟩,⟨Z1169,(R (R Z4865 u78 78) u106 106),Z1169,Z1169⟩,⟨(R u121 Z2123 121),Z5687,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2857,Z6646,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z560 4),(R Z4030 u78 78),(R Z7781 u64 64),(R u4 Z560 4)⟩,⟨Z1403,Z5232,Z1403,Z1403⟩,⟨(R u111 Z2336 111),Z5830,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u57 Z3001 57),Z6823,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4446 u32 32) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1744,(R Z5488 u91 91),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6136,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7044,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3546,Z7323,(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R Z4764 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2008 111),(R (R Z5625 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2743 117),Z6460,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3800,(R Z7587 u64 64),(R u68 Z365 68)⟩,⟨Z1205,(R Z4883 u78 78),Z1205,Z1205⟩,⟨(R Z2212 u47 47),Z5722,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2903,Z6722,Z2903,Z2903⟩⟩,⟨⟨Z609,(R (R Z4201 u32 32) u96 96),Z609,Z609⟩,⟨Z1473,Z5261,Z1473,Z1473⟩,⟨(R u46 Z2363 46),Z5859,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3052,(R Z6873 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z814 1),(R Z4474 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R (R Z5516 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2610,Z6200,Z2610,Z2610⟩,⟨Z3304,Z7073,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7126,(R u65 Z20 65)⟩,⟨Z938,(R Z4567 u106 106),Z938,Z938⟩,⟨(R u68 Z1854 68),Z5570,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,(R Z6292 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z208 65),Z3633,Z7418,(R u65 Z208 65)⟩,⟨Z1118,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1118,Z1118⟩,⟨Z2055,(R (R Z5645 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u117 Z2781 117),Z6534,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3868,Z7667,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5095 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z5772 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2933 121),Z6764,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4346 u91 91),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1553,(R Z5424 u91 91),Z1553,Z1553⟩,⟨(R u111 Z2441 111),Z6006,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3099,Z6937,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,Z7197,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z4624,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2696,Z6354,Z2696,Z2696⟩⟩,⟨⟨(R Z279 u78 78),Z3696,(R Z7452 u64 64),(R Z279 u78 78)⟩,⟨Z1151,(R Z4852 u78 78),Z1151,Z1151⟩,⟨Z2078,(R Z5666 u106 106),Z2078,Z2078⟩,⟨(R u53 Z2820 53),Z6582,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z517,(R (R Z3990 u78 78) u91 91),(R Z7740 u64 64),Z517⟩,⟨(R u90 Z1336 90),(R Z5149 u106 106),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2289 u106 106),Z5800,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2949 57),Z6787,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4416,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u65 Z1698 65),(R Z5448 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2488 111),Z6082,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨(R Z3180 u64 64),Z7003,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3488,(R Z7282 u64 64),(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),Z4682,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1972 u110 110),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2726 53),Z6416,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z334,Z3756,Z7525,Z334⟩,⟨Z1176,(R Z4869 u78 78),Z1176,Z1176⟩,⟨(R Z2131 u106 106),Z5693,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2881 u64 64),Z6666,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4046 u78 78),(R Z7790 u64 64),(R u4 Z566 4)⟩,⟨(R Z1419 u32 32),(R (R Z5236 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2351 46),Z5837,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3011 57),Z6834,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4454 u32 32) u96 96),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R Z1762 u106 106),(R Z5494 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2575,Z6150,Z2575,Z2575⟩,⟨(R u111 Z3247 111),Z7055,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3577,(R Z7342 u64 64),(R u68 Z166 68)⟩,⟨Z1077,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1077,Z1077⟩,⟨(R u111 Z2012 111),(R (R Z5629 u32 32) u96 96),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2748 117),Z6474,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3826,(R Z7604 u64 64),(R u68 Z372 68)⟩,⟨Z1211,(R Z4887 u78 78),Z1211,Z1211⟩,⟨(R u111 Z2220 111),Z5746,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z2907,Z6732,Z2907,Z2907⟩⟩,⟨⟨(R Z622 u15 15),Z4206,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1479,(R Z5269 u106 106),Z1479,Z1479⟩,⟨(R u46 Z2367 46),Z5867,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3083,Z6887,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z851 65),Z4494,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,(R (R Z5520 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2634,Z6214,Z2634,Z2634⟩,⟨(R Z3313 u96 96),Z7080,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,Z7095,(R u1 Z6 1)⟩,⟨(R Z888 u26 26),Z4520,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1827 4),Z5534,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,Z6238,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z171 68),Z3586,Z7364,(R u68 Z171 68)⟩,⟨Z1103,(R (R Z4816 u78 78) u106 106),Z1103,Z1103⟩,⟨(R u111 Z2021 111),(R (R Z5634 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2753,(R Z6492 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z384,Z3833,Z7643,Z384⟩,⟨Z1224,(R Z4893 u78 78),Z1224,Z1224⟩,⟨Z2225,(R Z5757 u106 106),Z2225,Z2225⟩,⟨(R u57 Z2914 57),Z6737,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4237,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1499,Z5282,Z1499,Z1499⟩,⟨(R u111 Z2430 111),Z5958,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3088,(R Z6900 u64 64),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3380,Z7139,(R u65 Z25 65)⟩,⟨(R Z964 u91 91),(R Z4582 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z5585,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z6310,Z2677,Z2677⟩⟩,⟨⟨Z228,Z3644,Z7426,Z228⟩,⟨Z1123,(R (R Z4839 u78 78) u106 106),Z1123,Z1123⟩,⟨Z2064,(R (R Z5650 u32 32) u96 96),Z2064,Z2064⟩,⟨(R u117 Z2786 117),Z6546,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z436,Z3877,(R Z7681 u64 64),Z436⟩,⟨(R u90 Z1319 90),(R (R Z5116 u32 32) u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2258,(R Z5777 u106 106),Z2258,Z2258⟩,⟨(R u121 Z2938 121),Z6773,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z664,(R Z4366 u91 91),Z664,Z664⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6034,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3104,Z6961,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,(R Z7226 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z4636,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u46 Z1935 46),(R (R Z5602 u32 32) u96 96),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2704,Z6374,Z2704,Z2704⟩⟩,⟨⟨(R Z303 u15 15),Z3725,Z7466,(R Z303 u15 15)⟩,⟨Z1160,(R Z4857 u78 78),Z1160,Z1160⟩,⟨Z2083,Z5673,Z2083,Z2083⟩,⟨(R u117 Z2835 117),Z6606,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4004 u78 78),Z7757,(R Z543 u91 91)⟩,⟨Z1346,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1346,Z1346⟩,⟨(R Z2294 u106 106),Z5817,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2974 121),(R Z6805 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1724,(R (R Z5471 u91 91) u106 106),Z1724,Z1724⟩,⟨Z2499,Z6106,Z2499,Z2499⟩,⟨(R Z3207 u110 110),Z7022,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3500,Z7297,(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),Z4704,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,(R (R Z5618 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2736 53),Z6442,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3778,Z7567,(R u4 Z345 4)⟩,⟨Z1181,(R Z4874 u78 78),Z1181,Z1181⟩,⟨(R u46 Z2154 46),Z5707,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2893,(R Z6688 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z583 68),Z4166,(R Z7807 u64 64),(R u68 Z583 68)⟩,⟨Z1447,(R (R Z5245 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u46 Z2356 46),Z5845,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 Z3026 121),Z6851,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4461 u32 32) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1782,(R (R Z5509 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2598,Z6174,Z2598,Z2598⟩,⟨Z3292,Z7063,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,Z7107,(R u1 Z11 1)⟩,⟨(R u90 Z901 90),Z4532,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1834 4),(R Z5548 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z6254,Z2658,Z2658⟩⟩,⟨⟨Z175,Z3594,(R Z7397 u64 64),Z175⟩,⟨Z1108,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨Z2033,(R (R Z5638 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u53 Z2757 53),Z6502,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3854,Z7647,(R u1 Z395 1)⟩,⟨(R Z1232 u96 96),(R Z4897 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2232 111),(R Z5762 u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z2922 57),Z6741,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4314 u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1510,Z5296,Z1510,Z1510⟩,⟨(R u111 (R u79 Z2434 79) 111),Z5974,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3092,(R Z6916 u64 64),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,(R Z7162 u64 64),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),Z4590,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1885 53),(R (R Z5590 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2684,Z6322,Z2684,Z2684⟩⟩,⟨⟨Z251,Z3651,(R Z7433 u64 64),Z251⟩,⟨Z1127,(R Z4843 u78 78),Z1127,Z1127⟩,⟨Z2068,Z5655,Z2068,Z2068⟩,⟨(R u53 Z2807 53),Z6564,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z464 u26 26),Z3882,(R Z7696 u64 64),(R Z464 u26 26)⟩,⟨(R u90 Z1326 90),(R (R Z5120 u32 32) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2267,(R Z5781 u106 106),Z2267,Z2267⟩,⟨(R u121 Z2942 121),Z6780,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u46 Z668 46),Z4374,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u79 Z1599 79),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u46 Z2467 46),Z6054,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3443,Z7242,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),Z4648,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,(R (R Z5606 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2714,(R Z6398 u64 64),Z2714,Z2714⟩⟩,⟨⟨Z310,Z3732,(R Z7482 u64 64),Z310⟩,⟨Z1164,(R (R Z4862 u78 78) u106 106),Z1164,Z1164⟩,⟨(R u57 Z2093 57),Z5681,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2845 117),(R Z6628 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4016 u78 78),Z7770,(R u4 Z554 4)⟩,⟨Z1358,(R Z5221 u91 91),Z1358,Z1358⟩,⟨(R Z2321 u47 47),Z5822,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6819,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4438 u32 32) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1735,(R Z5481 u91 91),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6122,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7038,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3539,Z7305,(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),Z4732,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2004,(R (R Z5622 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u117 Z2740 117),Z6454,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3794,Z7578,(R u4 Z352 4)⟩,⟨Z1195,(R Z4879 u78 78),Z1195,Z1195⟩,⟨Z2198,(R Z5715 u106 106),Z2198,Z2198⟩,⟨Z2899,Z6716,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z590 68),(R Z4194 u91 91),Z7821,(R u68 Z590 68)⟩,⟨Z1470,Z5254,Z1470,Z1470⟩,⟨(R u46 Z2360 46),Z5854,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u121 Z3037 121),(R Z6862 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4466 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1790,(R (R Z5513 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2602,Z6190,Z2602,Z2602⟩,⟨Z3298,Z7070,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R Z7117 u64 64),(R u1 Z15 1)⟩,⟨Z922,(R Z4558 u106 106),Z922,Z922⟩,⟨(R u68 Z1848 68),Z5564,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2662,Z6274,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z202 65),Z3613,(R Z7410 u64 64),(R u65 Z202 65)⟩,⟨Z1115,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1115,Z1115⟩,⟨Z2044,(R (R Z5642 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u53 Z2762 53),Z6526,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3861,(R Z7659 u64 64),(R u65 Z418 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4902 u78 78),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2239,(R Z5768 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2930 121),(R Z6747 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4336 u91 91),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1535,Z5312,Z1535,Z1535⟩,⟨(R u111 Z2438 111),Z5990,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3096,Z6923,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z7190,(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z4613,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),(R (R Z5594 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2692,(R Z6346 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R Z275 u78 78),Z3691,(R Z7443 u64 64),(R Z275 u78 78)⟩,⟨Z1135,(R Z4848 u78 78),Z1135,Z1135⟩,⟨Z2073,(R Z5663 u106 106),Z2073,Z2073⟩,⟨(R u53 Z2817 53),Z6574,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,Z3886,(R Z7722 u64 64),Z493⟩,⟨(R u90 Z1331 90),(R (R Z5125 u32 32) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2278,(R Z5788 u106 106),Z2278,Z2278⟩,⟨Z2946,Z6784,Z2946,Z2946⟩⟩,⟨⟨(R u46 Z672 46),Z4392,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u65 Z1689 65),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2485 111),Z6070,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6992,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3471,(R Z7256 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),Z4668,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1966,Z1966⟩,⟨Z2718,Z6410,Z2718,Z2718⟩⟩,⟨⟨Z323,Z3739,Z7503,Z323⟩,⟨Z1172,(R (R Z4866 u78 78) u106 106),Z1172,Z1172⟩,⟨(R u121 Z2125 121),Z5688,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,(R Z6650 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z561 4),(R Z4032 u78 78),Z7782,(R u4 Z561 4)⟩,⟨Z1404,Z5233,Z1404,Z1404⟩,⟨(R Z2346 u110 110),Z5833,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3002 57),Z6824,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4448 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1750,(R Z5490 u91 91),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6138,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3237 u47 47),Z7047,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3547,Z7333,(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2009,(R (R Z5626 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u117 Z2744 117),Z6462,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3801,Z7588,(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R Z4884 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2215 u47 47),Z5730,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2904,Z6725,Z2904,Z2904⟩⟩,⟨⟨Z619,(R (R Z4202 u32 32) u96 96),Z619,Z619⟩,⟨Z1475,Z5266,Z1475,Z1475⟩,⟨(R u46 Z2364 46),Z5861,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3072,(R Z6883 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z840 65),Z4478,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R (R Z5517 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2611,Z6202,Z2611,Z2611⟩,⟨Z3307,Z7075,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z7128,(R u65 Z21 65)⟩,⟨Z940,(R Z4570 u106 106),Z940,Z940⟩,⟨(R u68 Z1857 68),Z5571,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2667,Z6294,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z212 65),Z3635,Z7421,(R u65 Z212 65)⟩,⟨Z1119,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1119,Z1119⟩,⟨Z2056,(R (R Z5646 u32 32) u96 96),Z2056,Z2056⟩,⟨(R u117 Z2782 117),Z6536,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3873,(R Z7672 u64 64),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5102 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,(R Z5773 u106 106),Z2247,Z2247⟩,⟨(R u121 Z2934 121),Z6766,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z660,(R Z4352 u91 91),Z660,Z660⟩,⟨Z1564,(R Z5428 u91 91),Z1564,Z1564⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6010,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3100,Z6940,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,Z7200,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z4626,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2697,Z6358,Z2697,Z2697⟩⟩,⟨⟨(R Z280 u78 78),Z3710,Z7455,(R Z280 u78 78)⟩,⟨Z1155,(R Z4853 u78 78),Z1155,Z1155⟩,⟨Z2079,(R Z5667 u106 106),Z2079,Z2079⟩,⟨(R u53 Z2821 53),Z6594,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7742,(R Z518 u15 15)⟩,⟨(R u90 Z1337 90),(R Z5150 u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2290 u106 106),Z5802,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2951 57),Z6788,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4421 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1700 65),(R Z5453 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2489 111),Z6094,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3197,Z7004,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3489,(R Z7286 u64 64),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),Z4683,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2728 53),Z6418,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3758,(R Z7530 u64 64),(R u4 Z335 4)⟩,⟨Z1177,(R Z4870 u78 78),Z1177,Z1177⟩,⟨Z2138,Z5694,Z2138,Z2138⟩,⟨(R Z2883 u64 64),(R Z6670 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4130 u91 91),(R Z7796 u64 64),(R u68 Z574 68)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R (R Z5237 u32 32) u96 96) u106 106),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u46 Z2352 46),Z5838,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u57 Z3012 57),Z6839,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4456 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u106 106),(R Z5497 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,Z6162,Z2576,Z2576⟩,⟨(R u111 Z3254 111),Z7056,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3581,Z7344,(R u68 Z167 68)⟩,⟨Z1087,(R (R Z4801 u78 78) u91 91),Z1087,Z1087⟩,⟨Z2013,(R (R Z5630 u32 32) u96 96),Z2013,Z2013⟩,⟨(R u117 Z2749 117),Z6486,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3827,Z7618,(R u68 Z373 68)⟩,⟨Z1212,(R Z4888 u78 78),Z1212,Z1212⟩,⟨(R u111 Z2221 111),(R Z5753 u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z2908,Z6733,Z2908,Z2908⟩⟩,⟨⟨(R Z623 u15 15),(R Z4214 u106 106),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1495,(R Z5270 u106 106),Z1495,Z1495⟩,⟨(R u46 Z2368 46),Z5903,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3084,Z6888,Z3084,Z3084⟩⟩,⟨⟨Z859,Z4498,Z859,Z859⟩,⟨Z1817,Z5521,Z1817,Z1817⟩,⟨Z2635,Z6226,Z2635,Z2635⟩,⟨(R Z3314 u96 96),(R Z7081 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,Z7096,(R u1 Z7 1)⟩,⟨(R Z890 u26 26),Z4522,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1828 4),Z5535,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,Z6242,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z172 68),Z3589,(R Z7369 u64 64),(R u68 Z172 68)⟩,⟨Z1104,(R Z4819 u78 78),Z1104,Z1104⟩,⟨Z2026,(R (R Z5635 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u53 Z2754 53),Z6494,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z387,Z3835,Z7644,Z387⟩,⟨(R Z1229 u96 96),(R Z4894 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2226 111),(R Z5758 u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2917 57),Z6738,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4248,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1500,Z5285,Z1500,Z1500⟩,⟨(R u111 (R u79 Z2431 79) 111),Z5962,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3089,Z6904,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3382,(R Z7144 u64 64),(R u65 Z27 65)⟩,⟨Z966,(R Z4584 u106 106),Z966,Z966⟩,⟨(R u68 Z1864 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,Z6314,Z2679,Z2679⟩⟩,⟨⟨Z248,Z3645,Z7428,Z248⟩,⟨Z1124,(R Z4840 u78 78),Z1124,Z1124⟩,⟨Z2065,(R (R Z5651 u32 32) u96 96),Z2065,Z2065⟩,⟨(R u117 Z2787 117),Z6548,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z440,Z3879,(R Z7687 u64 64),Z440⟩,⟨(R u90 Z1320 90),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2259,(R Z5778 u106 106),Z2259,Z2259⟩,⟨(R u121 Z2939 121),Z6774,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4368 u91 91),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u79 Z1593 79),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 Z2448 111),Z6042,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3105,(R Z6970 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3428,Z7228,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z4638,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R (R Z5603 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2709,Z6378,Z2709,Z2709⟩⟩,⟨⟨Z304,Z3726,Z7474,Z304⟩,⟨Z1161,(R (R Z4859 u78 78) u106 106),Z1161,Z1161⟩,⟨(R u57 Z2086 57),Z5675,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2836 117),Z6610,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z546,(R Z4008 u78 78),(R Z7758 u64 64),Z546⟩,⟨Z1347,(R Z5215 u91 91),Z1347,Z1347⟩,⟨Z2295,Z5818,Z2295,Z2295⟩,⟨(R u121 (R u90 Z2976 90) 121),Z6806,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1726,(R (R Z5472 u91 91) u106 106),Z1726,Z1726⟩,⟨Z2500,Z6110,Z2500,Z2500⟩,⟨(R Z3208 u110 110),(R Z7026 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3501,Z7298,(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),Z4708,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,(R (R Z5619 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2737 117),(R Z6446 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3780,Z7568,(R u4 Z346 4)⟩,⟨Z1182,(R Z4876 u78 78),Z1182,Z1182⟩,⟨Z2160,(R Z5709 u106 106),Z2160,Z2160⟩,⟨Z2894,(R Z6710 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z586 68),Z4175,Z7810,(R u68 Z586 68)⟩,⟨Z1450,(R (R Z5246 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u46 Z2357 46),Z5848,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u121 Z3027 121),(R Z6855 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4462 u32 32) u96 96),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1787,(R (R Z5510 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2599,Z6178,Z2599,Z2599⟩,⟨Z3293,Z7066,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z7108,(R u1 Z12 1)⟩,⟨(R u90 Z908 90),Z4548,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1836 4),(R Z5549 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,Z6262,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z176 1),Z3595,Z7399,(R u1 Z176 1)⟩,⟨Z1110,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1110,Z1110⟩,⟨Z2035,(R (R Z5639 u32 32) u96 96),Z2035,Z2035⟩,⟨(R u53 Z2758 53),Z6506,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3858,Z7650,(R u1 Z396 1)⟩,⟨(R Z1233 u96 96),(R Z4898 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2233 111),(R Z5763 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2927 57),Z6742,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z653,(R (R (R Z4318 u32 32) u91 91) u96 96),Z653,Z653⟩,⟨Z1520,Z5297,Z1520,Z1520⟩,⟨(R u111 Z2435 111),Z5978,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3093,Z6917,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,(R Z7166 u64 64),(R u65 Z31 65)⟩,⟨Z970,Z4599,Z970,Z970⟩,⟨(R u117 Z1900 117),(R (R Z5591 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2689,Z6326,Z2689,Z2689⟩⟩,⟨⟨Z254,Z3683,Z7435,Z254⟩,⟨Z1128,(R Z4844 u78 78),Z1128,Z1128⟩,⟨Z2070,Z5656,Z2070,Z2070⟩,⟨(R u53 Z2808 53),(R Z6566 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z466 u26 26),Z3883,Z7699,(R Z466 u26 26)⟩,⟨(R u90 Z1328 90),(R (R Z5121 u32 32) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2268,(R Z5782 u106 106),Z2268,Z2268⟩,⟨(R u121 Z2943 121),Z6781,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z669,Z4377,Z669,Z669⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5438 u32 32) u91 91) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u46 Z2469 46),Z6058,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6983,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3445,(R Z7247 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z4656,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,(R (R Z5607 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2715,(R Z6400 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u79 Z315 79),Z3735,(R Z7488 u64 64),(R u79 Z315 79)⟩,⟨Z1165,(R (R Z4863 u78 78) u106 106),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z5683,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),Z6630,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4024 u78 78),(R Z7775 u64 64),(R u4 Z555 4)⟩,⟨Z1363,(R (R Z5222 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u111 Z2332 111),Z5823,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z2999,Z6820,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4442 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1736,(R Z5486 u91 91),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6130,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3233 u64 64),Z7040,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3540,(R Z7306 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 Z2005 111),(R (R Z5623 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2741 117),Z6456,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3795,Z7582,(R u4 Z353 4)⟩,⟨Z1198,(R Z4880 u78 78),Z1198,Z1198⟩,⟨Z2199,Z5719,Z2199,Z2199⟩,⟨Z2901,Z6718,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z592 68),(R Z4196 u91 91),(R Z7822 u64 64),(R u68 Z592 68)⟩,⟨Z1471,Z5256,Z1471,Z1471⟩,⟨(R u46 Z2361 46),Z5855,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u121 Z3039 121),Z6869,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4468 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1799,(R (R Z5514 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2607,Z6194,Z2607,Z2607⟩,⟨Z3301,Z7071,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3355,Z7119,(R u1 Z17 1)⟩,⟨Z928,(R Z4564 u106 106),Z928,Z928⟩,⟨(R u68 Z1851 68),Z5565,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2663,Z6286,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z206 65),Z3620,Z7414,(R u65 Z206 65)⟩,⟨Z1116,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1116,Z1116⟩,⟨Z2047,(R (R Z5643 u32 32) u96 96),Z2047,Z2047⟩,⟨(R u53 Z2763 53),(R Z6530 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3862,Z7661,(R u65 Z421 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4903 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2242,(R Z5769 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2931 121),Z6749,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z657,(R Z4340 u91 91),Z657,Z657⟩,⟨(R u90 Z1544 90),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u111 Z2439 111),Z5998,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3097,Z6934,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3415,Z7191,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z4616,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),(R (R Z5595 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2693,(R Z6348 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R Z276 u78 78),Z3692,Z7444,(R Z276 u78 78)⟩,⟨Z1137,(R (R Z4849 u78 78) u106 106),Z1137,Z1137⟩,⟨Z2076,(R Z5664 u106 106),Z2076,Z2076⟩,⟨(R u53 Z2818 53),Z6578,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3963,(R Z7726 u64 64),(R Z514 u15 15)⟩,⟨(R u90 Z1334 90),(R (R Z5126 u32 32) u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2285,Z5794,Z2285,Z2285⟩,⟨(R u57 Z2947 57),Z6785,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4396,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1692 65),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2486 111),Z6074,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6995,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3472,Z7260,(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),Z4674,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1969,Z1969⟩,⟨(R u53 Z2721 53),Z6412,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3741,(R Z7511 u64 64),(R u79 Z327 79)⟩,⟨Z1174,(R (R Z4867 u78 78) u106 106),Z1174,Z1174⟩,⟨(R u121 Z2126 121),Z5689,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,(R Z6652 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z563 4),(R Z4038 u78 78),Z7785,(R u4 Z563 4)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5234,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u46 Z2349 46),Z5835,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3003 57),(R Z6828 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4450 u32 32) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1760 u106 106),(R Z5492 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6142,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u111 Z3243 111),Z7048,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3550,Z7334,(R u68 Z164 68)⟩,⟨Z1070,(R Z4780 u78 78),Z1070,Z1070⟩,⟨Z2010,(R (R Z5627 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u117 Z2745 117),Z6466,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3806,(R Z7596 u64 64),(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),(R Z4885 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2216 111),Z5732,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z2905,(R Z6730 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4203 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1476,Z5267,Z1476,Z1476⟩,⟨(R u46 Z2365 46),Z5862,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3073 u64 64),Z6885,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4482,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R (R Z5518 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2613,Z6206,Z2613,Z2613⟩,⟨Z3311,Z7076,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,Z7131,(R u65 Z22 65)⟩,⟨Z941,(R Z4574 u106 106),Z941,Z941⟩,⟨(R u68 Z1859 68),Z5575,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,Z6298,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z218 65),Z3637,Z7423,(R u65 Z218 65)⟩,⟨Z1120,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1120,Z1120⟩,⟨Z2058,(R (R Z5647 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u117 Z2783 117),Z6538,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3874,Z7673,(R u65 Z428 65)⟩,⟨(R u90 Z1315 90),Z5108,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2248,(R Z5774 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2935 121),Z6767,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4354 u91 91),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1566,(R Z5429 u91 91),Z1566,Z1566⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6022,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3101,Z6941,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,(R Z7201 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z4628,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),(R (R Z5599 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2699,Z6362,Z2699,Z2699⟩⟩,⟨⟨Z281,Z3718,Z7456,Z281⟩,⟨Z1156,(R Z4854 u78 78),Z1156,Z1156⟩,⟨Z2080,(R Z5669 u106 106),Z2080,Z2080⟩,⟨(R u53 Z2822 53),(R Z6598 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z520 79),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7747 u64 64),(R u79 Z520 79)⟩,⟨(R u90 Z1338 90),Z5176,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2291 u106 106),Z5804,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2952 57),Z6791,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4422 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1703 65),(R (R Z5454 u91 91) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2490 111),(R Z6098 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3199,(R Z7008 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3491,(R Z7292 u64 64),(R u4 Z150 4)⟩,⟨(R u53 Z1038 53),Z4690,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1974 u110 110),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2729 53),Z6422,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3762,Z7533,(R u4 Z339 4)⟩,⟨Z1178,(R Z4871 u78 78),Z1178,Z1178⟩,⟨(R u46 Z2147 46),Z5695,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2890,(R Z6672 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z577 68),Z4134,Z7797,(R u68 Z577 68)⟩,⟨(R u90 Z1435 90),(R (R Z5238 u32 32) u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u46 Z2353 46),Z5839,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z3013 57),Z6842,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,(R (R Z4457 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1764 u106 106),(R Z5500 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2577,(R Z6166 u64 64),Z2577,Z2577⟩,⟨(R u111 Z3257 111),Z7058,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3582,Z7353,(R u68 Z168 68)⟩,⟨Z1088,(R (R Z4806 u78 78) u91 91),Z1088,Z1088⟩,⟨(R u111 Z2014 111),(R (R Z5631 u32 32) u96 96),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2750 117),(R Z6489 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3828,Z7633,(R u68 Z377 68)⟩,⟨Z1215,(R Z4890 u78 78),Z1215,Z1215⟩,⟨(R u111 Z2222 111),(R Z5754 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z2909,Z6734,Z2909,Z2909⟩⟩,⟨⟨(R u79 Z637 79),Z4220,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1496,(R Z5274 u106 106),Z1496,Z1496⟩,⟨(R u46 Z2370 46),Z5907,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3085,Z6889,Z3085,Z3085⟩⟩,⟨⟨Z864,Z4506,Z864,Z864⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨Z2639,(R Z6230 u64 64),Z2639,Z2639⟩,⟨(R Z3315 u96 96),Z7083,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38981 ok38981)
