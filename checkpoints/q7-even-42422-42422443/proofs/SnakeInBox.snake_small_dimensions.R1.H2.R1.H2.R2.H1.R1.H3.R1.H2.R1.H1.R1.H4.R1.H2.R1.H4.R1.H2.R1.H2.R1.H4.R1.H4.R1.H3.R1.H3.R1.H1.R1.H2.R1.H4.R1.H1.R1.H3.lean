import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s25026 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 8191210140627843072142) (lf 6862999530218191224862) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015844126878) (lf 1022413883174158368) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018385) (lf 8560118009296671146032) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 15637749927) (lf 95665833902126) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 1022435875822960708) (lf 5973352521) (lf 5973352521)) (lf 1941707)) (node (node (lf 14027202705) (lf 95668115193886) (lf 14027202705) (lf 14027202705)) (node (lf 105015240155303) (lf 125352647884876) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 7969930266636251168782) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8389566565)) (node (node (lf 50031738740763) (lf 13825065036) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930775) (lf 1022408384407977998) (lf 34638441930775) (lf 34638441930775)) (node (lf 103971162662587912732344344) (lf 6493974574551758274586) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244301))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 927828393113272350) (lf 11208532131) (lf 11208532131)) (node (lf 12416589985) (lf 1022424878559035428) (lf 12416589985) (lf 12416589985)) (node (lf 64328208785445) (lf 7305766440476973973564) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9887797105876965343236) (lf 15436144742) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550774955) (lf 981883683269722164) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 8191029985643268849676) (lf 6107537483) (lf 6107537483)) (lf 7584194605)) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 116555749523540) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916691) (lf 6789194534027151147028) (lf 14295916691) (lf 14295916691)) (lf 7986798679)) (node (node (lf 981886983952621706) (lf 13825441870) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515689) (lf 1022408384810631188) (lf 1515689) (lf 1515689)) (node (lf 122610245066907) (lf 7010555469509138186272) (lf 122610245066907) (lf 122610245066907)) (lf 3227927))) (node (node (node (lf 122887) (lf 3457381) (lf 122887) (lf 122887)) (node (lf 8412490009117514285188) (lf 810742499382820908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853827) (lf 1022418282294476848) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563297027211302) (lf 8191327260602071187536) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 96216999387275) (lf 95665967710213) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318390292645) (lf 8322285622) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784527) (lf 6493929531958414721038) (lf 52232238784527) (lf 52232238784527)) (lf 8523735087)) (node (node (lf 84023517546408279848181766) (lf 12080037940) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 126452159529056) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109332) (lf 6493974572352735019030) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1108019664322756792)) (node (node (lf 34636696870927) (lf 14362329174) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029098) (lf 1022413882503069718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389304397) (lf 8560145022098342395936) (lf 8389304397) (lf 8389304397)) (lf 3260709))) (node (node (node (lf 1187975) (lf 3391859) (lf 1187975) (lf 1187975)) (node (lf 1035923583082487942) (lf 8412526041208705155118) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127007486173379) (lf 1044959920468590648) (lf 127007486173379) (lf 127007486173379)) (lf 62129454227497)) (node (node (lf 3288473615) (lf 981902375571374166) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 963872583295090746) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606491791) (lf 7010483402019495477262) (lf 131406606491791) (lf 131406606491791)) (lf 111830139851395718072385586)) (node (node (lf 5972893717) (lf 786486) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740181) (lf 1022407284762116108) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 7010591492808599076886) (lf 122610110881943) (lf 122610110881943)) (lf 115457101795695841518534718)) (node (node (lf 122606352326807) (lf 15435956326) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564735) (lf 1022408385213284378) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 7010609514903689986084) (lf 69825364451359) (lf 69825364451359)) (lf 3424567)))) (node (node (node (node (lf 286727) (lf 3342661) (lf 286727) (lf 286727)) (node (lf 53328528793617) (lf 837756396002263070) (lf 53328528793617) (lf 53328528793617)) (node (lf 12819308721) (lf 1022421579755667488) (lf 12819308721) (lf 12819308721)) (node (lf 6510288929) (lf 8191210149419573297200) (lf 6510288929) (lf 6510288929))) (node (node (lf 9597722763) (lf 8926396423) (lf 9597722763) (lf 9597722763)) (node (lf 12416589993) (lf 1035923579323858990) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 1022435875957178438) (lf 14027399367) (lf 14027399367)) (lf 1958091)) (node (node (lf 1812111379) (lf 10603823134) (lf 1812111379) (lf 1812111379)) (node (lf 96218744414351) (lf 963883576398102606) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027440272) (lf 7010438369321756573716) (lf 14027440272) (lf 14027440272)) (lf 7852564533)) (node (node (lf 10404369013426501148690) (lf 786508) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 93696104730989123407855638) (lf 1022421578547707918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210304249880) (lf 7674566195271317061658) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211535))) (node (node (node (lf 1597587) (lf 3227993) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 963857190132301854) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295642878112) (lf 1022439172210409508) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 130307766132933) (lf 8560145037491505184828) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 774698310208405636) (lf 1089660) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452171) (lf 98964503134260) (lf 11745452171) (lf 11745452171)) (node (lf 13893197963) (lf 7674638245168773726220) (lf 13893197963) (lf 13893197963)) (lf 8389500973)) (node (node (lf 117110136283283) (lf 125355869110316) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795094032) (lf 981902372954128470) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 7010609506107596963860) (lf 14698569923) (lf 14698569923)) (lf 2023639)) (node (node (lf 18144022454287) (lf 14227865684) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064487963) (lf 1022421578950361108) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126021967331803290) (lf 7010591498306157215776) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162395))) (node (node (node (lf 1171591) (lf 3539303) (lf 1171591) (lf 1171591)) (node (lf 1368103) (lf 7822257251347178405932) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 1022425978875985968) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407143297191)) (node (node (lf 96217938911371) (lf 98964973010996) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304007577765) (lf 125352647884854) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 7674521152677973508110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040714415)) (node (node (lf 711652314142883974) (lf 12080382004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824099) (lf 125352782299236) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 7674566193072293806102) (lf 1761367) (lf 1761367)) (lf 1007675)) (node (node (lf 52228882882575) (lf 14630649946) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227823600260169882) (lf 1022420479572934678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 8191291205416773091360) (lf 69825498701915) (lf 69825498701915)) (lf 3260711))) (node (node (node (lf 1187973) (lf 3449251) (lf 1187973) (lf 1187973)) (node (lf 3288670247) (lf 95663954509870) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 1022431477239513148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257833)) (node (node (lf 5435957261) (lf 119855693693018) (lf 5435957261) (lf 5435957261)) (node (lf 26941189349391) (lf 8486529196882861523002) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297806) (lf 7305658328797149446158) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007219)) (node (node (lf 10268893333) (lf 1015862) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 1022420478901846028) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068487) (lf 8191201127926667378710) (lf 135804653068487) (lf 135804653068487)) (lf 3326211)) (node (node (lf 105014032031895) (lf 1032304) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 1130504671874973722) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825364353055) (lf 7969849213937586257956) (lf 69825364353055) (lf 69825364353055)) (lf 3227961)))) (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 1297089471455674384) (lf 7822257243650597011486) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1564849) (lf 1022435873407041568) (lf 1564849) (lf 1564849)) (node (lf 827491) (lf 7010609525898806263864) (lf 827491) (lf 827491))) (node (node (lf 10403045515) (lf 622597) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 95665968349230) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1022435876628267088) (lf 14564270277) (lf 14564270277)) (lf 2056395)) (node (node (lf 10403094675) (lf 10603986974) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 963883578411368526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 6493974571253223391252) (lf 5839167571) (lf 5839167571)) (lf 2007221)) (node (node (lf 102815008776331) (lf 1015884) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772813353) (lf 1022435872199081998) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368585) (lf 7010510430214329516058) (lf 14564368585) (lf 14564368585)) (lf 3178773))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 8486529181489698734110) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 1022420480646676518) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 8191327249606954909756) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1171471) (lf 86868935032839) (lf 1171471) (lf 1171471)) (node (lf 26941055131685) (lf 102262903357494) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 8191201122429109239820) (lf 5436448837) (lf 5436448837)) (lf 7584211047)) (node (node (lf 954862087049461892) (lf 11543756844) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11879702697) (lf 8486529212276024311894) (lf 11879702697) (lf 11879702697)) (node (lf 5973385285) (lf 7969849205141493235732) (lf 5973385285) (lf 5973385285)) (lf 2023609)) (node (node (lf 34636831121431) (lf 14228095060) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550665754) (lf 1022435872601735188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305357) (lf 7674692299359418548256) (lf 6510305357) (lf 6510305357)) (lf 3522847))) (node (node (node (lf 139271) (lf 3457387) (lf 139271) (lf 139271)) (node (lf 88859811120682653817520134) (lf 94564443062316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 1044959919931719728) (lf 56630687899719) (lf 56630687899719)) (lf 8781695141208057757862)) (node (node (lf 6420178585566483398790) (lf 9060728886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 8456634422) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606508239) (lf 6125012664882062114830) (lf 131406606508239) (lf 131406606508239)) (lf 13577312605488510992432)) (node (node (lf 963857191810515078) (lf 12080611380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538930286643) (lf 124805710831654) (lf 33538930286643) (lf 33538930286643)) (node (lf 52232641470535) (lf 6936714444521079078934) (lf 52232641470535) (lf 52232641470535)) (lf 8389500989)) (node (node (lf 86441664369572614550765582) (lf 15435874400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570860077) (lf 1022431474689376278) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 8560289137286418513952) (lf 53332690001951) (lf 53332690001951)) (lf 3522863))) (node (node (node (lf 1384593) (lf 3391869) (lf 1384593) (lf 1384593)) (node (lf 3825541157) (lf 837765196524503086) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1022425979815510078) (lf 1646665) (lf 1646665)) (lf 892971)) (node (node (lf 9731956877) (lf 1035953267547095140) (lf 9731956877) (lf 9731956877)) (node (lf 34637904994319) (lf 102263038115898) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 8191147080333092323342) (lf 53331750412365) (lf 53331750412365)) (lf 2023603)) (node (node (lf 10805780629) (lf 117660227125306) (lf 10805780629) (lf 10805780629)) (node (lf 103915996881045) (lf 1022431474018287628) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 7674728322658879438870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3383707)) (node (node (lf 122608365592731) (lf 774706005782396958) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823216672815) (lf 1022425977399590938) (lf 69823216672815) (lf 69823216672815)) (node (lf 122609976598687) (lf 8560081975002093977638) (lf 122609976598687) (lf 122609976598687)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1204357) (lf 1204357)) (node (lf 10805829777) (lf 86868935409694) (lf 10805829777) (lf 10805829777)) (node (lf 1548473) (lf 1022413883442593828) (lf 1548473) (lf 1548473)) (node (lf 1892579) (lf 8191210153817619808312) (lf 1892579) (lf 1892579))) (node (node (lf 13624369291) (lf 14228168788) (lf 13624369291) (lf 13624369291)) (node (lf 3959775267) (lf 837768495059386420) (lf 3959775267) (lf 3959775267)) (node (lf 15638143177) (lf 1044959922616074328) (lf 15638143177) (lf 15638143177)) (lf 1941613)) (node (node (lf 12013723795) (lf 98967589650476) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 113258154164302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 8560009907512451268628) (lf 5839151123) (lf 5839151123)) (lf 2023543)) (node (node (lf 120409073868939) (lf 13825212494) (lf 120409073868939) (lf 120409073868939)) (node (lf 1405154423445192728) (lf 1022399588717477908) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6107586587) (lf 7969822186842263846938) (lf 6107586587) (lf 6107586587)) (lf 3293461))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 86869875228702) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 1022431475763118118) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 8560226103384309628990) (lf 1892455) (lf 1892455))) (node (node (lf 81604190059559036492267526) (lf 94566456066055) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941055082509) (lf 116556688949302) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 7010429358823966933006) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8523735143)) (node (node (lf 47832447049751) (lf 11677728814) (lf 47832447049751) (lf 47832447049751)) (node (lf 797232803100295312) (lf 119855223930970) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307415701) (lf 6789095455934860443670) (lf 119311307415701) (lf 119311307415701)) (lf 1908953)) (node (node (lf 52231030448159) (lf 125358687682646) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559963) (lf 1022401787874983958) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389353549) (lf 7305766425083811184672) (lf 8389353549) (lf 8389353549)) (lf 3277089))) (node (node (node (lf 335889) (lf 3408241) (lf 335889) (lf 335889)) (node (lf 127005338427555) (lf 94566456623148) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 1022425979412856888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129454243941)) (node (node (lf 7600842271574514024582) (lf 9060483148) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709976289488486564) (lf 927843786141843514) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439694991) (lf 8191048001141289992206) (lf 122609439694991) (lf 122609439694991)) (lf 958515)) (node (node (lf 3825410071) (lf 13825065014) (lf 3825410071) (lf 3825410071)) (node (lf 33538661720085) (lf 1022398488668962828) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215052822) (lf 8191102048734865047574) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 14093884496544902529118)) (node (node (lf 105014166282395) (lf 126459138850916) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685107373) (lf 1044959918186889238) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 7010591500505180471332) (lf 52232909938767) (lf 52232909938767)) (lf 3260721))) (node (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 7046897705) (lf 8412643134799017001006) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 1022439173955239998) (lf 7047028807) (lf 7047028807)) (lf 109412288176133264657432618)) (node (node (lf 10805715085) (lf 126452763705446) (lf 10805715085) (lf 10805715085)) (node (lf 91277957943850287122169870) (lf 116556688949324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192777) (lf 8191201123528620867598) (lf 62128917192777) (lf 62128917192777)) (lf 1859795)) (node (node (lf 14563942553) (lf 126456320278586) (lf 14563942553) (lf 14563942553)) (node (lf 9002839869819446395028) (lf 1022399588314824718) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 7969930271034297679894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 7010483411371519295630) (lf 783713204097630238) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 1130525562596212762) (lf 12819325103) (lf 12819325103)) (node (lf 122609909481630) (lf 8191210143922015158310) (lf 122609909481630) (lf 122609909481630)) (lf 3522875))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 286725) (lf 286725)) (node (lf 8191210140077751713934) (lf 8412526032412612132894) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819341489) (lf 1130500274231050272) (lf 12819341489) (lf 12819341489)) (node (lf 53332690018337) (lf 7010609521500759752752) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1812062219) (lf 3473791) (lf 1812062219) (lf 1812062219)) (node (lf 11879653541) (lf 95665968119854) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 1022439174357893188) (lf 7047094345) (lf 7047094345)) (lf 1941675)) (node (node (lf 7674638256168252850316) (lf 98966650126366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524477583) (lf 8456634444) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027440328) (lf 5903633724897170210836) (lf 14027440328) (lf 14027440328)) (lf 8389566549)) (node (node (lf 50031738707979) (lf 14227767372) (lf 50031738707979) (lf 50031738707979)) (node (lf 31339772698647) (lf 1022413881966198798) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438565912) (lf 6789122479731647971354) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3293453))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 8043744273325080887326) (lf 12013838499) (lf 12013838499)) (node (lf 1515697) (lf 1022425978070679588) (lf 1515697) (lf 1515697)) (node (lf 107598678076773038304280644) (lf 7674701321951836094524) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017446539126980612) (lf 917509) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 8486529193584326639668) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 6493974566855176880140) (lf 6107553867) (lf 6107553867)) (lf 8389501029)) (node (node (lf 1220629) (lf 117659287601196) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 116556554829908) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698602707) (lf 7010591491709087449108) (lf 14698602707) (lf 14698602707)) (lf 7986798647)) (node (node (lf 981886983751221386) (lf 13825458254) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515673) (lf 1022413882368851988) (lf 1515673) (lf 1515673)) (node (lf 122610245001371) (lf 7674638256163890004000) (lf 122610245001371) (lf 122610245001371)) (lf 3277079))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 837764092583657516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377182403) (lf 1022420481317765168) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 8560262142076933308496) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 96217938927759) (lf 95665967710215) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511147) (lf 8456503350) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104501263) (lf 6789077437138304417806) (lf 52232104501263) (lf 52232104501263)) (lf 7449731119)) (node (node (lf 118207768879251) (lf 102266661453876) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550840499) (lf 8322416736) (lf 12550840499) (lf 12550840499)) (node (lf 9002984002601856041108) (lf 6789122477532624715798) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1024123)) (node (node (lf 52228882915343) (lf 14630518874) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150620029082) (lf 1130500273559961622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 7674728328156437577760) (lf 1826911) (lf 1826911)) (lf 3162407))) (node (node (node (lf 1253511) (lf 3424627) (lf 1253511) (lf 1253511)) (node (lf 1035923583015338118) (lf 810743598894448686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 1022421581634715708) (lf 127008023044291) (lf 127008023044291)) (lf 13282160193960348811304)) (node (node (lf 5435957263) (lf 117656804655190) (lf 5435957263) (lf 5435957263)) (node (lf 1433647) (lf 981886981804605498) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 7674566188674247294990) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023669)) (node (node (lf 3825475609) (lf 15301640246) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995749) (lf 1022408384273760268) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 7674674279463350894614) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 122606352326799) (lf 15436054630) (lf 122606352326799) (lf 122606352326799)) (node (lf 34638576148527) (lf 1022413882771505178) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418639) (lf 7674692301558441803812) (lf 69825364418639) (lf 69825364418639)) (lf 3522871)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 1297054836638023696) (lf 86866519310366) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819308705) (lf 1022424878290599968) (lf 12819308705) (lf 12819308705)) (node (lf 6510223393) (lf 7969930285327948841008) (lf 6510223393) (lf 6510223393))) (node (node (lf 10403029131) (lf 12080021511) (lf 10403029131) (lf 10403029131)) (node (lf 15637815465) (lf 1035923580263383086) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1022439174492110918) (lf 14564270279) (lf 14564270279)) (lf 1958059)) (node (node (lf 5570207763) (lf 116558836432926) (lf 5570207763) (lf 5570207763)) (node (lf 105015105872015) (lf 8412679181188222074958) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912791167120) (lf 7674521155976508391444) (lf 114912791167120) (lf 114912791167120)) (lf 7852433461)) (node (node (lf 10404369013426501148682) (lf 15301640268) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 93696104730989123407757334) (lf 1022424877082640398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 8191075029336124031002) (lf 14564384981) (lf 14564384981)) (lf 3244303))) (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 981871586628550686) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1044959919126413348) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 8191246184813662093372) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 79174300680324) (lf 1015815) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550758563) (lf 98964503232564) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 8191147079233580695564) (lf 14698504387) (lf 14698504387)) (lf 7315497005)) (node (node (lf 117110136316053) (lf 126455380754476) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914660876304) (lf 981902374967394390) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 7674692292762348781588) (lf 14698569875) (lf 14698569875)) (lf 16577781975)) (node (node (lf 34636831121435) (lf 125358553464916) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064422427) (lf 1022424877485293588) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126020317460381850) (lf 7674674284960909033504) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195163))) (node (node (node (lf 1237127) (lf 3228009) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 837764097012875308) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 1022431476434206768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 135805189808295)) (node (node (lf 113810124955787) (lf 98964502642695) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915728511117) (lf 125352782102582) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 7969669057857863204878) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 131407076245678)) (node (node (lf 7895918115861830975622) (lf 125356405981236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 126452293828710) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 7969714098252183502870) (lf 52232775721031) (lf 52232775721031)) (lf 2056411)) (node (node (lf 52231030431767) (lf 14630748250) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548349) (lf 1022421579084578838) (lf 1548349) (lf 1548349)) (node (lf 53332690034719) (lf 8560226086891635212320) (lf 53332690034719) (lf 53332690034719)) (lf 3309863))) (node (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 3825541159) (lf 1035923578652377134) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 1022439173821022268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638241481)) (node (node (lf 3288604689) (lf 126452897726560) (lf 3288604689) (lf 3288604689)) (node (lf 34637904994343) (lf 1026922977944174650) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125265038) (lf 8191102044336818536462) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056439)) (node (node (lf 10805780631) (lf 1032246) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 1022421578413490188) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 7674701301061115166742) (lf 122609976533143) (lf 122609976533143)) (lf 3416479)) (node (node (lf 122606218076311) (lf 1032316) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216705583) (lf 1022420479841370138) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245099727) (lf 8191291207615796346916) (lf 122610245099727) (lf 122610245099727)) (lf 3277113)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 10625756950164884619280) (lf 837756399626174494) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1564833) (lf 1022439171941974048) (lf 1564833) (lf 1564833)) (node (lf 843875) (lf 7674692312553558081592) (lf 843875) (lf 843875))) (node (node (lf 11476787339) (lf 1089612) (lf 11476787339) (lf 11476787339)) (node (lf 3154485291) (lf 954862082686631988) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 1022439175163199568) (lf 15638012101) (lf 15638012101)) (lf 2056363)) (node (node (lf 12013707411) (lf 10604118046) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 981897974907617358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107603027) (lf 7010483405318030360596) (lf 6107603027) (lf 6107603027)) (lf 16443547861)) (node (node (lf 120407194820747) (lf 1032268) (lf 120407194820747) (lf 120407194820747)) (node (lf 31339772813337) (lf 999877189246369806) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368537) (lf 7674593216869081333786) (lf 14564368537) (lf 14564368537)) (lf 3195157))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 88255274414891845003001860) (lf 1026907584915603486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1022421580158320678) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 8560289152679581302844) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 25840603766799) (lf 94563100622855) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538393350187) (lf 102263037575222) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388872717) (lf 7674701295563557027852) (lf 44535388872717) (lf 44535388872717)) (lf 8523751535)) (node (node (lf 954862087250813060) (lf 11677384750) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11879702673) (lf 117656066588758) (lf 11879702673) (lf 11879702673)) (node (lf 48933972254741) (lf 8191210134026410508308) (lf 48933972254741) (lf 48933972254741)) (lf 2007273)) (node (node (lf 52229017165847) (lf 14228111444) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550600218) (lf 1022439171136667668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402715) (lf 7969840204539308245024) (lf 8389402715) (lf 8389402715)) (lf 3178785))) (node (node (node (lf 335879) (lf 3539307) (lf 335879) (lf 335879)) (node (lf 88859811120685952419553286) (lf 94566322110508) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687948871) (lf 1022420481854636088) (lf 56630687948871) (lf 56630687948871)) (lf 9076843046387410583718)) (node (node (lf 7600770206283894702214) (lf 102262098051079) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130303739076749) (lf 8456732726) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945487) (lf 6493947546356924235790) (lf 122609573945487) (lf 122609573945487)) (lf 13577312605488510795824)) (node (node (lf 1253401) (lf 12080627764) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 124807724097604) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641372183) (lf 8191093041535610290198) (lf 52232641372183) (lf 52232641372183)) (lf 14020088513050675347516)) (node (node (lf 86441664369572064459407374) (lf 917600) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570810925) (lf 1022435872735952918) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701903) (lf 6789194542823244169252) (lf 69825498701903) (lf 69825498701903)) (lf 3178801))) (node (node (node (lf 1646737) (lf 3416479) (lf 1646737) (lf 1646737)) (node (lf 7046766629) (lf 837765196658720814) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 936853182742134846) (lf 4899528773) (lf 4899528773)) (lf 909387)) (node (node (lf 10805715087) (lf 1035953267681312868) (lf 10805715087) (lf 10805715087)) (node (lf 61027123601455) (lf 113256140750924) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843434573) (lf 7010591488410552565774) (lf 62127843434573) (lf 62127843434573)) (lf 2056419)) (node (node (lf 12416393365) (lf 119859250413626) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 1022435872064864268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 8191237156723686408214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 105014031999119) (lf 6641611579735509680158) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672799) (lf 1022431474957811738) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610177982670) (lf 8560118003799113007142) (lf 122610177982670) (lf 122610177982670)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1138823) (lf 1138823)) (node (lf 88521290481808) (lf 86869740716062) (lf 88521290481808) (lf 88521290481808)) (node (lf 12685025441) (lf 1022418281489170468) (lf 12685025441) (lf 12685025441)) (node (lf 1859779) (lf 7674728341350577111096) (lf 1859779) (lf 1859779))) (node (node (lf 7453250302387237781643) (lf 786437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959775243) (lf 837768495193604148) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 1044959923018727518) (lf 1663051) (lf 1663051)) (lf 7584194661)) (node (node (lf 14161207443) (lf 11543167020) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 8043744303011894837332) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 7010501419716539875348) (lf 14430150867) (lf 14430150867)) (lf 8523800679)) (node (node (lf 837756402512576650) (lf 125358150811726) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1405154423310975000) (lf 1022401787740766228) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6107521051) (lf 8191210137324945391642) (lf 6107521051) (lf 6107521051)) (lf 3326229))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 783720896786710572) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 1022435873809694758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 8191327250706466537534) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370651179753903570950) (lf 95661135872005) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538393350157) (lf 1035945568885194806) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 8191020979543525720078) (lf 1695823) (lf 1695823)) (lf 7449927759)) (node (node (lf 84022336846697872777953286) (lf 11677859886) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 8486529214475047567450) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 6936669408524805292054) (lf 134704738771093) (lf 134704738771093)) (lf 1908921)) (node (node (lf 17044242358287) (lf 126458199326806) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399648923) (lf 1022405086409916438) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510256205) (lf 7674701306558673305632) (lf 6510256205) (lf 6510256205)) (lf 3178789))) (node (node (node (lf 598033) (lf 3441009) (lf 598033) (lf 598033)) (node (lf 783718705347707014) (lf 94566456721452) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768226848774) (lf 1022431476971077688) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 57731273498697)) (node (node (lf 1187857) (lf 7516815367) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 954865383906115642) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606491847) (lf 6493974567954688507918) (lf 131406606491847) (lf 131406606491847)) (lf 974931)) (node (node (lf 5972893719) (lf 14227767350) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 1022399588180606988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110882003) (lf 7010555464011580047382) (lf 122610110882003) (lf 122610110882003)) (lf 14093884496544902529086)) (node (node (lf 122606352326811) (lf 15301738596) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665325) (lf 1022405086678351898) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 7674674287159932289060) (lf 69825364451415) (lf 69825364451415)) (lf 3309873))) (node (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11342766245) (lf 8486430111093989425198) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 1044959920871243838) (lf 5436416069) (lf 5436416069)) (lf 1958125)) (node (node (lf 11879456909) (lf 126452897923174) (lf 11879456909) (lf 11879456909)) (node (lf 91277957943849737030778894) (lf 119855089664076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553310987325458780586000) (lf 7674701296663068655630) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1859763)) (node (node (lf 14564139161) (lf 12483166266) (lf 14564139161) (lf 14564139161)) (node (lf 9002857884217955877012) (lf 1022401787338113038) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 8191291199919214952470) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 8191075032088930599054) (lf 783713204902936606) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 1044959918455324698) (lf 12819325087) (lf 12819325087)) (node (lf 6510338137) (lf 7969930279830390702118) (lf 6510338137) (lf 6510338137)) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 1318945) (lf 810734802667208734) (lf 1318945) (lf 1318945)) (node (lf 12819341473) (lf 1022418281220735008) (lf 12819341473) (lf 12819341473)) (node (lf 53332689952801) (lf 8191201142220318539824) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (node (lf 12416524453) (lf 8486529190285791756334) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 1044959921273897028) (lf 7047159881) (lf 7047159881)) (lf 1958115)) (node (node (lf 1204243) (lf 10603642910) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 8456732748) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912791167120) (lf 6051207677487115059220) (lf 114912791167120) (lf 114912791167120)) (lf 8389566517)) (node (node (lf 10404224882845061103626) (lf 14362001484) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638307581975) (lf 1022418280012775438) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691760790363645214744) (lf 6936696432321592819738) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326221))) (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 963857188119035934) (lf 11476983971) (lf 11476983971)) (node (lf 1515681) (lf 1022431475628900388) (lf 1515681) (lf 1515681)) (node (lf 107598678076773038304280612) (lf 7969849227131725791292) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797121270329483268) (lf 917511) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11745452195) (lf 1026919679543509044) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 7674566187574735667212) (lf 13893198019) (lf 13893198019)) (lf 7315693613)) (node (node (lf 10182836929063844724740) (lf 119858310889516) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11215841098488869093392) (lf 1026937271595335764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 7674674278363839266836) (lf 14430134467) (lf 14430134467)) (lf 7986667575)) (node (node (lf 1302559) (lf 117661971955796) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 1022418280415428628) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868874) (lf 7969786161343779700768) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3293463))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 954857684640120876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 1022421580829409328) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805324288167) (lf 8560289163674697580624) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 113810124972175) (lf 95666572345390) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915728511141) (lf 1035953265466703926) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 6936651389728249266190) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040911055)) (node (node (lf 118208171548823) (lf 12080218164) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 8456634464) (lf 12148170915) (lf 12148170915)) (node (lf 1098995421161226388) (lf 6936696430122569564182) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1040507)) (node (node (lf 52231030431771) (lf 125358956118106) (lf 52231030431771) (lf 52231030431771)) (node (lf 9224227824150619963546) (lf 1022418280549646358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 7674737335355692335136) (lf 53332690034775) (lf 53332690034775)) (lf 3211559))) (node (node (node (lf 1384583) (lf 3473779) (lf 1384583) (lf 1384583)) (node (lf 1384489) (lf 837765192095285294) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 1022424880169648188) (lf 127008023109831) (lf 127008023109831)) (lf 15638257893)) (node (node (lf 2214731789) (lf 1035945570965700694) (lf 2214731789) (lf 2214731789)) (node (lf 26941189349415) (lf 102262098362426) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 7969714093854136991758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007267)) (node (node (lf 5972959257) (lf 15435874358) (lf 5972959257) (lf 5972959257)) (node (lf 103915996995733) (lf 1022413881831981068) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 8191183113528157863958) (lf 135804250415255) (lf 135804250415255)) (lf 3195139)) (node (node (lf 122608365609119) (lf 15436071014) (lf 122608365609119) (lf 122608365609119)) (node (lf 34638576148511) (lf 1130500273828397082) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232641437727) (lf 8191201135623248773156) (lf 52232641437727) (lf 52232641437727)) (lf 3178809)))) (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 10625756950164884619280) (lf 1026907583170396190) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1564857) (lf 1022425977802244128) (lf 1564857) (lf 1564857)) (node (lf 53332287299617) (lf 8191291214212866113584) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11476770955) (lf 442373) (lf 11476770955) (lf 11476770955)) (node (lf 15637881001) (lf 95665834033198) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1044959921408114758) (lf 15638012103) (lf 15638012103)) (lf 1859787)) (node (node (lf 1812127763) (lf 117658348077086) (lf 1812127763) (lf 1812127763)) (node (lf 131403384938639) (lf 8486466157483194499150) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027391120) (lf 8191029990041315360788) (lf 14027391120) (lf 14027391120)) (lf 2007269)) (node (node (lf 102815008776339) (lf 15435874380) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730988573316399126) (lf 1022425976594284558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384969) (lf 8560009910810986151962) (lf 14564384969) (lf 14564384969)) (lf 3260687))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 8412697169198452523038) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 1022413883576811558) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 7969930291925018607676) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 94567463469188) (lf 1106044) (lf 94567463469188) (lf 94567463469188)) (node (lf 12550758539) (lf 954865381221548086) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 7231952416195958210572) (lf 14698504331) (lf 14698504331)) (lf 15906676909)) (node (node (lf 810731505810817156) (lf 11543642156) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318524526761) (lf 117655261151318) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 8191201126827155750932) (lf 1744981) (lf 1744981)) (lf 2023657)) (node (node (lf 52229017165851) (lf 126458065109076) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638576115739) (lf 1022425976996937748) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956382669815962) (lf 8191183119025716002848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277083))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 837764097147093036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276495052932) (lf 1022435874480783408) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9076870068535266394310)) (node (node (lf 113811198697611) (lf 9060483126) (lf 113811198697611) (lf 113811198697611)) (node (lf 130304812916909) (lf 126452293746742) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945543) (lf 8191029986742780477454) (lf 122609573945543) (lf 122609573945543)) (lf 62129454063665)) (node (node (lf 963853893275631750) (lf 126455917625396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 837768498751226002) (lf 126452293927014) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232775720983) (lf 8560009908611962896406) (lf 52232775720983) (lf 52232775720983)) (lf 2056379)) (node (node (lf 52231030431759) (lf 14630764634) (lf 52231030431759) (lf 52231030431759)) (node (lf 33539064504365) (lf 1022424877619511318) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001999) (lf 8191327234213792120864) (lf 53332690001999) (lf 53332690001999)) (lf 3522861))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 7046766631) (lf 837765194645454894) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 1044959920737026108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1049465172316979368)) (node (node (lf 5436088337) (lf 7516979205) (lf 5436088337) (lf 5436088337)) (node (lf 26941189316623) (lf 1026922978078392378) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 7010555459613533536270) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023651)) (node (node (lf 12416393367) (lf 12482871354) (lf 12416393367) (lf 12416393367)) (node (lf 134702591025317) (lf 1022424876948422668) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 7969849206241004863510) (lf 135804116066455) (lf 135804116066455)) (lf 3514795)) (node (node (lf 105014032031887) (lf 6641602572536254922782) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 1022421579353014298) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099679) (lf 6789194543922755797030) (lf 122610245099679) (lf 122610245099679)) (lf 3309881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297089471455625232) (lf 837756400431480862) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685090993) (lf 1044959918857977888) (lf 12685090993) (lf 12685090993)) (node (lf 811075) (lf 8191201146618365050936) (lf 811075) (lf 811075))) (node (node (lf 13624270987) (lf 1105996) (lf 13624270987) (lf 13624270987)) (node (lf 3959791659) (lf 98964502659124) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 1044959922079203408) (lf 14564335817) (lf 14564335817)) (lf 1663147)) (node (node (lf 14161191059) (lf 10604216350) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 981897976920883278) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 7674566191972782178324) (lf 6107619411) (lf 6107619411)) (lf 16443547829)) (node (node (lf 120409073901723) (lf 116562057658446) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511025036863824265240) (lf 1022439170734014478) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 977398781112287384) (lf 7010555466210603302938) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227925))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 1035914784170360862) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 1022424878693253158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 7969930293024530235454) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 43433863553039) (lf 1035922479140667399) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941055131661) (lf 8322121782) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448781) (lf 5534689832924518449166) (lf 5436448781) (lf 5436448781)) (lf 7584211023)) (node (node (lf 1237015) (lf 11677564974) (lf 1237015) (lf 1237015)) (node (lf 11879686313) (lf 1026940568519573594) (lf 11879686313) (lf 11879686313)) (node (lf 5704818709) (lf 5903651740395191353366) (lf 5704818709) (lf 5704818709)) (lf 2007257)) (node (node (lf 34636831121423) (lf 119861129461846) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178115550791936065562) (lf 1130525562193559572) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107603021) (lf 8191201133424225517600) (lf 6107603021) (lf 6107603021)) (lf 3211553))) (node (node (node (lf 598023) (lf 3285391) (lf 598023) (lf 598023)) (node (lf 96218610196643) (lf 1026915281496997932) (lf 96218610196643) (lf 96218610196643)) (node (lf 98530627489893313900199942) (lf 1022421581366280248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9076870067985174806694)) (node (node (lf 7600842263877932630150) (lf 119855693643852) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130304812884109) (lf 102262903504954) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439695047) (lf 6936669404126758780942) (lf 122609439695047) (lf 122609439695047)) (lf 974965)) (node (node (lf 1677910037) (lf 12482723894) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 127558583541864) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 7305658333195195957270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 69826975096895)) (node (node (lf 88521357615255) (lf 1015904) (lf 88521357615255) (lf 88521357615255)) (node (lf 1423205656064065580) (lf 1022439171270885398) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332689936415) (lf 8191147092427720228900) (lf 53332689936415) (lf 53332689936415)) (lf 3211569))) (node (node (node (lf 1384601) (lf 3441021) (lf 1384601) (lf 1384601)) (node (lf 3825606697) (lf 95665967956014) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 1022431477373730878) (lf 5436416071) (lf 5436416071)) (lf 909355)) (node (node (lf 11879456911) (lf 125351842578439) (lf 11879456911) (lf 11879456911)) (node (lf 34637770711055) (lf 116554675683404) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 8191183109130111352846) (lf 62128917192783) (lf 62128917192783)) (lf 2056403)) (node (node (lf 14563877013) (lf 12483035194) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424759972) (lf 1022439170599796748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 7674737329858134196246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 122606218043535) (lf 6862972508620426952734) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216607263) (lf 1022435873004388378) (lf 69823216607263) (lf 69823216607263)) (node (lf 122610177982622) (lf 7010609516003201613862) (lf 122610177982622) (lf 122610177982622)) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 7896134291938117009438) (lf 2617548835) (lf 2617548835)) (node (lf 1548465) (lf 1022420480512458788) (lf 1548465) (lf 1548465)) (node (lf 1859747) (lf 8191291218610912624696) (lf 1859747) (lf 1859747))) (node (node (lf 1155085) (lf 786439) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 954862082686812212) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 6124994649384040972300) (lf 5302231115) (lf 5302231115)) (lf 8389533805)) (node (node (lf 12013756563) (lf 102266124582956) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 8412697198885266473044) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698586323) (lf 7231862348601457147924) (lf 14698586323) (lf 14698586323)) (lf 8523800663)) (node (node (lf 981871590588432522) (lf 126457662455886) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416622761) (lf 1022405086275698708) (lf 12416622761) (lf 12416622761)) (node (lf 52232909840411) (lf 7674593220167616217120) (lf 52232909840411) (lf 52232909840411)) (lf 3162391))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 6862972516317008347180) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1022439172344627238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798918) (lf 8560289153779092930622) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723237347941498886) (lf 95666572099630) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538124849165) (lf 117656200593462) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784583) (lf 5682272792713718054926) (lf 52232238784583) (lf 52232238784583)) (lf 7449927727)) (node (node (lf 84023517438318590189256710) (lf 11677958190) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 119855224160346) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109380) (lf 7010456384819777716246) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1777849)) (node (node (lf 34636696870935) (lf 14362214486) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911276699) (lf 1022407285433204758) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389402709) (lf 7969849211738563002400) (lf 8389402709) (lf 8389402709)) (lf 3195173))) (node (node (node (lf 598041) (lf 3457393) (lf 598041) (lf 598041)) (node (lf 8486285992611741450374) (lf 810743594062610478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 1022435875017654328) (lf 127008023060679) (lf 127008023060679)) (lf 62129454243913)) (node (node (lf 1140973581) (lf 113258758144078) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 954865384040333370) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439662223) (lf 6789122473134578204686) (lf 122609439662223) (lf 122609439662223)) (lf 974899)) (node (node (lf 2214797333) (lf 14362001462) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 1022401787203895308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 8191147084731138834454) (lf 122610110881991) (lf 122610110881991)) (lf 14093884496544902398014)) (node (node (lf 88521357582479) (lf 15301836900) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685058221) (lf 1130491477735243802) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938719) (lf 7969822192339821985828) (lf 52232909938719) (lf 52232909938719)) (lf 3424565))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 11879653543) (lf 927837188266770478) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 1022425980218163268) (lf 5973286981) (lf 5973286981)) (lf 1941731)) (node (node (lf 14026940557) (lf 8456634375) (lf 14026940557) (lf 14026940557)) (node (lf 97318524510375) (lf 8322285644) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901283135817486237712) (lf 7969849201842958352398) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1728691)) (node (node (lf 7969822190145161576596) (lf 12483264570) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002857885867424645268) (lf 1022405085873045518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 8560226081394077073430) (lf 53332287348821) (lf 53332287348821)) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 783713205037154334) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 1022407286104293408) (lf 12819226783) (lf 12819226783)) (node (lf 6510338129) (lf 8191291208715307974694) (lf 6510338129) (lf 6510338129)) (lf 3309887))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 53328528793625) (lf 810734802801426462) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564861) (lf 1022420480244023328) (lf 1564861) (lf 1564861)) (node (lf 6510288977) (lf 7674701315354766327856) (lf 6510288977) (lf 6510288977))) (node (node (lf 5033385995) (lf 3539327) (lf 5033385995) (lf 5033385995)) (node (lf 15637749925) (lf 1026916381008625710) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1022431477910601798) (lf 13490512069) (lf 13490512069)) (lf 2056431)) (node (node (lf 1543675923) (lf 102265185058846) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 8043744299713359953998) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912791167120) (lf 6789077440436839301140) (lf 114912791167120) (lf 114912791167120)) (lf 7852564565)) (node (node (lf 10404368998033136959498) (lf 14630469708) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93696104730989123407855654) (lf 1022420479036063758) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438467608) (lf 7010483408616565243930) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162383))) (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 8412679154799943008286) (lf 12013854883) (lf 12013854883)) (node (lf 1450145) (lf 1022435873675477028) (lf 1450145) (lf 1450145)) (node (lf 107598678076771388835266596) (lf 8191210156016643063868) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 95117487743115) (lf 1015813) (lf 95117487743115) (lf 95117487743115)) (node (lf 12550791339) (lf 1035926878798266420) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 8191093036038052151308) (lf 14698537163) (lf 14698537163)) (lf 8389501005)) (node (node (lf 10182981044251920580612) (lf 11543511084) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 91882494582086001678942224) (lf 116556689277012) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 8560117993903508357140) (lf 14430134419) (lf 14430134419)) (lf 2023655)) (node (node (lf 18144022454295) (lf 119860995244116) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638710399003) (lf 1022420479438716948) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126021967331868826) (lf 8191147090228696973344) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326231))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 94566456148012) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 954873085387358340) (lf 1022424879364341808) (lf 954873085387358340) (lf 954873085387358340)) (lf 128108608413863)) (node (node (lf 113811198713999) (lf 98964502642693) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318390243469) (lf 125351842578486) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 7010438366023221690382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040911023)) (node (node (lf 118208171532435) (lf 116560312827956) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 8456732768) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070629994644) (lf 7010483406417541988374) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1007707)) (node (node (lf 34636696838159) (lf 126458467762266) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224218816401005428890) (lf 1130504671606538262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034767) (lf 7969930276531855818784) (lf 53332690034767) (lf 53332690034767)) (lf 3227943))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 2751782949) (lf 95662612332590) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 1022425979681292348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15638257865)) (node (node (lf 3288473613) (lf 117655261069319) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994347) (lf 102263037886522) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781587041621250719886) (lf 8191075022739054264334) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2007251)) (node (node (lf 5973155865) (lf 917558) (lf 5973155865) (lf 5973155865)) (node (lf 99517816152213) (lf 1022418279878557708) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 7010609507207108591638) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 87421577519247) (lf 1015920) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 1022418280818081818) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418591) (lf 7674701308757696561188) (lf 69825364418591) (lf 69825364418591)) (lf 3211577)))) (node (node (node (node (lf 548875) (lf 3227975) (lf 548875) (lf 548875)) (node (lf 1297089471455674392) (lf 86869874753566) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12819243169) (lf 1022431475360464928) (lf 12819243169) (lf 12819243169)) (node (lf 1859683) (lf 8560289146082511536176) (lf 1859683) (lf 1859683))) (node (node (lf 13624254603) (lf 12483338298) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009301034123428) (lf 95665968250926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399365) (lf 972891875365814352) (lf 14027399365) (lf 14027399365)) (lf 1859755)) (node (node (lf 10134659219) (lf 119857371365406) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 963883577471844430) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 7674539170375017906196) (lf 1728595) (lf 1728595)) (lf 2007253)) (node (node (lf 120407194820755) (lf 917580) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 1022431474152505358) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 6494001596149522546714) (lf 14564384921) (lf 14564384921)) (lf 3293455))) (node (node (node (lf 106501) (lf 3342681) (lf 106501) (lf 106501)) (node (lf 88253503491431971867082756) (lf 86869875097630) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 1022418281623388198) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 8191291220809935880252) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 94567664820356) (lf 1106046) (lf 94567664820356) (lf 94567664820356)) (node (lf 1417261) (lf 102261024309302) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 7674674273965792755724) (lf 44535388921869) (lf 44535388921869)) (lf 15906668716)) (node (node (lf 954846693886673028) (lf 11543740460) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879702701) (lf 117656200675414) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 7674701299961603538964) (lf 46734814781461) (lf 46734814781461)) (lf 2023641)) (node (node (lf 18144022421519) (lf 14227996756) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665770) (lf 1022431474555158548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510305365) (lf 7010609512704666730528) (lf 6510305365) (lf 6510305365)) (lf 3490079))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 981879282807177260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1022439173015715888) (lf 1630279) (lf 1630279)) (lf 9076870068535266394278)) (node (node (lf 113811198828687) (lf 7516635143) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304007577741) (lf 8322416694) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 5903651735997144842254) (lf 114912858267791) (lf 114912858267791)) (lf 13577312605488510992464)) (node (node (lf 963857191877664902) (lf 12080513076) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1482805) (lf 8456732784) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 6789140491931134230550) (lf 48934106488855) (lf 48934106488855)) (lf 8389566525)) (node (node (lf 86441664369572614550798358) (lf 15301640288) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 1022425977131155478) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 8560262115688654241824) (lf 69825498701911) (lf 69825498701911)) (lf 3457327))) (node (node (node (lf 1253521) (lf 3375485) (lf 1253521) (lf 1253521)) (node (lf 3288670245) (lf 837765195719196718) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 1022424880303865918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 909421)) (node (node (lf 5436219409) (lf 9060728928) (lf 5436219409) (lf 5436219409)) (node (lf 61026184060967) (lf 102263038017594) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 7674638246268285353998) (lf 1712209) (lf 1712209)) (lf 2023635)) (node (node (lf 14563877015) (lf 116560715481146) (lf 14563877015) (lf 14563877015)) (node (lf 134702591025301) (lf 1022425976460066828) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 8191210135125922136086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567)) (node (node (lf 122606218076303) (lf 774706005648179230) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638307647519) (lf 1022424877887946778) (lf 34638307647519) (lf 34638307647519)) (node (lf 122610245034143) (lf 8191147093527231856678) (lf 122610245034143) (lf 122610245034143)) (lf 3326265)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 10805829785) (lf 837756400565698590) (lf 10805829785) (lf 10805829785)) (node (lf 12685090977) (lf 1022408385884373028) (lf 12685090977) (lf 12685090977)) (node (lf 1876195) (lf 7674701319752812838968) (lf 1876195) (lf 1876195))) (node (node (lf 11476885643) (lf 13825531982) (lf 11476885643) (lf 11476885643)) (node (lf 3959808043) (lf 7822257255745224917044) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 1022439175700070488) (lf 15638077641) (lf 15638077641)) (lf 9224444023323630321834)) (node (node (lf 10403111059) (lf 10604232734) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 113257214640206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151171) (lf 8191075026037589147668) (lf 5839151171) (lf 5839151171)) (lf 16443416757)) (node (node (lf 120409073868947) (lf 119860592590926) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511025036863824265240) (lf 1044959917650018318) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087579) (lf 7674638252865355120666) (lf 6376087579) (lf 6376087579)) (lf 3277077))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 125905692565667) (lf 86869741010974) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1022425978204897318) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 8191291221909447508030) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 43433863667727) (lf 94565516541959) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538393350181) (lf 8456339510) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167947789) (lf 5903624714399380570126) (lf 5167947789) (lf 5167947789)) (lf 7584210991)) (node (node (lf 47832447000599) (lf 117659421818926) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686289) (lf 119855089713242) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 6493947550754970746902) (lf 119311307530389) (lf 119311307530389)) (lf 2007225)) (node (node (lf 52229017165839) (lf 14362083414) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124557991190806554) (lf 1044959918052671508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389353557) (lf 7231979448788838760480) (lf 8389353557) (lf 8389353557)) (lf 3244321))) (node (node (node (lf 204817) (lf 3375473) (lf 204817) (lf 204817)) (node (lf 127005338443943) (lf 1035922480751755308) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1022424879901212728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1908841)) (node (node (lf 7600842271574581174406) (lf 8926265420) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 6936768500368374268044) (lf 102263037722682) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 7010456380421731205134) (lf 113813078204559) (lf 113813078204559)) (lf 958563)) (node (node (lf 2214797335) (lf 622646) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 1022395190134030348) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 7674593214670058078230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69826438225983)) (node (node (lf 88521357615247) (lf 1032288) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107381) (lf 1130525562327777302) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701855) (lf 8560081973902582349860) (lf 69825498701855) (lf 69825498701855)) (lf 3244337))) (node (node (node (lf 1646745) (lf 3473789) (lf 1646745) (lf 1646745)) (node (lf 7046832169) (lf 927837187193028654) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1022435875420307518) (lf 5973286983) (lf 5973286983)) (lf 614443)) (node (node (lf 14026940559) (lf 126451354222599) (lf 14026940559) (lf 14026940559)) (node (lf 91277957943850287122169894) (lf 116556554731596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 7010609502809062080526) (lf 62128917192781) (lf 62128917192781)) (lf 2056371)) (node (node (lf 12416458905) (lf 125356808634426) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759956) (lf 1044959917515800588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 8191246163922941165590) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227913)) (node (node (lf 122608365592719) (lf 783713201681711134) (lf 122608365592719) (lf 122608365592719)) (node (lf 11732412989545260630046) (lf 1022439171539320858) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610177917086) (lf 7969849215037097885734) (lf 122610177917086) (lf 122610177917086)) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 927828391100006430) (lf 2885984291) (lf 2885984291)) (node (lf 1548449) (lf 1022421580024102948) (lf 1548449) (lf 1548449)) (node (lf 57731139018789) (lf 8560289150480558047288) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887652990688889487364) (lf 1106016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611234467) (lf 954862083492184116) (lf 11611234467) (lf 11611234467)) (node (lf 5167996995) (lf 7674521151578461880332) (lf 5167996995) (lf 5167996995)) (lf 7584194637)) (node (node (lf 14161240211) (lf 11543347244) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 981901275321548884) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916739) (lf 7674584206371291693076) (lf 14295916739) (lf 14295916739)) (lf 8523800631)) (node (node (lf 981886983952621714) (lf 13825343566) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515701) (lf 1022407285298987028) (lf 1515701) (lf 1515701)) (node (lf 104576584825607806998102042) (lf 7969741125347505913888) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211543))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 783720901618548780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904068) (lf 1044959919260631078) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798886) (lf 7674737355146901635140) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723245044590043142) (lf 95665028186119) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 90673421238059478307651620) (lf 7516979254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 5903633721598635327502) (lf 44535523106831) (lf 44535523106831)) (lf 8523735119)) (node (node (lf 84023517546404981246148614) (lf 11677974574) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 125352647884896) (lf 3959857203) (lf 3959857203)) (node (lf 972894631594852500) (lf 7674539171474529533974) (lf 972894631594852500) (lf 972894631594852500)) (lf 15638143161)) (node (node (lf 52228882915351) (lf 14362312790) (lf 52228882915351) (lf 52228882915351)) (node (lf 105015911211163) (lf 1022408384944848918) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389402701) (lf 8191210140623480274976) (lf 8389402701) (lf 8389402701)) (lf 3227941))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1035920284480454790) (lf 6862999539014284247086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393151171) (lf 1022439173552586808) (lf 118211393151171) (lf 118211393151171)) (lf 62129454227529)) (node (node (lf 2214731791) (lf 113257214492679) (lf 2214731791) (lf 2214731791)) (node (lf 8707709974640019669132) (lf 963872583160873018) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532684431) (lf 6936696425724523053070) (lf 131405532684431) (lf 131405532684431)) (lf 679987)) (node (node (lf 3825410069) (lf 14630469686) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740197) (lf 1022405085738827788) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653084887) (lf 6936804516513626652694) (lf 135804653084887) (lf 135804653084887)) (lf 14093884496544365527102)) (node (node (lf 105014166282391) (lf 15301853284) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916332548268) (lf 1022407285701640218) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451407) (lf 8560118002699601379364) (lf 69825364451407) (lf 69825364451407)) (lf 3408183))) (node (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 12416524455) (lf 927837189206294574) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 1022431477776384068) (lf 7047028805) (lf 7047028805)) (lf 2056429)) (node (node (lf 14027071633) (lf 94568603549726) (lf 14027071633) (lf 14027071633)) (node (lf 97318524510351) (lf 8456503372) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 8191210130727875624974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 9224480056518695862450)) (node (node (lf 1269787) (lf 12483280954) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 1022407284896333838) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210438565960) (lf 8560289131788860375062) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3195149)) (node (node (lf 8191210140627843104910) (lf 810734797969588254) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911243935) (lf 1022408385615937568) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510338081) (lf 8191183127821809025072) (lf 6510338081) (lf 6510338081)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p25026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39423b1c76300293d5604a86969ea711ac30d84330dfd3d4637f81211c993d3e34782ad05561bfc293c5250a4e00b2726c68f0d1a026c771463f8d7218fa40fc7450d7e131c3b08e4d103d3d3621884689e9701240268312857f1a9411682be967b1d1c3a28b3c9e931874347824305b53d1e245849108693d16387851d0dfd007e032801f04851dc63a187709e87393c41d4f418c261af4391824b0c7d1d6e3a1875a9d8b1c0435187538e861d4a72dc2971cb51d6e3a98ec50eb5207642f881c8fe3176c3ac47718ee21fc279fc34d0dfd3cf61338c3e96472c8c02f4f3b85fe0c141e4484580be2c8c052481b908a21a440d4f398b1615ba420c85f10813cc635c863c8eef219c3bb805e89ff13fc793cf2700bd2cde38086a30c220de41bb822b079618943a9883f10d221d2412c8250f3b21ac3ce486190e621843704b2b841a3cc43d04827904e1e4e4368792965329041e78a4c96471dfc3ba4b1f8f6e085257ac5b30b7216dc57a4b15820e04f2589cb130b8a171c2e48b1096272c4c58c85d9165d2c4e2ed85df16112bf658985e316512bee59585cd16292bde2e785d3160d16d657d8af715fa16d45914af78b5e16c457b4afb966e2bec2dd8b1e9e6f05bc0a447e190d21f8279ac70910c721a443186e09053219c4144f338f661e1e43587869e63219c3db4ad387c62b4a3bfc86d0efd3cbe1c18ebc9e5b03fc03d4f2b8bb6177c585477980be1de44154f279e4e1dda794c8291e4f219c4104f2580920c623dfc8670f7d3c8e07b807a834305ec03d419f834200840cf47f9852a0f441d9454787661fe42cf453f8a7e1b9c2a34835886610b429e47f98ff2200441a4f118e4a3c42790c295053208ba411c8691045206635a84f30cf220642624f1f9072207a78ec8010ff1211e42f88469d931d241f38ec890f71d241a083e5075d1d6e43d87f10e8a1d6c36e83ae9e3739dc4374f199dc61a5a766c6131d993c5e38d86b90eb13c5607a80d29e271a3437c85aa9e2304e41c64e4b8e9a39241e38e4b06920d2c77647a990d61ea2787c7b91e1b1de402f4e498e9a1a5415582ad1c91213e3db87e990ce1fa240cc84f10e62062416c82d0fdb20dc3f64f0b8d661d62428c8510cf13ba63a686fd06920d2c77485ac9e131d342d386fd079121c628e85a48ed71dac43847718ee221bc3a94f078e9a0a9c1fc83c49e0b033c2744e738e9a06642568e731e091d7e3a2875e9e0b1d341568199078d3c0e039807704353c0609c8d6e9dff1c7c3ae4ebb80be3aec1cd4efd822e054277dc6b30e3e1d622abc57d0aad3be61c7831b08513bde28f8521005915de3a681951dc115c62bb86ef0ae13bd636087450e3e0fc43ad44a9895212940164ef38e8a1c6c35c875a8c83184c3204ef18c321b14232872b0ca921f6140827b0c65213630c861d04b920ce33c886f10fa21323b6c76d10653bbe43988309ddb12b47744eeb8132065c774c4ab0059142628488309dcf00a40ce4ee58cb218fa768ced111013b8e30d861d00593b8629185ed0b593b7e38e85e30eb1205e42f88169dbb09e41398dd89db7393c42b4ed98d663b5e3a2875a9dab089c1314ed3819e0a9c1ff83149d43185c3568ea08fa33b1443d476f8ede1f42768c86910893b3e149831d05ed395672a86789d9b114c3204ecb8ec23b0c17b4ec986820eba763c6710cee1b4c17484c68eb31d143ac4ec590fa21ba3e7c85f0f9d3b0e3e7885f11053b0612d86c704bd3afe026825b0d8e3a2a75ec39900be3aee3f5877990aa1de275cc42d08d10df601d827b0442090a1b9c3730dd20df2054c037059602a275bc15d02120494107879310da1ed20c5c5230b4d06260c5800b03113ad6072820a9d67045408986fe9d630d0c1e04eaf80721c3c38881328abf1bc437e856e8ab7156c2af86fe9d5b00e40b9807a8ad3191c24685689d57186432486969d5308841204ea787a21fca752c6170c361122751c27d04f60b6226ac4d50862119a750c74d05421a5a2b4c04d0ad13a7e026827f00f53a76088812c9d37066c0ce83bf0b461a5a74cc11102e604b22b4c25f005611aa2b3c5690ace1bfa74bc489099a142a74ac04f091a01ea749c2d11d193a46088836b02593a3e1dc819a9d1b00dc05447bd90da1ef2745c27b1d1500060068001045e1a941194e8b809a088412f430186023a26026827d04c1202e435880a9d0f1d1438f83f30ec13a1624b807a9d070654740c3fb1cdd39fe03785948aab14442be85549cfb1b242764e7b8e5216342b74e79831e064c0164e7790fa1fc273ac74506821c7c1db8e630eb514263b5887e8a07140c03985089ce71bf42d64e479c8e16b2738c45f005939be3a682a107b20f12736c74507d61b0414b875f1cc60eca72cc6110e121a9472c46318c2e18c2735c39f06ed39a60c083b69ccf04e40e74e5d8e963972732c74b0a4617ac25385ac9cbf1c1435483d30ea5395e3a28e648fe71d1472f877110de395c3f9876b10fe39963ae875f0daa19bc3a94e5787621b6472b4e6390fe398643987f29cbf1d143f8887b07621b743ae4e5d8a46129c2f585a49cb70cfc1d74e59845a189a72bc3b30ce21d4a72ac873109d394e1a4825e9ca310b4243870d0e1e112a727c87d10f539363b688849c9716ac37e83c69c9316ac723c5290a5600b2237c43108dd) (q (ReplayFast.packedGroup 6 0x1aa43818752a01f149c2b948518e363bcc7688850a01b1bc437e8572a0170a5c17c4e47890e391a804c21d045d401e1638240a00b05d4099500385420f12800c34b078d3ffe12f83129ffb05ac0a74ffb81e6035a7fcc1251fef1e4c3cf4ff58d8a1a5a7f9c08b03393fc6048819c9fdf03c40574fed8d821d827f5c1bb19c13fa619e8fb69fcf045c0a54fe585263eb27f1c7170dfd21b6360886c9fc31b1439584650c993f7e11687090c493f761f9883c9fb719dc1db4fd787ea3f5a7ecc3cf10a93f5e360875e9fab1ccc3264fd387b23e1a7e8c29d05b93f3e14e83149f9b08b41ad4f4f86863d3c7584fcb87761bfa7e4c24b1e213f1e3eb8fc58fd20e6a7e1c7150c613dc63868f709f8302240164fbf8e4e1952544c6c115113ebe1fc8fae9f7b05a40a44fbb847a18ca7dcced11e813ede309872310c53ed61f28aee9cb71b0c72d4fb3855a0f127d8c6570c9d3ebe1538f809f5b02dc36182f89f57054477e811907853c3e787820a9f531ddc3c54fa786823c427d2c1390e4a155e28885569cd71c447354fa38d2a0b727d0c34107613e7e0b7814e9f3b09fc1304f9b80e201d410d4f198332065c1df8f189f3301cc2244f97890e11227cac5410a7e1c4c2244f938a3615027c8c06f0a193e3e1a183769f1b10741884f8b82d6052231bc23d0d5a18da7c4c6c90d2d3e1e15083c09e4f0d0c37f44fd9e4e13f27c2c2a11f013e0e11a82d89ee31c9c7b84f8187ae3ac27bfc3f91ead3df638588629ef7195c227864c9ee3199432686530cf61b1c43e8f7104b53de628e853c9eef1f443a94f758d8e19327b9c223047d3dc611086329edf10b42334f6d8ea63c6c1d84f6b8a3614f2060c2a901820c527b4c28104b50d861b0812c9ecf10ec3ff805e90c3218443f4f65854e0c627b1c09101a13d8608b8f5f82da05227aec28d0cd93d6e18a8317054a097a7acc7cb0ee93d5e15383c09e93008c0cd4f458122036279dceb302593cc60758f218eea1f2c194463f84f209ac31f4eff8e2618c2772c09101a53b3e199833100f53b2e07b80d69d8f03fc10d4e9b8506091a748c28b0cd93a3e19b833500f50cae3ba87cb065539d629185a49cd30a5c1db4e5b852620ba272c68909c9391e216846a966f07c474d4845805e211258ac743166d151e3a485469033127440c48738d863b1a436c7451d9521ae30b8f4890d31d2c72348678e9239a2432c3e71ce918fe309863e90bf1d2c7a2485d8e9a3cea42ac7491cb5214e0218b1490a3184c798484b80663c823fcc7490ff120fe35b8ece907b1d1477f483982e63a4241bc08b1d1d188e3088622824b00c4092463d8c2618f2118c033046108ce0198232845f00cc117443b806a10ea21ec0350879028e01780a2813f00bc04f40a1805e0282052c02f014904fe021813e827b010c09e41418086050209dc043027502e602080b8817b010405e40bb808202ea05fc041017d093e022824e84a30114128424d808a093221fc035087d094e0228252824f00c40934457808e115a22cc04708b11156023845488b7011c22d475d8e8a1d72418c87310791d9e42a8766900f215440347c990aa1f223e0c8550f811f6642a87d88f1b21543c6481190aa2042407c86710951f1e43387c68f43219c3d0479590ce1e52400c867101d1f8e40087e28f9b20043e647b190021ec23d7c8390f5d20be42f8850902b217c42e47dd90d21f72404c869107d1ffe3ff8808900b1ffc41747fd8ffe20523edc8370ff91f2e41b87da8f8720dc3e5476590da1d923d5c86d10091df643687aa8ec721ac3b1477b90d61f0a370c8650dc119e6429867880bf1df402f47758ef6017a3b9c77500bd1da63b9805e802b1da400a47678ece00523b2c76500291b7e35886131dc90ece2f083ed03020ec436f8745076619dc36e86750ec221fc43988310b3d0ebe3a483ae876f1d241db43b18e920ec21dac74907691d863a287608b3f1d1c2cf46258c221892313c6110c4d3d360278f4c9e8f186c7a34f3780963cda78ac0491e293b560268ed49d7f09ec75f4ec1809a3b02054c0fb015121f630b887c9d73013c75c4ed38d923b4a77ec04b1df93b7e35f8ede9dc31d2c770418b8e96062a758c74d1d61135602784d49d5309ec7544e9980723a622b4c2810ad13a7601c8e9c9d27022c749425b809a096a12ec04d04b9097e026825e84c70134131446b809e11aa234c04f08d1119e027846688db013c236446f809e11ba130c04d04c1090601d82409ca7013472945a98e9616a22d3c74b0b4d0f263a683c88b5b1d2c2d645a58e9616922d5c74b0b5521c63a58870815b00dc05640ab806e02aa114c61d045110d630d8434826300e4098412f807204ba096c0390259035602480d481b3012406c46558c3219520a5c04b02950536025814c82a3012c0a8414f8096053a06bc04901ad034602480d081a7012406940af806e02ba0a4c04b029104ce01c81328c67185c31946358c2e18d2329c6190ca5194630c86508c9f1864327464d8c32193211fc03b047d091e01d8246848700ec121424580760912224c03d0891111e01e8446889b00f4226444b807a112a1e0c74d07810f0e3a683c2878b1d341e243c78e9a0f1a72fc7431cbd18de30b8636967b1d0c59e401f8076007a789c74b1e252136026884c9d4b00f47524e51807a) (ReplayFast.packedGroup 6 0x3abc75951818e521c9c235517f885a391c233917d8d8a193a8bdc15d20710da61b48e98811b02340478696a2d315848b45179892a05bc2b08594905b1624416839aa2ef13040db80baa2eb0bd405c50cb84f6432a8b9c4bf017545c60dd9016a06b00c481a516f92ee252c1e789dca2db10ac31d8456a2d707b47b140a380fe12cc051516982de3f9a8b3c03701f201ea8b2c4950a19458e239842b08aa2bd621d87ab101916d62da8af522c617044c3516395ea269a26fc5ef0b49135e26b84df0d2d4586084853520b5457e0f58fe6a2bb153c09e515b82120d5c092512784d6449a8acc48d0c8e3d328abc16f0ac2052a73fc0731cfd4556133821d0465454e28d858b0e1e150a17fc09305fe0352742c1011d094546181825d004603528a7c0830171453648b890707d624028a5c68f0c2e187489f80ab00e203ec12182d8a293153c5ec48318c4a20c44215145936e27444cc84532289451e0488ee2a1d743ac4e7501f81be407a8a2c9d7139e27448758850a27f1a3c89f514398f62dac62a8c33179609e401780e51e5f058c7974ba5a25e306c62983591749450606f8b8ea27f0b7c81282dca27b1b34607512b973a0584608512786fe0e5223dd127190a11ec64a4f3da2563cf4615513b86b240225d8c16502ba2ec289cc0f10112034289bc0e5226b020404f50258c2e1874812513381de03845c7513182d2043c0974a9387062a4a897d12f174e0d4c5cf512f86aa0d5c60e512d98620d545d0512b84e609b460b5129806a00cc6105127890611fc63f512581ca03b45b850418f264102891c42305b1448600d80610155447e1b590e4a23b01140208b80a1fb022406a50fb8d9a43ea64bc48b21f918063028c111826180460746058c0a32443018c928c0b18343028c96a237055c0ae8bd321a22ec2412c13d104a160288cc1110261445e74e806321c143460b490d0a22b1e1c05c50e58c2e18748725113804202aa5cdcbe717be0d5c5cd5111899e11a2887c61f181544360ab813ca217011c0218bcea21302ac010812ca20f1bb437c86190c3615d42b984cd08d143d688290f51821441630586091921440e30b861d050e090a880cc0b0a66304287fc4d3205d01a6034807101fa040443550fd8c32186c2ae846aa1f70bb419350f9891e112287bc383177543d63038c0ea1c300e487049ad98562edc1ab8c609357185c30c89af135a19644d550f38c2e18644a7894d0cb2252a878c48f21df03f428650ed9d3a3c4a032c6170c32019c032866ca1d7274432c89d29eb33d6419250e986fa0c4250fc5e3143d439e0c9818f1dc52c262f48b08a1cb0a141214afd96262bf2871cc8b192e153c5ea50e18222022c77150df8c2e186486ec07700ea19b286dc49721b304042854fbb8e2a3eea3bcc7790b01435e33d8683062943561be90cb21a71ab4318503f82de40fa868c10f0259433e13f825ea19b043c0b4814ca197088411f50c981f63a32863c24306fa0a1c32750c586920aac1e046558caa3da432650c383323eca860c1751d393f563938fd50dfd42fe6588de50572381285ec0f31ec542ee0258049040542e60ca8ee9217142de85b83c6a173065485b83c89dd31bf477450b78d2a0aac1568868a16b1c7c76b4fe38a363f8a859cf770eb142c60e38cdea15f1bf42d08e49079142b60b6814ea15701bc0a44ee98b5a12b477450a98a4615ba853c4650e5615ba3f8c71d0fe142962d08e4a963f1ddc58f50a38d5a0b722bbc577032a1a541e450a1832a0f0a84fcf1d110e3b5a3eac0e7064a027c3bf87d4a13b0d1c759837aa1373b5c33a83ae848f0a1c12350998926112284bc6650e8142562298edf0bc6220c40e84c4926b24e449a893ca1271acc34f84f70d9d424614a83aea11f195c18d86d0a11b0b6416f83370155422e39386ca9ccf0fcc73350898de20dd2843c23d0d5a0b6242cc83110b1421617082dd046a0a8c01650838cb2188a840c6ef0e8141fe38283cf0ea541f676d8758926b16fc49a4fbb8d5a3eea7a7c74d1e9d41ee7a0824b10921f8c1c65079804e00840a1900ea0ef3acc834507581be06a41055073829a41c608d81190dfd41be04480f101551da683287689f7f3efc336506d86920aac1e3506b824a0e543f68798a0b711cc215812720b610ea834c171025d419e31d824ea0cb1e743bd813b049a069417180d0a06b40d43b944eb8ffa1e9a272c4e509d535de02380431aed0c9e3ba87cb064d418e080850ca0c303f4285505f82760044126505d8dc61bbc2a0505b8ffe1e6a82cc1171e6d415e23c8776a0ab1a0434a82d8a0a70584083854f027d41462ca870f0e4e1bfa827c62d0891413608e86fea097041c09350498dfe411e1118242a08b0d9c096504384f6096a820c1250016027a81fc563029940f6088812ea0771efc3c0809ea07304240935037811602aa81ac793024d40ce1c1821d04a140c63bf87889fef04947fb813ca05f022407880d2a05b3b5c815ce63075d40a607e80aaa04f129c2f785ac9ce3149c807856f028e39c2812c28304853fd62548ff4a0470a1412050218b72262280fc1af02ae405c086878b0f4204f280ec4810c1a03b427f501b8a4615ca59ac5cf0bb62cd236ec6dd075d406607080df1b45405e04180baa02b03b40718cda9a3b00c401a80331a39404e2408c94a023))) (q (q (ReplayFast.packedGroup 6 0x16a2930c5ed031521ee14a887aa4bf3c6c3fc436386c61bfa92ec03b00720dea0a5c16902951956232872b0d8a195292dc6c11eed2c263608ed68a533c4c29485aa943f2c242f38a1e96132c245124a778d8229da92cc20103fa024406a4a778d7e29da91cc199032e3b8a294c5290a5648e434b4e0b8c16382a7fcc10702aa3fe27d8d1d91f61495e90d8654a4270a747e79213205e088416d52558b82264a929c68d0dfd3bb61a28eeca4a319bc37f524f8cb24822926c1811399492e3668e3ca4931ca480d50818dce4202923c1950789295e15383ff0789295652a865914ad4916393864ca4871ba43788740a483127441746c38d8620ba12ec07904b948fe125883ea47b17044ab4f339e6608327fccff9027548ee75981309e7f00a40158f3ea4730aa4152802ca46f12b4255866f005a08d41ba52358a461bfa919c6c9094e1a5a657c0ed165532b665784b119593ec608f81a290b3216436742f78f9e205417b86d104923ec2900c3452401111e2488446a4030a7c90052318302272a6d6c0250052066a580c69f0d362c0268bccdf1a8a07246da4d039a0635a40db8cc49a0706cc0d78cf899eb33d46d68d430392337267accf51aca06dc6614cb79a06345c0e48cb6a45f05cc81e522d85420d0c1ed83c6a45706dc6605229854e0f12913c5a70b521bf434a83c6a44b423404582dea447216436852218d6e1b4290fc665243b1c9c3274ee7804a3b9a217c42f088d486e02784630059486607e8e8c969b19645a6521785ba41bc1875215809601241004f099e121a542d4521386223c5418c52118abe3cdc2bc4879869221e41e44f058d923c12907c2a707fe0f22906c08b0159422637190889f070a7c7c1520b9082205431282b70da142de0ca90b68297043c0a550ada15a053c0b48376a4131a8c38086249ddb1bf41a38eed0b59481e2d385a90a564816256802ca40714a425585a4a40308d4114487b8ea63c6c43d51ff85420b6236dc87920d9151e2f081810ebe1d7433a86730db6151a8fece5f0fa23f5a43cc023004e0672418c023053e42323e6c69b0cb220c48fd42bf87a60a4c18e8e5f057e1f3443c4f779eee3b5a8fdc6591e81424619f83cd212120b60b3882ca0a318648284ff58c323fd2738c5f11ce13c663a68f188b0b05842c24fd58c323f52835c15f20d540760b2901c9ea7013c7a948198d3e206284fc71f213d47e6037903ca31b1d348c64b2b821a2caa3d8c5e70f61452e33e914aa0f301ac83c507582c641d27dec10f1f79425635f9094a0f71c8c83d486b8cfa21aa75bc0311d6d475e1a091d6a16b1acc85a4f2d80963cb28adc15f22b545ce0719172a2ef038c8bb516d88fe45b28bfc48722fd45760ad915c8147038c05151c98956472289dc2672275446e0b2911aa2a303d48a851f782e23b1a833c26d20cd464e2eb8fdca27f16cc8104ecb89a63b2a316c2870c5944560b49192a09f124c82744df894e137a804c267201101a633e8068a1fb19f489f50078506401a80cc0e32031405607790148c7f1c6c31f485382aa214a41cc03910711f4e0708329222a1f4a17fc0f505fd1c5607890fc8c6f1c5431b4f6f890e3dba75fc2211d7d3ae62438eb89d5300ec754509f87ce427c76451d7852a0f9c1d74cf5835e06cc67a466f868e475a2c1c66f0ce240b20d0c28903410dbe0b9813306de0db22bfc57f00ba160a765c1f51d9547d603c807704b6009c0a651f38086056c3bb4fc3847e3f0c12051f184da187c10e82308c671c3431951ef81ea035417f8f54817b003c05e51ed85520c347aa51eb81ee134c0f78ee4a3d31b24273462d8c5a090a8f3c0fb1d19479607a8f62a3c71a2c34a84eca3c306a48a751df8cf61a2c16c51dd8fb21ee28edc7290af1023604680aa9d0b0a2c74251d98132025c34b5029811640a28ebc3450059410e1109042a3ab134c07b850490d321a40cb802c9e5b05ac7964f278e9a3c9a8e9c345068e12a238bc48908d10c5e29f853d0e2e3a72187c3170d160c3a8e8c6b705f13e86443875e9ccf21fc7308fa08f631ec473351cf86860f5c73547b18f62221c74351cb8bce472a8e6c3d112e939467718e51085a1bfc1a4802c8897186c30b844aa1071a6c84151cb9fba399c3d78884a39300940148529033616aa746c08b1d19471e8d991c5a38227528e1c69d20fd47064d485c1131146fe14b8864a37b1bbc37391bb884a1d028d9d1b3237316f48dbc5bb132146d62d581db0b4939d62f68e74a36726c48d8c5bf1305412e0aa904aa09b119c8be846a823f047c82640a180fe037405051af843a093200ec01d003205d424a807aa35b122c03d5173810645ca8c4c157231143fe0f0821a904f07d487f4585824e209c2c242e189a603dc06942d785ae1a0c17051ab89d611628b3c17922cd46a63878540a34f41bc7e751a58926112a8d1c48d08d5468611f90d30485467e07c80aa8f2b1e2c3ca8124a33b03e47464b2b82ae069c595813ca33714742d54fe783aa3f9a8ccc0dd0175465e2458466a32b045c0a65193821e07cc0a55191821e05328c7c51d0b4d415e0239056a31b1c441a1855a8447088c1a64017802e006c03d5183a30604ba1b6ceb3025d0d7e1b6835f0dfd45a60f59168a0831dfc820518b896e02828c4c043034e3c3a8c3c49501fe14128c2c12d2307) (ReplayFast.packedGroup 6 0x309c2998b9e91f72db45b9853316b1234699a920e918b234447d824b1189216e42d89e89693185c30c8b48a20344045ce5337969a305299ac18d03223b8a5d1cba318994ad695a8a9aa21f1a6c3688623221d3d7630b8619092e3d72999c97f07a227aa98ec6170c3a4c72998cb6d096a31fa52dcb2914b62aaa594cb2907a60f4454d532f96be300415c8bfca65b0bb40e8532b9882306c15c8b669753307c62a835717514ca6617863b18b14c9e30c861b0ac611aa992cc170c3e30d257cc5bd0b7e2be229cc5390895443e92a89b2969b443c5fe4b49969a2d2252dcb49045a296a96bc6170c324b5a991c03304e22c7a358c6b70d622a2a96bcaa50cb22a9a42dc6170c32279432c89de90130f74120462390b6202437c86e50e024b5c3114ba3974614cc62353218c2e186498fc07300e219b2158c6190c360ac252ac6170c322952225c49108950b1630b861d058a4c761418240a27b305489e8c00a4bb0b741204b2398162db45f780e502ba2c8a06bc4bb01ad451e08b91469e9f1c4492e8f4ea63715cc2ba85c3089e1902791c4951e45190678b8ed10c814c6635686650c654c5e0cf819b0a3a008c9025315893a4252989c48b092a138a903d2031cf2481a975c48b207e158c014846690630d0c97542378d5a08dc41853118096013c2bc52118de24842973c51d204d46b602791ac955b0d0c973421183d2416205ec523094e2ab4108405f80be1ddc3fe878b017a115a987c3d1052a0fac934c6c10da93e9e1f28fa69fb706a467f46738bb614543398fdb076e21fc33a8760a4a712242354ecd8e3a179c3b047218e423b32928c7110e961a342569250a0571d2c92985ac9efb42447318fde8a27144c7be48338c2249a23b8c6110d4620cc76243b58ee20ed243ac627101221d4762475b909e085236ac75b0daa1b6481546d59dae1b543ad530d87ce42d284dc69d0ea51fde44287f706821c7c84d4fd98db20ed21adc33f1fb20f3c382835aa6171c44821825b04fe0dd2984c28704810aae1a482ab07914c1e67b8daf035e359a982c4430a893b3635d8ecca6071acc8595001826244648005301811600b291ac3db1dd5206e3a592348997190440d84caa5ff07f40488200a5fb1c4401d803906f12bee5898afa86df1c441ba836f06f53bae388834324ba3baa6a5cce5038e352a78dc26f064a1f5c3df8777001208ba3fcc3d10ff23c6c7624eeb9dd648b294bc2b906490ac62468468843f09bc158821f045d3bae7758f84955b1b14232929703ce13b2533c3f314cd27ee1f589fa942328441f98aaca5f70fd41f88904a5f30f444b752f78bae3f5a3e8c7d10ebd4bd61f5875ea5e7126c2d546dd8ebe1d7433a86dca5e31c7c3b052ef82fe16aa976c8831fad4bae1eb90a0a5d31acc3af52b78cb24ada943c71f250d497e25385ac9dd70efc78c9225046a3baa808d25f202142861fd90a0a5cf0f5c1e152e58d6a1adc53f52e39db63b5a970c6b30bce1c743ac52df89c64b76245846aa5b702440cd52d98e521d0296bc4370a794b562e792d38e3a3c2a968c17900f6122c24a84e4a59f146c2c5857285fb09f411282fd04b5417e3d087c720bd4b3603f80b885970b2c8f352cb829e05243949070a593124401e804901ea0682963c1711d394b16010806f02593e261538f88a52b147426f4b23964644da948d29105b90ece1f683b2a4cf1bec9334879855621e2919c74b246541e60319078a4eb0f7493a4fdf8e3a4a52320c71b0c812c0634e8b008d4b1a947ef4769808a1da2728c04f1ca1496692c80f5040127f61f289fc8a0b125428252c387ca0f8c4fe52c1937e17044c252bf879a296a95ec22504c54aee0378504960b16ec58252b98d6a13d436752b78d621b3a95ac3e314c53fde0838ff6a5670a5c1d752978e564a5a958c42d08913f6e7308eef1fb54abe27a86d2a55b13dc34f86d2a36f46dc4d852ab8d661b3a954c69f14a54a9e2d88990a54b16fc48f4a4f8b6616fc5274825a3ba082a0adc15b1049423e02280430719421e7dd908f210d4a8e2dc891ea54316e44c74fdb9fb6167a920c6a724814a7e22485448feb1d243608297105d0d6e1ad87f4a53b12442a2476d886e15122a3c0cf07fa0cbc3648fce87670ecc73185468ce73c7444387f70eda14542ed87610ce6167a94dc5730e563ae294cc3fd06214a5e2328578a5270a5494952958d7e178c3b0528987fa07f2943c34107ce160c3a9928725114a4e359909ea52341bc189528f85820b2434b528d83f607f41fe8714a37f1b048df4fe5863a3f92945c6930629428e15090a2a513160c7bb528790de19d473b8ec8a50b1a247705283823205421adc7dd06b53fc60f78ff0a50341bc16b527f83d63eaa93ec06f067149ee22f8434a4f31acc35f8b16a4eb0cbc93a50a7804e066a7bdc49d0d9e3dec26242118a4617ac8538e64841f083c02b8210a4ef41c40a85275853a421a853c72b08ca429c82c85788fe30a041304577832a17b477485768a1314243f8519f8116467a816c3eb0d820a5c8165273a3b2066a938c695062949be0db8cf68d87128c361526d819e0802935c68b05b9481690192050b49190635c8640a0230f4480852698d3620ba8a8c27d22a1499e37286171d520dd2932c37d0625498e0ca92608b53129c2d44439931210e44e745a98bde)) (q (ReplayFast.packedGroup 6 0x1874122884915352346342868f0df61b949338375263a0c42465cc6106fe30fa180cc1b18560dfc43d8c16803325ac180841d00310ac630c861d04fa097a0a7c14f009a0ac2435ca4118090ac6342868f07fe3c940a7c6fb11a1006600c8ba706020ac456586850d1e186430e861b029e0ff47468c55062a31145f5825f1d16033c03c8c1f08d2107c0198c71181211e40b180eb1e360abc7f78aa0829f1a3c3428ba70602053c00c8ba706020ac45658b49169631546228beb183e3b74019841f1812058c07588cb1f5e0f7443548cb8c2e18645538aa511964a625a5c301174e2d241fc8b4b10d71a3c3428ba71e960c0456586fb0dca0f7c1bc8fbd077221ac4bf8f1318c52d2e180801907ba254a5a4c6850d1e1864745840706212a8630c83fd1d1a31145b58e8b0572307a1c8cbbb03762df200cc301080e00640bf8391174e1a3c37d86170c322fac1e48b4880331a3c3428ba71e962b2c30c801907fa0c4418a8bed1d160ee45d44019869e1a3c3428ba71e960c04565801921a2053c435c3b917da0c2c5a543b98072187430d8091022200b200cc391069e1a3c3428ba71e960c0456586170c321874435801900ea01ac037825f04860c445cd91471dca0ee47fe907a90d71a14347814f880e0c5200cc391069e1a3c3428ba71e960c0456586f90df621ac00c8aa1029e048483a8ba9077241ee50b8ae102722f145de8357173141d637686850d1e1bec37986170c3218743728e8b2206090c188807907723d4c4bc8a1715c204e47a0486b8c320524435803b1d163b8c0488b4a90d72ea45cd83b925b50066817834f0d0a1a3c30b86190c3a006401080d300e2097c121886b06222e6c1dc83de95432e9c342868f0c323ff47458aa106213ff61808acb17522e6c1dc8e5d033d0e465d383010722101c5f54c63a49a245a5f5c6850d1e0c4443d8c7a87230e94180834f07be0abc5d382b115961a1434786190c3a186c203841f18aa0c446228c0907220e4c12f8e8b01d601e403a8ba9183e0c9474e90d1025a00cc3eb8bed179604143d09057034e04f4638854908d52e9e158893e959b07cc0904aab950e08b451f4aa1880e0c0243dc6190c3a1af6140825e86030ac4566907b18c61bec83a8acb18a61af437d86e506022f2443d92fd06ee3ef408781a503be07cc7718c07170e01f40b180df244602e243dd12f06022f245658c5314c62a6c1fe8fbd140e2e9c0af8411188621ec07580e101ce301c5c38b6902d63ff48179291022e2fac7328aa090f72b2c629912f14c60c045e48411188609d41fe8a071556185c55286a30e022a6c95f87d710f60c9295fcacb18a6298c2088c4304ea0ff47de8ba7118f057c7e24301a25e2b2c62986fb0c2e186430e86e500860e0c0ac8c3104be098c18583011d1609941408b8718860dd463680e1118e2a9494cd2d70cb63c82897cacb18a6186430e834f07220e4c8978c3104be098c18583011d1601d41408b8718862e94636929917924afc74e8beaa57f185c04181bb0fa619641fe8a32a533043c948512f9596314c1c9834f0c2e18741c18bc925324a4403a8169048644ba94cc34f1596314c37686170c3a1b94087912f2206090c63680790c76319c9938740a52305240d281e903be07cc5f58c07170e037c8a792238f0e1ecc10546bd8096013435e507ba0f60ac437d893f1efe44b688b895295430604550511793d60f3c4bf50f78df62ca47bf893496532ca457892bf155541ee1588be78df62f9c4bf90759efe24fa7a0cbbf17b218ec5e74e8d8d0a1a3c94c4be797ce27ac1e8893097cf18643728acb0df60dd47459291127d2d2e5f08bb907062f9a457c6170c320c6c1978a8715222a3c9a286a30d6222ba52dc32f0625290687b8bfe915f488c9044849845a306a421c59d0ee10ac615886190c3a0b8c1318617159a092c6198411080e210c5768af114b61c0411587cd15dd210e6188c2d0d1e1bec1e3884910862d8c15d8930908730c45658c2f0df6185c30e86e5108622bc1bb824514820adc60b48afa1c2018474648498df61a3c1e38acb185e19f416e88430df61a3c1e38acb0dca254c7c788af21c1210e1a7911722591af65e4838318610ac6566885b052e0d041d286190c3a0b8c1318acb0d7a092c83d8f41187e30bc61988431092104420984011cc21dbc6168bff034a0edc17d80eb021a41d404187b30f0e1e7405d910d0976114c1588c36959b18644f24a5b982e2b2c34786fb0c2e19f43728c3105b20dd452d4acba4aa10345658b4b269a0f8c5668c3296974d2437d84190d1e10341e086170c322d26576897915a319645774acd95961bec20c868f081a0f04342842324aa0c4430c934d269e318c9a68acb0496186434284230d1e495420683110df610641e0934b26922d2c1cf8b49079e4b5a565d3490c2e18645658acd0cb22b429a7c3e326954d369a4868508461a3c92a840d06224d129a5c979049629ca9a4c68f081a1a14211925506221cec61f8c5118f60bac49f5347a66624c29a2c6170c322a2c5478659150d4a46342868f0cfa0cbc9485343a1a22f629a0c85b18a14cfe99f8c86a67b4cf46065013a02612142418c90a027404c64c533f992a18ec61c533d97fe18ec60a533b88fe121464052558c32187486749b3936649544f5533998fa187c61145338c3e) (ReplayFast.packedGroup 6 0x1f941ca445187060dfc5e68c6f02d6077c0a4439181124322001c003070609ac1cc4371811202a2001c38304d6011437686fb0de6186437287e50fd61e743bd83a504a6000c008813f027615240d981af034e320c5c58bef23d631fc0768f0d08e211421b4d31d055e027a0a0cb8b01ba027402081a50c32187400883710afe07a40f881d9179a320c605810702ae2eac128878b0f8e050461a826305c60e42128c07f0c32186c8bb919918fe12ec261871718f9050601787bf02820da462b41418f421bb437d86f30c321b94135838304a21ddc0a084710a92114622886019ea631f22bfc10517de04240868bab179a00e40258e4c86d30da463288391d3230841a782bd20110e96135838304990e460d28b8b01ba4b343c787cb0c32187412f8e8b056209946109297188d0dc6342868f06e20c64158831486e32e2c63789350603186430e82e305ea0c0205cc6190c3a02e48ba82e30603098c61a42f381d6209419242e781be03ac5c1414f872201b60d381a916f1006630c861d060215fc1d2801905ce180412f887b00da053c1b842e78afe0b8c17382f3079643da00cc3a50afe0b9c18082f312d600641f08acb0d0a1a3c37d8249070a0dfc18c8849178a079c1e443a58afe0b9c179896b00320f8456586850d1e0e94594862304920dfc188841d18a5188e18082f305ce0e94565801912d62ca430082b10d0a15fc34783e1062a0f7c1f0842918a607741c08bc88c0315fc00c83e10d0a1a3c31e83108aff1874179861705ce09144b580190c32098c3008c170afe0e941f18aab2569180630e82f30c2e0b9c122896b00322b2c1bf8c1b0c461864462830112d600641f0868f0df64d3c12583c911f24cd22bfc6190c3a098c179861705ce0914180896b00320f84565868f0df630bc60b8381177e012c2bf83c921a24cd45d08357119115fe95a87d3045a2932173c2f312d600641f08acb0df6186430e8fd30afe098c95a860114e64d2c6178381177e0b9c3e68c1706a618f620e8c308c03185c00c896b07c21bec7e9857f0fa6186430e826315960f8c54887ef1196180418d8a8f1d221ac424c910e8c030064179896b0afe2b2c1f187ef0c32187413188cb22061a3c33e82d9159600644b586190c3a15fc13183e30fde232c17983e10df63f4c95a8a91079e185c3e986a315161c8c18086850d1a107c7628a8310ee211c40a8739151e1ac436f92b90d9e18f41c2837f14fe13bc2278bc509ce07d430047ef8afe4d123e9caed07c62a1a2bfc01907c20bcc402437180320f84179837112d62b2c30b8619153625e45768ad114810c0630b801912d615fc3e982f307c22b2c30c87ef140e28d450b92c306e2210c4f8822d0602196451c484380320f84179896b0afe1fbc50b92c3100b0dc4342868f0cfa20123f7c01912d615fc17983e10d0a1a3c33e83e507de29cc1b887ef100b0cbc8d382da8fdf00641f082f30afe25ac1f783e514e60dc430c89791536185c3e98acb149a08b456883008fa72bb41f28a328aff185c2bf89de8c472aac531457f8afe1bec00c83e10d1e0f044b58acb0c460e040d8841f1809188e00c896b0afe0fbc34786fb07c20f241e082f31596188c53187ef0fa64b5c55447ef8d0a1a3c3f74623803225ac2bf83ef0c3a0bcc30b86fb07c21a3c1e083d9048a0f2456586850c460c0455587d30fdf21ec7c647d38dda1b943a0905917b1188e30e82f30c2e1bec00c83e10d1e0f041ec824507922b2c37686e50cae1d0482c8a55045a2ef22bfc61d05e6185c37d801907c21a3c1e083d9048a0f244b58acb0dda1b945038a3313e208b460d83010702195c5de90590e810dc6342868f0c323a2c812831085e7186430e885b04c62b2c4b5801907c21a3c30b8f810afe188c1c0837f177e1f3461682e71516230454388c315220bcc42d86190c3a098c347801907c23e044b5862306fe0e045df857f0f9a0b9c5f38c3085e709d437d86e506e2107c5d08b1517fe057c32d86591e610b9e6168b5112d600641f08acb0dda1be437d86170dca0f8c1f782e705e60bc45788aed142e2e040f381f503ba2f848158c3d08522b8c1e588428f9b08ac4b580190c2e186498e88af07c62bc44bc8aed15de1c043e646238c32216c30e8263159630bc347801907c23e044b5934f127d15fe347801907c23e0430c861d10b6098c56586fb25fa25ac30b86e506ea0de41ee88d10cae0c042bf8c2f269e099c1c2934b118a2a1c51f8a91178a0f943519131021e05a40a68ee300fa162c5418c5d083a107c31187d3180a1ac430686ce8fa7310499587d31fde2e122bfcacb003225ac468865706021b9437d837506f2186430e885b04c60d3c1c0837f04e22efc898810f02d205342a4852d0b1630ec20f816717fe0e6c3f788050c1215fa468c6e515961bec1bc868f00320f847c086190c3a216c131896b0dda23441c0837f177e44c40878169029a162c3a048d1959600644b586190c3a098c46586ed0dca30bc9a7838515162f14994810f02d205342b1874090b700641f08acb0d0a1a3c37d86190c3a1b9417188d11e960c4418a825f1d1621ec132837506f20f741dc8fef12d60064565934110b62a8252aca5514b12a861808bfb16ee020415c87d491a300641f08acb065e10744684a4198c226b41c093429093293430b8aed1596)))) (q (q (ReplayFast.packedGroup 6 0x185c30c861d1d1630d41c18bcd022e052403a8808851b004c4638c568283004c62b87b70f721f640508c21049a0d3c0a0424d8026315c091857f188e09d40af80310c2e186430e861b220609141be8243190a0abc61a807920ae0c9463e82ed08d2133c5c541418026315c09180a1184215fc6238275118e1eda06bc15f073502863db87e902be09c41ab839a8027028406b8013188e1094605815d051a1edc1268140851b03ac105840d18de099e0dc81b5190647ac5c5424d8026311c13b8425181603ac0ae826700621e843bb863d0fa502ee07e80f716da2e2c05d807f013d004e06b80130f26185c30e824d16da00dc04590070596308463283590842302c0ae8125020a041c771804b17990936009877f051a09345c5807f013e0abc98e8c21057a0e42126c24d01ae004c3c9804901221084605815d024a04140838ee3179a01ae03581e702910a3607287e4849b0d3c8728c2106b20e420b6c30522d5035e0b68c0b00261dfc5f780d716da09342108c46849b039c05d913482db2fbc06b8b6d00261dfc0ae913708b602ec1b48c6481af2fbc08482670142004c3c980d718160574092834f21ca30840b6824d04e63d74642416d8142186430d847100b605b439f8c850c7a11e45e687d318fa1e8c234878d0976133c8b88b8a82db03f401b8c812676180423b8c8502da31f41468e9484cf011413340d78842311c20b80d708b704240098793024a0d3c1ac90e51841105e0bb80a101fa00dc00987bd02c205546408bcd092a3a7c7968c35050a308420b8c65056e44ea126cbef0212004c3c98c0b02ba04941a790e518420d64632824d06d31054623424d981605745f7803101d61ddc3c5824d171647841768267a4aa30d2126c0311816057407587770f6e2fbc01b80a102461be437d861d0c360124044802d0242209c64181ad041a180c1b440a180261ef409180310df21bec30e861b18fe1f1c92a8c35008a02cc0508c4704d21094605815d049a31bc13382e305da2e2c024845b0f1e00dc0788089005a2b34068478f88b6109492a8c350142311c13480450f8e00c45b680bb1645116e0508c4724aa30d4018804500261ef40598269084a302c0ae8c7f0f8e0934637826705da2e2c171878f03da3d1425d901d06d31cf4640426798fe1e3c3e38f20849b09a402282eb0f1e3c8206bc41718c902ee30b861d055e0ae48118c2081431f9406b8b8b049a2db403f80130f7a495461a80b3008a1f1c63f877f006205741b48c210142099c3bb87b70f1602ec0da8794817702ec278820c849b105430e8617200e308492a8c3500261ef43c98c6506b244ec15790c901162fbc084812502ba1f9206bc0130f7a495461a80b30f2601241268c210842302c0ae80d7006e0224771810506e23194228c3590249035e92a8c3500261ef4059824d18422db406b8391882a3192126c0490512004c3bf86170c3a00ec8728241200e0d3c1578b6d208244d40aa8bef228e2f3206bc2bd227502ce63f86170c3a03bc07180e9188e2e2c5b68371200e0e446328c21055e44ea009d2550f3e00c461a804508a22f340aa824d0fa61dcc00987ef18fd004e0098c3508a22f340aa824d006201143cf87d30ee6041c3e682e301b61e7c40684950912125c6408c7d190a45742a7863b034a02cc22d80d71715004e61a8451179a05541268031008a1e7c3e987730fde004c63f47ef81de03b462387e58842302a009c79f08a21f4c5e68c350f8a20343e684950912125c6408c7d190a153c833863b002611623e6cc3508a22f340aa824d006201143cf87d30ee61bb437d86f30c321b943f28c81220e3d4c63e87cd20a51f9661a8451179a05541268031008a1e7c3e9877302461be4372817b0fca15242a285948fcb041c0aa813f0f9b0e1463784090f9a311a3e9cbcd0c32186c23887c70c021cfc642847918fa11a423584cd099e15246418b8b0392214a300c4710dda1bec37986190dca320423b91070c011f1e3e38c7e8f9b03ac2058c0a8f8f120423d873f19011e562048c6e8f1f1b340a04451986a108c6238269008a00c439d8c850c7a1e3c3b980eb08a11e3e0ae8451884a302a126c26d02831cec64240bf8a92186430d854d0aa6320496e8c7c81730114136877281372e2c0d281410f2a4b3202ecbab056230d437d86190dca0e3c02e857f049630841bc83571299017602e81630d61017602e8bcd00061ac202ec04b049a00e40878ee30136017413580451f7a02fc05c84511716037c358c4271815114604481dd16da039460540b99f7a06940258039021e3b8c03e826b008a02e406481dd11763c3c60540b998de092402286850d1e2e2c18c80b911763ea205fc1a50096185c30e81f303be07a45c58e4d18162fbc06f9007017d026e02e824d007209ac022868d0d1e185c30e838306fe2f34637804b021e3ef47718451034a07cc0f4809b18162e2c5f7900702c61e3c05fd14f22523ea202ec26b0c2e186423886b1179a0e0c74886b1179a017402d8471190a11ec23c810118fa142c74b84bb099e320c5c581c9017e417c3c5478f81be03945c58b6d03e60c1404480db01a109361c7857f049a0dfc2088c6e8d63185c30c84710c7a3a44642463d88e24cec23c8623a64e31f22bfc6fb0dca0b141bb9024849b2eac0af826b184208741ab824d0ef6) (q (ReplayFast.packedGroup 6 0x19600c800b01764c8486f87390e7602cc6408c571816059c0328413084e43fc63f8c6f188e2f34240838104ea03bc021888d1d7902ee02e86170c32321487585b313ba278c32c89e681730e9c1c289548167002c2e186190e721cec6408c5702ce019463f848101da183444e889b163e274431f8ed11e2d02761cf8e9c813705641c183a507321f243f5406582ce437c99080650016000c5d580390c2e186424b8e971d0a0a34285866d18fa311c2698281050e011c23b8b8b186a44a407087751d7a1fb41c1839b179a02061a790d080bb270c009c9cb0b7e261a005c68d0df2320c2d2800b17de165c00989c3130e17ec2ff93311902302c00fc0ff22c9004e837800b17de000c5d586ed0d0a1a3437c8b8b003e12ec27484ed01fa1224003854900ba2f340098573203e05d410d8c0a80bb1be43729131264e14f200fcb8b1906000c5d586f90dca007c898853d00ba13042618c7f18fa1254993405d9906002c5f785970d1a1be42d28996803f002c5f78c831716070c2cb868d0df2169437686190c362f3405f80131456288c2fe85730af231fc24a84688027002c101841303f5002e34686f90b4a320c0018bab0dda1a14008800b16da4384025804f26222f3427680bf16262382005c0031756004404e800b0d1a2e2c641868518fe13a499885fd09822bca005c003175600445c580dd1906002c07f81011816311c0db85ff04a21e243c3877f0f6602ec106816318ad002e8b28c8300062eac37686f90dca320429e800b0bf644c42b989b6802301241dc400b8a92152c63e80078c32186c92940038006004c62b812304ea09c4623857f1841000e0018c7f0026315c0af8007179a041c0088b6d003e04943cb800b0f8202ca00fc01318ae185c30e834f06ae0d546108c6505a20912008c007179a041c021800318fe004c62b815f024600c45a986170c3a03a40058125069e0d5c1aa8c210afe0df48818245188e30d4642847b055e0e0c3668845158e0c9c56784af05de0b943b8400b820e010c63f801318ae057c01886190c361e443cb879d1e1a11c423d847518fa11ac2a4813f070621ec61a4007800631fc0098c5702be048c018804b003e026c3f587970282001c5c580410ee61ef40058c2106ae456c0928bef020a0044117806b16da0ae4623805d072d01ae30e861b006e4c02005c00318fe0504018801f0026315c0af8007171601043b9877f01361e5c02581230d0a1a3c30b861d0c3600ec2bf8c4700d60d3c0928105001604240168bef01162db404f82af26123aa46428c3506261b34176893a80d7004c091857f188e010462b815f0062185c30e837d2206091461a8c85055e43ea003c00318fe050404d8797003e012c0098c5702be00c430b861d00d6311c0038c210076451c5f78109024a0d3c1aa837d220609146328c35190a0abc16880b916da1dfc040400781361e5c0358c47000631fc0a0801f0096004c62b815f00620d5c8ad812517de001c00891470ee600dc3de8b6d057208ba035c04b0026315c0af81230afe30841ab915b024a2fbc082806b228d050607780ed0d62311a04dc00318fe1f0404d80b381de038c0598c47171630d406bc27d0606213204dc031000631fc00f801318ae057c7868045186a004c62b861701360df461083571115026e09186fb0c321b947458378803f11c424084750c463202001c00317de04240098c57003e0d3c146815f024a1e643f6839a803f000c5f781090026315c0af801f024a1e643f6828d0026035c62b40818102039c04f401f80062fbc0098c57051a057c09180310dda1be437d86f30c2e186430e861b0dca0d5c1aa8c2118ca00ec2bf82432206007c122837d05a2311c03c8c85055e30d45b680e7008a44d43c0877720ae18f463e91111ea1000e0098c570006302c04d8355083e319204dc01302461bec372809b06f2050462b81d900ba25020eccc2116da1a3c33e8c4705b60ae448c409b8006302c0a08b6d049a004c62b828d02be00c430b86190c3a026c881824506fa32141578c35208201143b9894d0cb6252a04dc003181605045b6824d0026315c0af826717160da40ec8c6f0602026a1b4c2671716004c37d81230dca0ddc0018c0b18ae10145e6839106d23fe2202c0ff02d6086a1c8c1c7080a31ba133c0130df6048c37283770076000c6058c5702be01248f5809103ae451c7718c83179a041405f81250f221e741b4813e8283000c60580ff0026048c37d86e502820de47498376849b039c2138c468283048c37c86e50a8a01a64a389510b7a2522001c01318ae057c091800301d6039406f8c4716da2e2c2bf8037059601248f59147174a320c5e680bf03663fda001c01318ae0a340af86170c3a0504105826718de01a41a7835706aa3084632803b0486007c122837d05a201c41578c3516da093404f807d00fe3b8c5c5811722d62f341718002849b1e043c187cb04990a3630b861904ca09e464284970cd901a60098c5702be0504105826718de069410a828d0f021f5c034801302461bec37283790df21b942a289470b7a2542034c0130246185c30e857f188e0e44122837d055e01a461a832505c60bb47b18b8a8723004c0918c5702be00c437d86170c3a1b941bb8369072a41ac3f58105000e002c0838f0d106e2f3431e8b6d190a027c157930886d3) (ReplayFast.packedGroup 6 0x185c803803700b2036c1c28383183e315410e82891eba05cc127807b18f6122431d8c7082971f6c3e1815b0296307c8d78c3282b730c48d78c1c82970e9c1fb41418f46204422a410188ee41bc173402f97f62e5c8f58c9a8007000c0f2802e81030ac45b1406d8c2e1864336402f800605040368081020200bc5b980bb896a02ea017c0810202000c30b861b089211c4226852d220a0594017858110521edc0768214805f020408080030c2e186c0368449090e124c238807900ee1134296824d0dda1b9401787410c32187488f825f1e7900be2a4815b220a185c30e814b005e101488f824316ce0d3c416415ba322442a0a5c16501da4414786882b0b11040600186170c3601b42248487092611c403b8067089a14b41268081220a00f46488b71192a321c0b2802f01ca011c080815b0ef215242a7854b02962f44649915f1c99056e13c827318b6447c612414b8a92153c2a58bd1192607d40a541018222043c0808bf280db0204001814100da41bc1b4406d80060934036912121c101b6193800302820e948098081220a12f488f8391223604cc868852d00da13045fd406d80060504809808102b601b4414858917a6309c021803304e61dda036c7b7041a41bc03644c18c322fd45ef8bb9006609cc02187790a92153c7238bf087230e7c25e40bf809602fa0adc0030282404c040803d0c3a186c64c815b02ca012c0878391005a02245cb44bd874a0c020adc081000618645ec815b165615247234327864e000a080c10117a112be10a91dd064911de07580e516c9112e0238045186d1016019802f16c10e460208081000618640d48391041a0b8c3d987b90f0e405c25d8eb9080a3c340198c2522e6308a202c265109a3cf21c8c1a91e6647821b4c0ed22810946342868d0e2a03440fb84e282b72fec64a8bd9195e32648a48c8c8103000c04083a502b603cc024803d0df6186430e861b0dca0c9c20f84770a721244213807b080a10941b48377005a09440648263051d0c0637286ed0e81094634786170cfa187412182451f360e4416e415b874a02041288003049a1a3437c86190a7205c45c8844b0602391c5c684af02b646d420244af8a96153c5ca90ff16f10c0622581710a720c0437686f90aea43fc2b7415b972e14e45c8848508262e2425e86170c36112430c8e47171a14b429c8b910d0a1a34033848f171e139c0ad8b7b21c22d5c25a898482b7181c0ad8b79029607842578b9482b704340de815a897b185c30d844c895f165c25e8b068897185c30d8f9882c31be437285408103000c1288b7d0c2e186c84c8141182a112c5fe82730066012401e86190c3a303c24181610a7230442608c01227a12bc07785010f7e47cc5dd810f1dc6022499790cf17fe0204804450181de208429c8c110c0e140425a906f16bd13060b0853902db1bb437284230e81058660a8c0f09062e748378b5f01d215340b6815f02c230149648c1082db112c5fe80d717fe08740228c1504e600cc01e86170c361dcc3c9816d17b6130481c416d81ae2ffc07a80490c3a186c0489147005a2eec0828769070a05b4604454da0de112c347867d227a4cbc16d892c898314b4226444b88960932257c6ed0dca15ec3a0444b88961bb437285390e81112e88f824c8723187430d8049011200b41b4c6f90df607740eb812084a3000c1b483910006094430d8617234a112c23b42518006185c30d844904a214e424984778dda1b948dd41e58c2e186c0f2445b87ce006220bc4bb0ba62bf21cbcb6f09862dd21c8c61909763ae430b861b181a12fc1cb436986d2000c30b861b21f2000c1c883a5882e000a1c8c0b10d0a1a3430b86190602139c646899d0722266a1b4c00306d20e9420b81410d1a113c34280b109ce1a3c30c841318ea116c158933f18720c6417a8a7a88b731d464a80b10d0a1a3c30b861918960c541788a7914f6196453e440f8382103c5b544178c2e186c84c4405864e086a1dcc6170c323a421d2c6170c360e5e87c8c0e849b1be430b861b0dca1134126844886d31a342278685016213bc27380030c2e186430d899b133a0da42248981092612d45bb83918cb2267a1b4c68d089e1a1405884ef09ce1be41c885ab132e0da44c043918d1a113c34280b109ce225c37c86e521c226841c88541132a16f44cc43918006094422543698b722682193c6170c3601dc22443018c2e186c7cb42ef87d60062172caf715f90b4687182d10a9615345e742d19912154c5e9428d82d63f9a035c04b022e01aa128c6170c360944224426781f2086a128c6f90dca0936248854083cb124422441d988263e120a0c6170c3643e2091c17103b63b1a04fd031013d04062a78b2a80cb294c5278a50801701247e0400380ca002c0018bab0d1a1be430c85ab00222e2c02081231816037c0a086091902325c8b487390e7a31f45e68c8518ae055c080847904f20764870804d114218ec61a41d996da00bc78741418246302c0018bab00ca1be434685ab00222e2c088800b0072187430d86e5113e39e448881af179a44c48ab853c8247000c5d580650df21a342d580111716044400586850dca05c483491b50a7a086c64b91f701f231f42738c7f266212fc4c0410180062eac0d381af17de00445c540ff82e2079476340bf821e3b8a05dc60b131102ce89f92a713a9))) (q (q (ReplayFast.packedGroup 6 0x7463a80850f761f043cb80a917a2049e05f8451175d02a602b805901b60e148324085843a016411882af219100760808409000203b4080836901ae30e41b88c690c3a185c8038c2500ae016437d86190dca316c1ba8353154645543de87e7072a449c1258c75060a2982000c001020205040b64001892a418400180df000200745c6842b020205045cb861d0c2e401c5bf861f006e016c06d86850d1a12ec2768085009602a424a917902de14b403d843d04fa200c5c0880b22d902a601b80010c3a040430b900701be2dfc00e808500d612ec5c6800302822e5c30f868f0df618640549255082a2e045c383c722da18ec40689790f7a45541e691f0815304040a08300810b12ec06f8b8d000604040a08b970c3e1bb437c861716f2021424a8b910aea153c4dc408581be2de4001810102822e5c30f86170c3202145c891070a9e2cc431d82b11701021606f8b790006187c080805901b6185c30c82b1170245b431d881311e61f0c0d09033170900be02b805b0275007600181010282037c0008b970c3a185c8038b7f0c3e036c0038489010e13345ca804f000610dc37c86170dca397400e806b264e2dec5c8853d0b2e14c458e401d972a00dc10286ed0df2185c5bc8573036606845c282b117020e0c506903703f50006000800d899e021a000c10100020b2c3728003086e012487086f90a8a1a348f585a500d605fc01b80891dc6041406b81410c3a185c80380df00ae1bb430c8579001a12ec00e802f17322ecc5cf8ba1175a187c31d8553166100be02b805b0006185c29a81270f221e5c4058807005e2c7459285b9087d00be0018437267245b4992401d97b230ac0178bb718da32340d9855306b23fda006c1010112036c06a832f23cd0006024803701123b8c08080d70282187430b900700a2036c37d8619003a000406a82e3060a217404280870152003460b8bdf1846307c31d8979074e107460e40a9820a000c34686f90c322ee45de8bbf179e3d0410e842b20ce25e42d5814b0f89021e30c861b0e2d003600180850c3e022400081011e2a012401b8ee301ae1bb437c86fb0c2e186437280bf104e051c8158007003200345d98ba1010e2eb2006c0891e2a1bb400c86fb0dca1be481580030c3e069402480371dc6041406b86170c3200341ac837118d630c463380879e5618ec59d400d80ae016430b81250f221e5c3d487c122aa08cc5f08c3d001a3cac0c340858202022406d800101aa0c14171801d009200dc771810501ae050430e8617200e015c02c8bd9187e30ac63d80bf176e056c09287910ef646bc21188ca80030074024803701123b8c082810101ae050430e8617200e014402b805b00b2036c00180350c1e12ec26984cf0152050c6468bd9187e2fec6158b55085602fc0c281ad043a2edc63d80190eaa1d5c0ad81250f221e5c40587a90ec61f0422a8087010a00048aa85510bb620bc3108189075a1b820adcbb70c3a185c8038c2b06b226b420a8c6c828718740808617200e05040448049006e3b8c082801d0976134c26780a901b6056c0d6814282b7035c001868f0df618645f08bdf17722fc48b6821d030a18ec40983c917da25e43e1801907d6419a0a1c61d0202185c80381410112012401b8ee3020a007425d84d3099e02a437d86e50dda1be481580d700b2036c00184370d1e18640c181850792056c00c80d105c6050c992861f267245b460f863b102625e43e183e704a5050e26784d3009200dc0448ee30dda1be430b8a2d0bb6289c2b781431e460cb47f7418583e60c1406841838006185c30c8bbd1e82187c2cb8b3a82b7033c30e81010c2e401c0a08089009200dc7718105003a12ec26984cf01521bec37286ed0df240ac06b820500ae000c21b868f03fa0f2400c80bf02b62eb461b8c23267206143e08797024a456c1ac8182830b45541ac83570307319c20a8c5882b7012401b80891dc6041408080d70c3a185c803805100ae016c00184370856056c5d0932503061e444058b3508a9060e06b861d0c2e401c60b8049006e02247718105024a456c1ac8c2f082a30c20adc0030856186431d916d12f220340a58c1f07d60f9c535414b800600d430b8619043a187c3b28183167502a637d86e50dda1be4815810101ae014406d8003006a1a3c30b8619187a30a45fb8bd51916326c10e80a90856187c31d916d14622cec40681f30eca0f240c18ae88283125c1dc40a9834a06ac068830518f1007600e81a5034e06cc81784d317ed00760808089009200dc771810501ae015c02d80db000602a406a84bb09a6133c00e8c3d186e10ac2a9813b828204f200ec6f90df604d409081050202015c06d814b221a04ec1688383003a0a2462f855318b1052e080805b0f461e7440887b30296322c2ff820e829704d4001842b08aa45b42a982d1193612541dc40a98c3a040430b90070112012401b8ee30df21bec09a812101ae0164171830502961e9405487c317c22f7c0ad91ae8297041408080d70092015c06d910d02761524003814b070a0e0c6388c5522ba0a240b98f2318ed052e0828c33186e0e048ae8c2f18760a2400e40a982020c1417180890152012401b8ee3020a035c30e8617200e016c02c80030f4a1e7c3ce87c30efa1eac3d9814b02b630cc61883a7041e06240c285b10b5e003c21d415b8c3a) (ReplayFast.packedGroup 6 0x5402c80db222605c437d86170c3a1b94005812d005e401c20d837480b3005400e805b00161084017d1331706038c6254015803a0004017800100fa2f6c086801d01b6444c0008bdb003a00dc06d8003086e185c30e800b16fa053c07080831802401c0a08bfd266e0ac400a804f000e021c24484cd007607ec0d0886b141900560018001181a10ac60a805100b200d45ff933d043a00543b287fd0f8a45b405a824e80fb007406d903680b7008406d80ab003900be06d8c0f01c62df404480aa801700dc30e861b0015007600e80e700b601f401d8007010231245e080e7189a153c001842b01ba2e0c0008c0101b61bb437c86fb0dca02a4008817117c6086c08681a503c600bc0428c4e8153039c00184370df21b942a18ba31349020603e805b0076001c00086190282020415884211776304499e8c0d0a9e26ea040c07d0282016c180403b8dda1be401d857480fb01f400e405b803a016c03ec0e90002303c07384271895016e06d84950a16000c03e801d01ce03745c1800d18922f0402d8179092a1bb437c84bb09a615e462785950aa614b425b916280fb109c02dc495003a039c06e800101b62df4600805b09a6142a02dc00d0002050406b933d182a30340248bbb092a036c00184370dda1be430b8619182615e42a98b3111ca2d340d082830afe05d4791403b8912441a00ec01d16de00045af805b16ae038401d405b80022d7c006808080af05c410d401d96b6000c37686f9089e10ac00e8b59020e01f42e185530af202a405c805716ae0724261802e80af154c001842b00022d7c02b805b01b642f477284bb005e11540e587fd16d61e9c185813f16c60e0c2058b66817302a42a985c3000610ac37686f90df61b945ae902b037e00bc51285c7144502a62a985c3000610ac227800116be1bb437c86fb0dca0694017839716ae075c042d02b082e006203ec01d00022d7c5ba807d16ae078c0428b7101de2d9406b8b6301522d645ad8003086e1be437d86e502ee05e42bf8b6711f6150c5b0837906ae2a4a054c00116be036c10d408596ea00045af807d16ae078c78191d480fb00745ac800308562d6c0008b5f00b6038c0708b7116ca05045bb807d0c3e2d84210857e80fb000c29a843d0ffe1e6c825401d96b6036c00e854f16e601f45ab80e322ca2dc203ec00116be036c03e808196e203bc01dc42716c9007600e8b7101de2d94000842716bd00760008b5f000610ac5ad805700b600745ab80e116ca05045bb803b16ea048c5ae810d081e04f43d1881108b218ec040403b82822ddc5ab844f0dda1a1434686f90c2e18642e184c30af213b45858b0d0cb22c3a00ec00116be000c215844f16b6036c37686f90df61b940088b5d021a007401784bb00762dd42bc902b000610dc37c86e5230e165c5b9853d0a622c6a01dc17103c6086a00ec01116ba06f40df8b6b01fe2dd2000c05b01b6000c07280df020200048928b570282035c5bb8b63001a2dbc215863b003a2d6c01d8b5d021a069c03e845909d6443203ec00d16de154c2a78b7516e6134c282403b800600345b7842b002247ac5ac8b750366154c8d58852803b03940008101224a05045bb80df16ae035c5b1800d16de18ec01d8049228e007201dc0030c2e186401d808511e1007600080e50202037c5ab80d716c644940a08b77001a2dbc31d804900061bb437c868f0df6185c30c8b5d003a00e40b4807d16d20f1c4bc83a716d60c140f991151d9615bc5ba8f23035a0a0c51880858c3e2d8203ec01d007202fc00080e50202037c5ab80d716c644940a08b77001a2dbc31d8003058a2d8430f840316ba1a3c37d86170c322dac1e481ab12f228c406482ef15090076072800116ba040406f8b5701ae2d8c892814116ee00345b7863b01b6000c34786fb0c2e186400e82c516c2187c03e818516d60f244bc845b158901f600080e50202037c5ab80d716c62d8410e8003224a05045bb861f16b204240068b6f0c7610ac028805b006a185c30c802100fa02145b581ab002a1d9c51887fd0f5a07d48b68459030e17645ba4085800605045bb8b610c3e2d6437d86170dca0c140f98ecb1ebe2dd45b38379035a0d5c501401d96ba035c5b1814116ee1a3c37d86e516d20f1c00e8021010a2dac18281f31d963d7c5ba857f06ea2e940d68902810b18641d381ab12f2241c31d80cb010e2dba00ec0d716c605045bb80490c3206145b583a70356223c4bc89071dc618ec0a3800716dd000608080ed00ae036c001868f0df6185c30e86e5006e401c000836906e23094024808901ae31a47718c39020a007430f8c95015203445f983c7017202fc0c2808506f62ebc63a879906b20e9c0d587ed1d6e280489381f518b61cfc30240d18c3a185c8038c2521c22ebc89d82af23cd02e6076800117a20404001861d0c2e401c612801d0c3e32541b480d71872012401b80891dc60dc463480db0df21a3c37d8bf3078e048406880b918e903461458089006e1bb437c86190c360c14068825103ee468c74a81750ae502a607680010c3a040430b9007184a0da406b8c39043a012401b80891dc604141b8805700b2036c3dd87c10f2e02145e8906501520e0c63a840918b502166348037024d0076076861d0202185c8038001184a0da406b8c39043a012401b80891dc604141b88c6900ae)) (q (ReplayFast.packedGroup 6 0xe492b4405807242e2201c0391cf10fde01c9204877300e42bb43af807214a21d6c039246d0e9e01c921a874b00e47764397807242da1cac03923a50e4601c866e870b00e4434437f807239421bdc03921cd0de601c90ae86ef00e4842437580723ba21b8c03921490db601c8ff486d300e473843618072149a196c0391d9d0ca601c8f18864f00e4747431980723922186c0391c950c2e01c84a8861300e477b430580723b8a17ec0391d3d0bbe01c8e94805b00e4016407b807201ea173c74d0e96067a168c24b05a10b5616e82a30542066a169c6f90eda000a168c7211da23f7a167c6f90dde1bd43739276859b1f4484d42cb8e8e144a162c3ef1f9104fe354813e80b705d402d42c38a66000a04dc26b01350a2e1a18f4e85131c74339425d8dfa484207fc6f501fd094e3a68f8880db125c036415587ce1fda092c155024902f624580bc84a3149493d424f8d664b92126c7111f1d08ce3888f2684631c441ba422f8e220dea112c71106ed00160218004842b075c85e420f8046484a106c29d242d07de34d920a83eb476459b41e58e2242b20e5c743248106863a386c283131c4484e4125820e04920c3c3d312a506163b58e61067e41fc33883ae830700e491c8f1282ef146c2c591a882db19ec34084e682d306d40e38d4882b714d4083815520b5053e37186e70ae9052e44a889f0b7e22b20a1c04f0096148c8ed41418c0e372209fc29507a23f643a9413d822e42ac7b1413b89c2136434b41278e220de2091c0b313aa270c8cd91c0814b0394052405982ea016402d40a182be028475a41218d361a74564410d82e60d82084c51b0e523ce2082c0cf0d920ffc7b24101892a418a07fc1750a6e016a06dc6b5102a20742798f7a81af27ac2df89d681a30cbc7e7830f1d7e477a065c0250052068a064c0390de21bf4988927b005902fe2068fd2817b158c81f802908d502e633d868b05bd02d63848fcc807300e445440a9879e00f201cc8930072170444c403d87d602a201cc0b5007200f438785450a3a16e42df88e8816b00e401e88d70e1e151428e85b311a902a614b9268813f0f4436a409587d63df2049c33d00f9022673b8e4f0bae0fb436e40879106205495540858d661b42040c3151d820c3a03fc5eb017a399203ec6111e69015615d8dd480a7361c7f58d4680a301fc06e809f2599002602680490d2a1a2418c4005808233346bb8055000a35fc00488a4800b014404080531942001403e8041199a01146ac82810c5218ac6b98d53096622cc15c8d5d01ea0ce2028c08100a632840228d591aee3aa40438d531afe002447a88db0c3e01449588d728103014c650807d008a35646bb86ad010e35fc040848900a235ec00488da810301f43568041199a35dc9588d73010a35ec07b8080810b35dc0228d5900fa1ab40438d7f00a6328400484b311b5014e002807d008233340228d591aee1c542678d7b00a60b4c3568d53010e35fc004808511e9021e140848d0c8e19b2029c0411fde3332028c489090e35ec2598d72800b010466680451ab20c0c0288e8b010e4a04043807d05aa328415780451ab2010466683031aba0b8c00280530fa9021e0228d5900a23a2c6a98041199a0c0c6ae808705723fbc650408780a222d445c8045008e1902042c61f1ae6020e24392b080a335dc0228d590c8e35fc0208ccd0c720c0c6ae80510d9a01566bd80f701050146171805100aa014c19487d7101e198a03ec041199a01146ac8d7717ae2f5403e80f71af60214184830b061a030c0638d6f0d2e45646bf800912ce23f41f988b0810b0104666807d01ee35ec0788ca101ea357403880451ab235dc12d8261208608943238d5305b635fc15c8009116d01f60208ccd008a35646bb8bd717aa01f404284d7044a021c12d400980121b346ae40879aee01146ac80870c8e35fc5eb8041199a01f4042846517aa135c14884cf1af609f46ae86cd117e239c467872511fa010402283f10d820bec7618760810f35dc0228d5900fa2f5c0208ccd010a2f5495e84d6810b0354012802301260254755825d08d101f60208ccd008a35646bb8bd717aa0c24181830b061a47b426b8d5d1ade1a5c06991591afe01f46bb8431093600fc44488df010a021c2378259119e00b447e83e711a606341a5920e810f0104022804708ba23dc47e86bb099502164448431007e3d34233864b04ae096403d900f2436233c47e817907ce07f40c688d280fb01046668d770d9a020c6bd4009808a35640208ccd17aa2f5c6bb800905fa01f2004c0451ab20104666830304fa03d419c800908463592041c4890103133c2834009859e32840208ccd055e00140288053207601146ac8d7700122f5c5ea82af010601f416182c10101020e15782cd059202066b48d5306a608ba03ec30309ae454432491ee80b74014388836c80b314dc29d86fe806f25d4387897d003b16f44b7400d92fa002e2df896c8003000c21b86f90dca00048e387390a790006000800b177600345e880ef084e2f02006c00100162eec00a8179003a00dc347867d0c32109c20f842508262f045e28bcb01c22de4024800d1fde3c8c7518bbf1e820dfc4b2402f8b1616d2005c0150016036c8b24015800610dc37c86e50a7a471a005c01d0016036c00184370d1a1be43728545206e16ac2da400b803a) (ReplayFast.packedGroup 6 0x11e618484788fa313cc27884f5130111b6245846c8f0305d479d40a380064cf45be8c0f181a028c5af40178206005a261d195040111e6389930500590d5e1a5802c85d33b5414742b588fe11e471f415d82ba058c3e8415f82ba058c692405f80821e046e5864b1b56371467184c301c23674018815f08f218ec02f4051856a0ba402840478fda011c69583571bc51fbe0b791948987372467184c31b891fb6023835506a6347a3f4c1b9036e33ea3f3c69d0d424aa23ebce071b4606ac6cb43598e0a426a023cddb1a4a0d647094041808e01140208ce881cf468482387d681cb039407347e5836206bc67d427184de09c2072c0eb01c9039e07280ef01ce32923edc60b0bfe39123ecc00305ae2d946218c510b6230623e9cdc10d9a36ea1cecd7d036238e2169c6e505a5014e1ce80528f9b35043668d4c82d333240b48d6a8f7b010c3e6478381d61ef2029c0530f06333c0e38d348f031f4c68a40e181c21ef2257c0eb095d038607780e084df09dc13782750faa377a007c0350eee1e0425b918b001e3d9a138c7d504e10e0e0b1804323123af41c18d928faf187437f47d584ca43543cb427184e209e46eb47d39a221b3468c47d19a421b3469347cd808e01146aa47cb89f23c3213ec04d04fa01ea3e4c7c91a9e0d646af47c986aa0d5c6a847c799e606c466147c58f8a36540e38d368f8b07040dd8d5a83d707ac2ba47858926020c7df448584f212121cac3951e8d0e763c18785036a06c465e40e984760e741b940e581d203940768ca881d3328c0748da28f870c2c73e47c199c605a46dd47bf835e06cc67847bda032405467747a78c12382a3d1c7a70f4632d23dcccdb1a8207246d347b78d664aac31f92e28f67345468781ab1a5d1eb61548f5506250c967e3832481c3038467147ab8ce63a2c11745978c1618247214221809a088215cc2b90b2d08861c8802d044208ba3d4c1b7035e34323d3c1af036a34223d2c0f70ed112162428eba8417058c0d2820b1f8a1eda3d1c1b1197107a60f48efc8f431d042c9858b02991e7e2d989cc8c631c3431845c58b9e17144e6479d80aa14e23cdc71106ce1bfa3ccc2c721911e5e3cb879904ee09a46f947998f2e37b41368e008f2f09ac13c82751be11e561aa83591bb11e460b193228f1f105c24c8f7483d707ac2b7478d9f6600b23c5cdff1c3a1b3470f47898696097236dc6db14160fc44fb46db87ea299a21fd0c507f61b6a129c3f91efe094c862843e8f0f337c6c281bb1a891e1669e8d87035e335a3c1c783038206ac0de8cbe8f07014c0d481a7198d1df66ba8d631a1635c464f8d3f02be12dc8b0477b8a6a12dc4c147798b9226d23bac34312fa0d0c4ba834300151d9e1a1876712ea0d0c3b3800c828b05141774771a042270a3b6c4430c691da6247850c8ecf1da41f389d706861d9c4f5476992d20d0c4b087678b7e19ba3b2c3e512d51d6e3ad83e907ca24ca3adc90107c624123abc5bf12111d562df89568e8f16cc4af4721853a1a5e30b86ad0d2d1c5e2dc898a813f0a5404f47158d661c1a1b1c71106c51c2e354930e8e0f0a541e8909e8deb3ee477a46e182223fca36ec48f20c51b0e37486fd0a791616346868509cd028e239842b097e028c22b87fd0f09041e2a781070b091aee0bc85948d731b1c90f46b180ea49f215ec6c9057914ee383870b129514e629c853a8ce7089c12f466f92ae264c1f3896c8cc70f8c4b5464b99c636741768da2899f01dc09684ce8c8326dc2ed89c28c7f1c7c38d871d157518f61f183eb156d14ee29d8a4c8c6725d40c089c28c5710dc84c80031e7d188e32b90928c43398c974461f809a0a0403d42bd819e3d6a02ad0bf00aa0adc15e8caa80ab015465344f189ee13c44cf44f393a6262427989988c1f09e40b1875b073518161a0829510cd18061f889348bb329141f38a488bab0f344a983e7128116c615e85978c3e24a22c4c07300f20ce22c0c729259d026e6fe8e1d1bd6026c6bd45778aee29741fa89fe8aef0fc41f989f28a7728f41f88a428a7314e429d45578aae2b9c56183e31505155e2ab8a6d07e22aba2abc3eb07ce29a22a6c54d15660fd4504455394e627d41f98a648aa30f9c4fe454d87d60f8c1f48a0e870f1c7c1c3454b8baa17445884543943e175c2e985cf14390876589821c83f707ec94480d485cb01e403a8594843b0b9457d8b388137087404d453b948e0f8c51f453987d60f9c51d45338e0a0f3c94345318bae4ba2294cde11c220d5c6944527895612b401645258956106a289c6ff0a7a10dc001450b8bde1012283ce672619140632c86a489d70d2c0c683c289c334b41ab8de489b321f412d44d780ee3e42269c33f00f9133e94e854089971ae43598a8889834ad41f383f114bd114e3098453103106161e78184897b25dc1e889dc8967185c38686fe85170f5c14544a98d5a18ca246c1390aad121e1f58fec88ef0a9c1fc831488df1724442875d0b922214974871f12cd118e393858b08c615d40f5810888d7031410c820088cf125c286445b8432085c03d4455863a4882228c08b033510fe1a5830a887b01bc81b42d187e20b42210c5e71d0d0f6e35682a107b648b411e9224824b44ec1ac87c10f2e049201cc039228d106e01c9250882f00e48d6441580724c5a207c039240d102e01c92d08813))))) (q (q (q (ReplayFast.packedGroup 6 0x26fc4d0892f012a254244ed2f91241226e8dc91b091330f441e98a9690d708c484486fd0a4a16aa42cce350c1636f22ecc5d907a2284212cc259062521262df85bd153920b63f983e71cda24ca3f4c3d107a6250a3ebc5850b7e25b41e8891e8f07112404180730f051f561e783d107da27b23e6c7cd142a0fd453847cd87da27ea3e2c68306251ece11b802d0efb1c4c2218f788edb452c04590fc8a131acc284859e8c6318c42fc465d832a0c32269c74909a519066df86091c7518f698f84668c63020c8e4819b21f202440b646258e0a0b32310c9b71332273c38e86bf0d4642ca2efc70f1ef1171e92182308283177c0a045798b8e15e2302c077257516162c286090c1638b22fec29f00590ad615a854314521734510410f8a3a10b42d340d3a1a2043c06945cb899e08dc22441418b9605046e640d381a61cc429245df8bf617fc2fe8dc68b9718243058e4086df08d41b745c78bf617fc6d945859b66181c6d845799b6a182471840a993aa26244a4897513ae24e435380a88ac3035c4c943ff87fe0ee22aec9e70b7a26ba278ca9115a62bc2243c4f1131d0fa624383ed07d1154e2a982eb05e233422a9ccd705da36422a8ca750c7a2b5a2a5cac116821bd454044b7800612dc2588b70876b0a541da454584ee09d470f447f800611fc2398c8c8a0b08ec03d4409964210245a144b59e3a3e82252c049009e1392243ca1307d627e2234c705153d11563a2871b10c23c5a223ce63090d10be01190a68837106c2c5802f081226ba20dc02f13cd10262de89d287d30fd453743b195de28e41f48a8e82b7351c6dc8db702b6344a1d6c6911f6100be20e802e873b070c670427384e60fc42a943638f8a111a111c3630445045e48a85d713d5010608b8ff2806300c44eb85e1138500c62e585d7139900be020858b085e101c0a5802f003216d472e818307620eec3e883ed18e900be0178e5d00610b3635982cc870707a493f437f9a06345a1abcf9d10d50bde0c68848856b175c2a5427387c61542138c3e50c09044e3508454821b044c086426f8d3a4ae2133c58504e103a61ee80e884a305c413341e78e261db209ec1e7027903fe37780fe8073012401c420f894a09420aec6b705ed050e395840881a71c441d6405b8e9a0dfa018c0410e52162c39a841f0b6a1d2c2918407076200c4817827300a615840c540318082162c394842f0e6a107c2c685b50e96148c02d83b11366206c19d840707961f44018817f023e15140ae83bb033620b40a180910fd100c60208729085e162c39c8735083e16d43a5852300b61f4407283b11036052c203873d031616ac3d987d70aba15843408689056a12b4255841b006209bc32680530f9a18c43be84b506ae034c06c839d0cba0e0c107807104bd111e6768cc1037a334a217c5031cba00ba0a1c3ed02850eee4b789750b7a25f21d8c915122216f448542738dfe047c1dd415d9d4a111c2a291c8828718841d840418832162c02092610b69017e02f8dba8083162c02040a181ee1412020c7350082079c0f780490b1a1ce439785b50e96063c2918e5d1cea480c1bd83f70dfe15e42348689044e193a020c41f0082162c21740418b16010202fcd2f1966385c0508de6808301742f69203088e017472e85ed1cea1a3434486952406498c2918193031e1d2c0d287350b1a1ce439781430dfe00b420d8223044e057468e864f06263d3428187d10c82017c139804084e31a3434284e882bb1f5413840418082038402f815d1e1d15163a68fca8a6b14d42a289a30b92265a2a2c5c70ba6273229ac9d71332177c4e144b5896a1f444c18d250a6a386a216c5f50bf2129c8cd43afa4e20eba184c8590c49057e027802d061210b42a2415d82ba057a44bcc93189e1b3464d48939db23b6c042488f8c361864346868525bd223671b924b1c1112d665684b5096e386a445c67b0d060c42410cdd11b4e1b346e447798ef203b40758e0c8ef3369c0778dc88c83275434e88208b8b19044eb85c51381190632085c50ef122266ae8d7b0d9a35fa43ece051c661b34717487b922a241c47f8ea7122d21ae8218263068a08c2412d0cb104a0912434c11121820d0c0d14867877a1002293c5272335217618e87fc86af0e441ef82ab06ad216e359863f10a741f4369484d8d361a84494482193ae24e44ea8975015225223fec82112511efe01180aa882b1ff420a45ad8a3a16b23dcc7b90f7e48ac6ae4849832221161a4802c8777022c1dd819a8f073d8c27340e18f060382421c39f046120e682a84e6906f0a147b9482d9a2a32943bd8dc290571a242d548298cd201ea091c1b1036a3312009c0b30026048a413c2330f011f4e483890b122a404447f47cd8f9a36ec6a481bd1b111f363e688270d9a1f4c0de8d8c904f36840de8d80904b00ac82648218cb224aa40cce8b0ce6049a3abc9150eae24423c6d0c509d61e3202ec0b300b9204e1c8822480c7019c03185949023450c60447db9e2616d2217c17520790ad6248842e84e70ad43ed427184e209bc6e982731c01011e3e88046901f01641b28780901b25244ea83cf12e9197632f865d13b1161664b85848fff0b5c40287fe9017058c75d42df8cfa1a3c16f48078a3a480c94f48058cfa1a3c16e47ff82ea3acc82280588ffb006c0cd47f78d023e8a3f6c67b24d5) (q (ReplayFast.packedGroup 6 0x7c42fc83e10b42170c2c2817f0e961004364818703124d1c43d812512f624b44d7901113cd06263868dad0e9646a42ef84450222066c939809102da18a48c08740830f05042fc85c30b0a05fc0c3934710f60624092c1250e3a1c7c4ae418992f6276c49687f913cd061e364813ba352044435792728243259c4bd83e713d1045e1a8851081fb1abc1294097812e10a48d986dd0bbd025e00e803709de05fc1f0809707f607c41fe85790b4a420432b9347022e03f433287e70f6d045e9a380fd109a021c2e789bf12e224dc385892281fb259c49d91bf12f5025e2088097006e21c48d9409781fa0f8400e817f0b8616848f5813b0bf213347b8811707f2025c3e989b30c7e048442441258a6204864408823091a16f444e87f312dd025e8d485df02221da40cd80710046025c7ff41178276168401b840110ce0ca426b81172365047e4f581871261045e8d485df1d3a18bc11840fd882203f41fc8dad236643e42ef40fd806e100407e824d022e16944389081207a125c7c84117803a045a07ec401077e066443381e907c200dc277801d022e480c2d28871070a420488c8657092e091c0be82290ad20a0430f826101fa03dc32184ed06520ad434c8055113224b208bc401032e1d2c09d86af03e900de2538502803b1d2c08b8429065e00740a0858510b2168c2d08037023e3a0c0c785ef024219943af86cb0d2e0a7c3b3834c82431c3409084a8823f1ab42d085a30e9617e408f8199032e0a847508f85218a3e1c26d802d248610d43169224823f1ab409284c1047a42240c4927308a202e201bc117003a05042d0885908520cbc3a5811f1d0617bc01b87330e5a1d7c0a085a10ece1d2c31585df0cde16fc8db40378282168c18d874b006e1c442e381218e82422c94740378b2e05042e185850612093c01b87410e4e2c048b787d10cb2216c4f2403782fe1c3c3e88036823f045c00e814110b21614214832f066a0cdc2fc81210e661d2c396811f0b421d7c7b185a3206e08dc0cc8f85218a0a1c01680b909ce0bbc23090dc846f1d9c2a641218b0a10a4197831b24863f4c090412584e6445a090c859076205042e1854d16021c443a0872707d213c200ec117003900de01b8485024a220c40a86d30ce221940904125a61a4b544ae401d88520cbc19b82af0e96140c26b90630dba119c253919508e212242ef9081248640f42d284df1fa608942e191eb02764a3c7ea8e89024a453400e85ba827713442fc4117822e05040f885f906ce1d2c0a086ad03e2168c32584110e1a1004150813b0b42219c3af8597046e157426c85ff8bfe24d22aec74b0282168c32581f1080206640cb87b30ab9192e36487208bff22a42ecc64b0f4e18246fd82ed1a0113f645189db127626f4489865b049604e427e8d5686cf0d9c2ef91b286cf045c20881410b421f5409681f10222170c1f0874b086e020c3e682d70fda0b5411583670d3218c43af8fd507f2165c2ec85610bfe4ba23e6c083086e045c20881410b421f540f881110bf2168c1f0874b20de1144273816d23d20ef48ff86c50ebe08ac26785970282170c58085610f9a22a6366860b0a77181c6d244cf93ce11262df898e825b044488c812d0e1e177c267807500de112481b802b0a751f5629591b28ebf1ccc39686fe8a77090c16b4309929e279c1e7897a822f0f8408b81f1081e104411b840f053e15e490181931d0613bc28184d720524a5426f903d05ae0b74840881304561a6432b916f0aba226489686b30b9e0c2429d89a4822f045c20886ad0e96140c81484a70fda1c8419484008a5714748d4411789de0f843ea902908221d7c295908105aa195c34c855d1132226c08b475fa052135c81e8503094e13bc1f0874b0b4a170c8f584d1099a22a41fc83bd1faa1d5c4d9863f0ebe2204411889b091b26c44df848d12d122a61f08401053a22a416e82250d32490c32b855d113326cc043c08725d11f5628184a709ae13bc1f0874b0a3a21c48d485df0b8613442668111025a10dc36e90f121f207d416b91c90d3208ac1b383f91faa17642b087cd8ebe1edc2ffc883108217fc4ee85bf131517fe32c86270e02278a2ecc967115a278441e8883110221043f085d9146e16fc50c45d993b6189c36c8701151a0b14599457d8c7e1d622a6c4c109e209ce3e68273079e1532288c9671f6a28e203ece9b00f90d464b383e70bfd01f603e87d506a216f444c43518b7a292203ec7450bb222bc54c8adf15d62b6c38e92d50a2215f4116888100fa0d446ee48af87da0f3450245d993de0fb452545518c1235e21f2c32f0fce0c6c42d84f707ca16f42ec43e595aa286c1f28ab489e315442df84f08db71f3429c827307a215362a68a6487d3216c27b86da87630fa41d8485990b2181c3048dba915b2d3c2df8b028b2f165c6e586071b9d0a1e3998287209117fe1f98a128b7717fc6a588ad07ca16ea2ffc6090aed17ee426885a8b772b842be8adc8aef06c40da8cca82b717ec2ff8dbc803b1f341f4869d099618fc3e6801d0eb10496092860902b6351c6dc8d130b76041a260c57709822a52092cd6d1bee389469881251bd122b655c857d1579121657c8b05164d059e0b38484909318fc3ae475f89961d7a00ec87f10921dac83f801c91530cbc14e82d70d2e4992450c91707de25aa04ac93d12fa) (ReplayFast.packedGroup 6 0x5b405c801d00ba471c11b865d0332065c901851d10e21d14016868109361a242538349218a3dfc1f080d914ee091c09d80bb0a4a48d438c8761131224444cc8935124e220c35580b71726396a05dc05d238e21c42538e9d0c0a02ec0fa8187830e27520fac05d238e480c0cb81f4827721c43448681241a40dc775813a848f14fc82e8f951ede124c326823993a226dc4cc896105a224d20c9c19313ad05b60b680b90443088402e4229874a0892110d18f238d05b60b6805c832726dc2f1899882db00740b68124817736d465880bb1c5d05b60b6818f032602e42079203053e08a41a29201046a0884118922f10e21a048464229817205b48e3840f031e480c0fac51d0e1e172c2ef416d817205b48e3418984ea12ba0b6c52b022210520adc543165e28bc2f28b18825749e43ac410f92c224e41f889d6817302e402e40d393aa26dc4ba896113a6270c4e785150e3a0d0496986110e02218205cc0b9003a034c186812481a7471c00e80b9025617e4186919b0d021a54256908d0a56034c163815b1f06043a0add0cd20de07e40a0c3fd015104ae253919b238d02e609580b90cba017205cc12b070602e42e1801d0bea16844ea815b13ae26dc488896107e604e40a08d671f5e061a0adc12b0b8602e42fa85a1003a27541f083f90283275c4db89271222274c4b089350e3a0c7414991fd10da25241258233025b1c9c4e8412b81720074092c9d513ae249c4ba89d30e2a258207dc9d5239a249a05cc0fb003a02e402e8125238e3e141ed8faf08221c447bc82d70fda08ec82180830f0a19440904125a38e168405c871101f600742a08f79025604941938445091e1104096819308060e4411a8423046104b62d087110a823de4092832f0b4617e43c186c502410496088874b05ae1fb411e836b085207c431881f48173471c02e80fb0b4604b432e85f9024a197419791e5066a0a840cb81990f66104486283c1005a090c37486c3106a02e436e84e6824b065c16b87ed05aa3a841be85df024a0fe4445412d81f60074096832f015104b62d1874b0b86007416b87ed025a0a7439082dd06fa222c4ea89d7101a25244e983e10c4904b616b822b003a04b40f88429071e25d44ea89d7129224e41f5835a825b16842d185f91b5a1fb416b814100ee01d403784d71f2a04b4756818882833a7418b8f95088a0496041814109ce1e0c0928f62828343e43b48125805601c412140fb80ba03ec906412193ae258487589390dea274207dc14120de170c00e82290cba065c7c28faf05420f6c2fc83e12052471c388874b01163de407d8437024a020c11c802b02da04841b6822b02b6273c351870110e908e621b8125010600ac0b6812106da08ac0ad874f0ea2273c313883b1c9e212411bc0d715fd056e0ad8b46845305048e387110b42022c2a08129033607c407d8207873e10a20c3c94907a6249a0adcb431682152c32c8b3e8283471c81b813b80de3a7429541259f3240da07dc0fb015504868ef883881fb061c2ec860b0c0e33941768d9e803b007402e409587d639a200ec01d236500de4be8951079a24ba00ec0370b0a007418680fd268e025c35987450282170c28e842d233616a424d8121012a043c1cf852510d61c6439687270472165c3f38f0b10b61ff444184bd056620ca04bc97b13ce0f4449640958b0a4d1c04b885907fa1f5c04a40fd803a0c343a580370b0a03f4206839f0e620e8c42c912d230a14ac1dd83e712d216f44ad40fd803a03f44358235021e46ca090c7d1090d043e28e91a90252149a07ec01d01fa00dc2c2830d0612043c8d980d38b521d2c28e919b23521a0434480d30fee104419791ef03f1043e8d9906f0a3a466c8d485df0d021a5425684ab01a642343cc81f9209e0ff42cb90430bfd03f600e810f236500de00e8037233646ca075c3f307da255204bc11f0276045a00ec01d073e3a643ea407d82b6190200ec09701d6216403e801d0cba06640cb90c51dfa00b43be81e908523d5c7d79243223219ac0be832c803b01f400e80eb08520c6c04b8859028216842e185850e96048407e85ef024a045c9a341258d424ccc386813b0ece1bfc39387d110b503f642c8429028216842e185850e9617e409286c903120494090870d268e045c09d87670dfe1c9c1f2407d812e03ac42c8141003a01f432e85f901fa07a649a92fb114101f600e80eb08520c6c04b8859028216842c2874b00fa17bc09081410b864d1c08b84bd02761c443b3875f0dfe165c39386590bf613d44ce413b8baa250c1e9897c822f24741f3891a80fb007404b81410b0a03ac21488590b4217e408b812506621b2409d934700fa1d9c112823102223d24120413b8e9604ea092c6db266614e2075c097028216842e18585003a1d2c20881f103d204941fc83bd0ebe165c0c380eb09661c9c0bf8935040e1b3418e89311246246c47f91cb02721542103c967125a244c4de820713c20aec09c83570496483464e40eb82fe007404b81410b8616841f081f10bf212ec0f4812507f20ef43a5875f0b2e10440c3893501d6217c1198207063a24842de892e840f24b448989e713d247f44a740eb84ee1c64393885d01d5061e3d3853b1b4503ae4b388a5125a244c4f389e9137a278414991fd2396092c2df886d129e03ac103835709f9049600e80970282))) (q (q (ReplayFast.packedGroup 6 0x270c28a89d70d661c740bf85c30eb221fc777859f09422622002c9d7136e1c7400b81f102fe170c00280951352275c35989d50d3a1c0c85980fb00be0cbc0eb4095936e005c0f781f102fe170c00285930b2225d444f89d713aa4b4c34e887f1cc21dac09f907f124e252419383dd00be0344416405f8796081c40640339cc60252014c4e11c29007e0c992e70b89005e01984110e7200cc1fd83fd002e007c05e806300be026c0ba812f022a00a204dc0a91cd60e9459e809a817b007c00b803307f60ff49738b3d0152026e4eb81250b8a3eec069405f880e00ca014c4df0b69007e0bf803307f60ff40eb401780660ff40028503002e01d4037816f003e07ec0128023232e096c39786530472275a00fc503002e05d42c9817b006600140f680e107f60ff4203840901520d3c1b990430f2e064c3c5820b1041005e39e803307f60ff4002801f002e4a341f0872f080e049416b87ed2086193c0548fbb2289005e01983fb024a00cc20387350e5e07b41fd8005002e40f486081110b2200a40d1801b01160b5c0818504805314dc3a588710ffe448429240178066101c39783fd07c200a40748e6b06e63eec08e9043002e39fc20b86532289005e00280330e6a07b41fd8591100e068c0458016805300cc1fd8140803f00cc1fd804b0422053486681f325d600a4010811b0232101c409872f0e6a2034815821d003d00ce39c805f02021cf400292150066101404d85930b69026e019874d0136017c00280c303fa07fc740814d019e162408d8119079241443458695017a138a061c005242a00cc04d805f0fde06340c8926d08d6030c1728595082e0ce424883d91fa6431437e82f7061610d2061c59104fa01ec141841d218a1cbc016917d03ce0482019c09b00be001490a803302de05d40fe926d0d6210740548e6b06e63eec37b811d068a0b24160836d024100ce04d805f000a485401981fd029a046c81380c30b2216d2061c327024900ce04d805f000a48543f792ff24da11ac2ab803305ca165481e8339018602a473588130dfa0e52061c3dd015100ce2c8832704fa01ec07d8265050610747118daf1bea359c6f08e291c22120c076804500663cba04dc05f01861cf404d40c3892a436204dc05f000a026c0fe81ff02de053407a82ff004204641e480d5065e0492050c5930b220cb204dc05f000a1fbc1009259065e0c0c198830705c61074397864f08da1ef4050821d024a43147d7823f030e026c6f28db51c2a38ac07684750f21028602f80050fde49641979215080a049202fc7390e7a0014065806f00be0314235919503fd017e0658e7f0a5a01bc002872f0e6a069402f81fd03fe038c050815a80bf032c037800500be03dc261405f819639fc03780050e5e10a439a9215034a043c3a584050a3a063c1bd880f0dfe41cc111820101e2030c2ab84f300bd043e10e89d3021e1e2c13c85451c1d075e4eb893902bf25848df897482b708744e987790f16208444b816304261ed483990cd0f262fe48bd8bb48197032c02e410f843a274c446878b021e0e043f78888821f1de43c5882102c60e6442782128197471c2c98005242a164403d872f08521cd43a584050a3a032c37f80e3031e088c1478227081d038e90a851d01961d2c83981fc800b1094002408fa06e02ac04785ac81971bec1bd902a803f38bc43e8e2b04e633e2002c413003e0012046c2f105ea37ba002c739083e001404684a5019613ac862888f043205e4213872f0e6a038c0eb819109ca102c016843305ca08cc74e815e81c7129427590c506163c1410c81790f1a3a0455683c507861a0c345931309c61aec03d815b08c20ba2065c41f011a001425282190e5e1cd407181d708160b9494a84e50916223c065904d25ba192427486810759038e39a872f084e023400284a5111e08640bc91c70b2201ec132824f01c6080c83986870d2213a2071c4bb03ba033c2ab8e291c06388c7088d6709061b34077804302b223b427f400584a600140ca8191083e075c046828d043a109c397826113a61d3444b80e310d20162071c88d049a061c068810e800b094c14681d7083e02342138193000a098407d82af01a2155c67f8e371c7a38244468d6f01c609dc24188ed165a2afc09b832a84c3389c70a887d1ad20e0455f4253883e0864046817904a6295c27583c5029a0ab406a820284a7471c213808d2176107c10c81790b2201ec1278253231e0872129ce2710fa2d1457283e7157d093e40680fb047603a416b90cd20de080a0f1c255061d023600f805d083e076c04690a1078a1bf434a91b4811b02342c891c6811b17bc39a872f0e72109c10c841f03b6078c35d851d011a13548da408d84c21aec28e874b02f20a1c40680fb049e1ffc129808d0b55093e1b980e9208601ec329824e850f155c7018e291c4633dc71086cd04e712fc58b42618d761474187804d21ae1d2c41583ae84a73c4c13385f2849f23ac47188cd11de237416888bc811b1d2c34086890119091e1bc85aa846f20143cd82d683eb1b9437d86f90a2506ee390829d21d105b667f8d9b037635ba0add0cb104a45fc77f413b8aee352a06cc0d903563f6a06ccd9b036a336205dc1a9034e331205cc7a91975007600a805d017205b405d801d0cba056c2538871238d02ee0b6801d0176275418687708177) (ReplayFast.packedGroup 6 0x1dcc3bf8049014612dc05288d90c162dc200cc013001e1bec008801904624c74003806902ea030c81e8591064d00660038013020201a400381751d3a010c03490d10031010e0098069000e05d487685b50b220c9c0314039807209e41368c2e807331841358c3e8033004c00782b10086409400387391e7a06f400080110072000c01a843708f63c343f584111e1e450c00c81ab07e60e62034c00f0026004437d857f024e2e9416980688027004400386fb0e7a004c0358045800e01142c982d300cb43b402e4013800e1ce430c861b008a162c96e85930b220b4c008873d000610dc37d867d0c3a004c11881290076499c7e18071015e12dc4c78989131a44f4305933e8077201411d912100f6029c1824013808a0b4c00886170c3a004c122824303e62012009c0070e720114008867d0d1e185c16c80630fb212dc111803b0026019201dc007008a0b4c008873d0075018e05682d2808b018c022406b8462125434786170cfa18748b290ef00e24972031c00722ca140c73f8e5d0b690116003804502ea40f43ed4045800e004439e86fb0c2e18741128045048a1db43ed4045800e1ce439e80110df608945d28945129e252487984f7192900ee78981750df60112009c2b705762d82008c41d000e106c00884950026019c8b2807121de186430d92dd0d0a1ce423f873d0c3a0174789837b02220c1420380c104be01b2009c00708360044169806305ca0b4c1e586850d1a1be430c81ef1e2616940c1837b080e05fc8f585c3077600647ad8e6d0eb61fcc49e4011800e00ec0358013096e106c02e868d0df23c4c2d2801104ce22541bd85f880274484009406b8e7a106c04e82d300c60b9434786fb0cfa16d40358183024e03da04ec41b05a639fc81b87da80271a34870801280db186430d800725ba112c7cf81e9102101ae00184370dda1be437986170c3a1b9440480e680771ce4003400f8e7a001e0078007060201b40388466801f1bcc070800e800f001c0b9809d0de603843ed403985be000c30b8200801f43d410840078006082c109821d0e7605846088b9d040e305423e800700d6495401c8b5f17fe2df488e826d01ba003a003c003182211f401d8bbb000e041c60641618e76058400184370dda1be437986170dca106411f8211044e093439d8617045e108c3ec422f85be1bec117873b02c21a3c30b8223081a26ac1e08238847f084c10e84190e76000c21b86ed0df21bcc30b86e5243208fc126c285073e039a11fc68f0cfa448a11cc2c322dd089e3048c988447000c30b8b69183a0ae4636421d82c21f6a109d0f502c208460018617087226a2105cbb12255081e00184372201080e8da805c84032ff46038b5f0b623052022c2311d39010e0228043177d019e03380610a1906f60de8c0502b22eea0dec15702c62f1204ac711012906c63f682d70fee3a8412141ab835606f40d88d828357350c0d58d3883fb02642d1819c83f734ec0d78cd483eb044422841f380e201d488441ef85a616d20c8d1bd1cf506363c68191005904ce0c6813322a5023e037808e810715d4041853c83db10ac2398af508b104c639490d10b0204c20f5c51b0ae9079e85d878d078a117c8f141d78dc61b9c2b941cb8e26020a0d1c1770b6905ee24084fb1e5205ea0c9c58f0b1a01ea0c7c6671051061e3ca8d1b06a6348a099c58b0a361ca40f5819100b504c60998131200a41e20bdc4810b0d05be28e854082d705ac839415ba1ba1d020a0c3eb096a4aca097c44f0162132207ac3fb01e904b628a8508815b02b496280ae820b0fec7698105083a0cc47298f56825706541ba8396824b1b1c92241218d8e0c5208cc61308a904561528258821f095c334921c81ef0b6c1ef40d3816204d410140cf847a4c62054c6150a2e218a00bc6c52439001600f80051062005a002c125000a007e4e1902113a900164e980cf12ea005c4eb89b70e3a00141ee80a9003e24e42a381930256220c08783ab01a5007e00b89d7136e1c7400283eb052e2c2444191c725ce007c069c99913ae274c35989d50e8a26240e584530c22274406989ce819f033c1e5817f136e03dc087c9d5131217044d492951312274c4eb92d311062074359899909e6127426380b103ae040e1fe80d081ef05fc0c9854703ad033e4ba89d3015327544eb869d007a24e400b89d513ae151c93a8193139e1c04310401793aa1dc44e989d5129203dc05480171d02249c354870513ae26dc38e9303003e033a054c0a9024903de4ea898901ee06542dc89c281ef27544c486a702fe25243828975101a0cfc05483b5124d02a64ea89890d4e275c4db89d512922034382871d13a602a43598547032642ca004c4ad0956002401640cf8d66033c34e90b31eee170c1f080f5832a42ec20240f187f63e12074c7270d8e036e34f80da81c70cfc14440e18dda07d206ac6570de9034e1cf80ca819f1c0c23440cb8e4e1c3484b40179d020fec5568186800b471400b8005019e249c4ea89d7136e170c4e992d310fe1dac72f894901960172067c005002e3a042e189d7136e27544e992d310fe1dac4ba91c312921dc4065c89f0bde14748cd899909e6126c292909502590316392834110c5030e34680139e26004a05ec74d104d026e1f5844710a90256378907280bf09d41924005936e005c4e98005032a)) (q (ReplayFast.packedGroup 6 0x7bc1b184271a8d036e393922d124e081c4e940a7827224d41f781d1040a036c91689270526029c4e940db926a0fbc0d2897508020d04959900b07120f2c77c40d793ae24d477a88850f5e18041cf834f237e25d43ba874d07ae06f44db821d0bce04e48e581d3040a037c06b89d10e4e016400e40d79dea22043f0871f0dea092c307838a819704e421088850f5e179c1f981d3016222043f08faf0d9225d43838fa710ca249c124829114b502b635f85d3098d020e04185c1010646e44ea408380a226c42df89a880a30aec24e87d100a2020c2c580d70b7e26dc10e85e31dbe4c540f2888313a203a449a408381ae014415d849d0d6a1f4404185490bc63b7c98a8883103a205426280ad089e195c2df821d13a207943938f751269020e02882b501060172028c0db0fa20aec28189eb13aa174c387849d0d6a017429580510c12020c4df92d5262a220c4f1881d102a1c9c86684c52126153c32b91bb1a91020e28e8729010639d42f682750395020e3a581bd0e5214ac387808280a31f4415d850301b6177c21b852b0e9627ac4ea85d30e1e39046478051137e1ca40de85ed01073ef404182c1021a032a028c5d30e8a127435a869f0a921c7496a85f9049e220c0d28817103a014206dc7d10576140c4f589d50ba61d1424e86b50d3e162c4df871d25aa4c54127888310fe278c02e881d102a1c9c06d851d098e1a2436385ab10e224d42fc887305e207c46398e5485833dac75c81ea857726842df89988573152409c8efd0f92341c1a98d04853f0fe47d7874d07b20a7a035c4eb00d50ade4c289bf056b16fc4db406d8c6e08f4843844321121a4c03641d7937e16fc4c241cb8a36075c86881ca856714841a580ae841f172427b824e8297110c10741198a2a176c08c40338066052a158c3ed0a610a960c9825e854709d473a429f865e0344147d06f0375052e36092f481331d2c901918f10e214740578099023b052c08e423f829608fa036c14b00d908e60a582388517052c14541c18296070204ac14b012901ae0a5806a8453052c114418f8296063a0c9c14b032504ae0a5812a851b052c22d40a18296028201dc14b00750a260a5865c850f052c1ff401d82960072142c14b10d50a0e0a5881284fb052c23c42798296142a13bc14b0f8509d60a5852484e7052c207426d82960fda135c14b0771099e0a5839084cb052c1bb426182960dc212fc14b06d109660a5836084af052c18c425382960c32016c14b005901ee0a5807a844b1d1c4b442078d42081a02cc0590449093e3598852849b1a6c95b413b8c0e04ea123c5f71de217d2122c6a9007a24d2121c6b5255d072e82e8f930a7e072c2b742418a461d2c39484b2823b0474422819a847f1c441c880ae818711947b8406d8e220a8c03680c31025034e1a083e3052e1dbc3f182fb01a60e3211cc01d258e14aa0f2c5e90d7e02dc0f241d78ae2075c28d929b1ed505a63e087e502d108ce3648476845f09d413c86d0844f03cc02b40838a36020a06ec0dd0aca3e7a080c71102024b62111c3d70686210a10ec0051221084e7de814904230d1c112420d930e25b40c0890883770b5c3f687f70375082e24b861e840f0a4c18e815c8407106c96c42018d7a433c3a040dd81ba3cda0f9cf5f248503de259870d0c6a434c92180f7106d07be06e815083cb131c40e92ec838b1ca40964051905e12e402884c68383148c2928ee0830b0fc438f925a8113175c1f683cf01120614437887f1cad06f6394870f0a3602ba0c4c345031106de3548752835b128c021406d854617f201bc06d006d06ae15f89c4831b063449f866312fd0636300895507d624ca0c4c2350461060e8668224812b1ca41b081068003000404a416b800205aa0bcc0011e7502f600080bc82e700041b7416180021e020a0c0010f5903fe00080fe80b3000402c412d8002206a093c00125950456000923a82230004919410f800247b2083c00104650406000918c81f300048c240f780020d7a073c001230503860008fe281bb000483840d9800241da064c00110bd030e0008eb2818300042b340b98002156a057c0010dfd02b634e92aa81570fbc91f40a7863a0be2032c69d0d4e263a031c06500c6245a052c4430481028e7dd823d0e760dca04fc3f3216902760da8d6080c7018c48685db121d01b63f4891d079e2462035d0c5031901a67de858080cf02e465b406580c627042ee89cc80c717842f389b480c303ac7d781e8809f09dc7ac404d809a013c0e281b9039a333a027c04d01b2362c0e08ce6809b0134027839d1b0d013e0d681b719ad013606c8dbe8097129c73983490191012676b8ef30e3e2592022c76512fd010e2ed812c807f1b040a0403b848e3c2201cd28303c9003e03b800e806b17447d2401b8d8e045200cc6c7021d005638787a08027222c106401182c60622007c0790f1d001e354809e8007146c23140018006019c00040038002018400d80ab096e2252000c001084e0054003873d000610dc33e800102f21a3437c868f0c3a1ce48e3859105a6003c16e80111f86080c7cd40118df608c4032400f82f21a3c33e80f9015602bc8b381f3004200ec16c4007883e000600380130202004c00786fb00220114118931d055e185c30e9007000e1ce400c804d0072013c23f8003006a00fc0258001037a) (ReplayFast.packedGroup 6 0x3e748fa845d0b1a0642000c04903be07740ea81e1084e085c10c800100f60bf412a827b000a051c004801504f6034429a800f0ece070a007c10d21a2003a00ac1470d9209dc18a85630ada0aa412f400fa452006a004c0091dc100160ef81dd01a20754914804903c2109c10b814d0042046c8ce82b7000a005402a85c50b9e173403c400183be0774068842703aa48a40f0821704321094000810d21a20044014800f0b8a0adc0a685cf0b9a046c03cd0271345003e03c800f057a3d6c9428534801f0484349800e8053432c00dc0370051005608b8930800300040a38014801f435c363801b0e561174087800f04b215ba00ac0010e2201e400a858d22624b640c787aa8093107c0ef81dd03aa07842138425009205ac0c190cd0452034a0c1cee10a46034c34a868904ea0c54821908882d7012421281e1042e08640b581470213471c00ac7290212005414082ee81a7043486880d301ae0344821416b884a107c0ef81e1042e171470c8e2702d60434000c001030505ae1a7835521a234ca069c10d21a2432c06b40498022107c0ef81dd03aa0784213830f126a03ec0b585350b8a3bc4073893503921724265804912e6271c4af88870e36092c06941c9967a25fc4f589e9139a27944b582970d3a1adc309872304963644069859d0cf105ae0f081d503be00440ee8427061e24d407d874b01da0adc2e785cd1346409c37386ef02d502360468ceb05d633c20e1c27f04f608c20bac175003903ae0418992808b03ac02241c18dd606f400e41bfa54a24ba0a0c5f10211043e1548141021e0c520ddc67b0f8906ce86281b08353154c6ca4187853a0b7433f81ba82f7096c760847682f30a840bc8413078905e68cf812b80ba1fdc85182d7025616920b9c37d1d161c9c083416d8fee428c16b839f03b205cc0b68729003905b60b6810682e70d0c3a6872f00b105b602e812b8a3a04aa033ccb70f5232d40d980668257489c0cb8e730e9a480c2d2802d0dce1bbc11a81150a4605b4008812b0eae17442919203089a1d5c167817302723284686877b1ae505ce4b4923d12b505b696089a482cb431421740ed8a461ca415185ed031600440bf85ed026203d407683fd126a05944f5897d237e25a2076c01102fe17b407a816d13ce27ac4be89690d664c3407691bf10ca220c1e58037126a19dc40e80d10a8e02c44d084f5015905b600885ed026205962de85bf02ee260a0b1c3550219013602681ff0ead03f607e893482c31964449415f83d2216208ecf1712c9043600889510b7e251207fc9910106279a07dcdf91c120bb467f40a58c1a0292062c749018903b61f38506817b03fc05e40e98e9a0aca000c6f70001003e039800e81cf17c40f340e18b22164c03d40db92aa25a41e8891a81b325544a083cf12d1035e0c3852881973ef41088f8a816f099c11f80e102e60962053c4990c3d02960b280ed02f502660b18157178d01b601580a480a31e8c689403d9d5e1ca40bc80e7073e06f41b28428803f05b400f81c3037e331a00fccd7039234f2008c0d700a225d44e989d513ae1acc01e893500da25841a083e7261a1c7c2838707110222141e580fb0fc21ebc197801f000a26dc10e80390bce04e43d880cb03a60e2410285f9016200443dc401f803e274c72e809880db258401e893513a6275c35980d700a225d44ea8707124e01b493a89ce80db274c4eb805112ea4c3443f876b1102220c38f834102fe1acc4ea87430c221c0476288630756143c2cc883325e6270a01ec9d313ae1acc06b805112ea275434e82e3007a0fac03680b7136e3b3444087e101b20ea44b082c5014e274206cc9d700a2057a05bc05112ea275c05b91bf12c102de036805113a602dc04c406d80a225d44ea89d30d3a275c01e80fb07960a5c35980d70e86244410e8961261a46fc394839f110605fc0e08815138616dc4d4806d139e166c41940d793aa25243828051101a25d44eb928712c101464e9805101310326394851b02ee041c868405180ba39744db821d13ae0144493896113a6275497083f3110621fc3e7876b1cbe25241eb8faf04a624d40bf923f01ad01464b0874d13a627544eb86b30e3e03247c289490e0a0cf41ec8fd31cde431437486f10dfa0d2c0bf805101b2007c741826d0bd61d5c2e189b70afa3eac1f982cd02721ec444082050fc200741c4816106aa342206cc9d30133020c4c44051819227544e989d71f0a25247e986f10dd20f648628e6f0e0a25843a68989238201740288e832186129c04c86c50bd61d5c08e85c31d42431c4db823907e611841668161248a1cfc15c40c992c2275c38f89d30d6627541f08ed710fe1dac06c894906b20f2c1fd83f901b61c9c8e0805d0192219c12940db93aa274c4eb80d912920fe449a83fb0eae1acc4b0871f07c23b5c19e870511021f843a189d104963fa4162838d0a1e26dc09a87292636162c8e040d993ae274c35989610e3e0f8476b8883102a21044ea869d07b6273c38080d913a24adc84184b1131103661a189d50e4e4704064805c81af274439383430e2225843a6839f239e035c02c80d90b6a04b400e40b782fe399431940a7926a3bd444287af10fe398444087e111061f3c360871f07de0694393817f0e2215242f38139014e02c40d480b713321b1406d8975080218cc7d3874b05da)))) (q (q (ReplayFast.packedGroup 6 0x148c096827506764bbc019400f827624d414b8401002215843ab82b111061f3c030819f001e0c6c21391d10162014a007c19f080224d400982b70022158409d875700c20e7c1ee872908523e6c12d8019001e007c9188181048e16f44af89c7134e092c28d858b263500667cd87290e223fec89c80f30caa0b5c0c9821b047a056a009c5610032004c4b480290092277493a8fbb019e00e449a4049809200a41a7801312d204ec4f3930d110a1ebc44087e11106205442383e7068222ac453871d00320abc34d804f13c602740b0824d23f61b7c18d826910a203bc49a824908ea3d6414e85470d920c4c09b875701620e242f3880b03a1013e009813b12d2279c986888100921f84441881500321b14008804f126a151c3ab8fa704924874032c6231321013e0148013027625a44f3930d110200442e780490d8a1c9c31c869b0c2212ec1cf80190e220d3c4118883102a0f9c1a088ab114e1c741578297205a1fd40ae83d5063e0c843fd88011322424c24f86570cbe1d043bb84570af604dc2ac4049802603fa014c013005203fa01cc0d513c500a638e813b002625a41a0810d005224d481683cb237e279c98688850f5e220c40a88810d6601744c887e112d205fc49a813b068200442d492ad0eae100418d810b040a00f42144029802625a409d89e7261a22143d788810fc2220c40a86b307ce0d0445588a70e3a006415782e3065e0a742a387570bce00a409c8fa713960e241248111072606ec4c886ad016241bc06689dd03a2074c269820502fe143c92f82e10022039484992ad0cbe013a009c0130236255a009c01300b900de01681290505004e09d8533021a006401b80650026033c393801108920f9c1a0871d0b9e1d7444087e1211e220c420851d0a66043413a852d0e921acc2df88911316184438080a9018a14648cd817f10ca0a6c14c87630f76200c01c8893043e482201cc65f0cc210ec4258626802704ec299810d006e0f9c1a08013126a132c77a88831102221440a87e10f5e01243ab8039058a0c6c4c689e1255a0042024c13b237e05fc08b92e701a2020c168898c807324d41cf801907ba04ec1a085490eae00e420081390852356c102810b0021004e09d8533021a0e7c00c83dd065e004c16b837320de040c0fa82848027006409d8533021a49d419783dd04563a2c00983fd0eae179c7ee8883108200442df898b131a493c4c740379136004200cc13b02ce0044059813f114e22ac4f589e70e3a173c35987e725aa220c440887f0f9e20543f088231cc225a41a083e72526424401b8711073e005c49a80190eae04e47d383890492044c4c889e321264ab431d8323009100664f5813b052a279c359886502fe4b5443f8e6107ce4244949834111021d2400c89e31f6e046428789cb204e03fa00cd2d511061f3c40a8017126a0ff41e5888110461f8435985cf0e3a22ac45387270032044c1248387071a08bc0ac839b0fd605ac32b81250e82113c2458555051a26c40b7c0a1085105ae042808706461f2a089c6c70e4e1ae432789dd0cae07da00bc31d022648fc41f82430cae278c1248017134104fe059813b02ce15841e881b710de393c008928725aa259a059c13f13ce1f9c09d87490dae059c14a89eb0d66004496a8883105e21fc73086d9016646da0b4c5ab02fe21944b440b3893602cc4e5851d233603fc0bf84df076e0fb43ab413f8dae04ec0b3829500221d241e886a90e0615842e7807900ba16fc4c786b325aa220c43f882f1cc21dac24d813f02fe466c4ad4167837e00420b0c6570cb2051e7dd89dc828700442df805d123e01e42e185d704e61d5a09dc00d0021046e2df8010822f133c008410f924a4a8c497410b87de04e42e8932d1e2104264e492a113cd03ee3cf89ea81eb1bc439781c0807b106401e403b84ae0aac01d83c9095612b4073c34b005900f63a587370e7a10941d180f5024e00f4053c0a7003900f61d1873701ea039c2118425081a1cf42fc874b007a00440b7889b01fd03d607384250e7a17b400e40e7884a1cf407380ed0039039e1d184250e961cc439b873d024e406c00e40e39a6234cc3018d1280fb1d5c07181af040a004403e88590c1247ac67e40e3802218246b640d382e205d2068c2bb130102de27c865f0d9d00ae3528962804700ac01180b6814f17ac924400f801e06a204ec71b02c1023627a808680f71c6c2808f431e1501e61f391d71cc620f202cc1690276216202ac10b2069006e00d8d4319ba071c6d4404982ce1562014c18101c5009e1fc83d901a1008604680fa80371f1c0d7809c802b1cbc39e80588003000400a8581238d00562f88729084a000410b8219238e1c3c2c582c1031e1d02004c98701062722000c41f002a00240ee81df084e0004187804903aa07840c680f501ce14d200ac1dd03be109c000804903c202341878934801f154c6c782f519a5002610b814d03ba077c2138001061e012420f84eb0319000620f8000800b1a1c9454001800a000402481df03aa0784213821704320024131818d078a13ac34582ad02860532004d0430f7e0aac16b879c800b00040ee81e1042e086400280a70fe2191c322820b0c3e13948fa90a90a69001600081d503c2085c10c80050012098c013810902990026004814d0b8a046c2d340099fc2062c29a400585fa) (q (ReplayFast.packedGroup 6 0xf6c8e7930b0dc2025c3fb87ed0bee17d4060824709ce18f40804019808a0a8475890c50032109c7cd919f036100667e9834b008a43141508eb1003200f421183a1033a022c0d84019803200b47e980450036403400e401b808a10a419b83351fa61ba400c86f10e8200b41508eb10eae1d3400d81151d3a0044006c00d00b1006e37e86f102fa0bbc2ba801c803300b415080451d62009c3ab873d2182006c0f4801902c60142016cfd306961bf402280270e9a3ef477e814901323d840f980310ad643141508eb103fa018c01684350c5a0182031d0c51ed206642fb824721ba3a84268806880630d2c0f981491dfa43141508eb10eae019c2af806f033200c4031406f869600b4050845f08621b2c75090dc80c73d847de8011021a07a407183551c31017e031810c80b7400474e808f0dc101161ee83d9000900669838123003100be1478214803342c46a2400d80de3a5c06980f503d5001608b805d000a004c72e80fe800b004c02e8011027604340028757011200342f580ea801b04340028757027601741e7869d0e0a004c19f818b02fe01147b64005821a004c09d833f00320f2c02d85c30be217b4008841d022e00bc02f893507fa03ec359800d12d226844e5872907ce1c7c0aa85af09ea128c2c18087103e3c7c4d884c50cae02c4387844f024a0c3c00281e304010036006813a80bf0cfc01f80fa8033017c01280190021017e09d8013021a0f3c896805b0b8617c42f689a11396004408b84f501b21ca425186bf07ce16bc23789b11e3e146c2c5870f098a113c2ba90d10a81016e009813101da068a00cc0190276004c086805b13d625a41f380ed1396172404d8e2680b7016c00980ed0f3d016e086813b0a661d5200cc10d0026170c2f6805f02760cfc0d2801913d6026c214838f007e25a41f3871f00b60e241c380791b5e380c0ab826905e5026e1fe8969126a1c7c04d40198f3e00362d9853312bd002e00887570ac20fec1fe83e1001a002c05286a100322ac449a90b511061f3c40a923f048625e456c87270d8a081a00cc00b0d660a5400c909f12d1006635080db216a004c49a80ed110600643e78016814b24bc005c6b30016246c85a8883102a4ab448f400b8d66001c005400d87f60ff40068085926a0c74497400d801a02140df402b8056246a051c0b90be902861a58349074e1e2204ec34901cd026639a80dc812f0f5c0b6408d9f0a06ca02dc3e700b5014e1ec8052810b0f4412240778b161c3c1cf92d8800b0c3c00286730379016e3ef87e11cc22204764867525e1012e1a587290a4617ac12e8e7300b6012a033c07700ce33e40da8e2680ef36bc66f81cd1b6901d62148025804a004c076805c804b01d4208842700d6009438780f50b16032441a81ea804b023403a8025014224d2012c07500061044862806b09d601dc04680970a3e009439a872f017a041c13e8084812f0c6c4df89e713d626444e587e70e3a083c008408d884e0072042c10d010a24940d589c8810b04340878109057e1c5a001c0750822109c19a833701c20214862806b1fa6400c07886f1003a0094070870f0266000c15290d10581021603a8335066e038438784230026146c39492d9010a17c40a081450ae5021603a8335066e0384211870f00264b641978411031a004421390db10b101de208826b082213ac2138e8304f2491c0ca82ff054e07e4358814c80eb01d400982890b6901d607685b480c307a4030406982be0042033c1b924dd018e1bf8cf506aa019a030c0d706e6043202fc0010025008600985f500c621e40bd830f0041014e1fd842702f2076c737403b832a00ea010c0211269013e19980c7046501262e9808c807301a40bb40338f0e02ec0fd402985ae1fb485190c680471744780401f8c220682009c013056d003e2b087570276003c00f802312360a543ab83ed12d2259c34e86b30da9008e3ab800f01b6007e008813b00260adc3949193003e21fc04b8e610d6606fc14a83d104e2272c291827502d1007e008919310fe398438891d7076624bc4928143068a04b2007c00f022d006642b8e4f261a0892007c013056e00441cf83dd0e520abc2b086b30e220d3c09d875700c2175c1588883110a20543d7800f05c649d45808023033e007c00c81350426074c0e781530b1e037c3a086572126021495c86cf014a017c6cc4023801e49d45808013056e00442b0813b0eae0ac444188150e521c443a58523025a09d41a3802302fe006409380dd03e6195c86e92b900fe034200cc561001e006493a832f00260adc008813b0eae0ac443f8e611106207442085d700c20e7c1ee87290d661c4402e8523025a09d419d8347076e19c433b80231b5a11440cd826505ae08dc04881bb045608ec40c863900fe020c07f89810fa2262c2de84c50e0207b431340238a4616aa00cc32f05c61d5c008839f07ba0abc1a7867f0dee1d2c1738fd11cd6094400c801f17d22f7404c820900bd007e008813b0eae48c42df820c80332f0c5f281a71805003e1cf83dd00321bdc73582311f7a08d40074019873e0f74200813b126a0a5c00982b7002215843ab82b1110620543e780610e521c44011800f024e3ef406580dd00ee01d405184290e8219b418d86570caa3eb4042869d1341003e49a8013056e00442b0813b0eae175c3948711001e) (ReplayFast.packedGroup 5 0x6c0168027004625a2016c00513d6107400889bf25aa22041fc801b054e1f8408680ff0d920c441248969067a0fcc788401b87f226fc3ab801b083a107c769803b0022268427a89eb137e4b54441881d139617cc2518043015a05fc058804c80370fe415389eb1e0e0094923817f0059003600283cb001a006c08f86b3006226fc00892d5110622043e788151046005c1fc8f0712d205fc01380230eae00940ca802d9da6272c0d689a0804706941f98fab0045009e783817f12d20fe400889bf0706009c3ab85f507e600d43d8803d136208140b7807c804f3c1c01281951da617ca00bc011125e1f9c49a80170c0225a200bc01712d1006e002800d0796006c002800d07960fec013401b9cde00b400c400d800a006c49a829f001a020c08680ff07a6247a00dc00d00220f2c0868009023e017407687570bae3f5c1fa88830f9e010400d892e801303fc00280110b660024741801904a50036002800d00ba00e67328e830031003600883cb021a047c3598047125e012c4e585c9001a278c7f086570cca27744b4870903ee220c77d400d8022001402589cb0b920434309871b1e2e01ec441888113ba1f3c3868969067a003416583fb00d6052c4d8400d8eae184c4e580050e5200443a6810d067a02ac165893513620fe4783804f007205dc064858b01d23fc402b800d01f1012e086800501da01fc3ab89e30bae01ec4ee804b0481011e086804187a6059a018c10d07a60f2c017c00502ce009c1fd802d8006014c214873d0039009e00c822104a617d200dcfe51341003e007800480331d340228019005a006c39e8735004e10a41fc83bd227200c409582610145009e02282a1082608548378eb1030d006e00c802d008a1d3400d91cf004e104c01740278036473c00c802d008a009c1fc8f4522d604f489c80710362029c21f4027803200b404880451fa610a404e803d1dcd006e00c802d00360d0c1de92c7004d00b619791e4804f0114214803d07421b84046401b9f7a00640228fd31efe02fc20884131e8a45ac89c807300e204ac85187ed05ae1374821801d029e3efc96c4019808a1d3400c8413081a0ef400d8199004e00540c480950039009e00d8019077a104c022874d005a1684018801d0bd606f488c8503005a006c08b8019082601143a683bd0b4200c400e85eb048210340138173008e0432018c72f0e6a02ba013c0190826104401380fd002100b600d8197003210342098411008a1d5c150812b00b6017c21e8148803700642068413082201143ab801b005a04ac02086e100bd00b61de874d0bea06f42da401b808a10fc00c83bd081a1044013874d0e22))) (q (q (ReplayFast.packedGroup 4 0xf142098411004639940044023800a0a841e3834b0de241b43ab810d12d20cf44df8151058a00cc4f1906f0051006e0118935021a003400d835910de393c0138ef500224b5497b81d70eae03b43a34027804624d435b810d001a006c1ac8877102a24c418e8011255a264a011c561000a0fe435982a7021a003400d835910de393c43b8815103a21043f38023004e1d5c970809f12ba00442eb802b12b213d413782430cae0c6c092812f024100ae7f080c30cae00aa013c01b021a00341ac886f1c9e001400892d503ae0a1c02e4023821a00341ac886f1c9e001400892d503ae008c3ab8287020a14d478b8efb12c9008e2eb91930239006e00289eb0022006c011802712d23bec8c985c90eae0a1c4e5402793d6006c00886b30e8a24bc45587e7001a04344418881108220543ee802713ba1c2411686a5016e140472c86610cae278c7f0896913420cf438f8093048602d41ae8323072614bc02a4027910620544f5801100ca1c34002802307f20a9c00d8729002200343a680271efe431437e802d084a108c39e83a101ee02043d28584805b4b642c591c6804f1064101402393d624d400bc02311061f3c40a801680473bd44b4401b93d6004435989bf25aa220c40a801b010a4ab44c8401b800a27ac00889bf25aa220441186b307f2) (ReplayFast.packedGroup 3 0x360028711001e1d341a181bd038a16d2004c9eb00220024009813b000a003c1cf80ed0002272c4b485c91df6220c00683fd000624bc94983cb00e9000e02280030851003642380090276004c0028969068203b44e58001034a24d401f829707960094214800b031200344f18655019e2684580801f13b9003600286f523f6195c0a3400993d6002449a8017000a48b4078801880133ebc002c009126a006c14f80048013001400d83d90012006c00283d9055e00bc08680230e0a1a7400d80050022003401c85b3139a06144af40238022008c95389ca804700144f5801b12d23bd444087e107b20a840068e830032)) (q (ReplayFast.packedGroup 2 0xdc03685de80070004009800510620172000c561000a0034394800f027603b4008800107ce0892000c6b3000a0034394800f02760004076839f00220024003800b0006293a005c005001a03b4008839f034a002434e840707fa002c0c485b500ee195c02485b3126a257c4cb86f50caa271a007c3fb0515) (ReplayFast.packedGroup 1 0x45c002800100260d0c3a683d7002a00740008013000a000c11183430e9a0f5c00a91cf073e109c20980571f36089c0ec8f81155a05948fc8021055a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25026 : (runProg 6 (evenMask 217) (s25026,get4 s25026 0) p25026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h91 h96 h102 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s25026 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z756,Z4938,Z756,Z756⟩,⟨(R (R Z1605 u91 91) u127 127),Z6302,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2459,Z7641,Z2459,Z2459⟩⟩,⟨⟨(R u1 Z180 1),Z3883,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1006 68),(R (R Z5296 u112 112) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z6610,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u68 Z379 68),(R (R Z4734 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1160,(R (R Z5696 u102 102) u126 126),Z1160,Z1160⟩,⟨Z2056,Z7022,Z2056,Z2056⟩,(R u57 Z2951 57)⟩,⟨⟨Z615,(R (R (R Z4838 u14 14) u78 78) u102 102),Z615,Z615⟩,⟨Z1347,Z6050,Z1347,Z1347⟩,⟨Z2264,Z7295,Z2264,Z2264⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z5011 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1649 96),Z6370,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2580,Z7734,Z2580,Z2580⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4032 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1058 117),(R Z5396 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z6761,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2757 53)⟩,⟨⟨Z436,(R (R Z4758 u14 14) u78 78),Z436,Z436⟩,⟨Z1192,(R (R Z5770 u112 112) u120 120),Z1192,Z1192⟩,⟨(R u121 Z2119 121),Z7107,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4857 u14 14) u78 78) u126 126),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6118,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2334,Z7425,Z2334,Z2334⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z913,(R Z5087 u127 127),Z913,Z913⟩,⟨Z1740,Z6450,Z1740,Z1740⟩,⟨Z2639,Z7834,Z2639,Z2639⟩⟩,⟨⟨Z310,(R Z4249 u127 127),Z310,Z310⟩,⟨Z1103,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1103,Z1103⟩,⟨Z1986,Z6905,Z1986,Z1986⟩,(R u53 Z2821 53)⟩,⟨⟨Z518,(R (R (R Z4784 u14 14) u78 78) u91 91),Z518,Z518⟩,⟨(R u57 Z1248 57),(R (R Z5845 u112 112) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2185 u110 110),Z7190,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u124 Z3102 124)⟩,⟨⟨Z719,(R (R (R Z4875 u14 14) u78 78) u127 127),Z719,Z719⟩,⟨Z1495,Z6186,Z1495,Z1495⟩,⟨(R u46 Z2365 46),Z7459,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3835,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z968 u91 91),Z5202,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1803,Z6526,Z1803,Z1803⟩,Z2679⟩,⟨⟨(R u4 Z340 4),Z4592,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1128,(R Z5558 u127 127),Z1128,Z1128⟩,⟨Z2023,Z6937,Z2023,Z2023⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1317,Z5974,Z1317,Z1317⟩,⟨Z2222,Z7239,Z2222,Z2222⟩,Z3237⟩,⟨⟨Z738,(R (R (R Z4894 u14 14) u78 78) u120 120),Z738,Z738⟩,⟨Z1553,Z6242,Z1553,Z1553⟩,⟨Z2417,Z7522,Z2417,Z2417⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z767,(R Z4952 u91 91),Z767,Z767⟩,⟨(R u96 Z1637 96),Z6314,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u46 Z2467 46),Z7657,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3959 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1013 68),(R Z5303 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),Z6634,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4739 u14 14) u78 78) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1167,(R Z5718 u112 112),Z1167,Z1167⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z7044,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z622 u14 14),(R (R (R (R Z4842 u14 14) u78 78) u102 102) u112 112),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1364,Z6066,Z1364,Z1364⟩,⟨(R Z2268 u60 60),Z7301,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R Z5028 u127 127),Z859,Z859⟩,⟨(R u96 Z1653 96),Z6390,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2598,Z7739,Z2598,Z2598⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4042 u14 14) u78 78) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1065 117),(R (R Z5414 u120 120) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1913 117),Z6823,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2762 53)⟩,⟨⟨Z476,(R (R Z4762 u14 14) u78 78),Z476,Z476⟩,⟨(R Z1207 u32 32),(R Z5789 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),Z7128,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z707,(R (R (R Z4861 u14 14) u78 78) u112 112),Z707,Z707⟩,⟨Z1453,Z6134,Z1453,Z1453⟩,⟨(R Z2345 u110 110),Z7435,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3792,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z917,Z5105,Z917,Z917⟩,⟨(R Z1761 u102 102),Z6466,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2658⟩,⟨⟨Z321,(R Z4310 u127 127),Z321,Z321⟩,⟨Z1115,(R (R Z5497 u91 91) u126 126),Z1115,Z1115⟩,⟨Z2002,Z6911,Z2002,Z2002⟩,(R u117 Z2848 117)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4792 u14 14) u78 78) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1279 121),(R (R Z5862 u126 126) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z7196,Z2189,Z2189⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z723,(R (R (R Z4879 u14 14) u78 78) u120 120),Z723,Z723⟩,⟨Z1499,Z6194,Z1499,Z1499⟩,⟨Z2404,Z7476,Z2404,Z2404⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3861,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z976 4),(R (R Z5215 u91 91) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,Z6546,Z1814,Z1814⟩,(R u124 Z2701 124)⟩,⟨⟨(R u4 Z347 4),(R Z4622 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1132,Z5572,Z1132,Z1132⟩,⟨Z2027,Z6964,Z2027,Z2027⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1326,Z5990,Z1326,Z1326⟩,⟨Z2232,Z7254,Z2232,Z2232⟩,Z3327⟩,⟨⟨Z743,(R (R (R (R Z4900 u14 14) u78 78) u120 120) u127 127),Z743,Z743⟩,⟨Z1567,Z6252,Z1567,Z1567⟩,⟨Z2421,Z7534,Z2421,Z2421⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z782 u14 14) u32 32),Z4969,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6330,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7688,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4001 u14 14) u78 78) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1023,(R (R Z5312 u126 126) u127 127),Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z6654,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,(R Z5724 u127 127),Z1177,Z1177⟩,⟨(R u57 Z2086 57),Z7070,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z639,(R (R (R (R Z4847 u14 14) u78 78) u102 102) u126 126),Z639,Z639⟩,⟨Z1396,Z6082,Z1396,Z1396⟩,⟨(R u124 Z2282 124),Z7323,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z887,Z5042,Z887,Z887⟩,⟨(R u65 Z1698 65),Z6410,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z7760,Z2607,Z2607⟩⟩,⟨⟨Z281,(R Z4107 u120 120),Z281,Z281⟩,⟨Z1077,(R (R Z5429 u91 91) u126 126),Z1077,Z1077⟩,⟨(R u46 Z1935 46),Z6845,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u53 Z2807 53)⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4767 u14 14) u78 78) u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 Z1213 96),Z5802,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u46 Z2147 46),Z7140,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z711,(R (R (R Z4866 u14 14) u78 78) u126 126),Z711,Z711⟩,⟨Z1470,Z6150,Z1470,Z1470⟩,⟨(R u46 Z2350 46),Z7447,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3467⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3806,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z941,(R (R Z5131 u102 102) u112 112),Z941,Z941⟩,⟨Z1773,Z6486,Z1773,Z1773⟩,Z2662⟩,⟨⟨Z328,(R (R Z4368 u91 91) u127 127),Z328,Z328⟩,⟨Z1119,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1119,Z1119⟩,⟨Z2011,Z6919,Z2011,Z2011⟩,(R Z2881 u64 64)⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4797 u14 14) u78 78) u126 126),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1289,Z5903,Z1289,Z1289⟩,⟨Z2200,Z7205,Z2200,Z2200⟩,(R u46 Z3178 46)⟩,⟨⟨Z730,(R (R (R Z4884 u14 14) u78 78) u112 112),Z730,Z730⟩,⟨Z1509,Z6210,Z1509,Z1509⟩,⟨Z2408,Z7486,Z2408,Z2408⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3874,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z984 4),(R Z5233 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z6574,Z1818,Z1818⟩,(R u53 Z2725 53)⟩,⟨⟨(R u68 Z361 68),Z4674,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1137,(R (R Z5586 u126 126) u127 127),Z1137,Z1137⟩,⟨Z2032,Z6979,Z2032,Z2032⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z583 68),(R (R Z4817 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1331,Z6006,Z1331,Z1331⟩,⟨Z2237,Z7266,Z2237,Z2237⟩,Z3341⟩,⟨⟨Z747,(R Z4920 u127 127),Z747,Z747⟩,⟨Z1571,Z6266,Z1571,Z1571⟩,⟨Z2445,Z7576,Z2445,Z2445⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z792 96),(R (R Z4998 u102 102) u120 120),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6354,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7702,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4010 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u53 Z1041 53),(R Z5338 u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1864 68),Z6682,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2753⟩,⟨⟨(R u65 Z427 65),(R (R Z4752 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1181,(R (R Z5737 u112 112) u127 127),Z1181,Z1181⟩,⟨(R u57 Z2099 57),Z7080,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2999⟩,⟨⟨Z645,(R (R (R Z4852 u14 14) u78 78) u112 112),Z645,Z645⟩,⟨(R (R Z1419 u32 32) u60 60),Z6102,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u46 Z2302 46),Z7348,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z899,(R (R Z5053 u120 120) u127 127),Z899,Z899⟩,⟨Z1729,Z6426,Z1729,Z1729⟩,⟨Z2613,Z7785,Z2613,Z2613⟩⟩,⟨⟨Z302,(R Z4187 u127 127),Z302,Z302⟩,⟨Z1088,(R (R Z5472 u91 91) u127 127),Z1088,Z1088⟩,⟨Z1947,Z6892,Z1947,Z1947⟩,(R u53 Z2817 53)⟩,⟨⟨Z512,(R (R (R Z4777 u14 14) u78 78) u112 112),Z512,Z512⟩,⟨(R Z1231 u120 120),(R (R Z5822 u112 112) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2177,Z7177,Z2177,Z2177⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z715,(R (R Z4870 u14 14) u78 78),Z715,Z715⟩,⟨Z1476,Z6170,Z1476,Z1476⟩,⟨(R u46 Z2356 46),Z7454,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3827,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z956,(R (R Z5189 u120 120) u127 127),Z956,Z956⟩,⟨Z1789,Z6506,Z1789,Z1789⟩,Z2667⟩,⟨⟨Z333,(R (R Z4488 u102 102) u112 112),Z333,Z333⟩,⟨Z1124,(R Z5540 u126 126),Z1124,Z1124⟩,⟨Z2018,Z6929,Z2018,Z2018⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1305,Z5958,Z1305,Z1305⟩,⟨Z2214,Z7224,Z2214,Z2214⟩,(R Z3232 u64 64)⟩,⟨⟨Z734,(R (R Z4889 u14 14) u78 78),Z734,Z734⟩,⟨(R u96 Z1528 96),Z6226,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2412,Z7513,Z2412,Z2412⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z990 4),Z5262,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z6590,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u68 Z371 68),(R Z4706 u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1153,(R (R Z5671 u102 102) u127 127),Z1153,Z1153⟩,⟨Z2047,Z6998,Z2047,Z2047⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z590 68),(R (R Z4821 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1338,Z6034,Z1338,Z1338⟩,⟨Z2241,Z7278,Z2241,Z2241⟩,Z3355⟩,⟨⟨Z752,(R Z4933 u120 120),Z752,Z752⟩,⟨(R u96 Z1581 96),Z6284,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7602,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z757,Z4946,Z757,Z757⟩,⟨(R u96 Z1634 96),Z6304,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2461,Z7643,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z186 1),Z3884,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1008 68),(R (R Z5297 u112 112) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z6618,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2741 117)⟩,⟨⟨Z384,(R (R Z4735 u14 14) u78 78),Z384,Z384⟩,⟨Z1161,(R (R (R Z5704 u102 102) u120 120) u127 127),Z1161,Z1161⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z7038,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,(R u57 Z2952 57)⟩,⟨⟨Z619,(R (R (R Z4839 u14 14) u78 78) u102 102),Z619,Z619⟩,⟨Z1349,Z6054,Z1349,Z1349⟩,⟨(R Z2265 u60 60),Z7296,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z5021,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6374,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2581,Z7735,Z2581,Z2581⟩⟩,⟨⟨Z251,(R (R (R Z4033 u14 14) u78 78) u120 120),Z251,Z251⟩,⟨(R u117 Z1059 117),Z5403,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z6781,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2758 53)⟩,⟨⟨Z440,(R (R Z4759 u14 14) u78 78),Z440,Z440⟩,⟨Z1198,(R (R Z5772 u112 112) u126 126),Z1198,Z1198⟩,⟨(R u121 Z2121 121),Z7119,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4858 u14 14) u78 78) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6122,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2336,Z7428,Z2336,Z2336⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3786,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z914,(R Z5088 u91 91),Z914,Z914⟩,⟨Z1746,Z6454,Z1746,Z1746⟩,⟨Z2646,Z7835,Z2646,Z2646⟩⟩,⟨⟨Z315,(R Z4251 u127 127),Z315,Z315⟩,⟨Z1104,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1104,Z1104⟩,⟨Z1995,Z6906,Z1995,Z1995⟩,(R u53 Z2822 53)⟩,⟨⟨Z523,(R (R Z4785 u14 14) u78 78),Z523,Z523⟩,⟨(R u121 Z1268 121),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2186,Z7191,Z2186,Z2186⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z720,(R (R (R Z4876 u14 14) u78 78) u112 112),Z720,Z720⟩,⟨Z1496,Z6188,Z1496,Z1496⟩,⟨Z2401,Z7462,Z2401,Z2401⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3837,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z969 u91 91),(R Z5207 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1805,Z6534,Z1805,Z1805⟩,(R Z2691 u60 60)⟩,⟨⟨(R u4 Z341 4),(R Z4596 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1129,(R Z5565 u127 127),Z1129,Z1129⟩,⟨Z2024,Z6940,Z2024,Z2024⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1319,Z5978,Z1319,Z1319⟩,⟨Z2224,Z7242,Z2224,Z2224⟩,Z3317⟩,⟨⟨Z740,(R (R (R Z4896 u14 14) u78 78) u126 126),Z740,Z740⟩,⟨Z1564,Z6246,Z1564,Z1564⟩,⟨Z2418,Z7525,Z2418,Z2418⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z779 u14 14) u32 32),(R (R Z4954 u91 91) u102 102),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1638 96),Z6318,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u46 Z2469 46),Z7673,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3987 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1015 68),(R Z5306 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z6642,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u1 Z396 1),(R (R Z4741 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1172,Z5719,Z1172,Z1172⟩,⟨(R (R Z2081 u112 112) u120 120),Z7047,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4843 u14 14) u78 78) u102 102),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1366,Z6070,Z1366,Z1366⟩,⟨(R u124 Z2271 124),Z7304,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z5029 u112 112),Z864,Z864⟩,⟨(R u1 Z1663 1),Z6394,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,Z7751,Z2599,Z2599⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R (R Z4043 u14 14) u78 78) u126 126),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u117 Z1067 117),(R (R Z5417 u126 126) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z6826,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2763 53)⟩,⟨⟨Z482,(R (R Z4763 u14 14) u78 78),Z482,Z482⟩,⟨(R Z1208 u32 32),(R Z5795 u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),Z7131,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3039 121)⟩,⟨⟨Z708,(R (R Z4862 u14 14) u78 78),Z708,Z708⟩,⟨Z1455,Z6138,Z1455,Z1455⟩,⟨(R Z2346 u110 110),Z7438,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3795,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z935,(R Z5113 u126 126),Z935,Z935⟩,⟨Z1762,Z6470,Z1762,Z1762⟩,Z2659⟩,⟨⟨Z322,(R Z4311 u127 127),Z322,Z322⟩,⟨Z1116,(R (R Z5498 u91 91) u127 127),Z1116,Z1116⟩,⟨Z2003,Z6912,Z2003,Z2003⟩,(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z541,(R (R Z4793 u14 14) u78 78),Z541,Z541⟩,⟨(R u121 Z1280 121),(R (R Z5865 u120 120) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z7197,Z2194,Z2194⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z724,(R (R (R Z4881 u14 14) u78 78) u126 126),Z724,Z724⟩,⟨Z1500,Z6198,Z1500,Z1500⟩,⟨Z2405,Z7477,Z2405,Z2405⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z978 4),(R Z5217 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z6558,Z1815,Z1815⟩,(R u124 Z2706 124)⟩,⟨⟨(R u4 Z351 4),(R Z4656 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1134,(R Z5575 u126 126),Z1134,Z1134⟩,⟨Z2028,Z6968,Z2028,Z2028⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1328,Z5994,Z1328,Z1328⟩,⟨Z2233,Z7259,Z2233,Z2233⟩,Z3331⟩,⟨⟨Z744,(R (R (R (R Z4903 u14 14) u78 78) u126 126) u127 127),Z744,Z744⟩,⟨Z1568,Z6254,Z1568,Z1568⟩,⟨Z2438,Z7554,Z2438,Z2438⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z783 u32 32),(R Z4975 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6338,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7691,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4002 u14 14) u78 78) u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),(R Z5317 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),Z6662,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1178,(R Z5725 u112 112),Z1178,Z1178⟩,⟨(R u57 Z2089 57),Z7073,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2980 121)⟩,⟨⟨Z640,(R (R (R (R Z4848 u14 14) u78 78) u102 102) u127 127),Z640,Z640⟩,⟨Z1397,Z6089,Z1397,Z1397⟩,⟨(R u124 Z2284 124),Z7326,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z888,(R Z5046 u127 127),Z888,Z888⟩,⟨(R u65 Z1700 65),Z6414,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z7766,Z2608,Z2608⟩⟩,⟨⟨Z289,(R Z4143 u102 102),Z289,Z289⟩,⟨Z1078,(R (R Z5430 u91 91) u127 127),Z1078,Z1078⟩,⟨Z1937,Z6850,Z1937,Z1937⟩,(R u53 Z2808 53)⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4769 u14 14) u78 78) u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1216 96),(R (R Z5812 u120 120) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2151,Z7142,Z2151,Z2151⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z712,(R (R (R Z4867 u14 14) u78 78) u127 127),Z712,Z712⟩,⟨Z1471,Z6158,Z1471,Z1471⟩,⟨(R u46 Z2351 46),Z7448,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3809,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z942,(R (R Z5136 u102 102) u126 126),Z942,Z942⟩,⟨Z1782,Z6494,Z1782,Z1782⟩,Z2663⟩,⟨⟨Z329,(R Z4407 u120 120),Z329,Z329⟩,⟨Z1121,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1121,Z1121⟩,⟨Z2012,Z6920,Z2012,Z2012⟩,(R Z2883 u64 64)⟩,⟨⟨Z546,(R (R (R Z4798 u14 14) u78 78) u127 127),Z546,Z546⟩,⟨Z1299,Z5923,Z1299,Z1299⟩,⟨Z2207,Z7212,Z2207,Z2207⟩,(R Z3180 u64 64)⟩,⟨⟨Z731,(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),Z731,Z731⟩,⟨Z1518,Z6214,Z1518,Z1518⟩,⟨Z2409,Z7501,Z2409,Z2409⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3875,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z986 4),(R Z5234 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z6577,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u68 Z365 68),Z4676,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1138,(R (R Z5656 u102 102) u112 112),Z1138,Z1138⟩,⟨Z2033,Z6983,Z2033,Z2033⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z4818 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1335,Z6010,Z1335,Z1335⟩,⟨Z2238,Z7269,Z2238,Z2238⟩,Z3351⟩,⟨⟨Z748,Z4921,Z748,Z748⟩,⟨Z1572,Z6270,Z1572,Z1572⟩,⟨(R (R Z2448 u112 112) u127 127),Z7586,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R Z5000 u102 102) u126 126),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u96 Z1646 96),Z6358,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7706,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z225,(R (R (R Z4021 u14 14) u78 78) u112 112),Z225,Z225⟩,⟨(R u53 Z1043 53),(R Z5339 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1871,Z6702,Z1871,Z1871⟩,(R u53 Z2754 53)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5753,Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z7086,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z646 u78 78),(R (R Z4853 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6106,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u46 Z2304 46),Z7367,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z901,(R Z5058 u91 91),Z901,Z901⟩,⟨Z1734,Z6430,Z1734,Z1734⟩,⟨Z2623,Z7788,Z2623,Z2623⟩⟩,⟨⟨Z303,(R Z4193 u91 91),Z303,Z303⟩,⟨Z1090,(R Z5476 u91 91),Z1090,Z1090⟩,⟨Z1977,Z6898,Z1977,Z1977⟩,(R u53 Z2818 53)⟩,⟨⟨Z514,(R (R (R Z4780 u14 14) u78 78) u120 120),Z514,Z514⟩,⟨Z1235,Z5823,Z1235,Z1235⟩,⟨Z2178,Z7178,Z2178,Z2178⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z716,(R (R Z4871 u14 14) u78 78),Z716,Z716⟩,⟨Z1479,Z6174,Z1479,Z1479⟩,⟨(R u46 Z2359 46),Z7455,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3828,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z964 u91 91),(R (R Z5192 u126 126) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1790,Z6510,Z1790,Z1790⟩,Z2669⟩,⟨⟨Z334,(R (R Z4499 u102 102) u120 120),Z334,Z334⟩,⟨Z1125,(R Z5549 u126 126),Z1125,Z1125⟩,⟨Z2020,Z6934,Z2020,Z2020⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1310,Z5962,Z1310,Z1310⟩,⟨Z2216,Z7229,Z2216,Z2216⟩,(R Z3233 u64 64)⟩,⟨⟨Z735,(R (R (R Z4890 u14 14) u78 78) u120 120),Z735,Z735⟩,⟨Z1531,Z6234,Z1531,Z1531⟩,⟨Z2413,Z7516,Z2413,Z2413⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z999 68),Z5263,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z6594,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u68 Z372 68),(R Z4708 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1155,(R (R Z5685 u102 102) u126 126),Z1155,Z1155⟩,⟨Z2052,Z7003,Z2052,Z2052⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1339,Z6038,Z1339,Z1339⟩,⟨Z2242,Z7280,Z2242,Z2242⟩,Z3357⟩,⟨⟨Z753,(R Z4935 u126 126),Z753,Z753⟩,⟨(R u96 Z1582 96),Z6286,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u46 Z2455 46),Z7618,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,(R Z4950 u126 126),Z758,Z758⟩,⟨(R u96 Z1635 96),Z6306,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2463,Z7649,Z2463,Z2463⟩⟩,⟨⟨(R u1 Z192 1),Z3885,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u68 Z1010 68),Z5298,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z6622,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2742 117)⟩,⟨⟨Z387,(R (R (R Z4736 u14 14) u78 78) u91 91),Z387,Z387⟩,⟨Z1163,(R (R (R Z5707 u102 102) u126 126) u127 127),Z1163,Z1163⟩,⟨(R (R Z2078 u102 102) u112 112),Z7039,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4840 u14 14) u78 78) u102 102),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1358,Z6058,Z1358,Z1358⟩,⟨(R Z2266 u60 60),Z7297,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z5022 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6378,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2582,Z7736,Z2582,Z2582⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4035 u14 14) u78 78) u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 Z1062 117),(R Z5407 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),Z6787,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z461 u14 14),(R (R Z4760 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1203 u32 32),(R Z5777 u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),Z7122,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3015 57)⟩,⟨⟨Z705,(R (R Z4859 u14 14) u78 78),Z705,Z705⟩,⟨Z1447,Z6126,Z1447,Z1447⟩,⟨(R Z2342 u110 110),Z7429,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3787,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z915,(R Z5092 u91 91),Z915,Z915⟩,⟨Z1752,Z6458,Z1752,Z1752⟩,⟨Z2648,Z7840,Z2648,Z2648⟩⟩,⟨⟨Z316,(R Z4252 u127 127),Z316,Z316⟩,⟨Z1113,(R Z5494 u91 91),Z1113,Z1113⟩,⟨Z1998,Z6907,Z1998,Z1998⟩,(R u117 Z2844 117)⟩,⟨⟨Z526,(R (R (R Z4787 u14 14) u78 78) u102 102),Z526,Z526⟩,⟨(R u121 Z1270 121),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2187 u110 110),Z7192,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z721,(R (R Z4877 u14 14) u78 78),Z721,Z721⟩,⟨Z1497,Z6190,Z1497,Z1497⟩,⟨Z2402,Z7468,Z2402,Z2402⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3839,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z970,(R Z5208 u91 91),Z970,Z970⟩,⟨Z1808,Z6538,Z1808,Z1808⟩,(R u124 Z2694 124)⟩,⟨⟨(R u4 Z345 4),Z4602,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1130,(R (R Z5568 u112 112) u120 120),Z1130,Z1130⟩,⟨Z2025,Z6941,Z2025,Z2025⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1320,Z5982,Z1320,Z1320⟩,⟨Z2225,Z7245,Z2225,Z2225⟩,Z3319⟩,⟨⟨Z741,(R (R (R Z4897 u14 14) u78 78) u127 127),Z741,Z741⟩,⟨Z1565,Z6248,Z1565,Z1565⟩,⟨Z2419,Z7528,Z2419,Z2419⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z780 u14 14),(R Z4960 u91 91),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6322,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2472,Z7675,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1016 68),(R (R Z5308 u120 120) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z6646,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z4742 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1174,Z5720,Z1174,Z1174⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z7050,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z637,(R (R (R Z4844 u14 14) u78 78) u102 102),Z637,Z637⟩,⟨Z1367,Z6074,Z1367,Z1367⟩,⟨(R u124 Z2276 124),Z7305,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,Z5030,Z882,Z882⟩,⟨(R u65 Z1689 65),Z6402,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z7754,Z2602,Z2602⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R (R Z4044 u14 14) u78 78) u126 126),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u117 Z1069 117),(R Z5421 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),Z6831,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2786 117)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1209,(R (R Z5798 u112 112) u120 120),Z1209,Z1209⟩,⟨Z2136,Z7134,Z2136,Z2136⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z709,(R (R Z4863 u14 14) u78 78),Z709,Z709⟩,⟨Z1459,Z6142,Z1459,Z1459⟩,⟨Z2347,Z7441,Z2347,Z2347⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z938,(R Z5114 u127 127),Z938,Z938⟩,⟨(R Z1763 u102 102),Z6474,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2660⟩,⟨⟨Z323,(R (R Z4344 u91 91) u112 112),Z323,Z323⟩,⟨Z1117,(R (R Z5502 u91 91) u127 127),Z1117,Z1117⟩,⟨Z2008,Z6914,Z2008,Z2008⟩,Z2878⟩,⟨⟨(R Z543 u91 91),(R (R Z4794 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1282 u91 91),(R (R Z5868 u126 126) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2196,Z7200,Z2196,Z2196⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z725,(R (R (R Z4882 u14 14) u78 78) u127 127),Z725,Z725⟩,⟨Z1505,Z6202,Z1505,Z1505⟩,⟨Z2406,Z7480,Z2406,Z2406⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z980 4),(R Z5228 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,Z6562,Z1816,Z1816⟩,(R Z2715 u120 120)⟩,⟨⟨(R u4 Z352 4),(R (R Z4657 u112 112) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1135,(R Z5576 u127 127),Z1135,Z1135⟩,⟨Z2029,Z6973,Z2029,Z2029⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4814 u14 14) u78 78) u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1329,Z5998,Z1329,Z1329⟩,⟨Z2235,Z7260,Z2235,Z2235⟩,Z3337⟩,⟨⟨Z745,Z4905,Z745,Z745⟩,⟨Z1569,Z6258,Z1569,Z1569⟩,⟨Z2440,Z7567,Z2440,Z2440⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R Z4977 u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1643 96),Z6342,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7694,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4004 u14 14) u78 78) u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1032 53),(R (R Z5326 u91 91) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),Z6666,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4749 u14 14) u78 78) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1179,(R Z5731 u127 127),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z7076,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2981 121)⟩,⟨⟨Z641,(R (R Z4849 u14 14) u78 78),Z641,Z641⟩,⟨(R Z1415 u32 32),Z6090,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2290 u112 112),Z7334,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z895,(R Z5050 u127 127),Z895,Z895⟩,⟨Z1706,Z6418,Z1706,Z1706⟩,⟨Z2610,Z7782,Z2610,Z2610⟩⟩,⟨⟨Z291,Z4171,Z291,Z291⟩,⟨Z1079,(R (R (R Z5452 u91 91) u102 102) u126 126),Z1079,Z1079⟩,⟨(R u46 Z1939 46),Z6884,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u53 Z2809 53)⟩,⟨⟨Z493,(R (R (R Z4772 u14 14) u78 78) u102 102),Z493,Z493⟩,⟨(R u96 Z1219 96),(R Z5817 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u46 Z2154 46),Z7173,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z713,(R (R Z4868 u14 14) u78 78),Z713,Z713⟩,⟨Z1472,Z6160,Z1472,Z1472⟩,⟨(R u46 Z2353 46),Z7450,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3823,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z944,(R Z5182 u127 127),Z944,Z944⟩,⟨Z1787,Z6498,Z1787,Z1787⟩,Z2665⟩,⟨⟨Z330,(R Z4482 u102 102),Z330,Z330⟩,⟨Z1122,(R (R Z5530 u102 102) u126 126),Z1122,Z1122⟩,⟨Z2014,Z6922,Z2014,Z2014⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1300,Z5947,Z1300,Z1300⟩,⟨Z2210,Z7220,Z2210,Z2210⟩,Z3230⟩,⟨⟨Z732,(R (R (R (R Z4887 u14 14) u78 78) u112 112) u126 126),Z732,Z732⟩,⟨(R (R Z1526 u14 14) u32 32),Z6222,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2410,Z7509,Z2410,Z2410⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3876,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z987 4),(R (R Z5257 u102 102) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z6578,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u68 Z366 68),(R Z4679 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1146,(R (R Z5665 u102 102) u112 112),Z1146,Z1146⟩,⟨Z2038,Z6989,Z2038,Z2038⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1336,Z6018,Z1336,Z1336⟩,⟨Z2239,Z7272,Z2239,Z2239⟩,Z3352⟩,⟨⟨Z749,Z4923,Z749,Z749⟩,⟨Z1573,Z6274,Z1573,Z1573⟩,⟨(R (R Z2450 u112 112) u127 127),Z7588,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z5003,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6362,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7720,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z228,(R (R (R Z4023 u14 14) u78 78) u112 112),Z228,Z228⟩,⟨(R u117 Z1053 117),(R Z5353 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),Z6751,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u65 Z430 65),(R (R Z4754 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,Z5762,Z1186,Z1186⟩,⟨(R u121 Z2115 121),Z7087,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z647 u78 78),(R (R Z4854 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 Z1431 96),Z6110,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2310,Z7417,Z2310,Z2310⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3776,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z908,Z5059,Z908,Z908⟩,⟨Z1736,Z6438,Z1736,Z1736⟩,⟨Z2634,Z7794,Z2634,Z2634⟩⟩,⟨⟨Z304,(R Z4228 u112 112),Z304,Z304⟩,⟨Z1093,(R (R Z5480 u91 91) u127 127),Z1093,Z1093⟩,⟨Z1982,Z6901,Z1982,Z1982⟩,(R u53 Z2819 53)⟩,⟨⟨Z515,(R (R (R Z4782 u14 14) u78 78) u126 126),Z515,Z515⟩,⟨(R u57 Z1239 57),(R (R Z5837 u126 126) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u110 110),Z7179,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z717,(R (R (R Z4872 u14 14) u78 78) u120 120),Z717,Z717⟩,⟨Z1485,Z6178,Z1485,Z1485⟩,⟨(R u46 Z2360 46),Z7456,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3829,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z966,(R Z5193 u91 91),Z966,Z966⟩,⟨Z1799,Z6514,Z1799,Z1799⟩,Z2672⟩,⟨⟨(R u4 Z335 4),(R Z4528 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1126,(R Z5550 u127 127),Z1126,Z1126⟩,⟨Z2021,Z6935,Z2021,Z2021⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1313,Z5966,Z1313,Z1313⟩,⟨Z2220,Z7235,Z2220,Z2220⟩,(R Z3234 u64 64)⟩,⟨⟨Z736,(R (R (R Z4892 u14 14) u78 78) u126 126),Z736,Z736⟩,⟨(R u96 Z1537 96),Z6236,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2414,Z7517,Z2414,Z2414⟩,Z3566⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,⟨(R u68 Z1002 68),(R Z5264 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z6602,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u68 Z373 68),(R (R Z4719 u120 120) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1156,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1156,Z1156⟩,⟨Z2053,Z7004,Z2053,Z2053⟩,(R u121 Z2944 121)⟩,⟨⟨Z595,(R (R (R Z4824 u14 14) u78 78) u126 126),Z595,Z595⟩,⟨Z1340,Z6042,Z1340,Z1340⟩,⟨Z2243,Z7281,Z2243,Z2243⟩,Z3359⟩,⟨⟨Z754,(R Z4936 u127 127),Z754,Z754⟩,⟨(R u96 Z1587 96),Z6294,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u46 Z2456 46),Z7620,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z765,(R Z4951 u127 127),Z765,Z765⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6310,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u46 Z2465 46),Z7654,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u1 Z193 1),Z3886,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u68 Z1012 68),(R Z5302 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z6630,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4737 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1165,Z5717,Z1165,Z1165⟩,⟨(R (R Z2079 u102 102) u120 120),Z7042,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4841 u14 14) u78 78) u102 102),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1363,Z6062,Z1363,Z1363⟩,⟨(R Z2267 u60 60),Z7298,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z5023,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6382,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2585,Z7738,Z2585,Z2585⟩⟩,⟨⟨Z257,(R (R (R Z4041 u14 14) u78 78) u126 126),Z257,Z257⟩,⟨(R u117 Z1064 117),(R Z5411 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),Z6803,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4761 u14 14) u78 78) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1205,(R (R Z5788 u126 126) u127 127),Z1205,Z1205⟩,⟨(R u121 Z2125 121),Z7126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z706,(R (R Z4860 u14 14) u78 78),Z706,Z706⟩,⟨Z1450,Z6130,Z1450,Z1450⟩,⟨(R Z2344 u110 110),Z7431,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3789,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z916,(R (R Z5101 u91 91) u127 127),Z916,Z916⟩,⟨(R Z1760 u102 102),Z6462,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2649⟩,⟨⟨Z317,(R Z4309 u127 127),Z317,Z317⟩,⟨Z1114,(R (R Z5495 u91 91) u120 120),Z1114,Z1114⟩,⟨Z2001,Z6908,Z2001,Z2001⟩,(R u117 Z2845 117)⟩,⟨⟨Z532,(R (R Z4789 u14 14) u78 78),Z532,Z532⟩,⟨(R u121 Z1271 121),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2188 u110 110),Z7193,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z722,(R (R Z4878 u14 14) u78 78),Z722,Z722⟩,⟨Z1498,Z6192,Z1498,Z1498⟩,⟨Z2403,Z7474,Z2403,Z2403⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z973 4),(R (R Z5210 u91 91) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,Z6542,Z1813,Z1813⟩,(R u124 Z2700 124)⟩,⟨⟨(R u4 Z346 4),(R Z4607 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1131,(R (R Z5571 u112 112) u127 127),Z1131,Z1131⟩,⟨Z2026,Z6943,Z2026,Z2026⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1322,Z5986,Z1322,Z1322⟩,⟨Z2226,Z7248,Z2226,Z2226⟩,Z3323⟩,⟨⟨Z742,(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),Z742,Z742⟩,⟨Z1566,Z6250,Z1566,Z1566⟩,⟨Z2420,Z7533,Z2420,Z2420⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z781 u14 14) u32 32),(R (R Z4965 u91 91) u127 127),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u96 Z1640 96),Z6326,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2507,Z7685,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3994 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1018,(R (R Z5309 u120 120) u127 127),Z1018,Z1018⟩,⟨(R u68 Z1857 68),Z6653,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u65 Z415 65),(R (R Z4743 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1176,(R Z5721 u120 120),Z1176,Z1176⟩,⟨Z2083,Z7062,Z2083,Z2083⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z638,(R (R (R (R Z4845 u14 14) u78 78) u102 102) u120 120),Z638,Z638⟩,⟨Z1394,Z6078,Z1394,Z1394⟩,⟨(R u124 Z2278 124),Z7320,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3388⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,(R (R Z5041 u112 112) u127 127),Z885,Z885⟩,⟨(R u65 Z1692 65),Z6406,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z7756,Z2605,Z2605⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R (R Z4048 u14 14) u78 78) u127 127),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1076,(R (R Z5424 u91 91) u112 112),Z1076,Z1076⟩,⟨Z1928,Z6833,Z1928,Z1928⟩,(R (R (R Z2805 u102 102) u120 120) u126 126)⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4766 u14 14) u78 78) u126 126),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1210 96),(R (R Z5801 u112 112) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2145,Z7139,Z2145,Z2145⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z710,(R (R (R Z4864 u14 14) u78 78) u120 120),Z710,Z710⟩,⟨Z1469,Z6146,Z1469,Z1469⟩,⟨(R u46 Z2349 46),Z7444,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z940,(R Z5130 u102 102),Z940,Z940⟩,⟨Z1765,Z6482,Z1765,Z1765⟩,Z2661⟩,⟨⟨Z327,(R (R Z4355 u91 91) u120 120),Z327,Z327⟩,⟨Z1118,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1118,Z1118⟩,⟨Z2010,Z6917,Z2010,Z2010⟩,(R Z2880 u64 64)⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4795 u14 14) u78 78) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1288,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1288,Z1288⟩,⟨Z2198,Z7204,Z2198,Z2198⟩,(R u46 Z3177 46)⟩,⟨⟨Z728,(R (R (R Z4883 u14 14) u78 78) u112 112),Z728,Z728⟩,⟨Z1507,Z6206,Z1507,Z1507⟩,⟨Z2407,Z7481,Z2407,Z2407⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3873,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z982 4),(R Z5231 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,Z6570,Z1817,Z1817⟩,(R u53 Z2721 53)⟩,⟨⟨(R u4 Z353 4),(R (R Z4672 u112 112) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1136,(R (R Z5583 u120 120) u127 127),Z1136,Z1136⟩,⟨Z2030,Z6976,Z2030,Z2030⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z581 68),(R (R Z4816 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1330,Z6002,Z1330,Z1330⟩,⟨Z2236,Z7262,Z2236,Z2236⟩,Z3339⟩,⟨⟨Z746,(R Z4919 u126 126),Z746,Z746⟩,⟨Z1570,Z6262,Z1570,Z1570⟩,⟨Z2442,Z7575,Z2442,Z2442⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z790 96),(R Z4978 u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1644 96),Z6350,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7699,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4008 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1038 53),Z5330,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),Z6678,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2752 117)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4750 u14 14) u78 78) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1180,(R (R Z5734 u112 112) u120 120),Z1180,Z1180⟩,⟨(R u57 Z2097 57),Z7079,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2982 121)⟩,⟨⟨Z644,(R (R Z4851 u14 14) u78 78),Z644,Z644⟩,⟨(R Z1418 u60 60),Z6094,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2299 46),Z7337,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z897,(R (R Z5052 u120 120) u126 126),Z897,Z897⟩,⟨Z1712,Z6422,Z1712,Z1712⟩,⟨Z2611,Z7784,Z2611,Z2611⟩⟩,⟨⟨Z301,(R Z4175 u120 120),Z301,Z301⟩,⟨Z1087,(R (R (R Z5453 u91 91) u102 102) u127 127),Z1087,Z1087⟩,⟨(R u46 Z1942 46),Z6886,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u53 Z2810 53)⟩,⟨⟨Z503,(R (R Z4775 u14 14) u78 78),Z503,Z503⟩,⟨(R u96 Z1222 96),(R (R Z5821 u112 112) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2166,Z7176,Z2166,Z2166⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z714,(R (R (R Z4869 u14 14) u78 78) u112 112),Z714,Z714⟩,⟨Z1473,Z6162,Z1473,Z1473⟩,⟨(R u46 Z2354 46),Z7453,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3826,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z950,(R Z5186 u127 127),Z950,Z950⟩,⟨Z1788,Z6502,Z1788,Z1788⟩,Z2666⟩,⟨⟨Z332,(R (R Z4486 u102 102) u112 112),Z332,Z332⟩,⟨Z1123,(R (R Z5531 u102 102) u127 127),Z1123,Z1123⟩,⟨Z2016,Z6923,Z2016,Z2016⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,Z5954,Z1302,Z1302⟩,⟨Z2212,Z7221,Z2212,Z2212⟩,Z3231⟩,⟨⟨Z733,(R (R (R (R Z4888 u14 14) u78 78) u112 112) u127 127),Z733,Z733⟩,⟨(R u96 Z1527 96),Z6224,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2411,Z7510,Z2411,Z2411⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3877,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z989 4),(R Z5261 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z6582,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u68 Z367 68),(R Z4695 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1151,(R (R Z5670 u102 102) u126 126),Z1151,Z1151⟩,⟨Z2044,Z6992,Z2044,Z2044⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z589 68),(R (R Z4820 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1337,Z6022,Z1337,Z1337⟩,⟨Z2240,Z7275,Z2240,Z2240⟩,Z3353⟩,⟨⟨Z751,(R Z4925 u102 102),Z751,Z751⟩,⟨(R Z1574 u32 32),Z6282,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7600,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z5005 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6366,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2576,Z7730,Z2576,Z2576⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4024 u14 14) u78 78) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1056 117),(R Z5375 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1877 53),Z6758,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2756 53)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4756 u14 14) u78 78) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1189,(R Z5766 u126 126),Z1189,Z1189⟩,⟨(R u121 Z2117 121),Z7089,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z648 u78 78),(R (R (R Z4855 u14 14) u78 78) u120 120),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6114,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2321,Z7418,Z2321,Z2321⟩,Z3424⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,⟨Z911,(R Z5072 u127 127),Z911,Z911⟩,⟨Z1738,Z6442,Z1738,Z1738⟩,⟨Z2635,Z7797,Z2635,Z2635⟩⟩,⟨⟨Z306,(R Z4239 u120 120),Z306,Z306⟩,⟨Z1098,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1098,Z1098⟩,⟨Z1984,Z6902,Z1984,Z1984⟩,(R u53 Z2820 53)⟩,⟨⟨Z517,(R (R (R Z4783 u14 14) u78 78) u127 127),Z517,Z517⟩,⟨(R u57 Z1242 57),(R (R Z5841 u112 112) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2184 u110 110),Z7182,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u124 Z3098 124)⟩,⟨⟨Z718,(R (R (R Z4874 u14 14) u78 78) u126 126),Z718,Z718⟩,⟨Z1487,Z6182,Z1487,Z1487⟩,⟨(R u46 Z2362 46),Z7458,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z967 u91 91),Z5194,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1802,Z6522,Z1802,Z1802⟩,Z2678⟩,⟨⟨(R u4 Z339 4),(R Z4539 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1127,(R Z5557 u126 126),Z1127,Z1127⟩,⟨Z2022,Z6936,Z2022,Z2022⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4805 u14 14) u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1316,Z5970,Z1316,Z1316⟩,⟨Z2221,Z7238,Z2221,Z2221⟩,(R Z3235 u64 64)⟩,⟨⟨Z737,(R (R (R Z4893 u14 14) u78 78) u127 127),Z737,Z737⟩,⟨(R (R Z1551 u78 78) u126 126),Z6238,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2415,Z7520,Z2415,Z2415⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1004 68),(R Z5267 u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z6606,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u68 Z378 68),(R (R Z4733 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1158,(R (R (R Z5692 u102 102) u112 112) u127 127),Z1158,Z1158⟩,⟨Z2055,Z7006,Z2055,Z2055⟩,(R u121 Z2945 121)⟩,⟨⟨Z599,(R (R (R Z4825 u14 14) u78 78) u127 127),Z599,Z599⟩,⟨Z1346,Z6046,Z1346,Z1346⟩,⟨(R Z2263 u60 60),Z7290,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3373⟩,⟨⟨Z755,(R Z4937 u91 91),Z755,Z755⟩,⟨Z1593,Z6298,Z1593,Z1593⟩,⟨(R u46 Z2458 46),Z7640,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25026 ok25026)
