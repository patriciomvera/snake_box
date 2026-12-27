import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32087 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277083) (lf 127555160834096) (lf 90117)) (node (lf 10805829777) (lf 1117010364392734806) (lf 10805829777) (lf 10805829777)) (node (lf 13758980291) (lf 1035945568885194836) (lf 13758980291) (lf 13758980291)) (node (lf 134705812644037) (lf 15235514460) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1384601) (lf 3244369) (lf 1384601) (lf 1384601)) (node (lf 11342766245) (lf 117658348077140) (lf 11342766245) (lf 11342766245)) (node (lf 16174948553) (lf 9372026979807314968678) (lf 16174948553) (lf 16174948553)) (node (lf 811051) (lf 8117288046444081840142) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 3506547) (lf 1204243) (lf 1204243)) (node (lf 16174686377) (lf 95663149203502) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061472918) (lf 1044959918186889238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085497268139327664) (lf 84672461881366) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1270064576834265106) (lf 136347495333895) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 104465954111648) (lf 475190) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101321431) (lf 1022425978875985968) (lf 15101321431) (lf 15101321431)) (node (lf 1121531563521802424) (lf 104464342564896) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1335431) (lf 3440941) (lf 7969930293024530235454) (lf 1335431)) (node (lf 11476983971) (lf 15301910628) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301387) (lf 1144040757645852756) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266394310) (lf 8117234002149041668108) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476787339) (lf 3277145) (lf 11476787339) (lf 11476787339)) (node (lf 11745452195) (lf 1144034162723766362) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 1022413881831981068) (lf 6107586579) (lf 6107586579)) (node (lf 1663147) (lf 7305793436785970806798) (lf 1663147) (lf 1663147))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 117659421818926) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043033) (lf 1022407286104293408) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023635) (lf 8117396137233185439766) (lf 2023635) (lf 2023635))) (node (node (lf 14832328845) (lf 1089590) (lf 14832328845) (lf 14832328845)) (node (lf 97926681079912863791333380) (lf 15435874358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1022435875017654328) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 127554087092256) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1613957) (lf 3424567) (lf 120959433146436) (lf 1613957)) (node (lf 1026913085091496068) (lf 17046741118) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027415695) (lf 131955757547606) (lf 14027415695) (lf 14027415695)) (node (lf 66528037642281) (lf 8560027917512914272268) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1215980696489771014) (lf 3473761) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 91277957943850287122169894) (lf 11677319212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327672045589) (lf 1022413881966198798) (lf 64327672045589) (lf 64327672045589)) (node (lf 7584210991) (lf 84672327663636) (lf 7584210991) (lf 7584210991))) (node (node (lf 118208171532435) (lf 123155906617440) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511308765289750265880) (lf 442420) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825607806998102042) (lf 16845635616) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523817079) (lf 108861986488346) (lf 8523817079) (lf 8523817079))) (node (node (lf 122606352326811) (lf 1008918475777507404) (lf 122606352326811) (lf 122606352326811)) (node (lf 14430036163) (lf 1144037459110920250) (lf 14430036163) (lf 14430036163)) (node (lf 123710025212113) (lf 1022425980218163268) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178761) (lf 8560280132286187012132) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598033) (lf 3178821) (lf 127558113624156) (lf 598033)) (node (lf 783718705347707014) (lf 10603888692) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1712209) (lf 9371972933313251541088) (lf 1712209) (lf 1712209)) (node (lf 136904835899561) (lf 108861046964236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473613) (lf 3391851) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 981902372551442476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151126) (lf 1022438071625023508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722499121) (lf 7969822183543728963604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5973155865) (lf 95666571788334) (lf 5973155865) (lf 5973155865)) (node (lf 1432213954964668462) (lf 1035953265466703924) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123709890977997) (lf 1022413883576811558) (lf 123709890977997) (lf 123709890977997)) (node (lf 2039929) (lf 7231916398394055458848) (lf 2039929) (lf 2039929))) (node (node (lf 122608365592719) (lf 126452897726548) (lf 122608365592719) (lf 122608365592719)) (node (lf 13490512069) (lf 8486466156383682871372) (lf 13490512069) (lf 13490512069)) (node (lf 827491) (lf 13959454800) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 101166881374256) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286727) (lf 3277089) (lf 8117450199120411656248) (lf 286727)) (node (lf 15100813465) (lf 14630838362) (lf 15100813465) (lf 15100813465)) (node (lf 1794251) (lf 1026943867054456916) (lf 1794251) (lf 1794251)) (node (lf 9003074085041039229092) (lf 16846143582) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1138699) (lf 3391829) (lf 1138699) (lf 1138699)) (node (lf 11879653541) (lf 136350046027860) (lf 11879653541) (lf 11879653541)) (node (lf 123709085556937) (lf 136355548954736) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941731) (lf 90169483231246) (lf 1941731) (lf 1941731))) (node (node (lf 5570207763) (lf 3408249) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 1080959575597170734) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 1022407285701640218) (lf 66526426882133) (lf 66526426882133)) (node (lf 974899) (lf 7010483406417541988374) (lf 974899) (lf 974899))) (node (node (lf 14698143899) (lf 1105972) (lf 14698143899) (lf 14698143899)) (node (lf 5570650179) (lf 123151745450038) (lf 5570650179) (lf 5570650179)) (node (lf 140202833862815) (lf 1022438073504071728) (lf 140202833862815) (lf 140202833862815)) (node (lf 2056315) (lf 8560172043696106668064) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 3359023) (lf 8117540274411494113342) (lf 1597579)) (node (lf 1351717) (lf 1117019160485757030) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1144050653250650196) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 82472767504396) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532859376786292772) (lf 1035953269224816740) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 1022431474018287628) (lf 14698569923) (lf 14698569923)) (node (lf 7584194637) (lf 8560181040999756775438) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182981044251920580612) (lf 10604290100) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855654) (lf 8486529190285791756334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 1022424878290599968) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056371) (lf 108861718052886) (lf 2056371) (lf 2056371))) (node (node (lf 14832378005) (lf 8926167098) (lf 14832378005) (lf 14832378005)) (node (lf 8412634141899923931268) (lf 1144050653250650166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690018385) (lf 1044959920468590648) (lf 53332690018385) (lf 53332690018385)) (node (lf 1148555360443678910) (lf 6789194542823244169252) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 319495) (lf 3277113) (lf 118760544075846) (lf 319495)) (node (lf 1368103) (lf 1294380) (lf 1368103) (lf 1368103)) (node (lf 14966988943) (lf 8855446081551400173658) (lf 14966988943) (lf 14966988943)) (node (lf 108807751488355205353373736) (lf 7305703363693911605260) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10671497359) (lf 3391845) (lf 10671497359) (lf 10671497359)) (node (lf 97318524510375) (lf 123151745187884) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761367) (lf 1022435872199081998) (lf 1761367) (lf 1761367)) (node (lf 16175194343) (lf 7969714097152671875092) (lf 16175194343) (lf 16175194343))) (node (node (lf 963857191877664902) (lf 1294469) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 136351858360472) (lf 13690830900) (lf 136351858360472) (lf 136351858360472)) (node (lf 9224371956933029675210) (lf 1022418281489170468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800679) (lf 122056126218266) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014166282383) (lf 13690830853) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486466154191170060422) (lf 15435874362) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025113761) (lf 1022431477910601798) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293449) (lf 8560081975002093977638) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 10603675702) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418129) (lf 131956428636256) (lf 62127843418129) (lf 62127843418129)) (node (lf 9150666052579048063144) (lf 122055186694156) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5436219409) (lf 3285391) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688749) (lf 1144034160575987756) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653084887) (lf 1022401787874983958) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577312605488510795824) (lf 7969849205141493235732) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877015) (lf 1035923580733145134) (lf 14563877015) (lf 14563877015)) (node (lf 140200551768223) (lf 1144039658134208564) (lf 140200551768223) (lf 140200551768223)) (node (lf 123160135155916) (lf 1022424878693253158) (lf 123160135155916) (lf 123160135155916)) (node (lf 13872496543863466164280) (lf 8117360113933724549152) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8191210140627843104910) (lf 688133) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399365) (lf 8486529206778466173004) (lf 14027399365) (lf 14027399365)) (node (lf 1876195) (lf 990910671921840216) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 8560172052492199690288) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 8560280143281303289912) (lf 548875)) (node (lf 15100813465) (lf 15033475168) (lf 15100813465) (lf 15100813465)) (node (lf 42336231399437) (lf 1035953265466703956) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892455) (lf 6493893502061884063756) (lf 1892455) (lf 1892455))) (node (node (lf 5033287691) (lf 3359063) (lf 5033287691) (lf 5033287691)) (node (lf 15637815465) (lf 1008923974879150166) (lf 15637815465) (lf 15637815465)) (node (lf 132506252353737) (lf 2056291) (lf 132506252353737) (lf 132506252353737)) (node (lf 1958115) (lf 7231916388498450808846) (lf 1958115) (lf 1958115))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 1008901980485533742) (lf 3959840787) (lf 3959840787)) (node (lf 103971162662587912732344344) (lf 1022425977399590938) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 111830139851395718072385586) (lf 90170020102166) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797013) (lf 119855827861558) (lf 10805797013) (lf 10805797013)) (node (lf 14161584323) (lf 1117010363385823286) (lf 14161584323) (lf 14161584323)) (node (lf 17114587355) (lf 11811971120) (lf 17114587355) (lf 17114587355)) (node (lf 2089211) (lf 8560181050895361425440) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 120959030493246) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 16107217008) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793800333) (lf 8412724221582542372950) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454243913) (lf 6493974566855176880140) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797105876965343236) (lf 3342685) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189349391) (lf 1117019162029260902) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972369429) (lf 1044959917515800588) (lf 48933972369429) (lf 48933972369429)) (node (lf 7315497005) (lf 120955809267726) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447000599) (lf 112160790339660) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813353) (lf 126455514972206) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454455960) (lf 990879885596262432) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2007157) (lf 127553416003606) (lf 2007157) (lf 2007157))) (node (node (lf 1220749) (lf 125353251864634) (lf 1220749) (lf 1220749)) (node (lf 1630279) (lf 688186) (lf 1630279) (lf 1630279)) (node (lf 53332555800609) (lf 972881979761164350) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162371) (lf 8117396144929766834212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3440955) (lf 118761215164496) (lf 1368199)) (node (lf 56628540203047) (lf 95668115505198) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966939791) (lf 9371972930014716657754) (lf 14966939791) (lf 14966939791)) (node (lf 136905372803303) (lf 7010591487311040937996) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745353871) (lf 3359079) (lf 11745353871) (lf 11745353871)) (node (lf 131403519221903) (lf 442412) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232775720983) (lf 1022401787740766228) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718439) (lf 7231862348601457147924) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 139648581034110) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957909018) (lf 1008923970718318644) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956382669815962) (lf 1022425978070679588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986798647) (lf 8117306070738196004896) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014032031895) (lf 117656804573268) (lf 105014032031895) (lf 105014032031895)) (node (lf 5973286983) (lf 17046683706) (lf 5973286983) (lf 5973286983)) (node (lf 123709622460577) (lf 1044959921408114758) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244301) (lf 101166210285606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3260743) (lf 1646727) (lf 1646727)) (node (lf 3825541159) (lf 1294390) (lf 3825541159) (lf 3825541159)) (node (lf 12396716465226405969936) (lf 126459138850916) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9150666052578913616040) (lf 6124994650483552600078) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14026940559) (lf 3457393) (lf 14026940559) (lf 14026940559)) (node (lf 62125695672337) (lf 15435874348) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 1022413882503069718) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856689) (lf 107762072190996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563942553) (lf 1144009971790233646) (lf 14563942553) (lf 14563942553)) (node (lf 1564833) (lf 1117024657037197364) (lf 1564833) (lf 1564833)) (node (lf 69825498701911) (lf 1022438072832983078) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775456441) (lf 7969822190140798730272) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1297089471455625232) (lf 139646903238740) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638077641) (lf 8855473095452583051340) (lf 15638077641) (lf 15638077641)) (node (lf 1876069) (lf 14496325720) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 7969930285327948841008) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 7305793463174249873470) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 1080989263955099748) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 51132458639373) (lf 1144039658134208596) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563297027211302) (lf 5682263784414951669772) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3490135) (lf 10403029131) (lf 10403029131)) (node (lf 3959791659) (lf 1144031963700510806) (lf 3959791659) (lf 3959791659)) (node (lf 5839167571) (lf 1022401787203895308) (lf 5839167571) (lf 5839167571)) (node (lf 1859787) (lf 96766553096206) (lf 1859787) (lf 1859787))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741530132) (lf 1144009971319914542) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709622509769) (lf 1022439171539320858) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007251) (lf 91269531746326) (lf 2007251) (lf 2007251))) (node (node (lf 10403094669) (lf 126452897726518) (lf 10403094669) (lf 10403094669)) (node (lf 46734412161093) (lf 1144037459110920246) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 1022421581366280248) (lf 14967038111) (lf 14967038111)) (node (lf 69826438225983) (lf 118757993938976) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 565253) (lf 3391797) (lf 108864805060676) (lf 565253)) (node (lf 88255274414891845003001860) (lf 16644104312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854109071898132620) (lf 125358687682646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454227497) (lf 8117288045344570212364) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13758472331) (lf 3342687) (lf 13758472331) (lf 13758472331)) (node (lf 25841409253391) (lf 16644292728) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076821) (lf 1022399588314824718) (lf 51133264076821) (lf 51133264076821)) (node (lf 131957302001868) (lf 6124994653782087483412) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10256777044238889312262) (lf 117658348478550) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 66524279119913) (lf 136351119769646) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357961290) (lf 1130525562998865952) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7852564565) (lf 91269800181786) (lf 7852564565) (lf 7852564565))) (node (node (lf 990879889287708812) (lf 1089594) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 98531217821732469624815622) (lf 14362001466) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106389051217826615441096736) (lf 1044959920871243838) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326211) (lf 8117450188125295378468) (lf 3326211) (lf 3326211)))) (node (node (node (lf 335879) (lf 3309887) (lf 120960775323736) (lf 335879)) (node (lf 88859811120685952419553286) (lf 11678236718) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1071971074081079438) (lf 139652607492186) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 136905372803301) (lf 8560145011103226118156) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731791) (lf 3539303) (lf 2214731791) (lf 2214731791)) (node (lf 105015105872015) (lf 112155823800364) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232641470487) (lf 1022421578950361108) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114718383) (lf 91269397528596) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410069) (lf 360455) (lf 3825410069) (lf 3825410069)) (node (lf 34638576148527) (lf 14630469684) (lf 34638576148527) (lf 34638576148527)) (node (lf 51133398294605) (lf 1022439172210409508) (lf 51133398294605) (lf 51133398294605)) (node (lf 16712130775) (lf 7010510433512864399392) (lf 16712130775) (lf 16712130775))) (node (node (lf 122608365592731) (lf 125353251864660) (lf 122608365592731) (lf 122608365592731)) (node (lf 7047028805) (lf 1035940071327039564) (lf 7047028805) (lf 7047028805)) (node (lf 1013431976714698912) (lf 1022438075651555408) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162383) (lf 114360350015526) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646725) (lf 3457357) (lf 1646725) (lf 1646725)) (node (lf 7046766629) (lf 139648580960314) (lf 7046766629) (lf 7046766629)) (node (lf 15101206733) (lf 136354743648356) (lf 15101206733) (lf 15101206733)) (node (lf 1007727) (lf 6493947546356924235790) (lf 1007727) (lf 1007727))) (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (node (lf 11879702697) (lf 17046683692) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 1022435872735952918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919587504) (lf 8560280123490093989908) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 50031738707987) (lf 8926167092) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515697) (lf 112155286782006) (lf 1515697) (lf 1515697)) (node (lf 1576329145255452758) (lf 11140882470) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 136905641107641) (lf 7674701306558673305632) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1297089471455625232) (lf 1026938371845161046) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5167996939) (lf 131955086458956) (lf 5167996939) (lf 5167996939)) (node (lf 107598678076773038304280612) (lf 1044956066809143388) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 8191327243009885143088) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 8117423177522647384120) (lf 155653)) (node (lf 123705863954577) (lf 14362402902) (lf 123705863954577) (lf 123705863954577)) (node (lf 14698520779) (lf 1117010363385823316) (lf 14698520779) (lf 14698520779)) (node (lf 128108474179749) (lf 16846127196) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646745) (lf 3260753) (lf 1646745) (lf 1646745)) (node (lf 11879653543) (lf 119857371365460) (lf 11879653543) (lf 11879653543)) (node (lf 16175079633) (lf 136354877866086) (lf 16175079633) (lf 16175079633)) (node (lf 614443) (lf 87970459942926) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 3539315) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 981880382318624814) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 15234940950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958547) (lf 6125039690877872898070) (lf 958547) (lf 958547))) (node (node (lf 1270064576834265098) (lf 425989) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1597507) (lf 1008918473160097846) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 1022431476434206768) (lf 123710025162911) (lf 123710025162911)) (node (lf 9187586568371679461560) (lf 7305793446681575456800) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597575) (lf 3457325) (lf 8117504245614475083838) (lf 1597575)) (node (lf 12013854883) (lf 15301927012) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 1117024657037197396) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394278) (lf 8559955859918876213260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624270987) (lf 3342681) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 1026943870946803808) (lf 11745452171) (lf 11745452171)) (node (lf 14698602707) (lf 1022418279878557708) (lf 14698602707) (lf 14698602707)) (node (lf 9224444023323630321834) (lf 8560172033800502018062) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 46732801122323) (lf 9060139013) (lf 46732801122323) (lf 46732801122323)) (node (lf 65425170178103) (lf 119858445107246) (lf 65425170178103) (lf 65425170178103)) (node (lf 136904298930377) (lf 1022408385615937568) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023603) (lf 101165136543766) (lf 2023603) (lf 2023603))) (node (node (lf 1810587) (lf 442375) (lf 1810587) (lf 1810587)) (node (lf 97926681115941660810297348) (lf 16107044918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690051161) (lf 1022438074040942648) (lf 53332690051161) (lf 53332690051161)) (node (lf 115457101795695841518534718) (lf 7231871364596804927524) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3473719) (lf 122058944790596) (lf 1105927)) (node (lf 1026913085091496068) (lf 17046683655) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14966988999) (lf 136353804124246) (lf 14966988999) (lf 14966988999)) (node (lf 108807751488355205487820840) (lf 90169349013516) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9961448974183116652550) (lf 3490145) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169870) (lf 1144009971319816236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 1022418280012775438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735143) (lf 6493974571253223391252) (lf 8523735143) (lf 8523735143))) (node (node (lf 711652314142883974) (lf 131951999639664) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11511308765289616048152) (lf 139646432886836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350227) (lf 1022408385884373028) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121147495) (lf 114359544709146) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521357582479) (lf 1035940073541779532) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503777987) (lf 1035953265466703930) (lf 15503777987) (lf 15503777987)) (node (lf 123710025212065) (lf 990899678416175172) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211529) (lf 120957285662756) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598041) (lf 3195205) (lf 127558247841886) (lf 598041)) (node (lf 8486285992611741450374) (lf 123155906297908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750395977) (lf 8855473106447699329120) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905372803273) (lf 114358605185036) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435957261) (lf 3441003) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 14362001452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038389123694614) (lf 1044959918052671508) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129454063665) (lf 8117396136133673811988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893333) (lf 95666437783598) (lf 10268893333) (lf 10268893333)) (node (lf 12819226783) (lf 1080989262411497524) (lf 12819226783) (lf 12819226783)) (node (lf 15101305051) (lf 1022418281623388198) (lf 15101305051) (lf 15101305051)) (node (lf 66528440295481) (lf 7305703374689027883040) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7010483411371519295630) (lf 131950455947348) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14027399367) (lf 117661435084876) (lf 14027399367) (lf 14027399367)) (node (lf 843875) (lf 15235416144) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 104465416306736) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3326241) (lf 108863999754296) (lf 548871)) (node (lf 1319057) (lf 1026943869403299936) (lf 1319057) (lf 1319057)) (node (lf 1663115) (lf 1035951066443415636) (lf 1663115) (lf 1663115)) (node (lf 8707908163813707907236) (lf 15571116136) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1006739467) (lf 3424597) (lf 1006739467) (lf 1006739467)) (node (lf 12416524453) (lf 1294420) (lf 12416524453) (lf 12416524453)) (node (lf 132505178579145) (lf 139654083887216) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056429) (lf 7305658328797149446158) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 3424633) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 1116988373153005614) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769431) (lf 1022408385213284378) (lf 66526963769431) (lf 66526963769431)) (node (lf 811091) (lf 8117288050842128351254) (lf 811091) (lf 811091))) (node (node (lf 14698111123) (lf 139646903238708) (lf 14698111123) (lf 14698111123)) (node (lf 97322144410151951708749891) (lf 688182) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14967070935) (lf 1022439173015715888) (lf 14967070935) (lf 14967070935)) (node (lf 1040507) (lf 107762877497376) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3408175) (lf 8191327250706466537534) (lf 1335443)) (node (lf 29140078338083) (lf 15436128358) (lf 29140078338083) (lf 29140078338083)) (node (lf 130306960662733) (lf 17046683732) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129454243941) (lf 6493947545257412608012) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292748) (lf 1117018062517633124) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 1022435872064864268) (lf 14698569875) (lf 14698569875)) (node (lf 7584194605) (lf 108861181181966) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981059645284720644) (lf 10604290102) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855638) (lf 125356003328046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570648) (lf 1022425977802244128) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1859795) (lf 114359276273686) (lf 1859795) (lf 1859795))) (node (node (lf 1319053) (lf 117656804573242) (lf 1319053) (lf 1319053)) (node (lf 1026930679425286276) (lf 17046683702) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690018337) (lf 12348842040) (lf 53332690018337) (lf 53332690018337)) (node (lf 1148555360443547838) (lf 7674638258362913259556) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 581639) (lf 3309881) (lf 120959567364166) (lf 581639)) (node (lf 30239724216359) (lf 139648580960300) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040730767) (lf 123159932829786) (lf 16040730767) (lf 16040730767)) (node (lf 132506789404901) (lf 7674638245168773726220) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11745239183) (lf 3424613) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510351) (lf 426028) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106587159) (lf 1044959917650018318) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114734831) (lf 8117288049742616723476) (lf 17114734831) (lf 17114734831))) (node (node (lf 963857191810515078) (lf 1294343) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576115739) (lf 688180) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675162) (lf 1022421580024102948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800663) (lf 127553684439066) (lf 8523800663) (lf 8523800663))) (node (node (lf 122606352326799) (lf 13691297868) (lf 122606352326799) (lf 122606352326799)) (node (lf 1646665) (lf 16107044922) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 1022435875957178438) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326217) (lf 96768163708966) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3162439) (lf 1187975) (lf 1187975)) (node (lf 1384489) (lf 123155906297910) (lf 1384489) (lf 1384489)) (node (lf 62128917192777) (lf 136354475212896) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855486620552901755048) (lf 127552744914956) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956877) (lf 3375473) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688745) (lf 15033172012) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881943) (lf 1022405086409916438) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074417) (lf 8117423157731438084116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416393365) (lf 1116988374025961518) (lf 12416393365) (lf 12416393365)) (node (lf 139650795946142) (lf 1080990361923141684) (lf 139650795946142) (lf 139650795946142)) (node (lf 1826911) (lf 1022425978204897318) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466033208) (lf 8191147090228696973344) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8191210140627843072142) (lf 1089620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14564270277) (lf 8855464088253328293964) (lf 14564270277) (lf 14564270277)) (node (lf 1892579) (lf 1022438076188426328) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 107763951239216) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 120958627840056) (lf 286739)) (node (lf 15100813457) (lf 15033491552) (lf 15100813457) (lf 15100813457)) (node (lf 51132727140421) (lf 1080989262411497556) (lf 51132727140421) (lf 51132727140421)) (node (lf 57731273252903) (lf 7010402336126691033100) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2885902347) (lf 3408215) (lf 2885902347) (lf 2885902347)) (node (lf 15637881001) (lf 1026938373388664918) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353681) (lf 1022395190134030348) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056431) (lf 7674638246268285353998) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 12013813906) (lf 1080959575597203502) (lf 12013813906) (lf 12013813906)) (node (lf 103972048106303450790821912) (lf 1022431474957811738) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023669) (lf 6789149499130388987926) (lf 2023669) (lf 2023669))) (node (node (lf 10805797005) (lf 123154362794038) (lf 10805797005) (lf 10805797005)) (node (lf 14161600707) (lf 14362001462) (lf 14161600707) (lf 14161600707)) (node (lf 14967070879) (lf 15235153968) (lf 14967070879) (lf 14967070879)) (node (lf 2056411) (lf 108862389141536) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3260721) (lf 122058542137406) (lf 106501)) (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132676) (lf 8486511197877514797142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454243881) (lf 7010483400919983849484) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000834017446539126980612) (lf 3162463) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 15436333158) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132995624981) (lf 15234859020) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175177957) (lf 122055320911886) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256632912558071889926) (lf 10603888645) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 66524279136309) (lf 9371981913024715604014) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 1022438072430329888) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 6493974574551758274586) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832279693) (lf 136348368306234) (lf 14832279693) (lf 14832279693)) (node (lf 56630687899719) (lf 981902372551442490) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332555735073) (lf 1022435875420307518) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195139) (lf 101166076067876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3473723) (lf 120960238452816) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 1026916383156109358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966907023) (lf 126458467762266) (lf 14966907023) (lf 14966907023)) (node (lf 132506789404841) (lf 8117396131735627300876) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 6420178585566483398790) (lf 3408231) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904807) (lf 139646432886828) (lf 105015105904807) (lf 105015105904807)) (node (lf 65426915254343) (lf 1022405086275698708) (lf 65426915254343) (lf 65426915254343)) (node (lf 1958119) (lf 8117306064141126238228) (lf 1958119) (lf 1958119))) (node (node (lf 3825410071) (lf 95666437472300) (lf 3825410071) (lf 3825410071)) (node (lf 11585104749883086422042) (lf 14362001460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810525) (lf 1022431475628900388) (lf 1810525) (lf 1810525)) (node (lf 7986667575) (lf 90170691190816) (lf 7986667575) (lf 7986667575))) (node (node (lf 122606218076311) (lf 119855827861588) (lf 122606218076311) (lf 122606218076311)) (node (lf 7047028807) (lf 963882476215369804) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976714764496) (lf 15235334214) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260685) (lf 8117423167627042734118) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187973) (lf 3293511) (lf 1187973) (lf 1187973)) (node (lf 7046766631) (lf 123155906297914) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078722576) (lf 9371981942711529554020) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 893003) (lf 6493929531958414721038) (lf 893003) (lf 893003))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 16107044908) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 1022418280549646358) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057660081) (lf 108861583835156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139161) (lf 1144009971924451374) (lf 14564139161) (lf 14564139161)) (node (lf 12819308721) (lf 16107044916) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451415) (lf 1022439172344627238) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905775325369) (lf 8117396142730743578656) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 158336117121048) (lf 981902375571374166) (lf 158336117121048) (lf 158336117121048)) (node (lf 15638143177) (lf 9150621000632472748108) (lf 15638143177) (lf 15638143177)) (node (lf 57731139018789) (lf 15235481688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 8117504237917893689392) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 7969876249829001691198) (lf 1335429)) (node (lf 11208532131) (lf 1117018060839911524) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114947140) (lf 1080990361923141716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608413863) (lf 5903624713299868942348) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476770955) (lf 3178841) (lf 11476770955) (lf 11476770955)) (node (lf 3959808043) (lf 1008926173902405722) (lf 3959808043) (lf 3959808043)) (node (lf 6107603027) (lf 1022405085738827788) (lf 6107603027) (lf 6107603027)) (node (lf 1859755) (lf 8117396132835138928654) (lf 1859755) (lf 1859755))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 93091568007182266614972436) (lf 112161863598126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136904298930391) (lf 1044959918455324698) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007219) (lf 7010555464011580047382) (lf 2007219) (lf 2007219))) (node (node (lf 1269909) (lf 131950455947318) (lf 1269909) (lf 1269909)) (node (lf 55531042054213) (lf 1035953265466703926) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699579551) (lf 1022424879901212728) (lf 140202699579551) (lf 140202699579551)) (node (lf 14093884496544902529118) (lf 8560280130087163756576) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1155205) (lf 3424565) (lf 114362363281476) (lf 1155205)) (node (lf 88255274414894044026257412) (lf 1144050653720461432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854107422429315212) (lf 9371972927815693402198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500738633) (lf 87970325725196) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13758505101) (lf 3375457) (lf 13758505101) (lf 13758505101)) (node (lf 34637770711055) (lf 17046945918) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 1022405085873045518) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 6789077440436839301140) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301523) (lf 119857371365381) (lf 87421443301523) (lf 87421443301523)) (node (lf 66524279119897) (lf 9372062977818008420398) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961242) (lf 1044959918857977888) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564533) (lf 96767358402586) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357615255) (lf 1105978) (lf 88521357615255) (lf 88521357615255)) (node (lf 12027736550504451858438) (lf 1008926169741606970) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 12986944728738600517664) (lf 12751495230) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3416479) (lf 107763145932836) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598023) (lf 3350935) (lf 122060286967896) (lf 598023)) (node (lf 96218610196643) (lf 1144009973467955246) (lf 96218610196643) (lf 96218610196643)) (node (lf 1071978771065159822) (lf 8486529217773582450784) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132506789388489) (lf 104463000387596) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473615) (lf 3228009) (lf 3288473615) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 13690830892) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232641372183) (lf 1022425976996937748) (lf 52232641372183) (lf 52232641372183)) (node (lf 1958063) (lf 8117360107336654782484) (lf 1958063) (lf 1958063))) (node (node (lf 5972893717) (lf 1105964) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 1144034160575987764) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555767885) (lf 1044959919126413348) (lf 53332555767885) (lf 53332555767885)) (node (lf 17114783975) (lf 7305658338692754096160) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014031999119) (lf 125351037140999) (lf 105014031999119) (lf 105014031999119)) (node (lf 5973352521) (lf 1117004865827668044) (lf 5973352521) (lf 5973352521)) (node (lf 1013431976446263456) (lf 1022439175163199568) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211535) (lf 118758396592166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253521) (lf 3490125) (lf 1253521) (lf 1253521)) (node (lf 3825606697) (lf 963882481047224396) (lf 3825606697) (lf 3825606697)) (node (lf 16174948557) (lf 9372063007504822370404) (lf 16174948557) (lf 16174948557)) (node (lf 909387) (lf 84671925010446) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 3391859) (lf 14027071633) (lf 14027071633)) (node (lf 11879702673) (lf 11677368366) (lf 11879702673) (lf 11879702673)) (node (lf 8191327264458147414166) (lf 1022438071759241238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8892402629997261095088) (lf 120956211920916) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 50031738707979) (lf 5637570567) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515681) (lf 123151745237046) (lf 1515681) (lf 1515681)) (node (lf 15101321435) (lf 15235072038) (lf 15101321435) (lf 15101321435)) (node (lf 136904835801273) (lf 7969849211738563002400) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319071) (lf 1035945571099918422) (lf 1319071) (lf 1319071)) (node (lf 6107521091) (lf 136353133035596) (lf 6107521091) (lf 6107521091)) (node (lf 107598382910851810972958756) (lf 1044959922884509788) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162395) (lf 118759067680816) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 90119) (lf 3211553) (lf 8560145035292481929272) (lf 90119)) (node (lf 15100813471) (lf 14630469637) (lf 15100813471) (lf 15100813471)) (node (lf 13758980235) (lf 14362001492) (lf 13758980235) (lf 13758980235)) (node (lf 134705543946405) (lf 1044959923018727518) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1646761) (lf 3342673) (lf 1646761) (lf 1646761)) (node (lf 12416524455) (lf 123155906297940) (lf 12416524455) (lf 12416524455)) (node (lf 15101206673) (lf 9372063008604333998182) (lf 15101206673) (lf 15101206673)) (node (lf 109412288176133264657432618) (lf 6493992582353198022670) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026295952) (lf 1008901980485500974) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1777753) (lf 16845553686) (lf 1777753) (lf 1777753)) (node (lf 974947) (lf 6493974572352735019030) (lf 974947) (lf 974947))) (node (node (lf 10671579283) (lf 1089588) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 13690830902) (lf 4765294659) (lf 4765294659)) (node (lf 17114603743) (lf 1130517867491098672) (lf 17114603743) (lf 17114603743)) (node (lf 1121531562716496056) (lf 7674728328156437577760) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1204363) (lf 3506477) (lf 8191291221909447508030) (lf 1204363)) (node (lf 12013887651) (lf 1080990363466727526) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 16107044948) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076843046387410583718) (lf 81373255860236) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 95668988559498) (lf 15033679968) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134467) (lf 1022421578413490188) (lf 14430134467) (lf 14430134467)) (node (lf 1941613) (lf 107761669537806) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 8926167047) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 1022413883174158368) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056419) (lf 8117423158830949711894) (lf 2056419) (lf 2056419))) (node (node (lf 10805747853) (lf 1105974) (lf 10805747853) (lf 10805747853)) (node (lf 125907840344261) (lf 1144046255204073526) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690051153) (lf 1022439173552586808) (lf 53332690051153) (lf 53332690051153)) (node (lf 140203773386943) (lf 8560036937906308562980) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 122887) (lf 3522871) (lf 127556503011396) (lf 122887)) (node (lf 125355399856260) (lf 17046757502) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027382927) (lf 139652339056726) (lf 14027382927) (lf 14027382927)) (node (lf 108807751456828358694338600) (lf 91268860657676) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1215997189231337478) (lf 3514795) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 91277957943850287122137102) (lf 5637570604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400632852) (lf 1022425976594284558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449927727) (lf 6789122476433113088020) (lf 7449927727) (lf 7449927727))) (node (node (lf 7895918115861830975622) (lf 136350046134392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 475188) (lf 16711622825) (lf 16711622825)) (node (lf 122610379350171) (lf 747687706351681572) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147479) (lf 118757591285786) (lf 8121147479) (lf 8121147479))) (node (node (lf 105014166282391) (lf 1080976069815566412) (lf 105014166282391) (lf 105014166282391)) (node (lf 127008023044291) (lf 15301640250) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179345) (lf 15235317828) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227913) (lf 122056797306916) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3227973) (lf 598057) (lf 598057)) (node (lf 1035920284480454790) (lf 1294388) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192781) (lf 126458870415456) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905372803241) (lf 118756651761676) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288604689) (lf 3457387) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 1144031961552699436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 15234924564) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510992464) (lf 101165002326036) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780631) (lf 963865986829303854) (lf 10805780631) (lf 10805780631)) (node (lf 17114325167) (lf 1117018059967332404) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1022421580158320678) (lf 14832853197) (lf 14832853197)) (node (lf 66527500640313) (lf 7674638256163890004000) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8191075032088930599054) (lf 136347495596039) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14564270279) (lf 119860458373196) (lf 14564270279) (lf 14564270279)) (node (lf 811075) (lf 13959651408) (lf 811075) (lf 811075)) (node (lf 3195157) (lf 7305793455477668479024) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3522851) (lf 114361557975096) (lf 155659)) (node (lf 15100813457) (lf 1035951068658057312) (lf 15100813457) (lf 15100813457)) (node (lf 14698504387) (lf 15033172052) (lf 14698504387) (lf 14698504387)) (node (lf 9003056068993060733092) (lf 16846225512) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812045835) (lf 3473749) (lf 1812045835) (lf 1812045835)) (node (lf 15637749925) (lf 139648580960340) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353741) (lf 139654620758136) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941707) (lf 91268994875406) (lf 1941707) (lf 1941707))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 11677384750) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 1022413882771505178) (lf 53332287332425) (lf 53332287332425)) (node (lf 811059) (lf 87970996813846) (lf 811059) (lf 811059))) (node (node (lf 14698111115) (lf 112159246352438) (lf 14698111115) (lf 14698111115)) (node (lf 13356277955) (lf 1035945568885194806) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 1130525564072607792) (lf 140202699612375) (lf 140202699612375)) (node (lf 1007707) (lf 7674737335355692335136) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597587) (lf 3457327) (lf 118760007204926) (lf 1597587)) (node (lf 29140078370853) (lf 15436144742) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510062301325) (lf 8412697199984778100822) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500755045) (lf 7010456379322219577356) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217707533) (lf 3490139) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532857727317475340) (lf 15302115428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981902380672499858) (lf 1022438071088152588) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7315693645) (lf 114358739402766) (lf 7315693645) (lf 7315693645))) (node (node (lf 83572884127876) (lf 10604306486) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730988573316399126) (lf 9371972905825460846638) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018962432152) (lf 1022431475360464928) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1859763) (lf 120956346138646) (lf 1859763) (lf 1859763))) (node (node (lf 14832377997) (lf 119855693643834) (lf 14832377997) (lf 14832377997)) (node (lf 1026932878448541828) (lf 13690830906) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332689952801) (lf 15235219512) (lf 53332689952801) (lf 53332689952801)) (node (lf 1148555359906676926) (lf 96768029491236) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1171591) (lf 3359035) (lf 122059079008326) (lf 1171591)) (node (lf 56628540153895) (lf 95668115243054) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966939847) (lf 8486529214475047567450) (lf 14966939847) (lf 14966939847)) (node (lf 136904835916005) (lf 8117360102938608271372) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 96217938911371) (lf 3457381) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 139646432870444) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775721031) (lf 15234875406) (lf 52232775721031) (lf 52232775721031)) (node (lf 1974511) (lf 87970862596116) (lf 1974511) (lf 1974511))) (node (node (lf 1253401) (lf 1294471) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 139646433132596) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 1130507971080994852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800631) (lf 6493992592248802672672) (lf 8523800631) (lf 8523800631))) (node (node (lf 122608365609119) (lf 13690830855) (lf 122608365609119) (lf 122608365609119)) (node (lf 4899528773) (lf 16643981370) (lf 4899528773) (lf 4899528773)) (node (lf 123709890961569) (lf 1022438074980466758) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178765) (lf 8117396146029278461990) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3211591) (lf 1253511) (lf 1253511)) (node (lf 2751782949) (lf 125354929586230) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192721) (lf 139653010145376) (lf 62128917192721) (lf 62128917192721)) (node (lf 9150634525732254580904) (lf 8559955861018387841038) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805715087) (lf 3408241) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688721) (lf 1144037459110920236) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441649815) (lf 1022407285433204758) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507191877809) (lf 104463537258516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877013) (lf 11678031918) (lf 14563877013) (lf 14563877013)) (node (lf 1564857) (lf 1117019159478976564) (lf 1564857) (lf 1564857)) (node (lf 53332690034775) (lf 1022431475763118118) (lf 53332690034775) (lf 53332690034775)) (node (lf 113643491687329514818043960) (lf 96767761055776) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1318945) (lf 688135) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 9150611993433217990732) (lf 15638012101) (lf 15638012101)) (node (lf 1859779) (lf 1022439175700070488) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 8560181059691454447664) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 122058139484216) (lf 548883)) (node (lf 1335331) (lf 1035953267547095140) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 1117018059967332436) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118798918) (lf 7674485122781442850828) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5033385995) (lf 3424599) (lf 5033385995) (lf 5033385995)) (node (lf 1400875) (lf 1117010365936238678) (lf 1400875) (lf 1400875)) (node (lf 8855446076609772716176) (lf 1022398488668962828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958091) (lf 8117360104038119899150) (lf 1958091) (lf 1958091))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 1116988373153038382) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297584074776) (lf 1022435873004388378) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056437) (lf 7305658333195195957270) (lf 2056437) (lf 2056437))) (node (node (lf 1319067) (lf 125353251864630) (lf 1319067) (lf 1319067)) (node (lf 8338874188302428700867) (lf 14630469686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612319) (lf 11812167728) (lf 140202699612319) (lf 140202699612319)) (node (lf 2089087) (lf 8117504229121800667168) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3309873) (lf 127556100358206) (lf 172037)) (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8117504253868195217548) (lf 123159664394326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642341) (lf 7231844329804901122060) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797121270329483268) (lf 3244383) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 16107421808) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 16845471756) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177933) (lf 127552879132686) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777027746147745798) (lf 10604290132) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279136297) (lf 131953073193006) (lf 66524279136297) (lf 66524279136297)) (node (lf 52233044189211) (lf 999887084851019808) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121131093) (lf 87971265249306) (lf 8121131093) (lf 8121131093))) (node (node (lf 1810581) (lf 136347495383047) (lf 1810581) (lf 1810581)) (node (lf 12027664485213765386246) (lf 1008923970718318650) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332287299617) (lf 990896378270679102) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 8117423166527531106340) (lf 3227907) (lf 3227907)))) (node (node (node (lf 139271) (lf 3506491) (lf 122059750096976) (lf 139271)) (node (lf 88859811084653856798556166) (lf 1035923582410866734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978771065159878) (lf 131956025983066) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 136904835915977) (lf 101164465455116) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187857) (lf 3424615) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 475180) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 1022413882368851988) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040911023) (lf 8560027921910960783380) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 360453) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 1144031961552699444) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555817045) (lf 1022435873675477028) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114800375) (lf 6494001599448057430048) (lf 17114800375) (lf 17114800375))) (node (node (lf 105014032031887) (lf 123151745449991) (lf 105014032031887) (lf 105014032031887)) (node (lf 5436416069) (lf 1008918473160163404) (lf 5436416069) (lf 5436416069)) (node (lf 8302034753247350751392) (lf 16845946950) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293453) (lf 104464745218086) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253509) (lf 3342663) (lf 1253509) (lf 1253509)) (node (lf 3288670245) (lf 131951999451194) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461164236816) (lf 131956697071716) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 892971) (lf 7305586271203111387150) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 3506545) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 16643981356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068439) (lf 1022425977131155478) (lf 135804653068439) (lf 135804653068439)) (node (lf 132506789224625) (lf 114359142055956) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822190145161576596) (lf 8925921332) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308705) (lf 16643981364) (lf 12819308705) (lf 12819308705)) (node (lf 1576312652513886294) (lf 1130525563401519142) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 136905641238745) (lf 101165807632416) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 158336117121040) (lf 1008923970718318599) (lf 158336117121040) (lf 158336117121040)) (node (lf 1663051) (lf 126457528238156) (lf 1663051) (lf 1663051)) (node (lf 64328208785445) (lf 16846094424) (lf 64328208785445) (lf 64328208785445)) (node (lf 3277079) (lf 8191291214212866113584) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 8117450202418946539582) (lf 1138823)) (node (lf 11476967587) (lf 1117018059967332359) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947084) (lf 1117019159478976596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624254603) (lf 3211609) (lf 13624254603) (lf 13624254603)) (node (lf 3154468875) (lf 1026940572411920474) (lf 3154468875) (lf 3154468875)) (node (lf 6107619411) (lf 1022407284762116108) (lf 6107619411) (lf 6107619411)) (node (lf 2056395) (lf 101164599672846) (lf 2056395) (lf 2056395))) (node (node (lf 14161240211) (lf 3473791) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 11677630510) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709622509721) (lf 15234973722) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056439) (lf 8117360108436166410262) (lf 2056439) (lf 2056439))) (node (node (lf 14832328853) (lf 136347495350279) (lf 14832328853) (lf 14832328853)) (node (lf 55531042086981) (lf 15301640246) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587295) (lf 1022425979412856888) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902529086) (lf 120957017227296) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1220741) (lf 3473717) (lf 8191327254005001420868) (lf 1220741)) (node (lf 88255274414894044227608580) (lf 1144050653250650119) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8707854109071898083468) (lf 9150621006130030886998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500738601) (lf 7010501415318493364236) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918813498284261508) (lf 3408225) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026049777679) (lf 95661135872044) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610133) (lf 1022407284896333838) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211047) (lf 8117243013746342936596) (lf 7584211047) (lf 7584211047))) (node (node (lf 118207768879251) (lf 119857371365383) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511025036863824265240) (lf 139649654702126) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357895706) (lf 10738229280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7852433461) (lf 7231979445490303877146) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357615247) (lf 139646903238714) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503794375) (lf 14630469690) (lf 15503794375) (lf 15503794375)) (node (lf 12986944728738332016672) (lf 15235268670) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3514795) (lf 108862657576996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3547567) (lf 127557845188696) (lf 204817)) (node (lf 127004935774371) (lf 10603642932) (lf 127004935774371) (lf 127004935774371)) (node (lf 1071978771065127054) (lf 8855464099248444571744) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132506789388457) (lf 8117450174931155845132) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957263) (lf 3309929) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 123151745450028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65427317907479) (lf 1022431474555158548) (lf 65427317907479) (lf 65427317907479)) (node (lf 1974385) (lf 96766955749396) (lf 1974385) (lf 1974385))) (node (node (lf 3825475609) (lf 95666571755566) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705583) (lf 15033172020) (lf 69823216705583) (lf 69823216705583)) (node (lf 12839366271999406669900) (lf 15235055652) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 17114783959) (lf 91270202834976) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606218043535) (lf 125353386082388) (lf 122606218043535) (lf 122606218043535)) (node (lf 7047094345) (lf 13690896460) (lf 7047094345) (lf 7047094345)) (node (lf 1013430876934635680) (lf 1044959922079203408) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244303) (lf 120957419880486) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384593) (lf 3178833) (lf 1384593) (lf 1384593)) (node (lf 7046832169) (lf 981896879556739148) (lf 7046832169) (lf 7046832169)) (node (lf 14027432081) (lf 139653278580836) (lf 14027432081) (lf 14027432081)) (node (lf 909355) (lf 6493974567954688507918) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 3424627) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 1144009971319865390) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571222) (lf 1022439171270885398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919390896) (lf 122055723565076) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1270046982567772170) (lf 125351036878855) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1450145) (lf 131948912001078) (lf 1450145) (lf 1450145)) (node (lf 140202833862875) (lf 16845684774) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933528) (lf 8117423164328507850784) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100813471) (lf 1080981567373705302) (lf 15100813471) (lf 15100813471)) (node (lf 6107521035) (lf 139651667968076) (lf 6107521035) (lf 6107521035)) (node (lf 107598678076771388835266596) (lf 1044956068084252764) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195163) (lf 120958090969136) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155655) (lf 3244321) (lf 104465953177656) (lf 155655)) (node (lf 1319065) (lf 14630821978) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 14630469716) (lf 1663171) (lf 1663171)) (node (lf 9003074085041039229124) (lf 15235530846) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7379454317793767374980) (lf 3375445) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 131951999451220) (lf 15637749927) (lf 15637749927)) (node (lf 16174948497) (lf 139653412798566) (lf 16174948497) (lf 16174948497)) (node (lf 1958125) (lf 8560027918612425900046) (lf 1958125) (lf 1958125))) (node (node (lf 3422724115) (lf 3375481) (lf 3422724115) (lf 3422724115)) (node (lf 3691421747) (lf 1035923578652377134) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1022405086678351898) (lf 53332287348821) (lf 53332287348821)) (node (lf 974931) (lf 6789122477532624715798) (lf 974931) (lf 974931))) (node (node (lf 10671579275) (lf 425991) (lf 10671579275) (lf 10671579275)) (node (lf 5033746499) (lf 1144026463994478646) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 1022435874480783408) (lf 15101321375) (lf 15101321375)) (node (lf 1121530463204868280) (lf 8117450185926272122912) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1335435) (lf 3522861) (lf 114361960628286) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1117019160351539302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301381) (lf 16643981396) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870067985174806694) (lf 8117243009348296425484) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624369291) (lf 3391835) (lf 13624369291) (lf 13624369291)) (node (lf 26941055082509) (lf 1144037461258649696) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1022425976460066828) (lf 14430134419) (lf 14430134419)) (node (lf 7584194661) (lf 8117459183229922230286) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182836929063844724740) (lf 95668115922990) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 9371954891426951331886) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570696) (lf 1022418281220735008) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056403) (lf 104463671476246) (lf 2056403) (lf 2056403))) (node (node (lf 1319061) (lf 139646903238710) (lf 1319061) (lf 1319061)) (node (lf 918844288368394372) (lf 16643981366) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690051105) (lf 1130525564609478712) (lf 53332690051105) (lf 53332690051105)) (node (lf 1148555360443678942) (lf 91270471270436) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 188423) (lf 3227961) (lf 114362497499206) (lf 188423)) (node (lf 125355601207428) (lf 123155906297900) (lf 125355601207428) (lf 125355601207428)) (node (lf 16040845521) (lf 8412724223781565628506) (lf 16040845521) (lf 16040845521)) (node (lf 108807751488355205487591464) (lf 7231916387398939181068) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 96217938927759) (lf 3375461) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 119852807651372) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726246480931749908) (lf 1022431474152505358) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523735087) (lf 7010483405318030360596) (lf 8523735087) (lf 8523735087))) (node (node (lf 963853893275631750) (lf 1294341) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622809) (lf 139646432919604) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 1022413883442593828) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147447) (lf 120956614574106) (lf 8121147447) (lf 8121147447))) (node (node (lf 122606352326807) (lf 1117004866834595916) (lf 122606352326807) (lf 122606352326807)) (node (lf 15503909063) (lf 1144039658134208570) (lf 15503909063) (lf 15503909063)) (node (lf 123710025179297) (lf 16845930564) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260681) (lf 6789194543922755797030) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3260741) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1035923583082487942) (lf 139648580960308) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750395921) (lf 9371981940512506298464) (lf 53331750395921) (lf 53331750395921)) (node (lf 9150666052579048063176) (lf 120955675049996) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5436088337) (lf 3506539) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 14630469676) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 16845537300) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510992432) (lf 7231979442191768993812) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393367) (lf 981880385338818606) (lf 12416393367) (lf 12416393367)) (node (lf 17114325151) (lf 15301640244) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 1130507971215212582) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164312) (lf 7969786161343779700768) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140627843104918) (lf 136348502523988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638012103) (lf 123158993305676) (lf 15638012103) (lf 15638012103)) (node (lf 811043) (lf 16846028880) (lf 811043) (lf 811043)) (node (lf 3227925) (lf 7969876242132420296752) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 118759604551736) (lf 286731)) (node (lf 1843361) (lf 1117015860944044039) (lf 1843361) (lf 1843361)) (node (lf 1679437) (lf 1144037459110920276) (lf 1679437) (lf 1679437)) (node (lf 9003074083391570215076) (lf 5903597691702104670220) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812062219) (lf 3490133) (lf 1812062219) (lf 1812062219)) (node (lf 12416589993) (lf 981902377114878038) (lf 12416589993) (lf 12416589993)) (node (lf 123709085556881) (lf 127558583541864) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941675) (lf 6789194530728616263694) (lf 1941675) (lf 1941675))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 95663149236270) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769429) (lf 1022421579353014298) (lf 66526963769429) (lf 66526963769429)) (node (lf 679987) (lf 6125057705276382412822) (lf 679987) (lf 679987))) (node (node (lf 981871590588432522) (lf 117656804573238) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 1080981565829988406) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 1044959919931719728) (lf 122610245099679) (lf 122610245099679)) (node (lf 1007675) (lf 8117459193125526880288) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597603) (lf 3178801) (lf 8191345265104976052286) (lf 1597603)) (node (lf 55528357437477) (lf 16107044869) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323533) (lf 119861129461846) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642343) (lf 84671790792716) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652990688889487364) (lf 3539291) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1144039660281905252) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 1022439170599796748) (lf 48933972369477) (lf 48933972369477)) (node (lf 7315693613) (lf 118756785979406) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 10604290106) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8855473078959908634670) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843141784) (lf 1022435873407041568) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9224480056518695862450) (lf 122055857782806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1810593) (lf 119855827861562) (lf 1810593) (lf 1810593)) (node (lf 1026932878649892996) (lf 123151745450042) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332555800657) (lf 16845832248) (lf 53332555800657) (lf 53332555800657)) (node (lf 9408965512754617893054) (lf 7010591500505180471332) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1237127) (lf 3391803) (lf 127556637229126) (lf 1237127)) (node (lf 30239724199971) (lf 95668115292206) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624729743) (lf 125358956118106) (lf 13624729743) (lf 13624729743)) (node (lf 128108608659657) (lf 96766418878476) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10671480971) (lf 3506533) (lf 10671480971) (lf 10671480971)) (node (lf 105015240155279) (lf 3892756524) (lf 105015240155279) (lf 105015240155279)) (node (lf 65427317923927) (lf 16845488142) (lf 65427317923927) (lf 65427317923927)) (node (lf 16175194287) (lf 6125057704176870785044) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 139648581017726) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 981902372551442484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224362949183415074970) (lf 1022424878559035428) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986798679) (lf 7010501426313609642016) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421577519247) (lf 13691314252) (lf 87421577519247) (lf 87421577519247)) (node (lf 5436416071) (lf 1144050653250650170) (lf 5436416071) (lf 5436416071)) (node (lf 123709890896033) (lf 1022439174492110918) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195149) (lf 8560118003799113007142) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3227975) (lf 1384583) (lf 1384583)) (node (lf 3288670247) (lf 131951999451190) (lf 3288670247) (lf 3288670247)) (node (lf 12396644407632368042000) (lf 9150621013826612281444) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9150666052579047833768) (lf 81373390077966) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879456911) (lf 3441009) (lf 11879456911) (lf 11879456911)) (node (lf 62125695672361) (lf 15301640236) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 1022408384944848918) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856721) (lf 8117450179329202356244) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416458905) (lf 11678048302) (lf 12416458905) (lf 12416458905)) (node (lf 1564849) (lf 15435874356) (lf 1564849) (lf 1564849)) (node (lf 69825498701915) (lf 1022435873809694758) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905775456473) (lf 7010591498306157215776) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 158331889188880) (lf 1106004) (lf 158331889188880) (lf 158331889188880)) (node (lf 14564335817) (lf 125358016593996) (lf 14564335817) (lf 14564335817)) (node (lf 1859747) (lf 1044959922616074328) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 108863462883376) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 127555697705016) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1035953267681312868) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140365) (lf 15301640276) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563847118798886) (lf 78074720927756) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 3473751) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 14362591318) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 1022399588180606988) (lf 1728595) (lf 1728595)) (node (lf 1958059) (lf 8560081961807954444302) (lf 1958059) (lf 1958059))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 11363716797751741530148) (lf 11677417518) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103972048137830297449857048) (lf 1022438072027676698) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007267) (lf 8117315072439892623382) (lf 2007267) (lf 2007267))) (node (node (lf 14832378011) (lf 126452763508790) (lf 14832378011) (lf 14832378011)) (node (lf 1613893) (lf 15033172022) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 16845766704) (lf 17114587351) (lf 17114587351)) (node (lf 69826975096895) (lf 114359947362336) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 303109) (lf 3375413) (lf 8117459212916736180292) (lf 303109)) (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707800064226900869260) (lf 8486529212276024311894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454227529) (lf 7674566187574735667212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731940491) (lf 3318163) (lf 9731940491) (lf 9731940491)) (node (lf 34637904994319) (lf 1144046257351671920) (lf 34637904994319) (lf 34637904994319)) (node (lf 51133264076869) (lf 1022398488803180558) (lf 51133264076869) (lf 51133264076869)) (node (lf 15906676941) (lf 5903633724897170210836) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 10604306516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136281) (lf 9372026949020989390894) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232909840411) (lf 1022439171941974048) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121131061) (lf 90170288537626) (lf 8121131061) (lf 8121131061))) (node (node (lf 1810573) (lf 475141) (lf 1810573) (lf 1810573)) (node (lf 12027736542807803314182) (lf 1117010363385823290) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600517712) (lf 1022438074443595838) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260675) (lf 104464611000356) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204807) (lf 3522875) (lf 127557308317776) (lf 204807)) (node (lf 88859811120682653817520134) (lf 1080959578684653614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 999913480043151502) (lf 136354072559706) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 136904835915945) (lf 8117423153333391573004) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140973581) (lf 3457383) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904783) (lf 139646432919596) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232641470535) (lf 1022418280415428628) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089199) (lf 90169885884436) (lf 2089199) (lf 2089199))) (node (node (lf 2214797333) (lf 1089580) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 1008926169741606964) (lf 1564735) (lf 1564735)) (node (lf 53332555817037) (lf 1022438072698765348) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712130791) (lf 6789149504627947126816) (lf 16712130791) (lf 16712130791))) (node (node (lf 122606218076303) (lf 123154362794068) (lf 122606218076303) (lf 122606218076303)) (node (lf 5973286981) (lf 1026932871938080844) (lf 5973286981) (lf 5973286981)) (node (lf 1013431976714764448) (lf 1022435876628267088) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326221) (lf 108862791794726) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384581) (lf 3440973) (lf 1384581) (lf 1384581)) (node (lf 3825541157) (lf 1294394) (lf 3825541157) (lf 3825541157)) (node (lf 14027432137) (lf 9372026978707803340900) (lf 14027432137) (lf 14027432137)) (node (lf 909411) (lf 82472901722126) (lf 909411) (lf 909411))) (node (node (lf 14026940557) (lf 3539313) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 1144050653250650156) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 1022431474689376278) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587536) (lf 118757188632596) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269787) (lf 8925954100) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 17046683700) (lf 12819243169) (lf 12819243169)) (node (lf 1576329145255452762) (lf 1044959919260631078) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 136905641238713) (lf 7231979448788838760480) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1297089471455625232) (lf 1026938369496236039) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107537483) (lf 9150666036628746534988) (lf 6107537483) (lf 6107537483)) (node (lf 107598678076773038304280644) (lf 1022439175968505948) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 114361021104176) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 107764890763326) (lf 1204359)) (node (lf 12013838499) (lf 15301640197) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939107644646129676) (lf 15435874388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805189808295) (lf 7231790286609372577804) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403045515) (lf 3227993) (lf 10403045515) (lf 10403045515)) (node (lf 3959775243) (lf 14631026778) (lf 3959775243) (lf 3959775243)) (node (lf 5839151123) (lf 1022408384273760268) (lf 5839151123) (lf 5839151123)) (node (lf 2056363) (lf 104463134605326) (lf 2056363) (lf 2056363))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 1144009971320127534) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043081) (lf 16845586458) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023651) (lf 96767089967126) (lf 2023651) (lf 2023651))) (node (node (lf 1269901) (lf 442373) (lf 1269901) (lf 1269901)) (node (lf 97926090784102505085681668) (lf 1117019159478976566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371954918371161194654) (lf 1022431476971077688) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14093884496544902398014) (lf 122056528871456) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1351813) (lf 3408183) (lf 118760409858116) (lf 1351813)) (node (lf 92370051022980) (lf 17046683653) (lf 92370051022980) (lf 92370051022980)) (node (lf 14966989003) (lf 126458199326806) (lf 14966989003) (lf 14966989003)) (node (lf 66528037642313) (lf 8117306059743079727116) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 95661404307500) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51132995510293) (lf 1022408384407977998) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523751535) (lf 82473304375316) (lf 8523751535) (lf 8523751535))) (node (node (lf 118208171548823) (lf 119857371734106) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511308765289750364184) (lf 112155286749236) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 104576584816600607743361050) (lf 15235022880) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712114405) (lf 7674701303260138422298) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282395) (lf 963882479503720524) (lf 105014166282395) (lf 105014166282395)) (node (lf 127008023060679) (lf 15033172026) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212121) (lf 16845881406) (lf 123710025212121) (lf 123710025212121)) (node (lf 3383707) (lf 114360215797796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 3490115) (lf 122060555403356) (lf 335889)) (node (lf 127005338427555) (lf 10603675700) (lf 127005338427555) (lf 127005338427555)) (node (lf 1071978770662473870) (lf 125359358771296) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 136904835899593) (lf 107761535320076) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731789) (lf 3359083) (lf 2214731789) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 688172) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151174) (lf 1022435872601735188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913489) (lf 7674674278363839266836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972959257) (lf 95666437570606) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672815) (lf 1144037459110920244) (lf 69823216672815) (lf 69823216672815)) (node (lf 1567305453124927572) (lf 16845668388) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 16577781975) (lf 6789194540624220913696) (lf 16577781975) (lf 16577781975))) (node (node (lf 122608365592727) (lf 126452763508820) (lf 122608365592727) (lf 122608365592727)) (node (lf 7047159881) (lf 1144026463994544204) (lf 7047159881) (lf 7047159881)) (node (lf 1859683) (lf 1130531063778312272) (lf 1859683) (lf 1859683)) (node (lf 3260687) (lf 8560118009296671146032) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646737) (lf 3211601) (lf 1646737) (lf 1646737)) (node (lf 7046897705) (lf 13691502668) (lf 7046897705) (lf 7046897705)) (node (lf 15101206729) (lf 131956831289446) (lf 15101206729) (lf 15101206729)) (node (lf 811083) (lf 7674566188674247294990) (lf 811083) (lf 811083))) (node (node (lf 7674638256168252850316) (lf 3473779) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030849681) (lf 918829986595913774) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076770979996205891734) (lf 1130525562327777302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367650955440) (lf 127553281785876) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1270064574753816586) (lf 136348368306228) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12416589985) (lf 136347495383094) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195679) (lf 1022418282294476848) (lf 123710025195679) (lf 123710025195679)) (node (lf 1121531563521933496) (lf 8191210140623480274976) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123705863954585) (lf 1117010363385823239) (lf 123705863954585) (lf 123705863954585)) (node (lf 1679563) (lf 1026938369496236116) (lf 1679563) (lf 1679563)) (node (lf 130307766132901) (lf 14764761180) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244315) (lf 122057602613296) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p32087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1c6b34e0d8e921b0c27f8e0d09f944c687187a29c1b15ac1d887a321c618526b3c6650e3a1c543c086f50d3a1a4c6b382ff226242ac16784589acf194438e87150f0238341b99125214226ec516896f134a0d746b3514791ae214a706c791148a0d1c8924dc79baa199437a8dc722861e445228e0d18da451c2b58651190e1e4c62c8bd10a0a18a489385e10d3a1a4c615849b0606021c2908c450b3e0bf459e86c5112e0ec422c81e11b7e0d645d548978e9e137c44b8614a28f1e443c98c590d3a1a4c704856d188a115422d852101de42aa706d1431baa19943c88dc7148a1bd434e86930a4a021c61580f501de38342df845a9c1b1e443c98c590d3a10e4701855917f9371e6ea86f50cca449c2f891430f261a7434986dd228e1684292851b2292371c34e86931c19371e04380d501ea03bc70485bf08720ebc7018de7196a333c6e38033082e022c1ea8475016221fc8a5c9110f9d45262b5914b0ae6280c8a4514b8ad628248a4c08701de116a8a3c7932292451c5de51499baa19448a1914918ca452c2908c350ae61d243618bbf05ce1e2417e8aeb164a0a641ae90c704a22e5a8a5ca13224945266ea86510ade451c5e487490d860b9c3c482fd15aa2c5c14b9149218e09445c0514986be2e028a3d14706de36fa07cc17101f2021a8a3c35b06ba0bf4586514586b644ee1ae8b0c9c1b013402984589bab449c8a187250e3a1a4c38a86f90dee1dfc89d828f01fa383404390af00a6188c6ea8a2c9c1b00fc0208e0d1abe17cc6e34dd59c1a35f43098dd49acf09446b351438e3a1a4c38a86630dee45061f7877ca27f121c043513d81f6021a89dc71d0e2a1df40b9877ea25f0d5c1c05127a25e449a89cc7cf12221fc2616c56f185944de44384c48f8f1f1c09488e90fd142f603390bd114144d63e28905110144ce1bc86f8a2631a7c34990af010e01341724811920a2042897c71d0d261c5432c86f9225b0de43bf512b81e2021a893d12b0d261e243c88c7d0f26313c5e291270e3a1c5489687810efe1994331865118e244bc1b786fca25f1d243618a231442120c23d848718be2fbc043856f0aae0fdc29087a3187224644539114a25b0db4895c79118fa2f148938dbea25305cc043512786b62e72892c3030602021a891c19503463df242bc85710ba22ba890c7910eb61b443d4511f8f1e0d6c4614895921a225288ec6bf0ae61d2c46f511b82e60a3c88cc0fd010d445e42e8856a0cf210c46bc8f311ad16262c49066a19f1e3c1ad90ce8f3b0f1c31047098f161e74384834ea22b12742b68538a2271d24361879aa2231a64395854ea21f11ec22c510d87da021a3fdc90f0ff5442e4049109a17a019a883c807108f2414423484b916e212a882c49d09c1440e35a86f6a2031afc3cd50ff8d9e1bf287ec8e50d0943ee36587a6a1f31d743d350f781a2116a87ac91711491e863c587a0a1e71b2c3d648c38e9a1e7a3dec7bd118514ae08a814a8a4f141c27045018a4e020c29544fb8a021c8427d50f18d8e1e2c3a6835f0f3943be2058407006143b61e3875f0c4e117c22a82d901e2034a875c78b0e921b0c3ce46198bc61862874c5eb0da60f1c3af8626a1cf0a1c1408608a0d717ac2f7826291bf41ac3cd47bf8f7e237c34250e58b06176a456c7bd1159229e48988a6880b101420080308f771eec45350e3a1a6246a870c5ed0bde00c286fc4a30b1e154243cc8f310f13ebe13f82791f5d437633488eaa1b7126c2ac8538a1b31afc86bc78b0f39435605f8458a1a7243446a5069a0d21a1244bc8d711e6225a863c7a3218e0b02868c685115623cc47250cf861a0d3a866c29b061a0d52865c49909bd1e6e3c5879aa19307ec0f1482d91e620b2163c78b05360d7416387a3218f20b4479891ca18b098436a8264a187043409650c180a2098436a90a2a17f0d040338849217b23a43e344258082027421280bc848300fc1408240a177055c082812703e642e63f290b7922220120c1c4a30a9506060c1800d030142d606f81ee8223044c088872ea16700f40b580869f1b186c1f390ac8483086c1204f839f060f3c1e68f849f073e341ea8f829f231adc35a866a9f1342cc7c883cd1f1142ce1e983d91f050b4e16982210549113622690b30792110c1c68432a1670f841f18432a1631b4c1ff86a2a15b014485650af80a20a1404350ad84ca00bc1e450ab80a60f9c04350a99f421b8c7cb50a78bd61e443ad872e901f244440750a38502428a852c00f000208d43578238a147014410d8264a14301441418266a13f0044002800100ce0ed43e0886b921e21aa84ec7910eaa4262244c489010d426e0fe85890bad426636c83650f51425e1a28347010d42561f88086a12723f44868850a12301ec294508f8932141c26f508d8db6117a845c917109942263c5830d0e9a0d54838879ca10f41dc2db47bb8f7624621e0c3c10061421606882e0a0db178439d86af20d9420e3c985650312164c204854ca10317a4303507f8fe624143ee507d8f26100c2a7507b81a207a283cc3eb0ef941de33488baa0eb1e4c251858b08121522839c7930946162c2048550a0e32464427c913109d41be184834ea0db08cc2fe487d8fb2243c43e506b8d0a2464834c91311c1419e3c883670f5941961c683e10e7e0eaa334c9171229199e33380850cd1) (ReplayFast.packedGroup 6 0x17e22fdc5e10bf517f62f085fca32317b48c84cff809e33fa8bec79122f9459e3c89166942317ac508518d88f646328c4c6b5231143ce3c890f2a1f71e4487d50f98f2243e2860c2812181431602890c4a1cf17a487350c3807a430a295c04f0a55437e3c990de83071e4c0c142d3814a0b4a7c6c2871f1942663c8909884c30144130426380a2098a132c05104c909a602882688793014c1e447ab8f221eaa3d4c7910f511eb63c887ac8f4f1e443d347af8f221eba133c05104cd15363c9854c8a971e4c2a545518f2615422a4c7930a91153e3c9854e844f17bc11343958bda0e52313c5eb0c4d05160278144828f013c0a3414b809e052a0a4c04f0291034e02680d2817b00ec05e412d807a04b20a1c04f028518262f486088c1b17a430646258bd61892311c5eb0c4518862f58620847f00fc11f4247807e091a121c03f0485091601f8244875301041d443a780820e9a1d6c04107590eae02083aa875f01041d7460b8bd2182a307c5e90c1d20c63598830a2231e4c888506b80a241aa832c04120c91ec63d880168147034c05080a30d4546be8008ffb0eca3f821c9c3c90bda0e4c39751ab8e5e047c8d551ad894a129c01851ab8d3646aa6c6c15b007236328d5c699015243828d4c6c30c2d469e38b871f0ef946963c6878f1779468e39f86590ef9468635782330551467e552919d8ade2a7a8cdc78d0f1631623cec7590d9a17ac328879ca333014c27d51978bc2178c63850799d3e0ad47ea46078e7e41e430351958eb213f438c8780a3271b1c3618b30a2b33e1c2f98f508f0f00a420591588f0b1e143898786a3230f941f58394a263148c898518f82d2059c3c0518d8d9a0ffc22d518b8a4213ea8c4c6cd08f61bf28c3c6cd0cc6120437b51838bc61b143a89182a30b08141c0518384a2185a85fc159217d460638c84e50f0145fe2f088c7106e17e418b8629065e1dfa8bac5eb22e945f63aa9166a2f70c5c1549179907a208e4798822a2ef1b34241845ca0df0a6c83751758ca21d5c50851278d9a120c37e50d58ca23e8e36486f89d9f15cc3cd4d8d897636326a2c3130e5d21363c7829b06b20d3a034d1270c5201044188a210bc201a44ab86af213a29044c2873b046617e44638917109a26844dc88fb8532433a466c317096b2334479883c80d3449c3288069003601dc4b6826321aa2614893865114561b143148041106228842f0803d007e1cec4d0875104a20c1c6a28fa31d9e185c469891311f61c4425a89eaa2e70aa48b8c8cb121a20828b7c6970df945b64168852a127424c388516b8b02176a414c917105145a61368d769a9b353403351678d961ea2893c9eb008220c4510803f0d9a1bdc23d89cb073a3eec86ac041106228844c2823312ad407e36684830ded375636686f894231b2431148a5914a245c45d85b6940f1d6428d877c91cb1b3c17e86f8906317a439f86590c0d20ae81a901f0be63eda3c4c8311baa449c415847b0ca217843c987910f12272c3568a07148226e4515895707ee0a64361868511ca23cc455848307ee28442b790db13d5238647988cc91ab365c6af82a7196920ae418803b008237543288629224e1e4c3c887890d3a1a4c37e843705ce17845038a41137228ac4e587490d860bf435683f712ae25b414c835d0d0a238c470890d12262354415916105860ec486a51658b0e176a3ecc045121e1f640605163901207da8b0c6c30c291f1648287c500cd202e44281f110b6202a8afc473226b44d4033515d82ce021a8adc4e709da07aa8a1c89b0fdf243c3f751318a4a021a6e3c91311f61c423e3c7c700cd36fe0f88da79b8e1fca6c6cd67025235d644e87e592221f926b3c3d70a2d35368a587c29a73201c0fc4989820604d2418cdd50ca21994314912722861a4c6b386fd131220c248ac9151a722f9c2ac8c0c9a7315542ab8bdc922b312c5f2855b180d20c638e87150f021a4c34f87890f221e4c6a691311b7e1a7448a836310620b7c8ad826499ff05a40a14831855e1c7438a878122aa1e4c3c886dd0ec203c416c8087029a14840b881690b3e45746d38d8d19fe34e46ba827b01ca0c9417a8341108e20c28aec79322c1245638e87150f021a4c34f87890f221e4c6a6913122aa24548ae80f1010e14840b8915f22c311ec2b491611a82169c70151618f261e446368c4b0ae630d28afc4491c1142de0f787cfa16e1f3a48ad1550a0a2cf45918b25166215bc36187490f46245448b8887163a155439c849b09860e7423d8b1aa2bb1c7438a87810d261a7c3c487910f26353489882671afa333c15a8d96a2b700bc8aa8487010e14842cf91598792117a8aac525227f124c04351318bc201340288a09148a28b416f84830d861d244b789a5142609442b791310c2d36fe38e87150f0236fc6a6c3571a9a44fc0438171070144fe1ab80fb070126263498d670dfa450c4c48d4d06ae1a7c349913f05c203c484b513f8f2244fc8aa8bd122af0d7c58b515586b60d6459e513f8f2244ee5c0913b175535363c88a4513760d6c4d249899baa1a4c6b386fd0cca449c8a183470be2091c89f895b131208cc1b68d4ca2a70c241868b409083243442051518e7623f648688fd0e2120e64898838913f241444f514f9006453648787d8a29307c444f8dc7920a201a6b3cdd522861c7438a8dc70f02)) (q (ReplayFast.packedGroup 6 0x4a76085817f026a1fcc3ff529ba29602c294cc08d015e05fc3fd87cc8e131e3c94b88e310a6247438452978e0a1c3494ad0d720e20d3a949c4090b2615421e0d1ad24d613e40a083c0a5230a24121528f82a249ec08587dd0fe604d2886c04122194a3604b80bca517128c27e5289893a126460352878e8a142c2b684dea50b15c42b98c46a5071d1c3a28b92a5031f2c483527f821604ca93ec0db01b23d9293dc08f018149e607380dd1cf93f9e1ed83d51fcd49de3f98132a4eb00d401c80371da149ce1ed8ddc9adf372c6b786131bdd49c625c8128a4df15942cf48b78f8622dc324526d90b61fe2935d1ad09f949a63a490eb21c623a2706c29b058530ee1f08e0c9863232c48d4c2d987630b4618526782ca0522932c12724c71f943f852618d8e1e8a92fc2792211492e356924aa4bb1f4c3f4525b87ee107a92cc7410f3d495e08a8144920b1b1c48252558da61d7c1e38620a4a70fcc33845f984661cec2fc52518d060d52927c0df016949361198316a4970e742fe52498dae1eb2923c479248b0ffc90fc6d3243d481639f9204a48719fc29c52418eaa1eaa91fc09700610d9636c8364a47b1d5c31352078e7e481a597c6c7165d48ee3af8626a4731424270523782c6050a91ad0e3230548ce3a8906784a2460c8338328a463178c3a888fca45f039c885d10b03dd48b604280810a6148ae36b87a88a4f1264293522982d20522913c6770f35489603d8494a44710242a4436586ca1eba910c07b0a6144d614c830906a541de3a585070f3e41dc2dd4471a26a11c2902c7572409487e1e38454a43b1b4c38c8713078e18843ba84f8a4370e441d352198eb61b443d352178e7a23f290ac6690a7219ec3cd52138762137a908c62907621882902c64d2409483e456853aa40b188431286870daa439c9028260a41b18a42828766a4171b543105209843e08fa903c7570c9a1df43bf8505068a137c1d886210c4a1a1c862920584361822446c8791119480e368875b07ca0fcc31052018a4619543be51ff90da218c1d051fd850e09828fdc4bb1df947e64538538a3ef083c2ed51f5873e21a403348c5918a241a8f9cf991f26135478646078cbe181a8f8c20f0bb90e9635b83a5210147be6e38918a3db22b442f51eb873a45fa8f4c09f01a5479e08a91e582ce050a8f1c4850bb547861099096a3bf0a4c33551dd8e6618b43b451db85c20b8c1508264a3b309cc3e251d79f423e643b28f74906b1f0c41a82f4a3ab18b4876c6ad21d945fe2ac917f11a1474e48c88a711a141be8379062a3a309fc13888fea39f0e7482051cd8aca10ca8e5c02901a5472623c83ff08a9471e3aa87a6a38b0bec17c8086a387155c1fb88e6a383155c8db51bf86ca1b643d651bd8bee46ee261888f119d46ce20491b2a373142c82d51b787ee14e28dac6d70b0a1e9a8d9c5630a9146c63ae8597131146a61448246a3030a44335517f8986222c4545161822a050a8aac7350a1e1d9a88ec7c3106a0bda88ac4fb09f2129c0a150fd85221cfc33550ed873a17da86dc50b0ecd433614d8354a18f1d544c45089912a137a22bc69508ad41be80a876520b538361c683c893131b5c3d34917915a14e2489c5090ecd23461fb88d092231cec8bf490f8f163832486c6d321d9242e3c5911c920b1e2c86340a3809a028a3c3c01d0f0d225e2f18896920712448aa46078bd2181a163c6c7058d1136029844c92030d6c84448ff8bc646a247cc721230123ce3c7906e91e3011c4c448e98bc64582473c78d2229236e1ac90cc91871e2c46148d18f1a436a2fbc5e10bed049e01a81268c2b178c30a423b806e08ea11bc037046d08e601b8238846b00dc11a43a180720e821cfc039073d0e8e01c83a2816700cc05940af806602ba058c033016102d601980b4826f011c09b4135808e04d209cc047027104ce02381328187011406140c1808a0302062c04501890956024825484af012412b42538092094a095c035025508f601b823c84b3012412c4129806a04a21dbc04b076d0ee602583b8876b012c1da43bb80960eea3cfc78b0f3d185e2f18616903f244c40f488992262222464c91311911f2e48b87ca918b245c4684891922e22423dbc8e90f6d219e4748866903323a440c481391d2204a3e9c8e90fa520ce47488328fbf23a43ef488391d2220a438c8e910e11ed648287b490df241446d4865920a219240bc905102d1fce48287f28fcf24143f3485d920a21ba10cc85d0431211642e8844904f2174413438b918a0e2a44cc8c51131223e462888e90f7231443d48e391e643f246ec8f311e1232e486890a9077243441d488b921a222a45cc90d1195216e42d88b89163216c458486990b621a2451c85b1145221642d888490eb216c43a48b7916e237242cc8b710b120d645b8834903722dc40d4815916e20523d9c9110f65218e48888628ffb24443fe47b1921e1ec2459c90f11651c46481871090bf2404388480d91fe1c423e5c8f90e211a1647386848f93238c342438b90be0e2a10cc80d0431019e3e580668f871f2403347c18f86019a3dcc7c100cd005e3dc80168f6f1edc00b47b58f6a005a3d9c7b3002d0d3e3c7834e86ab1e3c1aa43518f1e0d421a9c78f06a51e8e3c587a28a7b1e3429e45418f1a150229cc78d0a7114ee3c6853a8a7f1e3429f45f98bc2) (ReplayFast.packedGroup 6 0x17a42f5807100de19aa4dac0f725b5267638f871707e245024c0c28b048525f639d85f3062d25ee6938d21062a334a492cdcf1bda135467e461f8bd217ac04180810cd5062e0c6818b0061187635f874121ad18162b9856f176913c65d985711775015e02380571ced0efe85e851087471a1c34782e08447088c189411782d213b40a3405b82d213b402cc3e50a59015e02c804b1d56045c2768eaf00b6430c73780571d4a41941c681c50c0213c475a4057a18639bc02d804b1d56045c2768eaf09e63acc264805900923a3425d892512f60e8c02b85f104823a242f983151d6a3a743bb92ec8747013c2d585a91d063ab40b280fb010e42bc1408e9d062a3a220e2c38d0755016e0258eab022e13b475784f31d6613240248e8d077e0f9c1f183e121463ad47568ea51d1216a42f980570976430c73740578016015c02d85110746219c450411780b20124746804b1d563e3475a81171d5e1814041808507c2051c752802b021a099473781c5097627943b292ed1d39181608b8eaf00963aac0248e8d1f1a3ad43028147029605940b181671cde3a743c2876513ca27fc25d84b90a0e3a947588a0f071a0e9c2c384270bb5181602c804b1d5600b4015810d079239bc0e284f180b2012474692ed1d3a1d944f2898109760c547528e890c0a0eaa0e2c04b1d560124746861d0e26419439f935f1d4a3a2425d85f313b5045e0258eab00923a347c68eb500b205a41f281470a5a043483287790e7e39bc7528e9d04823a2418a85f312f901660248e8d00963aac6678ccd00b205a427683e5028e00b497c861f079101660248e8d038a0a1414387851d3a3abc75a8765199a333c0258eab00b23a0c08b8e9f133a13c427b84f30f5628f41ad89b489e3012474681c5050a0a1c3c28e9d1d5e3ad43b289e500b23a0c0b2814913fe081428389f4838b3334667804b1d56012474680591d0605940e2814700564be430f8264838b05940258eab199e333427b92f903f6050a08bc165038a05240a1811709e11916204845a89e313c427b872e80b307b40248e8d00963aac6678ccd00b213c427b872f25f2088c322826504d20204141828502860d8c1c0464580960f1c755461b83ee20143f2812680b33abc0248e8d00963aac4fb86110c36187c9b38eb5199a333c97c936500923a340258eab00aa015c02d805925da3a743b289e5028e020c0b18e6f03ee12ec4038ea510de0e3432285f1075527de75780491d1a012c7558c3b1d4a4db48518f8d1d12183475a85f313b627dc2848a1ca6db3e349b681670f094db60a38f8d00561e149b5c28504c927d675780491d1a012c75589f513aa1424507936718763a9425d8e6f26d304340b18146a6cf186c30f877ca6cb012c75585b50b563ab42218eb2a187058c8615363843608fa9b0c28305221892943c49d250d4d7e1218241051a188a8fec62723fa18829aec0f501fa10da9adc6f30dda1a8a2b0c4030ac215329acc5db0422084c9aa866326af1bfc1bf8784a6ab425c04386650f094d4e1ce931ca6a31d3486b534f87fe11ec90f534d880615229a5c02b04854d2636486510ded4d1e3ef8800a68b241c3b55343a6861e1429185250e03449437fc7010d0e1bfa9a1c4930b8a124484b8784a6831ad424686f6a67f0c1c3a987caa67b0f1c92a93350a06189c67f828700560982995d32b0dc94cee0b38148a67301ec0a15337894613e299ac3c70ebe13e2767c74b1d9d34e63e28d38a66718d43b350b18bd642c28fdd04323f6416a998d1171242435a997d0d70cfa0d3a996c83b119623f418c84b10ed54cae46588eea653192c36486f683ff07fc993c51d0bb54c9636590f8a6470d5c1a7532191c62032101c20323c54c7e47088aaa63b17dc20d931b90f6233a98cc57d0f4d4c5e1468246a62b0fb41d75313860e1f2a988c64d0f054c3e35f86a908ca1b92986c299069d4c2e31482e70dcd242e1fb890aa6132324484530791ba1b9a46cd0dd0f3521168c1825111b221141965301a60233fa982caeb15be15545735303892a03c422f5301822e04643b752b7a56e0e9a3b7c7750ede1cba935c02b004a04f493552ff8576094a97ec31504694bee0a392f98232045c39752f7876a1f8643a87e0a5eb1a1c34a8436887b19ac91e8670886b10f434684349017039c405846ea5e7049c19e92f190961faa969c3cd070a04a4969839ea5df184c12a52ed82ce0a141a452eb8fde04ca91dc5010a62020491d866ea5d300cc07187b8a5cf452428852e58b961bf222ec8750ff1115e22b845ca5c71b443d752e18b6a416a434c39f10d21f5a96fc0fd09294b7603d852ea5b710b424a52c5a58a125296cc1330026094a96bc2910f091eb636c83690f594b56343869508714b4e43487eca5a31b8c83152cf8c560e82966c77b0cdd4b2e04787d8a5933ffc2d68ff6a58f0f4c3e252c5884610bc35152c384ee00dc023815322114b061ff8438a57f235c406528d81d64a32301c6030755046e08d872ea57b040c09452ab82064aaa95dc21f04854ae62e58528a56f11e429452b585020982959c77b06914ac62648528a55f497409452ad820a04a2955c8f125531fc4953c7e502514a9600680b0a54720543f552a1871a30ec32683aaa537022c94d47dba2961f6a931c12724c604d294fc08b01854a6e060929b0fb5))) (q (q (ReplayFast.packedGroup 6 0x13c89e53b182b24ec2a4cc0dd24f54f0e1ec93c2a76705549d9549782ae04a2977c27325dd4bf613b92fca59b0a4c96641ff8b0607fa101c58704054a861f692a0a4031d5c90051dd8e86477210cc5e7043152561f5852c871717941c553e382e24f8a9e4c5c527914ace14992b2a92705ac09653298d664ca2a48c0d7253d49f606e927ca4f303a493c51d18e92474247fc74911fd23c60a788f091d31d2447448db8f1e236a02bc04500ad07161f081c4a91f0fac5da52e38eb64b8a3c4c68b0f11430610d90c0a91b1b6c06882e4a6630d6c99890ce814f046c053818e9aeb056c6ba548b8eaa43eaa44c4030aca153242bc85706a5521e1f98530a2530a3c8945485875200a405e5483851208faa40cdc7107e0ca2a1cc3a728720eaaa3fc3ef0a5951f63b283408c4b1d7c312547b8e7e1822a3cc59909f51bee36686fb0d1a116aa3bc51b09f551d636d8458a4e304140ad9270a8e709fc0b087c4a8e305843b28516a8df00e443287c500160e7aa36c0ef23d121f606b808b0b5a030443e846ea8d71a5c350845ea8d31f3c85a5467862a04aaa32c4bf273120ce4198808a8c71d6428154618852501a84ac2912129029605380a50d45517e07e82910dea0c12a2ec0fb09291f663ec81f0a56b086c95a545b8d9a0ffc35a86a2a27b059489e54598db20da43d454578d6a0ffc8c6945585a203bc05154538e321c843c048f989f61d6447c84f8913b49ec085889ca5bb45343f780c1001a04ca171c07f25b90b6e171869705b5514636082c2a89f24843d0544d8ca21e12a25c4a30b1a1522a24c29b12012f6e0818bdaa7cf0f549f352bd829e4af243fc87f27b5511e88488a10a2951161d39407071e1152a21d14b27fd51069f98132a7a34f441e4411b823a046aa1fc4172877022ca1d543d8ec214c2a1dc0d7016150e635b8608a86f0e149fe54358b4a14d42ba543380720f54884543183e24b2e96588028033007c00c816d07de021a9b6d36d016150be1f28086a85b00cc07393d782a24f5aa15c7730ef20442a14c04b1a71509e05894258fae508e442846ea84321ac1dd541f881e02c2a0ec08d01c63534a00541b862a0d0aa0cc4151015505e2e6941582e214c2a09c45d077150463fa887107694a9e2da81f6913b41fc09945138a264a9c44e52b382e64acaa07c385076950361f683aaa8170f9c1e4540982e61dec1f9852c98c7318c0f753eba7d6049aa03c38d07c20e9aa02c3eb0a51500e3fd817ea803038c20a80b0a7ff023405853e982ae4fa29efc75d0b2e1eaa43fc88110fe21748a593df27fb0f3c1da53fb8a6a2a6a9fcc1511b7e04d29fbc293010d4fd61a093f390961fda5edc14f25522f6a94dc0d72535495e0dd9256a7e3022c06b80c0a7df19649f6c6b30df1441e0f7910706814fae3f2880503dd4fa60819398a7cf0e1426d83b4a7c30a3485547d98fb2200a4a8d14b10c64f824a7c951129e021a9f2c4db25554f8e1f785d10a5d4f8620c839f27bf004405852c780964b1a9eec21f06254f6e1e7846ea797074c9e552f1a5e204aa9ecc41901614f5e023910aa7ab371c4698618a7a7012c1c291f4a7a31b4c31153cf88f214029e6c1572559026e04d809d0d454f2e27593bea7930fbc0b484eb0a51180e1f68602a78f0aec061536385024d8a9e2c80703dd1f1e01a87c6a7870e1430983b6a78307548f453bf82d2495a9dec44108961a8a9ddc6b3203d4ee62c9854885a30b2c16886a2a76f041425f92d2a76b074c92b53b389aa04d29d8c105062a049a9d7c5b109724b9a9d6c7c32757212c19e53a9806e055402383df24bd4e9e0a8810b1b7e04ca9d2c10502b612e46bac1291aea14429d1c11519fd424603f9090a74310242a7539f84da085c11c52ab829e4aaa9cec0e51a714e6e35a843aa73307c485c8128a12b03f484a539780720f5c8845395811e030a9c9c4d51a01232646488d2a723027c870528f81b24a3a9c7cd150b6a344a9c6c5b51b414dfe06c8cc697ef334c0ad8d2e97e718bc6084bf1829e2f6e081813296c717ac5b18bdb073a2fdc5b2c62b17e52d8e31a862d17e20e7460d4b618bd217ac5b08b650c5e2d8a8b4d37f22d2356a9c5c15f02ae337a9c4c0eb270f025c069538581be4e0e04680aea70317a42f7929096e305b42984b6d96e22db29bfc27904e6350a9bec0df01ce32a29bdc4310759363e6ee85b51bdd35866b08d8f04de35da6b0c27d04e635829bcccdf0b6a33729bbc17307ca14c29bac6f523bd4dce0828d8c983b238c4298352982b14d467d4bdb8bd217ac6118bd9982a18ac60e4bd797b62f643168bd6a6e304d48a1851096e318ac5b8536f81be0234057936d8f9e07c2631d2eb100531762f485ef1301316e62e8c5b0c6a318a62ec62d0c5e31729b3d08b106d366e6cf8d9b082a328a694c5f31a514d960a881349803012c0238cf497ff17a42f58c010c5a2ffa9afc71f0e5613fc22184fca5b7382c6f987651b5946f6064845a93ef450469989f71a5d45068a085b50b6637aa8a0cdd90b62375a85ec5e90bde0a341214ded8d5a0e748de4cfd9b8a12ec6f94bbb9a5212ec697453b8ada127429d4bb58bd217b41d54bb3a29602ba51ecdf31bc616d469f4a1d884e283e1f483a893ff0c9467549f78b5e34b24facd5b19c60c546d449e587d203dc214849493b7) (ReplayFast.packedGroup 6 0x30ce359957291a7234c6368aeb172e30cc94b8c6498671b0ca7c48d3a4721e3c39a91212a6e30cc5cb8c65186a4a0c24c8dc711a636c4634862f23062c942c891beab27164487954f98532555448052978946162c83981892b2548e61868b96a1334a5c5df476d89361d1c39a912118ca1c3444988d3121236c4634862f29f2460c5929099237e1d742b58c350a1248e4192876c9b6343cc2ce8aa498671d8428085e31b6214246194c49989243cc2ce8a9aa52f2e5c3a3959b234a1cd46dd8c4b29522464ace8c6d252e447c30e90d718ca31a433e95992b2e15a4818559da7be55963b08c350a025592acdcb97061a2efaacccc6d0ad615cc9a78c34ab2f126ca5488fd1232214488f853506a95656a6790eca3ab1cd48ea55938ebe0f1c99a9591a746140aac7c28704cd563612894f8ab171d0488055898f763b3aac3c6bf1d9d55263c6879b1236552448c52818e6a126494055858bd6199c7055583a2e24682a80c4992a015606173957f865e0e029b3c309053208cc1a99367063943fe17e90feaafb0c243a0929586ba1b1c14d9294a26f1cd424c85090f9644daabdc8fd115214e2abcc78b0bc61b0c9905577a116231aabac919109e4c32ab9c64b0df155c60c4956f8b2641eaab6cda702714226844891aaad741d40cb9072aad3159483a55678aca4d32ab2c509205948462b98a9089bf1d142848499112a232c26f92111225558e1418304aac30624aae526da4da15d2aafc4090b261532aaec58f0305556e1f48454aab315240d18550aaaf422c986555582ee41ca4f0c16313c1554e1e3875f0da647f2aa8c64b24a9553e06882daaa9b4c541d783e90ded552e45688d08c33094430c554991fa490e4539242aa871e2caa15547a29a0312aa2c0d103d5438e8718618a65f214499755438d021c4447e9117265f246c9975297a1d61c3448c46818d024a5aaa0c1a3033e10e2059c08b01ae02caa9fc3eb0a6154f61f384faaa771c642815539a8ae4622a9bc75d0b1a1eaaa9ac5911311166e2cd87aaaa67163487c55318b2a52260c49488aa5f1ad423d92c0aa5b11eca95c3ff086d54a61f483aea9eb040c0a794f48aff521c1f9857ea6271d1c98955278da21882940c7452502244aa92c3eb075d1b66230845686d31d7436c8368aa4715ac97148c191ba2302a90c59d25c50da62cd8368915f126c457551f808200fc307551d8c5249521b4c3690f5d47ae24d91eaaa3701ac0185519880610e2a80c5091226540426155178452182aa8ac0e504fa34e2a89c6990e5d54460c485631a8953362c394ccaa1f1264868550d88121532945c75925154c2e12f930aaa1717cc1d0550987ba34e2a83c5250a36051aa82c3dd0f89540e36d845aaa0318a41cb9080a99b11e4a6654ff8eae1882a7ec6b728f553ee02880530c4d4cb63a38307265953e635e862f0e86185a20ec46901be1ba433d841ca6db023406f936ca9ef1adc84054f5a4ca04caa79c105024d186e08281570c3553c601a8039098d53be440886507411da631787430ed143462f190d09a8b10242bd854c90f300b40178d448dbf0e7439c85e107ee156435488e110f2238c87686df08354c6e06380fea4b74c6c92d54ad8bc252b242fc4c3111e217a92dc55924b5244e39a8912a97b1cd4a5e470d8e6a1c32a76c3ab0869244e3a289128ce3020c2bfc0810ce115862bf81890ac1215e42b94d0a9d7079c0f490c3251a06e2457c8af29a143463a788fc8e1b178c3a194a88e0b126c360829b0f1e1aa4a6890d10e0a1c3445754e98da21d6c31154e7821e04b2457c78f115222bc47e91170d020d52996c735265953961f583a6a9a31564a6850d18ab20fdc86854aba956063a91cc7452471538e016818ea9c3046c0c754dfa80e182aa6ec0f50179434686894d0a9630944a5854db991231d43168c7ea9b318d46414ee9897e3ba2a6bc7210aa153562f1875104a25202a68c49b29a1534e3ac84fca9a30fdc29f54cf8f96231aa66c3ff21ed532e34394c98d2a10ca1c7c38f0759531e1f583aaa98b1b0437354c38eae188aa60c38f074d508ea118066a97f1cfc32692050c1218341f0838d0d6e0e9aa5ec7450a121daaa5dc16d02590f1602983c5006152e6042852ca96f18ac64354b582d20512639c62f18e552ce027804d03d552c63a186bd0c5e185c4628768a95f1aac15554ada9522422a55c029095952a63c6849b1b8d529e2c3907aa1ef1b6c87b51f99d9e12742b991f91231210e14d830d04a20ca4160882d10854c2e36a82dd2616188aa52c6290dcd528e064845693c304340a2440d895210342a4448f8bd627848704489891e122260ec78f1839528614b91a095b31ab43578ad8a93f0d7ca4e8c310c3944fe248913ea61b0c249864bf38c6a2fcaa4ec3330e8e1da29eac5e327a94b1607b92c4a4770fcc91d43c18b320f02487c5e3121d24362f5890c814f1a74053546582ae51929d7c15f275d21fe071887e8a27056c28953d3879a4f4a9ccc15727314ade1f192b6a5e7056497950778ae241da1c9c05307254cc63a69330a8fb0584a3e547387be51ca9fcc10b27f1254606f8950a937169c9f4460582a207c2278c60509e149ae03a926a908b1d4442252978cee4a5a8bfc49b22fd47ae39c91eaa17700d485d53518d7e4d42a38c3df28e1519e0ac9466a27b)) (q (ReplayFast.packedGroup 6 0x179c23286a9066e2aca2f3c1f50ed2163425195671636179c906d29717e947563a38b3516e60ccc3b58909109e54823b4c76909962aea325c64b0c15324631691d526124552508c07f24412316068908c8f6b156c5fe4769a8d607d219bc6bd0c5e0cda310c35915f9179e3a3862f2b1a23148aa41f5a36207d22bcc75d06ce166a19bd32b22a907d626581f518b20cdc1b484cb0af217842f18c7d2aa2321a19bc4cb066e15645fe820f2b46160c55d433789962aec10785832b460cdc2f085e318fa321c359875f0c962844acc88e50ed10cde2658abb0b06083cad18bfd066e1ac457c4337861a1cd424d878f0e8e1f2c41b88fd10ee52a448484cb1576160c10795a317fa0fdc19b8c7d0d6657b428285db08c2106c1cb84bb16ee0ccca4e831b0c52545a19bc85f073a141420d84610bb507d62658c590992132c3a3830d03ea0da428795e9066e15a42bc85e30cfe324428787472666321c35b875f0aaa126c55d85e721ea14fc0bb907b078e1b4c85895530442189a2f3c747120e54748aa45798a1e57b219bc3690aaa143c24d87350e8e1d84186878f1bfe4164a5487cb1212221c8aa876b29e213142618337066a0ccc93183d91e5a05a402d853120960fbc025838520a60ed4436886b10c61ee423383a0878b22cc2bc41f583ea159c2a9873509961d1c1868c8b148229145fe820f0d52491c2f18677190e1d7c2f39537115e23b4484835706b22aec59e85830daa4a0cad0959f235a0f1427c920d0c41179e2f385e5147e290c2d084c902f605e43da8abb100e22d42c181f30af234d2923c3f70996126c39a8747061a1e3c47e8851115214fc0bb8abb109a215ea538b3c909b0c3442641f589960c340fa85591916491c5fe41f58b42126c39a84cb0e8e0c343c78a43147e57bc1078bfd15f20a6442b817702f605e40fa8abb11fa160ca758851264557be265830d1916491e5bb83330e1a491c64355ed8e6a132c3a3830d295257ae484876b295b0ccc5bb53338e6a322c63e94ad266557a639a85e12952322c4849332abcf06240f2520382e6480c29652638206498aaf2c29b069d1c3639a870cab5b1d7cad655e398d215bc62a43a9871a0ea2928c84f114e4942af0d013201a16cc7ba55df8d9a1162aeeca8b20f707ec1b1859920f5576e23286a90dd157660fd81892baf0d8cab755d58ab62d22ae9c0df221557463548adaab9f0ffc21d55cd8e8e1d9c3b587650b7616dc07383dd2b790bde07282f7106720cc0f755cb881215429b8c15526e157260248047065949469288540aaeb17843569574ab8f120c2ec55658bca179cab255c58906176aae1c5591bfe52a2ae0c695087555d63c786c70536238a399c733061a0ccc119930d2aea2142adfc737293956f619b8335221556ee3c782990d56238a999c73326655326072910aa65f120c8eec5870bb1474e35a848d07e60faca6493408d03474c3d144cb89960d6c1868747265e232c420883b252a1a0456583330e6e527418c831706560ca413991dd0fd64af28eec21723b948e628585b68997132c3a3830d252a168414c88fb2662445c3618921223e15c42b79239233e30bc59188d318a548e634084cb05324cc436188fb222e248488f85710d7616843b08c1f180a48e454555b987be1f12a53c205294d56de88b892110aa22b424e85730f4619ec2a055b58d420b7a265c68116961cdc26551c18ade4702ad9c295266156c606882dea3bb206c40a825523ba08da469c36311a5132e3a3835b061a550c99788cb108220ec3408333293a0c643b5832b02060f7c2658d74ab5f1fbc9b255ad878e140a881c6cd22051a063a3873506b60c34aa1849909361a045ac8b5315960a6499886c3252e2dbaad3c2992b4d56ae10285d8ab534afc0b985d6ab4f1afc99855a58d1a1a5437c52bf8bae51fc2ec45198bc64afc8c141ff8b0607fc2ed85192249568e2b3848d0bb1566e617959b16b1217e2f0839d10bd51263639448a48f160492346d987621b6437455a1830e03340f4559f830a05040f3430f8bce0c3c3e554a786c6529aa80c7352a0156761b48b96ab370ccca5e55998d921d7c3258620aae71b34a9c4d31803e55ca0fac5e50bce07d46985597900607caa6bc5910812535ca9a4c338d9230caac9c5e50bce4ff469e4369954a0da41b183670e8e2efc6368b25061a4a52abac83b062d55ce036812caaab01ec1825537914e126c29f867f295153ae0fd94eaa9bf013c02681e28ed34ad4a6f470d8e1a24243b45521aaaa236a9fec17902f607d2996d5750c391a06199835b061a1d043c7932f0d024cb2985c2992661312648d87a294d721ac9fe48d38b320344985476d82d2521a1b4cb9711a62efca7c878f061a0d643b68aa5164a31a41b48c352a6e2a94a9094f883eb1edc0fa476d861a53e453586dd0eda3122ab2c7b71a7a07d640481f383e601740fa4a6b972e53e4535878f061a564c6348c35154a1654971953798ca42662f19098a527062494954f9972e0d6c6364a6baa6e29aa91cc3c7247129aea7c946b14d553e61ad8aa728d70624839510388f6440a0a5d2f902954c2e36d9255078e4234a35845707fe0b841f882fd25bd4a0e150930aa4731d7c2c784a30a0613e4310813f290d4266317928091a7234c5df4db18d9e239416d828723b5234e84c88d32ac9) (q (ReplayFast.packedGroup 6 0x480e04f818ea3e30fc49fb51ed841e16328eac6bf23f1474e20488c4a20315c43a59100a26f0574885512186ce167492050f386ce45f2876c4a30b1e559a868c3070e7a371a858c3ef08ad1c5622a845901a2167a311c6d30e261c5431190b105930a0c11082c904c1244e4898c311d9d42ee3f9881725b1426e2079406a13305240a1875925f13f6e3bc84e50e5d37fe7fd8edd09763faa6f4cf8b1f3212ec7664dab8f920e7492d4c918936130a63bc3ff130f11ec21949818f1a470c24e91ec8f6f1edc400817c89670424259939886cb1ad41b248db82061f1a466c3f711c522fe2f4958491530f64a85489184fe51f2446c06d24d5222e39c924a8b371d742cd48398d6a54b23e4c73921d917e635785f88ed30fcc966475b843e2602386d0ab010e013422b45e78d5e17e411988cc8bcb18b463b4595a4621f2220ec75b2a4d0da62468439086a4b54200940d26810d9624686fc86330d6452d430f88f611520fac78f061a1d1c0fa83190b2a0ccc1878365083a57541b4441d8f1e0c343a381f506321654199820f0839165628484990e6a1d842f2441d86320c3c1b281f50e6a132c3b08b770b4212642a9830d0f1e2d242ac8b590afa48648df85d7257e2dbc57d808102da43441ac829b04a2099c42883551eba42ec76c4319861e0d940fa831906d2156c5f1431983ea0d941878b530666154c3b091f1041e16542be9219237e56a495f8c3f1642020412882671fa10c3e1b281f50e6a1d1c3b0830d0f1e0c3c20e83690a02143c2aa8df1063212643e58907297a0ccc5ac953114c90c6620e83690a1e1d840fa85011be20d9439a8747061a1e3c5a983330ed6242441c8dc709660c622f2d4bd1212371c6d58df10b1305cca5c8348883b10742848499061e07d439a8747061a1e3c2c48333297a24244838dc71122178c6d58df12812137c3868ab28b130c3c53284df8dae162220ec30f06ca154c0fa87350e8e1d84186878f16a60ccc26f85050ed6242420e94a91b8e30bc24b857d2acd10762f18dab240630fa187c1f50e6a132c3a38761061a1e3c8f884990a120c3c2808df108390c3e10785a123e2126439a84cb0e8e0c343c78a43147e2ddc19994bd157624244838561109e371c1878c590bca34f49fe88db299a2cf22cacc2f0ab22f8a2c6c4790bb115962c8922286cb163424c849b06ca07d43a387610b2a0da4280850f20b230bc2b28be30bce1644365850f0e8e48648df87a7187e2c843898c9104a230e47ed86b321ce099a2f3cbe3188211943548337187e1d6ca9a45958b1a126424d836503ea1d841078c2f16a615f42b183332b52404a2c6c36503ea1cd43a38761061a1e3c2c685e711160da42808df10ed223f46e39137117e242401a876b0666261c532922106ce1654879488b8b1a0d9436587350e8e0c343c78589115222344458dc6911b0d942c686cb0b12179c39a8747111922a61b2858d0d9616242f387350e8e0c343c78df11b8e2236484888d0ed5222e2f18dff0b7e486455945e786ca163436581f50a1e1424ace8589152d16360fa87350ec216342f383690a021da46f8888a8b2b1cd43a3876b2b360ccc2ca8a64911b0ccc532488b86ca1cd43a3830d0f1e23f46e39137117e242401a876b06662dcc4c38a65213257341b3952316dd1da63a3830d0f1e2d4c199876b121237c46e3470d8eb64864a93856b2425179e2c683650e6a1d1c186878f0bce1c346e389090ed60ccc5b9909916de1b442c48a648e1b178c6ff8df10b7e48648df8b3106b22acc1b38dba8bcf1e3c186874706ca16340fa873516a60ccc3b589091b8e178c6ff8df1187e16fc90c458d86ca07d418685050a1e1424ace8c4109be2d4c2b18333185e1c3461f8a9706ce448226fd09b152d0d9626581f50bce0d9220fc88d083d0d960fa87610ed214241b285011be216321b2c1f506ca137c3b485090e6a132c3a3830d0f1e2ff442f8c7d1116178c6f88dff190e172c994488b83ea16343b4c4cb1889137e3b4876103ea0d9426591d523e2474c2d085010d6a137c62c85651bd2163226fc365099615b4af685e30cfe321c29c86c91152137c44588cb0e2654023b4c76103ea0d948ea91f123a6168428087690e6a132c3a3830d0f1e290c51f8c7d18b2178447e8dc7117e2424910c56d2b99474e0fa87470ec20c343c7959d091a159c107905920a637fc7ce91d30a5a039c940913702ae05cc0b481f907ba00d48098f2d100e0cd402387c4a3e3132c0fa8c44a3ab1414287959d10ef12342b391f086cb132c0fa85e706c91da62b2905886cb1d840fa83650a020da43b4850f1be11da63c7830d0e8e132c1b283690a1e1cd46e395ea8bcf1264622436586ca158c2658d4503122aea2c6c73509961d1c186878f083b371c48494ad29790d9610785a103ea1cd42658747061a1e3c62c8c8b148628fc622849b157616345fe83f70d5210742f388a90a7e0d940bd8179167a0a6c36095652641179e28487350e8e0c343c7888b119623f426194bd1be234f41cc85cb2b7a11a46f0436589360d9429f441d8d52126c39a8dff1f3a570c940913711fa23b4320863f02ae21dc885939d083916360fa84cb188a1424af685671bfd0d960bb94a683eb07d43b4858d264a07d43b4858d0eba0d9439a87472a6615e490c86952896158c1b4850f23aa) (ReplayFast.packedGroup 6 0x27fc6934af796321a4434d8af706c6421257bca6715ee2f4260cc03d0bde17b404f810f00612bde58c85e516322bdc2f48b1918f6321460c4af797be56c457b4c19949658545574b3386c646122f2cbdf0e3e1a2438b862911ca1dfc2f24b1998322b0c2f48b2d0d221a2458c8afd2c2a18a437c8b32ac3358645964c7b8bd617bc143826495ef2f7c38f85e90d121c5c3bf88e5179e31ec57b85e52c29030e0619623a29a587e40181eeab630ccc6d44cef99de34043098cf4990b1a4434d95b093ff27fc6914c19983217ac2f782af04d2587c6bd4c1998320c342f595e510a6235c8c18c86983317ac2f782af04d235ec38f871717be18a43bf82af0bd632140fa8c18ac430d64b0fcbc904a22c6260dcc1b1855210e3a886c506b2210a5efcbdf1c164dacb0e836d06f22f7c8998b33166f35ecb0f8dbc966717a42f58b33166e18ac5964c85990a2ea41288b3aac3b1a4434d837906da0b72b0dc583246d3206b0e8dc898e7586c69545e598e617a42f58c890bca3202939d27307be0f746eb5273a4e637ba50ec5e90bda2872b0ecddd0c2635b2b0dcd230c2634eab0bd6171c154dae2f585ef26d537062f585ed0b160f22610cdc10be6354260cc5e90bd6308460c56179af6184c6e94bbb9776334a6b2ce0b1b8a17cc6ae4c679a5234ea5efd6170ef617a42f58d6523be0fc4633837b13b657d4149861f221a17740da81b717bd58369b98d0ca6eb2eac59e835917a118863108b469acb4dd46b2960ca6eb319c344912698cf0db43488c670d3617ac2f7829304ca0de416e4d658bd217ac1f8937498cf17ac2f7829304ca0db485e8c672c3a3594b0d96211b79586e2f48b2d2c363572b10c5e90bd60fc48ef86f52c3f0acc6c94d658bd617bc14982651af5319e2f58c67164e2e641288d6506b22f02b0ed6170ef60dec51e561b95fa58661198ac2ac2f17ac2f4866705265734b0656158bf255dc986561387e6583ab08c2932b99583e148866c9a9f354c64e84151a9d5836348868906f21bf2899c6910d1244cab05c6910d121bf2af6c5e90bda2ed41d685672bd92f7e34c8689086e378c6598dc517be33f667e8ce497bf10545ef5609993634941538d20aa3717bc2f680732a35581e6c48d57054e32b2b02c27704f6351a131c5eb0bde0c0417e8262ac071c7c38b87809ad317ac2f684ed079130a66a185f31ad13086610862d185134a66948d20a96f52dc63e560185d22cf2affc31525e5540601b82771a714f8634c86892a0110f614693e107e610f2af9c5ef0bda57caafec3151aa957ee6ae8d93054e32caafccd5d1b5a0c5467255f7850e41aaafac5e90bd601fc03e866a98e717ac63955f383164442628c56d18a131ce63986350c563212639c5e90bd631cc63d55f18dc6364aaf7c3090e760a6411991a122f20c5aaf6c6990bd21a242f683e908720eb2af5c78107e646029c8c115272157a638f85e90bd61c5c33382870f0257561f9866a981f303c63555cd87e219b2ae1c0df2b7b055c0f74c0fab3a303aadbc3ef227e14c2895c3ef2255568e7a98e3b054e3db2ad0d59d18d5566e7ce90530b5a417aacccf9d20b216d482955858b6616c4828544587da51129a2c7410ade155439a850f242a4d1298dc50f0ed50806100931aaacf198c3328086a69b128c9a6556580e201b4294510f8d9a014c02683ff221d554603680710a6110fe366868d087e1bdaaa1c3e507de1152a9bc65129fd4f8601f93e0aa67062486f55318b523de2168c2d101451f6604587d8aa5b055494e5237821a48daa17c053285d549e39c855b10bd145e48c884f123620ec48e882311c21abc14c83090e7608cc2fc90cf05520c5ca25831d0bfa0f6413e90be858b227c28b42bf858a19f415f516d8d8a45b2928c573093a56dc9288355123219f43d1550387fe540aa89c3e3079115463c995130aa1548e24c874b2a8554863a487a2aa2f054488552178936485a111c5eb0ebe0f1c36995ad0e5e189c97c8222aa17102c067845eaa0302e421d466d8bd617a4336535186b64d428b6c359109a09448b682c0a9d7026401851bd88fa46f2810c5ad20410c3e1ff830e8bef17dc5c9463b974607d45e545f783ea2ee21cdc39b0c7617da86dc74521b547b62b391eca9c3087415254b9886606dc21b51cd88061ad48e654ad9fd617cc7d64c1b98362f429f5c20503cd2ebe9f58bc8962b2c545d7549d876251f63668454a8970ab407082a8a7574eac3fb53fd89962e2a9fbcbbd09962e529f5c4cb1741485687a9214a6832e8c2658bca920b0d74482533d89962e12287c50f2b392e262658a70920b0a6c4824b1589962e22585cb0b06b62c52227c6a1089e0b92999c74d0f45131e24d839d0ab2131a932c103029e4992995c58708ad496e1ce925b1115424e3c5830d2126433a81ac62b20692ac63158ab0a6531afc3d053258a0e3fea98cc10502ae4faa984c30507014b66369933ca59b1bc4351528389061bfa8d9c36722cd1b2e36593188af715ec8d94c2389d6140260dc1f51755304e52c82e914912fce6098c230c5a306a5eccbf317b14a06317862b18f149ae5e291eb1759181e39f8606a4bb196437f46078d961d54303524b91a24c7c445524788aa446e1f283c88c0f1acc32c93ef2346181c37b911b0efd488e05294e0a443497495e5213822a))))) (q (q (q (ReplayFast.packedGroup 6 0x363a6cfc4491b16169c6c7cd891ac710b49464c0384fa09fc13c8c031afd351e08293989a2b0f3c8844cab87a644221d6cdc5291e3714b1b83ac98b717a42f78d61252245a2601cc5d1a8d287607793c0875b0eb46018c5d22810eb66f98dc518b62874a3981ed147a0eb2640d4430f810eb66e285e90bda591c62d8dc5143a49cc601938f187a51cc0af832f1b8a287402085e90bda2ed41d6807108624df464087c100ce452c442846f1b9232a49ff8d13016250ec84f8cc709aa4e4467b4c81806e00ccb1c4c3da6d64e4a601cdc518b617a42f68c3d180632049bd8cb0994704143e34c819b8a316c61e8c030e3e1c5c3c19473143a17a42f683ad086232ac6548ca30eca16d42b38c6a987b17a42f7826b187a09fc13c82431a9130f613585eb0bde36a413882651aed300e601947326fe371462d8a1d24e630f4a3980df006637142f481c52852374261ecdc518b6287461e8c0328e6037c019937f24e658cca148d9c987b300ca3980df00661c7c38b878326fe371462d85e90bda30f46408cdf075a07142078dcb258e1f4468a4c818eca31ac6e285e90bda159c1d64c3d980651cc055871f0e2e1e0c9bf8dc518b628749399633187a1d94af68c6a987b32046e54c03a8e64dfc6e28c5b143a49cc2f48d8f18064de461e8da1190207146e54c8184fe51cc06f80331b8a012c96387d100661f043f285e90bde17b45da83ad010a103c058800d024e090cafe4c3da8e6371462d8a1d1b1e300c9bc80df00661c7c38b878326fe49cc020872b0bd616d46cf876504fe4e349c78dc900964b1c3e087d10fca4af4283963d176a331c03880852722358c27f8c8118794af63488699257a33dc027939108b14e3eb198dc4a71b51cc6e28c5b143a037c9c7938d2c6637229c6c08d006617a42f692c70fa2507a601d47301be00cc9bf8dc518b628742f485ed075a0714207819d271e023405887d118064b1c6e585b51b91300e601827f2719590e149910c9a2b02c4a1d808d1992242468a5639993a31746514c0384fe09e46cf8c5d1aa52ffe38f871717fe1df460156358bd217ac31a862f142d261e027898698b737142f485ed281a3714b1c8c5a9943039406f8ca0ab63057c0a88cf8877f13541df4c5b98b651ca9c9c04b009235aa8d3d6351b9945069b5916898b745040f686910d1217748d38c6b0dee316c705537f82be05746d04d9981ce4dfa605cc0b0c5a30226b1c5eb0bde09925b6cdef272637425b5cd632b6236625b0c5eb16c22db4310863516d558fe0859370a83f507c1d6562f8e561cb40cf811ea8e758fc69f8dc5291e3714b1b8dc52c863334b17820f28e52db62f58b6d16c151ce2f485ed08a659140cb81a9035a51ccb23c40f075951ce9398dd31bc637cc7058cb31a3a3394025803301c64ffc0ad87d10f8a51cc13e8dad06fe364ab22c6890d221bdc8d38df31bc6382c70085af2c3158be10786890d221bdc8d38e0b2c5e5862b21d6391b89583e34885e90d1217ac333960f0df959061ad8318a4c7053c931563f9b8a58e46e280bf0d221a64b198458ac7b17a42f684b9075a37642078431287632a246dc14f11b558ee29a84db253946062f485eb230158e61f48bb4a3031bd48c056378bd217b4a0656359bd6135467d55f19c1657c46f156338bd207126fbcdf71b9a136c67d563186ba0c62b17cde31c0e16a46f94925924a58bc26684d119e958be6e584db19f1495e0b29256867b013c08a833cac5b4fc4b15c7db015d35a61f28d68ab2f1fbcacb5425a84a50eab14ca7f1516156454f562781be4fe2b12c71f0e565886027805309fd587e6328c1f0aaa314ab0ccc5b18d548fe026923e98c705440858c62aa271fbcb0f54eb87de14a2a33c3ef16e141ae1f7852e98b717a42f58c5a930f043487048198d321a244c3425382a60c9412983411032212260cc5a70c0924260268c188ecf17ac2f69512873714442878514867b17bc2f6803b29d508d614182cd20d5042604680e1015d041e48487668027201c4238805101e1f940ac803504ee0c54a33812706860cf400380130212041c3a387350f8a08d411c87cb0d5e231c1cd531d8d5a4c729e0c2cf278120ce0828832abef1a6434481b708664a32af5c5c50a51461626488f0a1ff039c0f84dbd809209cc3e04bdf838e0522007c00f015d2f1e0ae90b49067055c093425384e20c9412942f381ca20cc1794afd81b2039466042638d221a241318afd2bee1be257ecafd0d12239487f8b2d850e573257ec71f0e2e4dac63d877e95ef1c7c38b95e90efd1886316862b19111796678810d19a90c663108bab15ee0d5c5ef8319049257ac2f2918486332bdc1ab862106321a4434d8afd1632421257ec62115ee0d5c5ef95eb0bca35da310c5ef0bd209145d58af70bd609a457e8d43165a0d64b0c862095fb17bc2f4824517562bdc5ef831f1a922bf42f58bab2c422bda596c5eb0bde09a42f4824517562bdc6a18621165a08cc56b4b2d978e0d6459643198bd22bdc5d58aaf06ae2f7c5338a790632589452582330bca36f257ed61915f95896348869b0bd6428c9c082dcabd71a4434d85e90bd631ec16e82fd190a199aad8c32719e546166d4831f1aed36f66a48d5b063e31ec6a14af797562bdc1b78dbc990b1c7c2f485eb0e2e57ac3bf4b198bd617bc141826493ff) (ReplayFast.packedGroup 6 0x6ac044405d811203340d5801700ba0eb46978cd3197612ec08180dd025234b43f1935f0ece1fbc9d98d2a819b0224b178095807617bc2f6923e8113005c65980e1011203e49af8767019a36046928cf11b0e13540d783ad072e1a64344843b012a3622066c0f901124d7c3b38017075a0e5c2f485eb0bca096458c837f19d634bc69d8c731a561354066425981f21794044935f0ece32cc06b80170e3e17ac38b87831632096419e8cf91a0233cc6778765173d0cf658c871f0bca1c5c3c1935f0ece17ac96d8b9f172235bc26a89250892331212ccb1913fe096468183251af5096658c837716d503e612c8cb2811332cc0718de301f232cc07080d71982111419e817107de02241a540f9867a022465980d701f2111466640f981f2179458c84d7199633143098cbe81f317941f78b1906fe03e426bc17107de0d2e38f872b0892140c29440f9875a17a42f58cb9199632fc661832513322e6c4cb85f301f20a2465e433d9966038406b8017197634942248445002e179411a8c731a7634ac67583ad072e1c7c39585e90bd634dc28184db019b30dc9c08d28811332cc07080d701c6005c1d683970d321a242f58089019a09642e887670b9617146758cbb1a4a34ac6998d370bca08d426d841918e610ec5f0425981c6378a066cde30e3e1cac2e885c51976111428140898e3e1cac044858109f9022665980e101ae005c1d68089019a0cf41a5825919d617242e78925012a33ea1a5c3ad0bd634bc6648d870b92173c2f28235124a37ac6b7841917c10cf61d683970d321a2421d85cf1a7d09662d080e101ae005c02e8061075a17a42f582591976349469585e5046a0e1426a8c7307722f8461b886b073a226c2884259875a17242e78925012a3802066c0891966038c00b83ad072e1a4434c8689086e34b467b8dc91bae135406685c308a903366eb83ad1bb2025620c84b717a502262d08cb301ae038c00b8061075a0e5c34c86890bd617b43b3940b086e34b467b8cc71bae37742298ddb09a207f40448d131212337425d8bfe811313441d685e902164dc4549839d14f5015683a8914807b0e1404940198216024a00bc061075a037c06c833d00324df464985e5046a32c464f8445194e0e143098017192e00f464c810b00aa0ee422e936480ab111465384db089232ba01ec3ad088a329c1c289090892325465784db282623c200bc0df00320cf49be85e5196203646498235193e11146538613007a01349c88016807b0eb42f485eb007e28542f98c9c802f005c01e89870032037c19e80d9192608d464f937d0bca32c42228ca70c260eb49c08c9d0be60dbc38f86910bd217ac6528bc91552077406687af2c622ca200bc0df0032326419e80d9192608d464f937d0bca32c42228ca70c2603541d6871f0d2217a42f59381193a17cc00b8c15194a2f2455481dd0f5e59045cd40178032037c19e80d9192608d464f8c9d042e0eb49be85e5196232540828445194e0e1402a80390112005c43a93c280330eb41cb80192bee3662049c05d00c22bf200cc0d9199a067c00c804d0076025c8708101067a08d42f285ef0bd24a4402a805d00c2017c06a83ad00721c7c34885df089211145e182591ba234046bb8d1b1ab6323c1c28987182a085c67187af1b720c643cb879910da049c3f187e910d61fec3d88813076a025404990a5273e135c2b988e30bea06041a5880c90db17bc2f4929106f227d212cc5ef067a17a494880970032112422280d504b208d41d6871f0d2217ac6858d0919d234449e18217182a184c43987af1a1e2f2440d831906ba4bba12cc5ef067a17a494885e5012e013401d90e102020064224844517861cb438b871f0e56154411a805f01aa0eb41cb86910bd62c1c60a87af10da0c6406982af153a30a42f98c212786352c30988731792206c1ad8258953b17a454e856f154611e49464c1583b60b3c0694b07875a1cac39685e90bd6047c6768cef036617cc60a8c4c90db03442f7833d0bd24a4404b803b0892111439687170e3e1cac2a8823503da0eb41cb86910f5e079c18c898710da336c6b58d511842328440987e927622c1a650d39f062a2c1e1bc8d9c90db013401d809721c2040419e82350bde17a494880551af60eb41c285eb0c264f0c5e4886d1942352c1ae835b160d32861d680390bd217ac10b85f30f6605ec6264bc38e5a1c5c38f872b0aa20cf411a8055075a00e42f485eb1ae6356468c8dcf1c0a085c1c285f30c264f0c626886d0f6605ec5e145e587e2460200cc33d012e013401d90e10e561cb4097811f020206cc2f2823500ba01841d68449088a00646b98d6b070a136c57ed41102690066395872d025e047c080833d00ba035457e9365026624941928019051e369426d8d9c95fb0cf403087f50fde21c44018afd1b9e169c0f94afd825e0eb41c283b52786136c4928e0507de46022f2c12f00ba01841d68449088a37dc6e68135070a504219ec0e501ce1cac3968afd1942360c02680970076438419e812f0bca36240d081b3023d34362d3853509b649b409a45e581ca328457e80e71b060cf4026803b012e438408085e50892362a2f2c5a703e6200c3f793650992136c3b38d80867b013401d809721c21794678833d1a1a367c6c793cd1b531f946d0c80503e5363e026803b012e43842f283ad097e)) (q (ReplayFast.packedGroup 6 0x6c9aa4c9580364d0a1e0c01b0781324e00d91ac991f006c8e24c8180364782626c01b235530de00d91309207006c4814c3180364492614c01b21dd101600d84049843006c8704c19803642ba60ac01b215500c600d8030810f006c04343bf82aa0efa5bfc3cd06952c2e585835f06ba2dfa51bd5bf146e241a5ffc13f03d5052e39587210e4e1c640a54be180360fbc88c4bd382a604ca5e1c5a126892e7e3ac8fda9443012c5104b9b8f1a485a4d6c32713592e4606f8c1884a709c41294b6b8e96494258ad59d1629244e35f891292db523c4b646278b32189a4a9c55712a50f8614c83e084030bec1004b6387fe46f2263c739098d113e36d844e96531ab46d54b078d5a496a03cc14f00f12bf61e6940e8c970f94325433d859a0cf254ec59323a52a5606c93949527011c797485f82d605b43c247438e72217a19bc743066d0da635a836895131d24abc4a818e6e527a53dc6cd28ad29063af92d88bcf1cec2f34a3b8e764d9a51bc73726251b7e3c686de814f1a640534a3180724f4a515cb630759289e1c692b680f3040c0934005882a51bc3e880b1000a004403c4a2181ce345250dc41512c52856504855513dd27d6343868d08b127ae25f8103029e4b4a4efc7130e3213fa4ecce391f2a10547c349cb82be05743b549b980a6013c25194629367234498f87c89033440c8c4847b0d6a0ffc36685ed0bd61c7c1d6940b072e115422c883926ba20649c382cf22ce159c93749b18036440c8c4829108f61b341ff918d08aa54e407783e721561c5c395871f0cda14848c784fc83bf045499c91e881f3085c07c414583be05124d6c2b304de42ea4d4d149073526864d0850f18d6141c54a49a1950a2a042858a889333057c2d881f089eb059c0a1814909ea4be24cac6b522ea17ac3c490d526920b241ff935a8ca7194c7d1498b8036425a4c2c01b23e125fe26d93f886ab126c3a686bf06b652a438893211232445c3d1853706a925e60198c8092ef056406f8013216925d61ea803901ce05743e049718066035c3dc496d82da0fac298942b292525ae06f80e71cc525a600d82112249189e00d86db0ebe0f1c31388c52a16097c87791ad0282140a4b1c0df27fd257e01a80331c35255e138832506824fcc09c495388ca470c2b690f5117648e24a4c6ab052e0ba41544945860e0ccc039493583a2479a494c03724bd24460b281150376050a3cbc15502691e0e00d808722520a443bf4733803603f484a91290efd1b2e359865928f51a9600d804f22b9031606e80c48c9713b408b802d079117d61908bf08a33408c72b8415203901e601c841507aa47d203bc2e9294100ee82085f31f85006e01d8a410036252203ac7550f51006e00d8a310f2e25b44c283670b3a490497189a1146e1e0c5158737296101a618a8f4c80831d548da403fa61a08cc8458910803701a400d86a500ea01dc1a489a10a320c1c0208333126a1d1c01d807500f21acca8f85f5007e1c4c36585310a1e403a28cc9a1060e010439b851913d501063cb896b1366286c4269147133100fe3cb803f008227644d489630d66192c305835913be18a483345198e8e46943cb803f008207d449a895f135a1acc325860b1792126c314851880372684352873b0f2e006c03b830704c21ccc4b583331252179c4a9492980761e5c4b886290c5a53a44b447338d4a28dc4dc83590e66255a352c6a512fe25d44bb81f512f11a9601d898b0eaa46cc4944411853645b2039c73b249900ee208803b13ea1e5c039803f00ee0c147d6441193ea28c450a89b0807727d451889b1142a26144ab894513ea28c44d886c70f161e5c039803b008201dc14b86ab04660c145108feb1c9e364439f86a5132a23b44e5841120d125164d88a370e8225144c24a1585d2255a352c03f0082547c30686a5294927fe18a8e5093eb26c44c28069146e1d044a2c9f1137101a64c289570dba00fc0208945046601a47dd86b513960e744f549f186124a524dec3151db926c63cb896c934f1d2c4d346c98d9254da4d3c5710f35192e359864a933300fc02086b30c16192c3149183144d192e01f80410c95265e18389088f331cfc3064797937226844cc8797128a1e644f58797146201a435a8997139526664ab95a70f31265e1ce8957130a23ecabb906c932b00fc02086b70c1d25f635f86e6928b010451088311461236e02388da926b27644ca81f5136124be3a6909292570e741198fb88f2f27ac3cb8a36924b25f483649098bc24542439c50b0e8a1daa3ccc799213a2902436c1a320e51ebe8ac8f9a8f331e642fa47ad82ba3b823ccc799126a16743d647998f321ebc8df859d125d1ebe0fa91bf0b3a24aa3ccd1bf0b3a25123cbc9a103ea26e23c1c9a1130a0ccc51b45f5934e27c451d81f51379170e04580d72c564a7a26bc7391bd90f86ac185f8876b0e7483643a980a20134350869505c90e860428083074217c49a5812c86970e14033887525620ed219ec0ef2ac509661f083a881f34bf495193b0819b1d4428c4095986252f2044c6ad26a5017600b808900ba06ac675405d8112017400b81a51a7d0176044819f00ba022400b83ad072e1cac39685e90bde047c04a80cd1976037406d8d2d1a4a0fbc94885e518ce06dc06a808900762c6400b8cd3075a17a469984bf13ba2f6c89489fe819b) (ReplayFast.packedGroup 6 0x16b4704508588264eda83fc3d528393f7e3448699086d3f3e3dc914d27e13f268a694989eb7012c0248f5a9f8f3f247e3827d04de3f3a7e3cfc91f8e09cc7ef4fc984e209fc13d8fc8a0cf3f441378fe0a0470574a804fdb82d2329a7d1c27f2a09363613b941a859b0b345e1c28304c128de24d8bc290d3178c3178a36802b0c241f095810bcd00366c684bb001a00544344f95a44202ba3e3c1590f8d3e167c28f951cce104c72f4f95882a105c8204f85a076398c20c90529e9f1e9c0e687a89db309dc13d8fac800b0f540024e519dca39bc7608ebf1db2054c7284aa38cee5522202c52315450e56026928d012e10141ca80309b4b146c87249039b4a1244249890313160c041c04f4d8a3645aa0b7c5d70ba605bc07d8984997b155ca1d423da46a43c211dc04d1979017e1c2885d10ca4b3c1db400f80f21fa43e98813047a08ec02f800e8ecb0f7c13f8765288d087610e823e9a9b042c1ed963f0a1e353279fc27f006a05649634f3d82b6057c0b08ec49e5f011c96e80c100021ee2770c15f25cd3b461ea94ef08dd38b643a87d69c0b040c9b24db982e214a25afc0812aa92cce70286a2957b141c8808571210d1c5636d871491831aa44604aa38a4a323c59948c18d7e15c44604a638db62d7a189c027062526c64d88abc948f298c5398a472c2a2a8a574cf85083238da1c9c3931b720f22572cf2f06424052460c46511812b86572856f0ae22b82572cae90ada2b925c6c74d0e921d2c5c64ad79e7a3cfc20a8e2c957b2af456b470da9461c3272ec0ef010d3946192889c9c7b3b947668ec11db2272475f4aa78b3e2a6e36b8074951f2a3c54d8aa69c7303b407783809c370ffc36984589c0b08941528313804a0c4a352c5810d4937de183874d2a9137b60288287010d2d7e06891da819b0c1c066425984b2556c1d74abf957e46521aac30d06a92d6e1239317068a1e1210fc21f048900fe184803e96af063c013831296a3121423f8086969f2d442b78571169d2d465ab857316a12d565af8b5b0ada2d525b4c7390e7a2da255fc75909f62afc3be83c723bd2a6e9088a9a97334b8482a44b580e612d48364b7b80fe02141824b119e763d0c3718f4a954303441d14a998466106a547ca8f154215b454c4a8f8ae215bc5474abf8eb22afa567c5ad0b56414255fd53d0ef92af655f835f159d26c64d88abc960b2c145e08b9906b22c9a582cb0516220d7c5bd4b0586ba0d6c5824a5b86b6296a6eec62b2c2933263148cc8924b0c24b0a930d0c52214c428878511c220ec19789249bb709fca1649ff93fe38f26e7cf6f1e9e0c547634dc5805200bc1524db9805a00bc18944ad895a1dba6d5c085010214a264bc91b19dd2b4e2f98ac387b222da129c21704a50b5e16b84410d452af65698359158526c61ae835b157914f61fb85570a7920664d888192ae5084e3d088ad238108461098211192e32bc29185d10e01325e1098211192e32bc24893569b4b124c248898b0f0a1bd41c04d9f87ee15026ccc6db2109222e31585f88c331b1430c487b8e6a4c6a3a3c3330e8e1daa20dc49b07ee0e74445924b1b1e233c2d4887b0835363e1ce91bb1115362e39e83092a45362624185dc9b07020c91242ff890e0bfc0658d8193ea1bf2514d4fb145135de1848908965f1b0c35f8b2e87230fb41c883aa9ae7037c6314d59820a57fa4d6c9ad278935460aa83d109aa0e6a0fbc32103ee369c5e94d4d82aa14548a187969a97038c9ff4d378e8215bc3cd46778cf619dcabd4869a80210544344d1b821605fa68cc5e90e7e1cba68ac7a10ade483a689c7a10ade552a685c16d28093426190813899f3042c268813499ef0d749304b098e9a1e84456856f0f16155424d85390cf619fc3d190d112311e862b7891f0f3e15bc48f8b090f412e3e3ab864d0e7e1dfa584cb090ade247c677932919ee31fc92c8c890eae1aeca7d874b0e9a2e3a584c56f123e4ca467b86c70e9a2c2267bccf91a12247c2b7879f11861d2c67b4d098ade247c92c8ba70ade247c4614cf98ade247c461856f123e33bc5d04cf78f3a2e4a678c74d17412e3e5c7862714dd33be361952099db04e4660d07f27e1026e04d80bc943f0fc424a48c18b6e230437249e985d25312466c78d119927261928c62930700cc01b8039006a3b4c70e84311da1081e1058207195d17ee0198037006a26dc4c1895505320c242fd82ad104220ec4f4831c8bf719d435586b1145e27248818033006e00e43148659143e1abc2fd91710559320632c86f691d30fdc8fc441f806600e42ac83f70d52107c66048c9919223a2101c2050b0e080c64085da93d31cf44f44ce9ab6a51d2671c1112975320623f898a8d4b1cfc28d87590efa1e0432f8661068e1a940298c8118291a963ac851b28ee445410186a4990332048f14ccb8cb24eea664c32f0f0925a635985810906407c893865b12d24c9c6184cc7806600e401a8e5d03623bba661c03700721cec2fe4cc1893653c265fc31d22f20ab24c3c32529e90426070826f1a9a042200dc01b130d32f600d912a9973006caf94cb1803656da657c01b2acd329e00d942e8c0f006c303470180361c02386c01b0e1907fe00d81fe8913006c244448f8036123a652c01b227d328600d913c993f006c894418b8036062a64ec01b26b1326600d9094992f))) (q (q (ReplayFast.packedGroup 6 0x4a043268c21048e291c2358ed922153d7e71b90a916224bc47aac1ef0f9f1f3c4b14f4f8a021d541b8922a895b14043aa87910dba51647a791f506ce1ea434884ad02e61de497d90c8895b0d9c280875528b242446d581fb26110a969a19000844b0a94017802b044a12b27a7c5010eaa51648488dab2aca1ae436e8f4f06ce1ea497a83eb13164c22782cf051ebe3d544c38ec29db33b648334c219f1638ec7b68f35184241fa9abc4351a1606e27a7c5010eaa42bc97a8f4e94ab1af43608a54a6ab2efc01f8c5e989b1c5c396872b18993b167628ed581ca3b529a9ce8f03de46aa9a5c15102ba3c8a9a2cf311e3e1b8c79553439f96184c7f751298d0e5702749ce9322514ce618f90bea64f0c9c1929006a63f3c9c78c831f1e454c6e2c88db907e64b662b492d8a6274a6c73352ef81ea1e0a35cc6b925dd4bc67278e6b0dc6398a96dc07100da14ba228d2db1db90b4622882d0a5df161428052e7820a5192971cd830a5d4b6e77f86e31de946ae7868ecd1eea3d748d58f528d731ae40da92db0eaa0dbc91552db8d7205b496d83ef2bd54b860a88e6701863ac296dc5850d7205b429483f325a6164448a52d9922a4b4e8298ffd0dc64182961cffd1dba12fc7f546b98b0a1ae295ed62920a51ae63aa922b06de535c2b486b8a57752b480046b99b561b7484892b725621d5491586d70f220dc41b681b901361ae494689f50e7e2e3c1f28392a56f0fbc24a52b18dba17ac2f495d52be14a8e73d80c31c5d4a7e0778782a5233dd479a95a31eba3d4c07c8ecca5033e5c7958f431fb22724806527d8cae021a854d0a91ed949e62aa8a9ea4e7028c069868d0052491a937c40907fe15a2936d2b527a149860e893be8133026405e525fa91e10ca2a2c5450ad110ce34486990865494634486990875047e396872b023d39d60238e7480ff0214928407b80fe01ec296525b87e619bc928c0810a593fb61e783dd1fd910362068fb0955305a485246318c6218dc554524d82e60d22549c46b152548fe1488e5ca4730a2472e4ebb86ce079a083c7371b8e041a5f4c6350c5e2fa2747cebb1d1d3a6e74d87d91ca5307614c8c1ca46b2d242328b5c9a33087c9ee8d18a44b00d4910c15722153b7e0ab815d1dbd42e6ade90b9279901a676180691ebd485e3e8943aa3e31aacae851bba5025364638510782ba441a745c04b00920114745516b804e47c270fc035007200cc70f4e4b847e4aec8dd4e379c9638da73ac04b1ce93b162248e149d6f09ec8b54e8f9d1e3adc0a98ec49e0701240238f02a3c7046c04f4e4b81ca392a71bce4b01d2038471b4a9381ce16b4549910a9c3b00d401b80331c393ec601494e29563115c1f291e2801f0c540074aab95622aac3178aa89d2f0ffc22c4c6f8c6e18fc3188c6e9d233ec413b827f1f813a1607280d91d0a3a5c2f98e90a4230c841938fcca41f0c8463151f58b3a4e22558c635156147c6015818e9eaf023c8924c2184f609bc7ab411f823e308243cc5ed10f1458e073804702a250cc8b1401989b60062738c0471ce1478e36b91e188b6101e22b84070791474e0739508a35b00e407391ac9e2b011c78a4e9381ca3a4a894d1291d254716a8993649d77055c75d51c182a255b40f7516b86423562894c0e922513fa685a914f27e12ece11f802f04364f42061c08b216a030c40282e9176502be04580330f8a45ac3e882e9015d3f967f28fe9079a3fb27f2c3d907a63f928dec0d5092a392a10fc21f048a46ee2f7872ea35b0f5469c434384ee0c541a151ab862a261a8b5d16b12e13c5602580491e2939c602480451ce13ec67d8827920213a1e0288283010d390672087d91d0d4676268918f89aa3ffc8c6c4531fdd46169f8927b1c553fe69da8f3a973316b42da8ff8959f2b3c5cc47ad9e7a1eb204fc09f03aa063a8c0c0e301ce38ea8a8c3a928e93c1e07391509d1f05640ab814f1e0d39ce7398e971d1e3a1474883d9258545e60738ff69f2b3a0c71d808b1f2939760268e5ca2e33cec7278a1b1fd545b60288086a2d74534a4851679ffe134478f515da292415c1e99046a2930f741e7904ea11b3a6494d8e4e9c97423406f80e71c95423671880e31ec939fe614908c9c2b452473e80d71c61383e70a8e7f01c603747074e7f9c6e035c73f4e1581be039c06c8e148abb14d42ae4ebb82ba054475d5159809a03ac043515181b23ab2749d27d24f23a4a8a4c0df01b23842106c32129e90826104820d010d451e2d98ff6a2873fbc76e8f1f27ca3ffa7cace3b1d9a3e5478651418d56256a89fd5cf092944f6345869d087144c606580fea25709ec1a1c15925e20d0a894c0db1cfd446682b85b320c126b60a889ac9ceb011473a4ed581b603847074e6daa8e200a711c0e51c463b547369119054e58b209bc103026d0efe02383bea24b588c06051199cda022c7114cab809632aa852c115028d424e15b80c2994703dc24a49758fca25d263bc6b518ed239639f90808747239417e83a290cf055c9e68ca30fd2002c433839e96ab42948494b4f969e2d5288ac1690a5143be02380350f7243963f791850a5143861f284ed02d214ba86ac04b221542ee26a89faa15f05c4a0250ab8416021a852c1fb214a1e4455d50a59c121e4c8ce5097811e05fa581c35b06ba2c0a84ac69d0d26116a849cde71a82) (ReplayFast.packedGroup 6 0xc848e04ea1a2b63a6e2cc84569d2b56f40f7815d1dc539367268f1d1d2a3b6ca1d913911e12c0698282e9161e2c02742c2db2416476c86290c1225200bca1c4e7987a6442a728c8f11c831fbc40195bc816702cc17494909c47022c84940b9a08a02e47f54d1b811e346a637c321063e3c5a587cb250aaa2c8a580cb01163e4c2c5874c61a5363ad23d2d2a30f4a07ba628cf3b1dba3fbc9db8fea985b3a8c1e98ea097db3a0c94d8e3a97d33fdc79d8f6d1dba451c08280e727312f3e2d990fe97533fb44054b65862a3f1259dcefb20263ff479690311e8e3adc7e14b27a0aa4b447ff4b0b8d42089c6144aed9e92417c77e9015209a05649db8ab113ca410a574caed05d22c9a558ceb3253639a2528d3131d61276606c80e51d2926265858989179e0d645d4498996162cea4a4cc2d250a3144630458d97d2163246cd0d90f2343744be46b98bda17ac34c8691248d18c631889d885bb1a1c34782dc8c631ae457445cd863e3562205c1571dc50eae39b90da859f00d485f40ed91b21ba202cc6a70d562bba01dc03b218e14043c885cd01da06740b6852d07d61b7490c925b13121c4c36b95430d1a4204205805928fe2ac42d0807b24924da41d580d315560b3c31843ab81da00ec86385010b9a06741d547918076431c076816d0a5a0fac36e921924b6262438986d72a861a3484084090a0201648e49249257e394476c478784522522318cfa12002418c7988f4b209e03944bf458d96ca2fb21d5d3691d75063e0c782c38eea338a0c7c2c32976049e01683aa821f4a343c340ed821e39e4093803b24321b7407686311d0a2ac48df938881db043c076803b031e4f3c2ec8500831f00ec36b8127021e03b40c78e79243216341f791bf27121e1e3c380bc8b1b00ec90c928d15611596961914285c703740748e98831f0b8c07b85d8824f043c09386310076049c0878501031e16322a3c0a71a71063e0b893e30a8e14b2076c03b237e39e4087921901d9049e73c9229007649241b7803b2432043c73c91bf01da1b743c88e851daa121409391e90371049e36e810f0f223b542d0803b13121c84742856507de486473c91bf01da1c4c36b87871a3201fc92d92bf2b52099c0a68fc71ce206e4206916b031e446ca72823f0202387c528860d03f234e44028fe518de1f9471181271c8258a418a8e9a8f2300ec90c810f1cf246fc4c4871f0dae1e44558807b24e503b636b93e3156203b406980290816491a76ccaab2c52418216bc2d701453b561f792e29d8b03840718ff69d0b0fbc2e592e29cf300ec739c367249139469f181c9156138d682284151cd5294668c95a314a1385613b82711f4d346676a8e1496af0fac90d952529ca1cfc43c4a55a5c23cb2529c15702a23afa528cf8b1f3a3b3425f8f94943b0f641e990389053055c0ae8ee4821f00ec863406987de10d201dc03b00d2043ca5d46b9882e104c71a4601886a1adc3009519244518c62b385008a8f0fac21a403b8b0a14042c2803a895b0eb469c91ad079a37220cbc1730a5100ee034819f00d2068c01d40a781b2037c70b403b80d21b7405390910b22448436b8fb1213a1d541f7852902e612b43d493cb0892110c95b840f029a36e46d5876106de3b142a3873f0eea091ca63841d04ce107473a803b2b463f1c70e908d22160ba4318819714a23bfc25f904480774c1401d8aee8a8f1d543c8877f2446046c7c88b5704a6429a256c7170c3e1dfa01dc03b20c1029e36e80690eaa029c3ba859d07e614a430f87910236094c3b7859116ad094e2a394aa832f3f747e18f2d04a6404a053c0a7033e01a2053c5910b3a01a40cb87552456029c39f8fb1298e12b40d18434895b0dbc96c40a78eaa1dfc1a280690f2248ac36b8373014e57c48f180fe814f1dfc0538173194e116450e809f2be2046a0cbc069032612b40cb90af086912b654d8377263501a62c2806887273dd478683251eb90b0e39f811129261dfa112cd19287102e6371903a80d31ae43c886dd0a0255946d590910eaa0e4c1f793c9088614a46dc912129ae1b5c224814d02e605b491584ad01562794217909d060a02e408f92c5044a0a54708821d28f610741ab8a4914aa1aac03482e914b101a693a8fc71cea3f9403482ab2216207474280d910520b0c52944ad8a021d541c9922b07de14a40b68173029a112435c83ff0dae36e49e48dab2aca103c3c88c4d037210ac351909d06de3b1410e84ad1c23088413044ad895a4a449a992a30f4b200c402914d229649ec4b18e16895b12b4718929b1cf912b60f78803100a45348a591851cf2258c70843938a021d5484895650d723b641c9898b07d606dca65836d0f510e4e36e8501213a42446d58ed90d720c1425683ff23ea48a43aa87911e9e0e041ab87a5036206dc74794d708b246941f28e730c521dd47c683930c9a091c5238e93155a4a049a98e51235657842f085b300263f0a739ce930efe42a4588873f20ca07bc12388031012453493d8ead1ce61b8c75a406980d23c127a7c3ff212236ac0b890af035a329ca6584589db3140484e8755212236ac36e922b060a0db42808dab095a48a47a786b926ae06d474792b10eaa48ac1ab83ff0dae4274848840f0f223d7c1f987751db2114c06980a3004e47f47c84ed98c523a3c71b845900ae4a847c683931c3e)) (q (ReplayFast.packedGroup 6 0xfbc298817102d205b483a809709920892607c4a320f908965878f9d1df63ff460780e51c81082e3339253050e43a202ac0970a3e1d64290821f044a331c3ba877b0702015427581ab032a082c0c18ccf122a380c84c4055844a331c3bd8381043e025c0d5820b0a3e14846f6877b0ec21324628851f0eb2148402a8ccf8eea10d489e894d010e19841c88879298d331e83a821f25a6025c5874ca3833e3ec4a76422586e20db410f8759012e13241129075161d166e58784a30a96139c552915d0b3508969698e031f3a08943ba930119c63a5440187ef181f3bec4788f2c967732e448a4a5b81b207c2002c0e3000915961e7856485bb055c16e47ad82ae1eb21acc35914b52ba60af8cf885ff1b3c17f49e982a234224bcc6ab13d125c60228970908f073c9094137829e04da187c6cd061d077e0e781de8e670fbc39942238b32088a3ecc0df12f11596071942485bb037c3ec421f8eb2147c16e90751c0217a438b87250e56087c3b08a15122a3c5c23e81b113160eb46c995f919ca2ba46d642dd8a42147c3b080970dba41d416e804f09da1594078844b04764adc4c590c32426211a58fce2f054e3cda423c40f04d62c3c7018ffd20263bec8258f471946056401a81ab1cce03849ff87d1108e4b1c6c69061051a3f0a2b2c2dd09da13ac83a851f012e3c7458f90c30dba2c3c02b8ffd1d62404c77d904b01b6056401a8565035651742078a508acb3ff4809827b1f3a4c0488583d320c10b7683a87590a42147c04b86dd181e013422080f1089608ec2248445256e262c6a084a50a061c6439384a70efe338c9018ded051a328c0d5837108760b7459d8a550ac9328e0788381037210bc16b4c93961e3146796901302a6255a607d075012e1324211cb0f0846069c0d58cc088473ac479684231f3a067c9478f4694ab4c141748a54961f2c3c5524be9922a380258fc779018d2c3e93c8a8a9603169c9fd4ae9897e44aa4decfad1d7626f47f040c78a42426204bc09702e6031c0cd955d03622ba44ecd4870a620fbc1f589d895d3031c04b81b1034e066caae851f0ee61dec3bc8d3115d20db44c580f103c52ba6af892d319c644f448a40c7812e0dec06349d9886a4b62063c09702e6031ca43853126ee0f2c1f78451215200d40ab859b0caf5684606459ba5a616cc8a39119208e039413e90d4818f025c1b685790b360134264851f0ef6262c07580c701e24bc496984512152570c40187ef11e255840dc8a55260a073c1749147160a3c6a2cdc09706f6166c32b80968b37166c04b89d926ee3a6a4ecc1b90b3603fc04b851f0ef64b4c0c48a151315166e04b859b0caf067c32b403183d652cc08a80308caf0db40f1459b812e05cc1f785310ef21dec3b981b903122ba42cd915b0cae34648188e671df63e747fe89d91d61195e1a28915081e423448a8e850cad2ba61b6809694ab2c3c58e49d982ae388a211cd1914a9044e0ed8380812f044c0d881130356108c04b8ae92aba1324580857907020d8c32b89d896033e7477d8f4725a608944148105290e07bc0b488032b5e3cb24eccf6d17d2451cad044238846025c0898ae92aba1b741f789e5088a14c42cc91b101a205340b881690aca195c7ce90132082412c66380e504f60f3486a4657a60a2c0417486bf161e2c7a211c11303562ba45da8097822606ac2bc85210a3e1d840898ae92aba132404b842301d645641c0836303c2076c7478c0f0cae4b4c6f689568caf24541ff921f2c3e1af458092c317d1108e5748f05012f2ba4aae87590a42147c3b081130dba13244f28ca3081e10bc2cc8423009a025c8ac844501a20e040ed8e8f0a06047c38c872719261dfc9de82210cae255cb0f86bd18a23a02211c6dd0a3e044c2cc8ca3081e108c4f280f70a422ba4aae81e5009e13b404388c508be09ac35d89d91d02331c7268cce9d032c047b649d998a2276474a8803229a3d1c93d8eb098a320a45808c509c9b012c0228ea6999f3b2c7b98e811ed23e1c7c7815901b62dfa5dac5991c9a0792161cef51bc240346f28fbf002656f2112c0e501ce3fca0c7c8790449044e0c78ae92aba2454700818f15d2557448a811325b2333c0b694870eb2380c161418f8226333c0b68435227a0fac5da85310eb2063a78ec6930d3a117a682c47d010d044e66783ef02da14c43ac81a70702430ca5d81131a0a11140f085029a0b333c57481a7218616640f240c39a3234146d78d9702a6030a78bd48f24a1333e0fd8cce9e0b166422b84ed03c93b9624d84d69a831cfc330877e981f1d64772877f0cc20e4460744a5a98e07142528502942b28545094ccf95d206e20f1c1e309d607a2574cae9037a07541c04cb58e2654ea5b2cefd16ca4052061ccb51a82030c6674ae98af206245744ed9897e02e2726c599027e13b48588530981f07142814b1598d62c546074ae9832a2ba2660ce671df63ac46608f2c95d3067c5744957a0263cb44ab8fdc95d316640cd84c9070207441b18ae8998333044784ae99a322ba42078ed895d339345f68a511562169c57486bf16013b963ac871920ca140a76dc1d107013b6648a8a559f3a29547fe4e4d9c9a3ffc78f8e4f1dba3db47028da717210bce0f782f3100609ec8a68e5529223a7276acfe31e3e0c847f04ebb9e3e498c76e4eb79f963c7c4ab8fe09d47) (q (ReplayFast.packedGroup 6 0xb5c0638d7d1a3e339c6d78d5f11aa03e216bc03d0dba017c00783f3136a06d40d1842b081e1dec747857f00fa1dec3ac844908961114281872705ae0e0202fc05f007a0fcc36e847d0cd612942759244894b00f423e805f0dba0fcc3359245094a139c70d42d99d9a38ec79a82d91e1912961f98521009a021c36e866b001e06dc0da877b099243a48988241182626f223ec03d00be003c0db807d08fa13ac276845707fe115497a86db2396503223ec03d001e0a1c3bd828d036a46ac01e828708fa139c78a800f036a1dec14681b71c6e068c9408e8f0aa6260c135805f0c520e04885835708d6291a23ec03d001e06dc71b828703461dec94081b51d1e154c146898300be1d64252847d1e06308223ec03d001e06dc02f81b50ef60a3471b828703464a047478553130609ac314838106ae2a4c5234349a8ea139ca81405f807a19843bd852107e6003c0da81b70346017c11d840f08fa021c02780b59d1e15fa02fc03d0cc2103c3ba83ff00be13ac27684550d26031a02fc00f034606dc0da803d0ef63a3c2bf803d07e614840268087001e06dc898877b23620dac1c0403d807a017c1a486dd0b320fbc0078b7114221254213853102d24954a0b84c903462ed422280b5196a53dc8dd434980be00f400786dd07de284424a8427081e14c40b4814d282e2dc44da81a3069215fe68c908d0f4a2fb21a4d2550992112422280b5155632d4a7b40b5a0023cc47d08eff01ca394202fc0b5007a003c0db805f02d206d4870953f0a62021422881af2152055c0d18b11020a4bc40468e370ad214cc7af80b902fe10543ff834920ae403479f9046816b003c0db80b5007a438400784eb036a2c9c207800f035e13243e790a8816b003c0db805e815f4fc474c405f801e068c0d78e370afd00f600781af0a42147c007803d09da02bc3f081b50dba42a44da840f084e02d47c48e3b1f423e4c7c58e8300be485a05ad0a9047609ac7c4895f1c763b347d08f6d1f263e2c070805f0b861f440ac8f75016a0a2cad1475b80961f04033886310ea1d6a319c27904fe3f1c1208fa88b87012c5bf40af8dba147c0078633136a00f427681b50992170c95b80d501e222a405747e190da15a2057c9d9015e393c7f78feb0fc23a624ecce6b209e41143f08eb4815f387c50e827d015e27640ab8e251de239bc3f0cafd011603063f080c093b3015c3e2909f0f721f7443580c115fa3a92057c0571de639847558157015d24366308e6a915313b42758f1d0eb22d5a337ce6125363aaa2e1c6dd0a3e003c31989b5036a109c70f840f007a13b429085c31dba393c7f78feb1fca055c06f804b211a08ec135834a8b8706d42138e1f09da14843378e6b1dfe413c822815700960f34a64826b05d60bbc11d85c31d6921fe8a588052b8519be215842711ca06d420781a30cdd1d6e1c292cf077119be70f84ed0cde055c4148ec119ce38947788ef3173e258c1c2875b0fa23b5c43288a88cdf09f42768a1d01ca148486a800b943a3d04730903912c61f643e880490016015c4328fd7047622a41408fbc8c6700f42758b2709da003c0da851f099221fc0db915d08a2055c01a8e370f9e24343378ff71fde16b402581f11a72200c3199420921b415c8278e350b5a0e9c0f8838314d6200a337d15d0cdd21fe593840f036e1f3e8ae845102ae00d49788e370f9e19bc7fb85ad17511f3e82b904f0b5a21fa337c27d0dc64354823403d801e068c01e46018862501a01ec00f036a148428f84c9007a3c3436e90a9136a18047188f331d8623c43f887f522961f7c438866f1a3246f421384451ec22bf47b1466fa7fe103c95b80f124f639f2300cf351c7603844af8e3b1d9a3e84478814f04fa1fc43fa90ef1956452c1ec8f9327fe426c7c5403d8dba147c007866f136a132430080d501be039468c84951c5238ac22284270216392401e8e468c03003c0da86dd0a3e19bc4da86008e53200c40287ef22964a9409a466f8afe03948bc46018992180471484e91c5d180630084c909d205440f788030fde23c47604601801e3c045298f55081e166e83985688aff42a42648b11268a13a60a8810b2389111e8a58962884716b49b642d991e244e49ff42d382164d92112ca71157629dcad38a48843f467c55d420b8f9e42d2061cb9d161a2eac5a08ad117022e841ae8ddc814b2cc458b8b3d15821af498540558e522cca007c6dd001e0154af889db075a0e5c21980979676380202ac00f012e087c2f485eb0dba2aac45f400f80aa08941f994150dba0154112800f07e641d404b84c9290e02040b981690cde0e04211938905b243a2007c6dd012e015411280c3014a0fcca43857f010205b40b981690be219bc0dc875f001d029610583f31422521c24a808100da05b40b9816907fe1adc33781b9070256b448686d30e4e0292061c055044a030c04b84e909d61b74a43857f010205b40b985f10372003e169907522d6245411f8f2d1ffa399c77d90131f860a9c00742d3a27a4b5430040c389ce13ac11280550dba082c36e844907e62844a43849502da05cc1ff84470d6e06e41c080c324760b4c351422593b206ac4ec822525a6025c854819f0362114401a81570b35276602a8c5102e22762628c225012e3144041816d037241d496c8ca30d6e4b02628c05513b341d44ec422580aa) (ReplayFast.packedGroup 6 0x307c28b8ad913160c241fb856f0d8633bc60e843902ee57722cdc5470b86166c0f681fb233e16e445e88a714fe234454f45c396922d645b385a58ade47aa2cdc29906121cf42cd8bef189e31c435883f709362a222cdd1cf0ec227345f289cf17ea145c2b7898b225e33ba2a3cbbd0ade151a2bfc43d090e11f22a3d26b177913a621e847d0a421d6428f84e909d71f8483a44e9922a2ff45bb8c59185631b457c8a450d621cf4243898b010e350454c8c7c88fb002c1cac7e120ea0e5221ed189084510e61ab835d070207ec52c4423aad2002c1cacc8b072a10065e5835b17450e560058c8b18d22dcc6128c5516122e8a1a4cbcb05b30d7459a400f8aaa3152005c00f00161b741bc8c850bd217ac8dd88be85af398c6f08de51f2e3bd480689771f7d030e0618438856f50ec3ed9490844b013494f40f587fe52e2061c40129d9002e00580c3001e0de41b791b106fa03d494687e120ea245411286dd067a13242cc80d12b3e2dec5af94bb0a6206e43b081cf05673a3c4ab40f58566103c36e800f067a0de41b78e39009a46c41be859901a2567c5bd8b5f060a52ec91f853104d60a243b087590f06350407a82f3160a0b648138f8120ca4524414880a81eb103c2a981a3036e260c0f384ed22ba0b5c8c080f51eb63dd47c08ecd26723d7207ad15d10520e5440540c38186002c007837d06de3a841bc84c90fc241d448a80f509d64af47ce901320623cb40738ea281eb1f8475082f31549030e00786dd00160ffc1a48b5f16f655a41be836f1d420de426485310ec2108c27584e713ea116406182b701ea06dc7438c92856f103c9608bed036a4d2c15b4423801e1b7400583ff06922dec5af85310eb2103c1be83790992115c22d805309da1a1c34980c32972419467192ef1d1e0ada1dcc4a32ab10b5e7ec82d704e6415a1cac82903de16b477e8807202a413479f906286b32c54179d59b05e63e5c2d3905485e716942d98f9e85b32c144158c5e85af411c7cb8edf009625ac88542b79c1e0ee416c40c38d2a1a1caa040a58eba1eaa005c0c3001602940d186dd001e0df41b7819f02da0b5c15b8b5e85af41d426482d6856f46c4aa28224814b030c00580a5001e41d40cf836f06fa0de4264819b056e0b5e224859905872c3c66042b787de41d407e8e87099214c43b08c930eb203f41f781eb2966111465a87828187002c05286dd001e0fbc96f84eb269a05a40278be1051209ac07e8e87193213b40cf837d06f2103c0cd88471c3a3a2c5288ab1121a2fb42d388290cde0f4c2a340a58346002e005800f06de0df48d882b68017003c0b4804f07de323c005836f06fa0de48618169009e2f8414484ef09da4d8464c83ef01fa3a1c27586dd20e646c496f83ff081e0b9c0dc842f13ca02949c4821f15d9029630580ab09da13ac27291b108c2078cacf844b072a01541138295014a52bc4d88aef206a2bc2052c059104e23dc37480c30d820292005c00f23620dbc1be800b056f0adc2cc8224856f079c159d1b10449002e00783ef036a0dbc1be837901fa013c0b48be11d0e09ac144800b1e6a3b347ba8f811eba17347a9400b8dba003c1f792df081e0de41b789b5084e06d42768169009e326407e8e8717c209ac1448e1f056620a40058a1d0096442c06f8e2f1c4a396c72a8e450b9a390a159c4ed02d20fbc4da84271c3e20a4735904f208a037c2e140f981be036470940c787b20f4c80c403d86b20d7c527400f801e00f40d780c7034601742648d1d1a7e13a468140c7807a031caf8800f035e1b741f783ad0072523c3488699099213ac6b481b52606103c6c98e0b1a7e33946e980e5180628740ab875a818f003c0d186dd001e00f42f5861f07e657d46f685e90d2210f43b481b5036e36b46bd8d5d1a3a3394afd80f8807b003c0d7803c816741e415982b71d1900f600781a30079017e345869d086d00f600781b7001e166c01e805f290e05cc1f980b316e211f2059c03d0eda017e00781b7001e068c063840f00be2fb402f82d709da003c0da84eb007a1dec29083f31a32103c02782c3084e20a484680b305de0bac17940b39c3e015c0f7910b100a452c33583cd1d4a02cc72f42c39052103c2a980ff084619bc6f680870afe0a344c1882900ae34641618503879e442a02fc03d00be0b5c0ed85028cd73d049ff8e608aff09ec83344239fee3cec7ff84231c9d140e3bd838085af003c0d182d6894b369c70240b3900620148a6914b01650ee61dc81ee88fb103c74784c908fa3db471d80e105b111f623e8f1f1c9e3cec06f84e888fb0394252847d03dd12960728ebf1e0238a443f93fe88fb200c3f788f1026a1ca40858e1885af017c16b803c8773200c40287ef22960ee4a1d87291ced0ee671288f11c510b5e00781b5036e0b5ca35856885af1dec74785210ec2132420782d70afe3a3c1f980f1047637b414691ab1d6e039471e81ef100620143f7914b11e23c049ff8e2885af38dc16b82d903de200c40287ef22960ee475f87291c490ee64788f011a9638a202fc00f0346017a16bce371e563e5c2748f4280bf017c063c59b001d02d643583b880bf017c01e83f30a42031c05a804f1a0902d602f80c7007a1b741f9800f034606d44da840f0a4208ec3bd80b4818f003c02f86dd007a0fcc4da81b503461dd43bd828d050e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b32651d31f0642328a5bfc27f04e209dc7d2426196fe2ec2110c68f04420982654cfd5264e3c9a589c3cd07ae372a564c8b717f90b666458ac906be322c16c8b1299470c9c7e84c9381ce50ca637c8f9182a1e125b0c8bf2bf22d825d2c51b232909a601f919484c309a41304b7d8d1e45ba329c5d70fb62c52134c65304d12dae1e883d720712cbe9088c6f1e41102e597815d08152cbe7b981591d951c4e59e8b6b162d13f6389871909f92b3659790eb0e92438a408c3ad19c2345c9b98dea8f5b16a47b344f98e4e13e2290c7ad1e7a1482004c46f284622040248047001220447878eb925fa3c4a564cb7d05b22e92290cf7102b20574764451f8a42147c0434ac7959a2b242b78ac68cab195493e4c858b6a3532640cb1d161a07d458b463b8c763092632c3e328b9318e11986af05591d1e285874698c3421c8894c21984258522cdc35d0b365792311c7370e8d182631186088cbf1acc64043a58e7e197c1d24c5187e614a22a0c49d0a811b162f186c5119930b65a8870c907f09441af86c30bc60c1c3a58c2d1b8e4f5441f84db065931263a98996985b1b1c1af830724623122613c6bf183530861ab801489d3178c2744c1d85360d743844c1b8e9615cc3404bfb98862fb62fb8c0491ef0a8447b4bb7a376536a5dad14526e90ef636983bd0caa53fa1c7c1eb214a07a212cc38f04b12ea60b392fa973f1d043a58bb697132d042658b7496ff4ff46134b6b961a132c59c4b5789962b42083c309020d23661af88d896671674739430f907230ec1874b318da6530a391c7230f012bc635782332206462431482e722e617e2576c91b1232490c5cd4ae18e72022256cccc929a92a860688aa11b611b3e36782fd27dd2b4e3ab873f26212b3e1b1954491e71d4c18688fc88470d7421188f2928333dc8388940956f1dcc1c04ab18d221d9c22f4aab8d9a151c34a95430e011a5634686950ded2a16391877e84b7096c16d4a518e321c843bf443f887e577a44ec0d7113909ee138827b1f9510f605380d71d05053e0a792ad087a53ca319c27d0c651bee1d683971fbd003e0078c2484a73dcc76583151ea1047608e82528cbb19745678a848cbb2b3c7cc465b8cba196c04346f3811a023c70b46ed88821bcc3769454880f101c52886fa880f1b3422d86fb0ca2101a551c9ef0ab6273a507c47b0d9a4fb45074a9987da37b2549c2fd28d92a167cf85a91f2d29d65a5850716a5209e376882694df035c535cd1b268e49ea52bc32117a529461f38456949f12e45424a47899a0f4428a4a1d893a367a508cee9203525264a48b4f04662b824fad2dd1e5e1ee43ee800324ed2766000910a93af00e488549cd81ce318a413c6f3104d270608593b2937b2d7c8524983a6c60874a46496b82a207ba4afc2a10db60b824abd469249d25061ae90cc92572adc537835b14e90d261a48ab6921b036489247b58f6a30aa47bc25f05bd23560fa8ba0917b306c64648b7975a4cf45fd47a58f4a2ae2454ce011be616c469f45418d7e56242a0487f8bc21e3c18494cf20d9218e3c78d76908f211cacc47db8fb6218a343c7190e421df20e2c1c50d0d21d613e88b690db09e456948639f3a41642d5905e908f56147cc85af1f2d1ffe53f855b15151f6e3ed87fe905703647ab482781ee026a3ffcf9f0b62416a3f0d1c3115a1e823edc5a30b4e3e623e7c17716d51eae34686950df91e965c48a768f3b586445f4783875a0e5c6ae8d7b2bf235949cf41e38d9a11ec0f191888edb0eb420c841319511d762b785550eb91da6986907124b11d7624d8aa28eb730b41ec83cd1d511a4e1e983d9206d1a1e187928d0cd519be73b82b51e3119ae366845e8b9b315c9fb8c588b8705b4a9f45b987e60fbc37f406987d601a22d2c3ad07b20f346e8457f93ae282c1ce89c089d70ec4934439586f232120f1d45508b100fe28f8521007e078c1ca857f0b3213aa2cdd117289d13ae0f18395007e148428f84eb0aff250461844eb872a00fc290851f09d5151e026805308ad13ae1be836f296630c21cac00b18d2078e8d881e285671b3474b41e383c600fc290851f0566253461842b383c600fc290851f0ec213241bc837d06de0c0c61894b31d0e013ca6f858f0336068c50a82b283c7002c0f18ab4869329d41ae8a5683c7002c61281e30b1e522427541e3801631542cc803f0016151c28f852106de0df4a598c8f0aaa126c3ac8c8b17962cd41a4817703c6089490e83948a8f15bc645434999160d2468a44e98f161d248f79112887b1cf48bf4439a42a22ea01fd1b1007d108e8388cf6872b454c1ae95e5222e24846778cf119ed00fe3ac8439072a1bfc92e86650eea1dec1239189262a081c1c08357084600fc5f38b5d15d61ac49aa403f8dfe1dec1c083570eea4624314925d0a0a1d6421e8c1716962b7c5d88ad9007d10f63ac843d09d6170c2748adb1a262b9a274c4e92c2a344c62744e997de2d2423ec6af007d10f62758546884730ac2118c6c840f07ec4a6820688472ff45bb8af918fa156c3f0892a872b002c2118394887313a421e847d08c2147c282857f0d9a1e743f084eb27de54942fd843915b62b7c5758aef0b4a2b9a21cc43916ba312c5f38c0d177e3194184873d07ee126c3588299151110e648a91970ec2166c4f68c1717ba27bc5a58bb1180e) (ReplayFast.packedGroup 6 0x36e42e386b88037580c006c37b00130eb41cb8437016e0094004871f0e2e44b4006803f003602dc0b68c508037003405b816d00121c7c38b801b1a621cca00dc71f0e2e002489685eb0bda003401f911b021210dc05b816d0e3e1c5c0048523044a027c2d0856503361a6c34c80a90036017411a93810ef6332458c80e882130eb41e683d51b9103a61d680391a1234e205bc009086e003438f8717016e497c2f2912c816f10dc006803f016e559404b40b78e3e1c5c05b80e922661dfa074c00d0012027c21b85250e3e1c5c29182250b4217ac2f6803f223608d49c083ad00721dec2f285651c1e187c58c8d09095902de1ca8008813f148c292871f0e2e4bbc00e94dc804b06c49284009804a003401f8009013e0fbc0b68528804b003421b809f07de002401f95650a5205a401283ad072e49440cf93e1023d0096006803f001210dcab28b3b0049027e0128437001200341d68397086600fcab28b3a804b10dc70040098e3e1c5c00480250efe06c462e8550804b0034004819b0b4217ac2f6803f22360eb401c877b217a33cc0d888a1218633246008c7b004a34946958d071936582469183cd0211009660083ad007234e41e68cf51b3a34444e48d6a801300342d084370bd617b401f911b075a0e5c38f85e90e2e00243bf8c5d0b4a30f49b58d611c02339425f89f9075a00e400b81571a710026348800d001217148e384370d121a6439585492336148c2d0803f0ef642f42059127217a17142d085eb0bda446cafa95e9272611e467986990e5615242f585ed22360eb434883811562043c0dc88a124c2027c7478101004a334c4bd9609097e2b12012c3ad007234e40fc83cd100a336c3f284bf292d002638f91b500121c7c38b877f18ba00940cf8550804b10dc00686910d121bf41d6839708660024af880250e3e1c5c3bf80e90a4614942d081b926d60d141b6961d1316456405b951b0202051469f83ad03e651944018cd119ba3f2465b414585b236da012c3ad0bd2278c4e2839d1431002621b85d90d221a2437e800d0a4a168401f871f0ef642f44ed95f52bd232e48da85eb0bda446c9c98cf301d20eb41cb80392336102c1c080252796067c747876d095a3e0c6969609001100961d68397086600e40dc80bd004a051474784ad1a5a334c68390851a55102e2ef8d331b4633846ab840b002e004c0fc4437836a10da01fc51b007d10ee38f872b0e4a17a438b8e4a886f10dc38f87170efe003421d85cb007e1cb40db81a307de172c1d683970d321cac3b384492ab220e42b4472d8b9617a42f58dab2ba910ee21d871f0e2e10dc3bf461f82ae057466b443b801a187c0d1843a8c3f1a442f486890bd64e0414686fd2ba910ee21b800d087617ac2f6861f007e446c11a872c8ecf1c7c39285292aca05a4626472d875a34fc6f18d5d19ca34746d6827712ea4ec230fc43b001a0fcc38f87170a4a16fc11281b7075a34fc6f18e07199a32cc1ea841510f910ee21b800d07e61a4434486fd19e6187c21d857f807e14a221dc43715ee00342f585ed0a36446c9c981b7087510de0d184368aa30eb41cb85e919cd10de00684370b960fbc01f8196886f00343bd8c5d0bd617b421b803f223630f40db936b22d210ee1d680391a7e378c6728d1d1966055c83f4437801a146c2df86b8801b0034b014235998a08d49c9400d801a05aca7384370afe0034861935f0ece18c4675805d075a0e5c34c86890aa210ec8888b13115224546f58d33234e26a22a8c1b1001910de006819b001a2c4c1d683970d321a242a884370afe27dc88890c319d624541d68d331bb2345c656841526d915fe0da800c8aa3003458983ad072e06cc219911117d109be6fd85b11bdd00362a8826f001a2c4c454871f0e2e1df42f28689075a0e5c34c85e9033e10ec2bf8cb9122a37ac67084bb217a581c56e4551834609be40888a918ba4dac0068bf716261c7c2f485eb0e2e06dc1b683790efa26748ef86dd231235ec0248d9304de22841d680390e3e1cac39687170ad215446e08631166e20d24fccc6718e63042450c0171a4a038464d481196261a449b5836d2c3a01d45828cd8801b2c4c1d683971a0a228421989f71022067c006876d17aa12dc25f8cde9023228488883ad072e10cc5898761122a2042450c1a306f203a4b058d050ec21c7c38b877d147a0a4c30f95f526d6305462e8c3d19aa2282074c0171a5a03a469249bf875a17a44df89d1073a27e2589c71f0e2e1e0467c871f0bd21a242f587170efa26742f2912723bd18c658983ac8acb0eb41cb8d2d193618c469585651975343eb0d936884db34841368d229a1335741368d7a91432fdc3b083ad0072442469c88a11a5e2eec6b34cd5875a09bc6c3960d19a933ce679960504ea3522675d5b119d533160258045198934161d683d507ae375a5fbd38b17ed00363b083ad1bd63764670800d195933e62ee81b50bba16840db83ad1be60f5c3b083ad1be6378c672800d19652eee1d68397177533663b083ad1b6633649b98d0e976b44ec5da915699e758146bf4ceb9a5e05546754ce99ada09b46a9426f84ea09bc6a14c0b8db633a2506cc6b2b3a302a4fdc61313f5282e6358a0b0c5a2832673cd652bf62bba667c07100de19b2664ccc91a4e054c6754cc982a205746794cc7a04e16d48164cb58dd6)) (q (ReplayFast.packedGroup 6 0x9a63898bfb04d2309a2f6cbdd17162c746028bb10e9a12742b991b70f7633da2f5c5a50bd22f445d5830d117a159c5fe86a907ee30ac24d8a43147e158c8cd85a126ea2cf4360829b0bd631143a98b770e7a1c14ac993208bd72ddc39e80cd0aa2321a2f4c1a3294d1796314864d15c2313a2efc563153d16962d28041808213f22e8c1f514b916962b185a5153d03361838ad9019916962b185670aa62aec53f8ab515161afc3d28a7114ee1d341ad868104ee15443528ab3155a1ce4315858c8b3715445d0458d87ee0e744d9931d0ad611848fb456586be1a022a8cf4d0b021216242847f078e262c47c454189064592284d6271c9d13f653b8ab9151607d453844f596962d9c5b788c90f9100160028cb4895b00145d4448f800a1bb2246c005104d078e00281e280ab001402a42d1800a0b4223ac00525f5026e002809a887f0014671443d800a13d221dc00528a910de002909888670014a2d441b800a29ea08dc0050235102e00293bc87cf0014a1543bf800a4d6a1d6c00525f10e86002876e814700140514111800a04421cac0050d450d2e002872e86331a3c34b86f685b318ec6444277952e15cc54f426f975e321a136c24d0c2d09a61af913a84c71c6c3914245974a09a2121c5730a8109062b891b8846b1b1c60e422f8d8e166a112c43f08ad088650786fe83ff1cec43f41f98422240a0fbc15103ed007e2aa801e828b0b24110411f815610f2087c6290c6503a607289ac816f172ca3340b58daa23da054c0390695027e27e8abe812f057c4d44031806207a2033c03710d9017633c8676803f1ce420d401d87960e8200dc20503fd005e3ff8aa4801b1ce46c7400984ee3562002c009000a01c403680170a620514002c1f9000a32e400b800d075a0e5c04f8914802f083c006c009075a0e5c2f485eb0bde005c037805100a6333c0068c731a76285c1218d28801b005c004806d00de01c400685e90bd617bc00e8a0b003616c411f85310012333c0298051075a17a42f58d551ade17cc50b401b802e0034004810f0036132496d401d802e0024667804f1a02054402880530b4a017402183ad0072316c885401b8012333c02985a5009e01740288043000a0eb401c8cfb1ae237346fd815104e60e1430980b50f71005e006800500120eb41cb8017003610cc1f78b71000a006c1d6839727c2005c21983ef24a20034004853102d2067c08f4017800a003400485eb0bd2005c4548a0c802f0074002800d075a00e42f48dfb1a7637bc00b826f07ae12dc0af8c0913aa32e49828d390bd217bc135822f0486356a00ec00500120eb41cb85e90bd6199c63b801b800a025c006c0670036003434880530d3201342e2845e801b00246678053009e16841d685e92c4a003424680e9137e2db400e839d1445007600f801d001217a424789e70c5a2772006c10f0012333c0298051009e0eb438f8691016e316c00680a92c6a12dc6b78a28801b169402e83ad007237bc680800d1ba1043eb128009199e014c028804f000a17ac6fd8d711b9a469c4fd40e980a6013c0048ccf2c4a26fc5b680510bd6271c4e182250a1235ba00dc23500ce006c07486890d221be408483ef186205b49c08b19021d08d600485eb0bd2199c344801b2c26449a033c0670d221a2437b80e9801203a445f406780360024b098066844b00242f485eb17ad03a600485e90bd62eda00dc0050bba120c1d681f90036002407441f9800a38020a2d6250012333c0298051009e17ac6f98d032c2e42ec6e940b7ac4a00246678053009e17a42f589fd143228943108b6c800b06d40d78005270202dc0a2410f875a00e469f8e0b1af61e0c00b861f07b2203c6de40b786f2001600281b711420eb401c85e91a7e382c672855107b2300c1208d7b00924882002c005016e043c00486990e565844ae6828d2ab206dc348871f0f4e381cafc95fb158d043e34886890dfa00243ce8e071bc616b469f40b7835e06d408780b7270205160db836f0e3e1a443d483190f16177c69f8dad1aba33944bb8cb2821f0de405b410981fa0fbc64f40b7836a042400280b7036e00242a8922d087504260028009016e0fcc916866c816f1a4434480b70df2042205bc0090d2217a434485eb0cce1bf422181b7035e228400485eb0bd2199c5fb86910d121bf4ae6828d04d62cb436e83ad007218c49c98d932bf64472002c1b5000a043c2f28689203e02da087c1b5000a1a2489380b78b960422002c1b70df61a440028009075a17a434485eb021e584c37b8e0b1bc632cc5158415016d043e0db8691000a1a2497280090bd617a433385ef048a1542002c20f036a0012084c009075a0e5c67e80e9815222fa033c0090d2217a434485eb0dfa199a002c1b70b420024348868901d24e041bc810917ee341400483ad0bd217acb07866707ce1b74131823500ce34b464d8bbb04da0012033c3ad072e005c0338d4f2046366a084c6f716c103a60db85e90bde091400486910bd21a242f586fd0cce1542054c0090bd217ac5ec80a8816f16345f5406780ce09b40fc8809110611d46744067875a00e40338d39110a11d469640a9801217a42f58bf2813f06ac928402596962d241ce8b66803712dc6f9400d896e0efa004c009003605c401f800d0ba253aa006c71f0e2e0094006877e804b006c01f800907e6) (ReplayFast.packedGroup 6 0x12960f984a51db91c1626d869a8b2b1be474c81511ffa05b40cc823b1c9e09ac01980df172220242ca8fef09b632ac39480ab20011be60a88ffd0472200c8a686f927e2393a37ccffd02a208e440187ef01b2066476e949b11e24b0c26d94611fdd08de7b681511ffa3fdc2ec8bcf100a452c37c8f3b046e3a64a1f86fb833e393a11bc66702a23ff45e788091106039c2d0846f081e105c11b46f99eda05447fe8ff70b42187c72786f90df61bf69468e988df7039c0a892cb179d1be67b681511ffa3fdc5e788091106200c8a680e70bb21684207846f24f6199c74c40119eda3cec7fe85c51ffe168429a801112fe29ac7f786f7888a3a62008c10b02a2036474c84451fde136cb1d801101251bb61078f6c8d4b0fa47fe85b10d4a393c21481991e76110c7f783d109aa58fc5f18559243653042a78c2e815f3ff42d880af246e3c7a36ac3d7096e2542057c15f1c9e037c0f88807113e35447f78803229a114c05746a39ffa3fec7ff86a31e3e13442b286b983363b72351c699081a07b42eb86991ffa3fec2d88a4e8d33067c7fe8ffb0b62057c0f68e4f01be07c4401914d0d321a8c72786991ff61a960af8ffd0b62037c0f88803229a112405746a38bae02bc403889f039e3c7c6a8869b888a3fba34ccffb02be3ff42d880df03e220148a581ed1fee17741ed943f012e3a640eb81cf22cd1a460a88ffd1dba1a247ff85a7293607c496188030fde381426484db144e3fba344c3ef0b8a56f4340d0e5100519e610d8fac8cef039c06c8ff704763a62336cedd0332393a333c3cf2319199625c8c0c8c9f039c06c8ff70c77112474c463387a218c62218fee8bcb05440ab8f1f081b48dc76e43ed9b2e03dc21483e901361acca4242a785c649ea11cc5a714b502ae207829101563fac20c8237a51a393a055c40f010a08dc05585f1075d08de14882931fc20a347d6808100fa01bc0428553102620543f483af0cb608dc11c8edd062a4ec403c8f3b1e3e0e9c0e793cb081908e604094e5005a04b211bc29105263f840ae828d1f5a00dc1438fcb009209ac03e81ed1ff6179450f8ff707b6039c3e140ab85220a4c7f0828d1f5a0a1c7e5821704d6020403e81ed046e08e418a928d1dba393c05582a715320fb4026923f2c863db47e58fe10336057479d90c3025a3c7c0168101064a0e9c975840f0f9a258a055ca9901563d4c7d380df0c623eb40cd81b5163e3f0c3198e89009a590c7d989c921863c42319c6311f5a2a647d382b5152a0adc8a6841710063efc5e38fb31a622612318c2911a624432316c27104e6405a310ce691c7616ac732437f8da643a41ca90e71c210a3e37a85dc8413146c3ac8209140e1c64b108785051e1bfc248849313150a3e1bf851b04121e141478759140e1c64b10834704ca3294310437f8a3608243c2837f04124a0a201cc2b19de307a104c5810cc6100c33282090a365712201c51b0b02100a1b4c87706d2440c332910f017630da1b4d1030cb2159c1b446218f0a0dfc2ee461f882e4db2288c4b90a21185e45a88b3113e200c288861380c207c210dd0a304364314a7f45f382160c9c09945ef9d1a0c9473b43ad875a33fa2f6c2650bad17ae08184bf025117a613285d48bcb177422485d68807013c8cc41e388f61ad420193491032078c8e6858b1875173628385550b99177e4c193630512553a2e6c8ad0f7a226429d85bb0b6e2734882433f82a6510419f45a58e963b3c2b9849d2111166e87c836a8b2b11e4a03458d8aa62c3c83e80168acb055408188f109724aa216fcb7d05bd15461f986952a85016e0b4805b0a5a51f41f986948a83068c0f444f590461e1ca5f44858d9a47821aacb9518ae07d45de4265813e07e4241858523ed07e60fc8265157507e60fc8265151507e613281f90f4909a63a686c70ac907e61328a7104ca027c2b3826914fe2994524874d03f21b3c24d874d155a29dc1ce81fe83f30dac5da81f9193a15ac66588d10d0222ac36388e115f62b041da8b2a84d3177c132c541013d080e0178264813f169426f809e819b178c2ca409f8b4a027c2b18c59177a466c2e68563172a0d6c0668269061a160c10185510f0a46542f68c52819b158c2b38be5180e154c06682698bd22c8a066cc2f172a0c3424c874d0b0e080c2ed878508c218a45ac873d107e314c2f28ad30cfe5654627409f813e154c6458401184a2e8c31d8c890ace2fe42b1919b0b4a17a459a86c709ea306c620409f8b4a17a42f58563233616942b38553176a09a42c1809f09360d545c28ac9163636945a484850e7a03345fa43558aa6159c2d285eb176a158c134809f23360fdc354858d0e260d545a08b81174e4cb456843558936160c2cd829b22a62e240fa873d15120d5464185e1078e43a492a8c7928f20a1c09f864f1859166e5e68b4510d22a04a8e826e8b1b0fdc24d858d161a2d045c0873d06120a6c544859a8b1b17bc27ac7590936160c35282030aa21e1447c87810c520ec4398858d09ea033463845ef95f61cf4352820316561e14314858c813f2e2c58e8bb104c20c342c186a50406154404f8785183e17b60978629108909a65da86bf0bda126c1348b85175a2f8c3a6830d0ae61e8c5768b4884d317b424d8bb523361aa41348c2717262ee45908b5305361cf40668355187e17841018ad31871))) (q (q (ReplayFast.packedGroup 6 0xfa47fd8dff235e144c264926681f73cec0e187e310d6071c7fb80fb02ca013c0038087024e3fac0a18dab099213b40b3cafd1fdd050e0938feb02ca013c0e38ff701f6021c79d81c30fd6212c19780111dba04140fd8ffb1bfe0f5c0a192670992144c8d78ded1f960c7c1b88fe2824f05940fd81270291050e00488911f5a0a348004127854e3cec2648ffb02ca013c0e38ff701f6021c13581c30fd2204c19780111dba04140fd8035069a18cc2798fef009644240b38ffd0972144c8d7828d1bda3eb47e58315273e17c4093814282cf11240d681671d310d367fd80071ffe0b1432b85a31ffa109c1d3802d02850b163ac878120ca23e2153c165009e071c7fb80fb010e08ae00381bb1b55076e79d8fff0a6a05fa0e1c0111dba04140e38ff702ca001c09481af1ffa4b0c93883e903863fea0e3c0111dba059400389111e7604141bd8fe102b206ac0d78e4f1ffa105c6a587d10fce04a493892c31ff60fac0e1cdb9037700fc2984181835e3ff20b7c69b1fed059e06b8e4e802307ec91b4007800e004478f820f1eda03ce0ae81571fc202ae76e810d2925001e0088f1f000e3fec0558f3b041e3db42d080f31d32296c401914d27e21bea079c1cf274502ae115820f1eda004478f80071ff63ff42d0817701e617147ff853502563a6405581db1fc63514068816703e2200c3fd88b303022c0c2bb41679eda11e425240ab800e3fec0088f1f02d203cc2d0820f1eda08ac2e28fff02563a6411d826b1ffa14d40bb8d4508f2111449d893d14fa3fbc055900107a6129469c412b81b250c2079c22b041e3db47fe8ff7179e200c8a685a10c3e393c07385d924f63a64333880b081e4a32003c20f0456004478f85050bae001c6878edc800f14141158ffd00223c7c2d084b9000e059c0798f6d0bae1774327863327324ebc08282a681e7001c1158ffd0a0a004478f804f0b4203cc7ff816f20020f7c09584c9274a3cec08a81bb23c904ae1158ffd00223c7c92b8f3b24e2041429a87e30ff64cec0e1840c81e7004478f800702ce08ac7fe85a10b92071c7fb83db02563cec28493a4800f08ac7fe80f324e23cec0ca80068257004478f858124ad001e0798fe104563ff425c80350a0a16847b685d70bba525c32786330256001c0f88d39100e0ce416240f38a0a08ac2d087e5100a03cc7b685d70c9e07c2079cfe1069a393c1158ffd097216843f688a328e240043f4881300223c7c0b280f309ba14441f88ca11bda09ac1468fcb1f5a012418a939f272e17c47f58429290914460088f1f02ca08ac7fe85a10fda228c2828ff70ba60f6c0e385110a1313240a444dd869a393c0088f1f02ca08ac7fe84b90b421fb445188b10fc61fec28280610a22132492b8f3b020a13745ef85d289bb08ac7fe85a10b923ffc29a855d081e4a34206d0971d310d361158ffd097216843f688a30fca2014458834d081a018406f80d70a223db474c85c9088a3ffc2668fee881b08ac7fe85a103e23db42e481951ffe3cec29a855e869b1fb445187e90fa614141158ffd00223c7c2d08ff70bba174c1ed841702ca14446a582a789923fe2115c6ed054e08ac79d81ed00223c7c8b0804f02d20992115c2a714920a9c0088f1f081a159c25282a70bca168430d822b0699129606f80d90dfa393a1a6c34d036e393a1a6c1f110061fec08293990e7a07b4046936d02fa1ac41848299055245ec40e832f21164c8c1c0422b820a00d415385e50ace1684116822b036e393c06f808d26da4e644a584a4854f07b42b380111e3e16846cb82a7039e076c79d8fe3036a3b7401a8157020a06dc72780df011a4dbc9b6861b03e24e6435888030e7a1fec0be834d06120e04197816722f608b411584a5009601247f78fcb280e4bb46ff851b156e1de423a44a583e2201469c87b307960e641c183a71fd50a9e153801121863c7a153ce9903463cec06c85a11dba055ca184011841e00441538ff70b963fec2e08fff09a23db42d084a509b306740d985091e750a9e153820f002206cc72782a7041e3db40738151002216840f88803100a1fbc8a584dd280202c47f5840f280e3fbc2ed8fff12fe13622edc20f002206742df8f3b13823fea26ec20f0022023426cc19d1e750a9e1078f6d01ce00442a981510b4236546c88edd02060a9c72781f12732200c402914d0fde1f949b28bf100f212643a983070e7a1f2c44393f11d320134132850509860f54a0c42a79dba040c1078f6d01ce00442a985a11b2a36441538ffb0b7e3ffc2ed86050c36200c9fc897f274e4e648a684d909ba3fbc183873d07ca1f2c44384c322c609ac1988fe102e6456435c45db841e1b5400842a7841e3db423080110b4214142ed82a70dab068479d42a781ce181440193f9229a13541538fee8d7349ec74c46a59fee0f6c79d81a51c9e3b140468417284d0a9e22982a71d3116560c88edc866b4abca1f42378326393a07bc1911e7500467fe8f6d002208dc2e280f71ff63fac2c084430d4a3fbc76e84d50ac903de01c80111eda05440238ffd0b4217147fd84b707ae165474c80d927d207c47708d391dba201440384d504d61b5444f8fef1c9e359c02983e301ee06648598f3b1fc20cd49d34595889200467b68ffd0b423ffc2eb85d9002216547f586b902a236a42f545958df23a6438285a10b2a) (ReplayFast.packedGroup 6 0xcc0258007092a02ac800865b022e0f441e68ffb2a4a3faa08bc0df006644da055c06302ba012c1358e788153006437e81b700c605740478f3b1fde03640558ff702863fac1e680a88157070c8a794988153018c0ae804b04d6275a047c6fb0152018c1978fef011e3c7c0a981171eda1a640558ffd0102037c20b8ff703361a4208bcf1f032606f40df81c11c9e3a6476a8fff09b633b2054c08f00323fbc04080070342393c08b8f6d01520f441e683d31ff63fac800953f0cc2549208bce4f1e3e001c06f81391ffe076408b81268273037c78f84db024e075474c93f10fba1fcc702819d1db9049e0318f1f065e3b548e0408f8022018c1978eda80333fbc031832f0032023c00881271db63cea093c0111eda018c0ae8ffd081e0cbc1358113024e169c2d891471ffe4f247fd412780223db49b681f11c9e202444181271fd6050c9ed8ff6824f012c01c83cd1a71044e0088f6d01b2044c74c408f80323ff42078fef00c63c7c0a9808f1eda02ac79d810b024e34347ff412780c60cbc2078f6d01563cec0938e9903c20e02093cf1f251e3c7c0038117899213546d58ffa81573db478f8063065e09ac0408085000e1a640558fff03ae076474c8ed501b2441c8e08761099214ba055cf6d0d32018c0a98ffd0b4e136c0558e9903aa3f8cacb89e881573ff40408085000e036411c86810e5219b2047c0631e3e054c7f7832f01563a640478f3b037e070476a8fff09b604e43fa87df27e208da047c0ab1d323c7c00c8ffd081e3fbc031810b011e07347f18a570fe2452ca1d80f38356393a047ce99011e018c78f8153024d02ae0318f1f02a600647fe840f1fde0cbc0e581c9037a3ffc76a8f3b09b6042c09c87f10ff21ff442d94351fee026472781431fd64edc0d28edc81333cec04681da80333fbc025806304d60064727803301323db40088f1f02a602ac7fb8ec5079e44243dc80a90fea453479d949902163a6452b81c91fc502ae03180991eda004478f81530032393c0198fef084e3fac1e6838501523cec08580ab01ae3a640e58fff09b6024a055c3cd009609ac00391090fea4ecc09a8ffb099236aa054c06300223c7c0a9832f04d606f40df8e991daa035c96e8970813300647278033081e3fbc025806304d6057406f80991fee109c7f583cd0fb23cec0ce92211db9026606f80331fde012c1e787d925d23cec8a6942327e216b40e38e988033103c7f78063085a10c47fb8feb003202a47b640199fde0e1403180111e3e054c04c82e3039606f47ff80191e7502a60ae80e70133012c1ea803904d61ee44358a31010202140039437284602a4992406384d6020403e80851fc2306414582931f9640040fd8f6d00c603cc04c81171fde088420780ab08623fac95d821681573fdc0738fad006e3f2c02480aa84433fdc073829301e60a2c7d6803700fa02140408c191f960124135822101573ff48a38d3902a2055c0558f1e844309ac0d08f3b0442055c0d98edc8443039c01b80490f724534a4c86fc83872f3c7fe41179fc20a4c03180f305163eb401b807d010a020460c8fcb009207ec7b680991fee039c1358117000e34e42d685b51ffe3fec2738196822f05440af81571e3e3fec76e810d022d02667f0828b0526018c0a192bb1fd603cc0fd8f6d200201f4042808118323f2c0038099092a103c0e18fef042f0e148ff93c283873f84149806302860a2c042807d000e07ec7b68099092a10bc30589b51ffa4aec0798fad006e020460c8fcb009209ac22184451ffe3a642d380d91a7252240ab8c471dba14d40b7c1991e750266145829325763fac0798fad006e01f4042808118323f2c024900104d6001c36e9189013212949468f3b1d3249ec3ee885d10de1f149e1864902a2057c7f787611e3e43847fd4143800e279436683ec81e7400400383dd07b20f4c7fb8feb1fde27941c6822080c73f840fd8f6d05163eb401b807d010a020460c8fcb00920a4c8008e4f01e6018c0a18fff03c23a640ac83dd07a618c47fb415981be09ac7e741439fc207ec7b68e4f01be0a2c7d6803700fa02140408c191f960124149900104d609547fd814307b20f4c7f58fef071a001c149828b0102021429887792871050e1358fe1052601f4042808118323f2c024828b1f5a00dc0fd8f6d1c9e037c079910b00c73db40038d9700c605440af81571e3e3fec76e8935021a25b479d9369022e3fac2648fef054a056471683ba81e707ec7b68e4f05163eb401b807d010a020460c8fcb042e0a4c800826b1fc6050c74c81c31e3e05bc079828c82df0f741e9816e851b037c7e58049221509560af83df0b5634e20e1c26b00fa02140408c1905260a2c7d68fcb042e00dc0fd8f6d1c9e3f8c0a18e9901be40040a8832703863fec9d487f5027217cc2688f3b038f075c7ff41c382a23f8c72780df0526400403e8085010230647e5828b04d6001c0e18edd0d0207ba0e1cfad006e01240038d9712da3fac1ec91090fea17cc0b2c19b1e750566727808d01be4f640da8ffc8287037c7e580492002022c15d93c70fba205c97f8255064e18441528f1f0c963fec0af95b8824f58ec7ff40fb80223c7c08581030b2a3cea008c16503f645840088edd01f6056409340fb81f6049e1bd8fe081f7004476e8f3b020a07ec0e38ff7065e03ec1e583ef07e2)) (q (ReplayFast.packedGroup 6 0x3f8c2fa87f10fde1f9440195c31c9e050c7f581b70bd63ff206acedd01163a640f08fff088a022c74c801d1e3e00646cb8fef09b623c493187f7062a206c7d69363048e08fc10e8fcb04f608541928257054a17fc205408f803a3c7c0458e990032023c7fb823b02da05cc76e8fe101aa17d47f1844511e207847f784db1ffd035676e81fb1eda1fc43f787e51006035406f8e4f0286067c79d80f32799035600e8f1f03f618147b6408f83f63db400e8f1f02a2039c06a8edd011e007478f80d51dba040c0fd8f6d01ce022c74c812103aa3f8c0fb8fe102e6044c7ff8151000e136c7f781f107ca1a02090c1131ffe007478f80d51dba00d40fd8f6d01ce054402380071e7618144bf93f9100e3fbc26483e5032e3f847d189c920023e347e54113803a3c7c0fd8f6d01ce0544023808b1d32006400381d703c2199c79d8fe30c0a483c9d393f910123f8419384c9249a4acc84881731f96400465389290cf103560fd8f6d01ce007478f815101163a640038d9701aa3ffc0eb81e11e763f8c08581f71fc225b40f88805229606c48b840d582ca05b40fd8f6d003a3c7c0a8800701aa393cb13936d099210546858fea81ab007478f808b1d3207ec7b6801901d6456465383eb1fde3fac26d93e708ba0b4a00ec08b1d3207ec7b6801903ba3ffc0898edd02c6035433b823b1fee16b40da8ffd024203ac8ac8ca707960fac1f98fef1fd60e142098ed108de4aec4408865003904860458e9903ba3ffc0e78f3b03f6044c76e80d51eda058c00c823b1fee16b40da8ffd1c9e105c4b1914b1b4103567fd81211fee0f6c06a808b1d3207747ff81fb1eda16ac0898edd000e025c2649368824303540458e9903ba3ffc0fd8f6d0b56044c76e8163009a006400380f1010e0f2c1f18fef099a025a06ac08b1d3207747ff81fb1eda16ac0af81131dba058c0e78f3b009a006406a80e701be021c7fb8e4f07c60fa40d98fef1fd63ff42668535096e185c2ba411381163a640ee8fff03f63db40898121024e3fec2d581f2824f07ec7b6801902d219da090c11303f656f47b6411383f63db40ab812101163a640ee8fff039e3cec0038805100e1f9444f93cd02263fec6ff85ab24e2143c7fe8a471fde501c207843126da393a089c08b1d32073c79d81fb1eda1f949e6914b024207747ff8019000e05a411d8ff70b5a5674635803f0a520fac8b880f3836e4b0a045c0f31e7607ec7b6808b03b23ffc0d1819b033e3ff40898edc811703cc79d819b01e63cec0458f1f03a63ffc0fd8f6d1dba068c0cf8ffd0227393c2d382dc811707ec05f812f03d63db40a8808b01e63cec06c81ef100a452c1c0819b02e6068c0cf8edd0d123ff4727943f1fed04364788edc811703cc79d81fb1eda1a640d08e4f01163fec0af890c81e707ec7b680f31e3e03de0a8882a81e703dc0fd8f6d021a03cc0ae94931fc103ce0fd80f281ef3b740fd8f6d02ae20aa06bc3d1012d02a6192815124fd01f674c844324f60b8c7fb406392da3f8201bc4d10b52353200cc0a9003255fc031401980fa3b7403180191ff6058401b8f3b037e07440ec81d51eda3c7c7ff8e9909a216ac06c808f9b7e381203ec019006e3cec03e8f6d033a1a6203ec03701ed006601b8f3b0df60064031807d09da3c7c0548153011d02a601b81951e75023e00c807d09da132401b8f3b1eda037c09381d51fd23a6203ec0071b5500de01b8081010a08aa01bc08f081e018c197826b1ff6058401b8f1f00223db40548e4f01323ff403e88050fca49c40d88edc815300441058f6c8133103c216843103663fdc7f58dff1dba039c7f3886680fb00447b68ffd0226266201bc0631ff60584047840f04d6011c03e8f6d006e452c4b18e4f01321fd43f780a910063ff42d881f28133023c20780631ff601f47b680372296258c727810b00320cbc0038bd3064a3f2c14391af0f0a31ac2d880d7085a3ff201bc063011e103c03e8f6d0216011c0b0826b0fe22ba452b8bd31ffe3f8c19281e11f963a64143828101b240047d683df006e1f0203ec10b02c202643f8813514ae134403e4099a2961f943fe812b1c9e50ec74c81cb013104ae0d681a51ffa49c476e41179e3e054c1978fe31daa4fd452b40d79fee001c2d685b51ffe3fec2738daa815310b42188ff719263faa03ec07d1fc5023e00c8063011e3db40ae80d71c9e045c7ff812b088a3fdc2d6936d082a02a2095cf6d011a243474c4117822e035c727808f1eda0064135844503ba3fdc78f86672859045e0478f6d00c6057474c80f390563db206bc1b701ae018c0478f6d02ba00647b6844308a63fdc74c8e932596070a06bc063011e3db40ae8fff036e3ff42d3812b0df902a6a038fea811f018c00880fb1e3e023c74c81cb03923f8c52b87f10ffa03cc04cc0fb02ee02640c0408f80c6004478f8153065e06ac727808f1ffe073476a889c811f004478f81810a6a29ba00cc0191eda03cc0318fef00323db40478f3b00223c7c0a980a91ffe035c08b8ffc81af0234b1d40a980c63fbc00c8f6d011e3cec0088f1f021602a43fa87df03963a6406b927a822f0064055c1af1ed902a60088f1f02a6295c09a8fe309b601f60e68ffe80333fbc025806304d605740548e4f0066037c00c85031fed0066042806f00fa020413580631fde00640548e4f01be) (q (ReplayFast.packedGroup 6 0x194727929b1ffa0064003840f002d01e603c8edd006e059203cc019006e3cec7fe801d1ff60fbc00380791e3e4efc047c03f0cad01e60328e4f01be12cc00c85e503e220143f288030fde00dc00e8ffb000e36546c8810327d21a04099936500f213040b98753060e3f8438881f7222e0d445394065806e067c79d4037806e06dc04b4037803a3fec00c80071c9e01940b692371e3e00dc7f0808f013214a2047c01d1ff60f2c1f783f31fee376c8004037803200747fd8065246e3c7c0858e4f0bca001c05b808507960fbc1f983e5006e3fdc8009365285a09e413984c91f5a3f2c10d850080cb02a4727808f02ee00747fd80190bca02bc78f8065016e0fbc7fb90b722e102de00e8ffb000e02640cb40659fc23b7472780190bca023c01980af1e3e01940548feb216e4ffc1cc93c5008e04143f387f30f8a20cc1988132815f3b74054801d1ff600640038d9702d202dc0578fe10afe023c0bb801d1ff60fbc1f983e51fee40047f791711e7e1f4205bc01d1ff605a400386570a62308c1f792c8815f05a43bc84368153393c00e8ffb000e0fac0548f1f02d215fca9f40a9803a3fec1f58397012e154c04780650032179400380a916e214042988edd099205cc057920f1fc102a600e8ffb07d60e5c04b8553011e019400c85e5000e02646d581971a163f8476e920f015e02dc0548fcb216e4ffc2079525074e2e3c10140b7821602343f887ef22961f943fe880327fe05fc0f8856d029d02be085808d026a4a7493187f109361cf48a587fd09864e140be9557110d026608580190bca132401b8134812f023c0328177003a3fec00c85e503da001c7fe80971c9e06e491b8f1f021602647f585c3007e342a04cc08d27b210643e6936d0ff615540bf4097812e3a647fe808f02ee00747fd8019000e2c3c00b858d0a66303c25594b514d63c7a04bcffd02ee00642f28007251a103c1ff8b0f0a9a11247fb91470cce202a047c1770032001c07380df01b2193c7fb8e4f1d323ffc2208d63012d019600c85e500ca039c06f80d91fee393c74c8143011e358c2228feb1dba3ff49468fef081e4eda032c01d1ff601940b680991ffa00747fd8007181a451c1f781bb0a51026603281b30032019491b8f1f0216179472780371eaa00747fd806502da001c04c93651fee1324a7540378fde00da04cce4f003224dc4998007181a026474c8057003a3fec032816d0bca07b4230846308ca03fc0ac8a870b72021a04cc065003a3fec00c85e5000e023c7fb8099181a06cc7278f55081e119420a8a871fd61bfc2e186592a49026604780071ffa451c606408f803a3fec0b681770032001c220823b08923ffc04780979ffa1534580408f816e36ac60690c720e62a342b78a8280cb42e476e40639e3e110c26a8fee806f200c85a401d803a193c0328063006e3cec0db81b11ffa3b742d88d4680cb018c0d88edd09720352031ce4f01be00dc79d801d00c6154c0da8edd00ca16d47fb808f279a1f8c8a684490d71023e2828dff0a0e1434213940708920fa47f78e99074e0e0c045d2f724f5019676e8105011a037c00e856b0a0a00642f280071b2a36449cc861b03e24db49b7808f097a12c440188070d623fbc3fd889f07a205f40bf839b05320c241fb84d300ba4c82031c01d03da006400380af037100de00381a303363ff476e85b10cc9007600c801d09923ffc2688f1f13c213347f785ab0a0a00dc727808f1e76068c35140379ffe16ac00c85e5003a13242668fef006e07c440287e509a23c7c4f08edd0a0a018c79d93cd24e237fc3008ffc80c70684351403781ce036437b8ff6803b3ffc2d580190bca001c00e8fef07a2025c1cd80e701be226c7fb8e4f10d6050c57e8fea803b14147ff85ab000e0064548801d006e01860d18f3a806f001c00c85e5006e018c78f808b1dba1414082808f1c9e019403080e71aea3fdc0a18dfe80cb141400380190bca00dc0318f1f0116023c7278edd020a025c9cc80651bfe0264a03408f9dba041400c85e501be4db49cc840f280e37fa045c019246d018e26c810c806f1fe43f788a31006184c1cd401d9ffe00640038ffd0d46060c9fd8f3a8033022c74c80371fee111400c8ffb003a3c7c0458e99011e3cec0eb8fff09a207ec7b685ab00c6393c06f800701ae3fba047c08b1d3200dc7fb81fb1eda018c72780df00323fec00e8f1f02a2042c2228fef2a264eca01bc0191ff6007478f808b1d3207ec7b68007011e3cec6428037231d023e00c8ffb07b607ec7b685b500c6393c06f801d1e3e022c74c800703ae3ffc268809680c7023c00c8ffb03f63db400e8f1f02a203cc3f7880300c6022c74c80f30fea21c40a1844502ce3faa079c01d1e3e07ec7b688f105a605bc76e408f803a3c7c00c8ffb0116467474c40639fee039c953401983f63db400c8ff7003a3c7c0a88063100a039c0f74063811e07ec7b68019228e3ff407981b301e6452c0458e99011e07ec7b680191fee16b47ff81e11fc6075c79d80e7003a3c7c0038d9722e2483c03140f38ffa1f948a5801d1e3e022c74c808f03f63db400c8ff70b5a3ffc0eb8f3b0216141476e93cd10661cf40798e4f011a352c50d917f02fd03ce0fd8f6d011e00648a380d5836e3ff200cc1fb1eda007478f815101163a6400c823b02da05cc76e8fe101aa) (ReplayFast.packedGroup 6 0x64835905a80a701b4029804f00e202cc27d8091016e02445098053009e02cc27d8505003a00642308a090ade02d40218a2d142a318205ac09100a6013c059955109f50246029804f01660074a3b8090816716644a64091934a26ec2658a3880df013402780b480d7421c3cd40438da6014c028923c803b2914599894c803303cc51a804d009e0064059801d008601ac7868f2b1e0e03148a6880303de0db49a5406b81660074021804d0032014c027806b00de4cac74d836312ca55948f9406f80a60144026804f124e302c1b98393125901ae7838e6d12d5010e0298051009a07ec1bb8c0b124d007605980e90a8e15ac026801900da01ac029805100de01c407d801d1fae3f64021894f03f607647ae80f71e71010e06e83cf1af21b041ab878b2652247448c882d11ae010c00382b10dc61b8447f9069070e024406083b680870d5c173837705823d7414e810c803b03ec026801900a6014402782b5000e0ddc1b980431f263e5c1c98f75079e09c40a9801c8087013400c805300863c1c0a881ef121a200c00092dd04960c94885900b079e403207dc04d0032014c0288043009e3cac78c8f290cde03741e7800706ee0dcc7868f23269609c44ec890c8167044c07d80e9009a03cc035805100de02cc4b9411381f60134079806b00a201bc08980b381660c1400341138d7e03ec0268019009e249c0fd896129be05dc4ae835b12023c9c7c0829f021b054448640e981e6014c0268457022e044c2cb803b021a014c02786d70b3a03a449c893108ca411c79584d520a1045e2a3859d1285044e2c28546821b2a942ce854681f7014c026915081e703ec02680530a8e577c1d4896f01e6042c522859d129903ce02680532bbe1024504878d075225bc1fa910f139e151c2b5801900a236ec7ea82bd0572256c3588685115a03ca085c35d1375041614b86c481f7013402986cd06de3602079c9cf141223444f740e980a6013474b40d7935e2644a24896681ab0c2411740b7937214c205ac1e5127102be026804f03fa579a055c0ab13ce142c4e840ab8a1e141c50040a98ea21862053c6b711c902666098ab4806f1d7c36990e924aa53ec14383f3006e147404c8b51010e45dc22a80ef0f5500de05395ad02d24954a43875f0da653ec92a83f321d20a1c05395ad02d2021c3ba80a904763c74111803681531154a51869d086d029e92a80a7007e521a053c4e50ebe1b4c94b918b02e605b40b880a7248a1e9c2b48358814f462c253872724aa43a43af86d329f64a5c26480a7269e1bbc37a80a90cd630a405a8569070224542cd81e5033e3302054c40b05aa0512053c7270e32495487486d30ce2360c1ff86b708be0e5416a837e813349541f990e9050e1d7c36994fb0a36472428e925316a21c34043845508ae511434680cb14824ad438c860e812f16b43d64085aaa643a41e383bd04ba45b409f918a80fb0f1c90240798e7a543a032c30d0e9a2502031c09f0ba9018600391a91ea5015e6638f80806f0eb4277922880471e240f1859e80430fdc121401d808e03744fa401980323a741bd8e8300323a740288e8d009e39dc1b683791d3e03a4003401980a2013c73b85ef006e008400e80191cdd0076010803700a2013c2f78e8d04e239dc0a9801d034a06647418e7b27560b4a00ece17006600dc0298eab0046069c08f805707a60f3475a8ea50c06007474440578042014402785ef1d1a09c473b815300ae4eb2010c02100de018411f8e8880c300dc0278e7702a60c5473781a70362066c0da8e831c2e029c73d8eb10de64fe4169929d0fe2155c2234037809e39dc0298eab00da01c426484d509b63abc75995eb009e39dc0298eab09aa3abc26480510bde3a34138815300da01c401b88490a5a1d841a0403780a63aac75683cf00a2013c2f789231cee136c75984d51d5e3a34138815300ae28848848e830b8e264c236846713360acc4c6401d80a2013c73b85ef003a34c4737401d862a00669328136802301248ec4007803a3db40088f1f00323fec0aa80fb000e3b740328fff00c213547f780371ffa12e403c8f3b0326114c72780631d320cd47fb4079803a3db40088f1f00323fec0aa80fb000e3b7401b8ffd097204a43f1914d00c213547f780651ffe114c03e4061800e3b7400e8f6d00323fec00880611e3d01960038edd00323fec00e8f6d00223c7c26880618aca0602003c0191ff600747b680111e3e06940d481911c9e3ff479d808d000e3ffc26885352a59001e00e8f6d00c23fdc0d28e4f03223cec04681a91ffa03ec00c8ffb00223c7c031952d0f2e1fc48a58007197a18ea003c01d1eda001c0308ff700223c7c07d80191ff6018c3cb87f9114635443184063803a3db4008806280c300747b6819103523ff400c8ffb08c216bc352401980323ff401bc01d0155006600c801d06f63db200cc01d1eda004478f855306e2006476a81a707d63b749618bda80333f8401b801d1eda05c4008801906e23b5449690aa806f00747b681710022001c042826b06e203eca1e8116803b007400c8007006e3ff48a38aa4806f00dc030401d806e3cec03c819d1dba019472780df0032179404b8e99089211147ff8fef003a3c7c08184db2389007600c80371e7600749d18ffa812f019472780190bca3fa203ccffd00f2169c7ff84491d32))))) (q (q (q (ReplayFast.packedGroup 6 0x2c14a26958f0cb2198c37880e90dd600141b7826328a61e2498b803d02ea2a9409d80890372026c04881dd01ea047c0e2409183d2113408f84588113074c0ef91e0807b0dbc0b1819b0362030caa680892abe24540c9851917050056048812b051e1e12002c379000a0c0418181210f0a1bd407486290eb2468c10482fd06fa0b9c01e9195027e005201ec37d06060c04090944d05fa1e14ac786f10dea03a437582630eb2468c5ad82090f12028a00acaa5033a015c01e81bb136229a400a8a6c81471664168813d02ea06d4051413d8b16166409e811f02b1028e4238aa4800b0c0c18081210f0a03a4a2682fd2b1e1bc437a86eb04c61d648d18b5b0f1206fc8ca888d027e028c00286a108b50016002822700e106fe17e859906d506f663e801918b106ee52f835d149906ce57290328113038c04441ad816a03dc3c241a9994632a20d3c26f1905049e093878509da18920c9cb2f032506965ab8ad4833b29e45578a4b07c2299a0ccc16d2929064e7e98b2f1e4a0c9480141918eb200fc3c0418b86420cfa0c1c3ef2229060604f85d682f7109c04f92de82b7314c2ac8c1e82ab1b746c1412584fa039446d412387de4ae2071d3a1154d0226920854b151e245481740858c9a055203bc4a3266e13fc2c7843c803f16641e380f32946021200ccb7717a2006400f8af905322bc200fcbd116ee322c00f80190ace2aec107847923b9007e61585f116d200642078af90612126c2f0878d0112422c3e5930d003e208441d807306462eaa00fc08921164c3424d85e106121e343e5829904661a9c63180772896007c3ea885906c24cfc3a88c45190e2aec4698b3c81130a6411986a70612231c40e8837198617e4a25831d148618dc31c8125011102c61fd83fd0f61006600c8bfc81130a6418482330d5e126c39d87c50fa2022400f82ad1042207441d886321160c5c986876306460b3a00fc01f0161022614c830904661abc39d8a3b197e05ec058401f811a0ff40c040199856126c00c8b770e760e742ac801f0b422be411983b5160e492c00688cf006602b4447815b17a2290c18481ff096a133c3b2401f95f208cc356801f18d900665fe80e316ee1cec2f0878d07ee30ac24d841f073a156459489b30f92135c46388cf21ea223ca6884c7011a048c00c84cd099e0e2c3e583090616290c3db4019985615645bb873b07ee022423080e30dba126c26b8505136615ac0c180190a1d060e24d89b30ab2135c39d83f7011211941ed87c9119e223c0ad8515078a226a071cc2b17fa2ddc3e488cf111e2ca42ac849b0e76056c4d984d707ee02242d483db01c600cc0c18a4322bd060e5bb87c91652231c87a94d10ab2126c4d984d707ee1cec04485a907b6038c0c193830fae221423941838f1a178424d83f7073a1ab459489b316ee1cec2ac80890f92231c46784d707b616a444790f529a20234263812303062004118826b0ad617c4123818b0f7e1aec12c8fba8317534414c817c8307038c44184728033083c00c415b893615641ce84c702b6130a0c0c49b05320c2451d835310a6215447088ad20da12fc29f416f85d223620b3cbcb0eaa46cc53b40cb81d2121c06582ff1f1a0b7a0b2c583006e04d20b0c6a908ca0cda0afc9170f4105662cf84f32bbd0446088812c82ab1cfc3ab9201171e281ca5f9205068a2eca0a9c10b0dfe177418183010121053e2c08037878e00da078c6970d1e03c40514145860603a20a1c16901ed04e69ce91d30dd1018e0889492803300640314137803217a209ac0190bd904ae00c81f8813f006404f412980320992084c0190211049e00c86548243006428f411f80322c2a08bc0191cfd044e00c8404821b00645a8410b8032084207dc01912d103de00c8be081e7006431340ed803232c2074c019195d037600c870081af0064303401b8032006a062c0190911030600c8ca4816f00640c540b580323262057c019192902ae00c83c0812f00646474091803230da043c019186101c600c8c2880db006404340538032262a028cb991fe1013e5cc8ff4809b013481585b5204901362d590208087470c23288a4803b3dac04b8f648033013c00e806d0e96014c00c846100a20134021894d06c60b6c173914100df1afc0764043809e010c107806f06c6161ca59406f808600642418942809f010c00c8479003a01b43a58053041e0134027896f139e1b1c08587a31232229c4a68587015e079450481771439014e021820f00a600742b580710ae601bc49c8177296626ac1b1898f28922592038c56b0086083c00e804d009e01c449f81e5296605dc1b180d680e315ac02180af1299010e0388043141101c603689bb1426010c00c801d08c228544f78abd146a443c4e789a506b6344a036c0531405010e0218aa5009a013c0fd81890b260792021c01d00e215c43a5806d0032010c2308a2d0d8627bc283806b1546420c4a6407180a6024403889388123014c2c9893880db014c00e801908c2195c055806d016a1d2c2b880b713a6127450a8090816f195c02980ab00da02d450a801908c200742b884990e9616dc45d9215141102d6029801d003211844e88a0113e6126c2aa8741016715bc048c4390b6d01b60368593129901b632b801d00e202442b8806c8123014c49c4071809a013c0fd95e680db014c32b80ab00da) (ReplayFast.packedGroup 6 0x8c0a790e924aa04fc09b82870219062e5a38b4303ea2d3207bc5d701ee1762063ce69056e3aca028cc8311aa2f22027c741018d007600e804f0b560142021c5550a0e15b4021416d91262254453891b11ce19ec4d341058d620412025c04b008e138a0b3c58b2515056681690330b563e020a9c16908e9036624c873901b1030e3c785e30e922a2427488fd01850516880891f093a1d2c35f856f0e7a15546fb85cc81631b1c14b82330d5e17843c583070e9a0d7c3d18b09123a246c49088e1119a238c4208997198617e483683892b9212841ec839f10c202c4127821882830d6c47d9071118504f63c58669244e1f2a094c50f0aaa324208fcb750ba2298208bc91d0d564c1a006c00d0251043e9a08c8a820f0c2439b88fc809f013c7b540f980161402074c4cb173902ae0a086db022e0b8427684f7054602aa070c51b0269035e07082f4818f126c2b78555242a241c44387350a1e07d451b915500aa131413f830906224bca061c8510a6e0d4a05bce25062a390a057c1e91549028e13088bc813f1ad4a954081800a0e02026c04d1ef654c47bf406184ee2aea02bc0c904ed00f608580290926124402940378aa6042c6c48553006e042c002803d2b8e02bc1c080090412149436680cb06d500f60858553265d00de0858209068e0d1401b80c1281200a201bc3470182054a006c5bf291614141b4800d0ac600dc62c8c2b17fa47ac6658c7c806f158c00685cb0b7e148c292850506d20824665803d251203743148651006e121402b8c1e806f18a43288485006e015e91f86c3112e1eaca4e403d985e2f8c60291eb1871003601e85530a0a0da410485631996015c6178c3917c63014571849b001a08cc5a940578aa614142b99289180e2f946278ae7001a08cc5ac403d8b7e522c2e585530a4614942828369041230ac5fe8c450932332c63e84d70c52037201bcc5318e247ac5fa402982521772013c19907ce52ea011c3c7006e51e200bc5872b5500562e585cf013d004e98a95290dfd00465b5903f079a4122004c009040e0024085917d06ea00143c285b9236236e2004d0f314e243cc3aa90fb0022002406b909d000a1b740098629002a02bc3c285b90afd00561b6917c8013004487980d7213a1b74004801314e100268798005068e035c3aa90fb002200544a38083075e053404086290dfe02bc42f8785089200fc91495350886043c1238a650ad21a4c73a82530012442a00ad6290afa005a009ca8b155a29fc0b38a590f9255dc4264011800a4622004c0e5000d0016002836f22f90016180837d06061e241bc8015000a00240118009002200141be837905fa06dc0da80270f0a05140ba801303ba00a2013c2fd0012004423d81b707fe009c41c402380462062004c01106fa0c0c1808379002a0bf43c480e90012517c24681ad14a21e14041814d02d2030c937856900ae0efc94982c9014603c41b78e711c3e55642218107007a03e488580c70eb63fa472c403d9f5e2dfc802400981d200441be830306020de400a82fd05ce00f404381450796294434a87850632464465383eb0ad21b244188267048e49d408f8227016e0dbc0db82d723020484095813b1eba3e040308f351eea3b3418f8008827720a4885412b809601247eb41219c2a18b47e8411f8e362a1201ec36f0079015e11f91a9005e0e9c418403d86fa0c0c1808379002a0bf401e80f101d22a9402b80c31062091c7db8eed200e0c54532403d80220df4181830106f200541b78569031200f42c981e6820f3dbc7ac8ec71b9e261c784403d86fa0c0c1808379002a00442b48169007903c65da937481d306d400840778f2601da06cc78f11e5034e06c93e8815b1d4413640a38d3e03c204ec0372669026e3c78106812318445664089824231ba033c78b107d01563c6875c807b514c94940298f12265435a847b08660ffc8c395df1b8a0f22009c995061d004618182fd000a00440099175007a1e2402a80bd251a1234014809d2236577a02acc7708521094013c6b50f121b34881865f00aa0e441d040139786428401389950179004604d836f007a0df4181830106f2005400282fd0dba1d840dc8aa90146020c008936321421b2c30889950ca20ebc0698e8f0372019c044801322463dcc129820d1e15022672b8e271c7e394c08183150315004e74880df2b8602246fc90111f8237f40094089900e21bc323864307b217846e1900900263ee2033cebd1d9638847698eef1df2011c06f8066802300f4051809b06f20df400281b915523a3c1b783030602005417e86dd0ec245d407481930bf629c40c4919b2a5e030c04488312352024437a8e9101ea26c473380ad023e441c0088ee2823f3c0c7cd8f870f5e2b0a008c0ad2b86441c403901120123f341ec801081eb400c7be8fb51b6a395c4bb8eea81d354bc04d837906fa06e41818301002a034e48a8189002d030e04183a72a4a00bca4186ca8147001401e809b06fa06e4554836f06060c041bc801505fa021c0a281ad194e0fac0348a510d2a1b248508091122a4ee40c680d30449026e1b7803d06fa0c0c1808379002a001417e936902da342c0a281ad194e294434a86c9033606c49cd854f21422454048c1931f0a02265c18b8715fe2cfc5bc8b8d084615c45f1403d86fa0c0c1808379002a0bf43c286f5108e)) (q (ReplayFast.packedGroup 6 0x8c02d836f161e00cc23d856900e100ce011837d00b62d54179841b0ad1008e02d836f06fa008c0d181b703ce04fc0198005010e028432e953f013e15a2050c48b0ad100ce1be836f0046068c0f480ef03ce04fc1bc833d00661d6401f8127039a1972019c37d06de008c0d181e9067a079c09f81b700b60de42b481150cba188421380b50066112c07e40338066068c0f482cb014253840908010822b002c16c40fd8cba10842158445072a1c7427c402386fa1f6c01f836f00460bcc91680ed81fa0c140a19544804700fc1b7837d0602008c0f3813f0286521c5554023833e016c264837906de03b40d180231526066c161402385fa0df401190a1099254bc48a81931e5a3e7473380df238103b60718301000a0df40d187db02d203b417940e381c62a94018c1cf0061038e1bc82450cad02968b093a31b061972038c0f1206100c61be836f015e04540d180a50062006c4de403186fa0dbc0578115030e067c0d180a505fa0be417d838f010601c41c78083092a1b6c1ff88c501c60b9434782a1227e0e3401840e3871e020c856825f078600c2038c6db21ee115c8f0807104be113a052c1d306de0df4052813f01c604a432983ef05e6195a094c1d3027e038c1b780a5010e04a4005810f191104a60e980a506fa194a071c37906de00fc096878480d3083c0b88529032a083c28083f302520dc40fd837b035e06ac52880e3274201a2094c37103f6083c1bd85011b7249041f98a51035e06540714117990e2eac59e884317a103760048aba813316042ec404190a60d3a01eca6501ba010401e803f152e002455d894b149202645388307022e1b3c53b8aad053223ec2f082330d5e1cec4298851125e208c06c849f2896078208bc00906d502665248aa506ae002455d8ab522022464427809881bb03742f085e3155a021455940dd949229dc14c803d0a362a5c545849900122aec5388a650e7a24ba065c6bf022e4402020c009157629dc538874d14ca01044f88a5880830104532803d0ee61de453b8a711492002455d835b2b4e11f455a86cf1559010653b8009157629c401e803f00822924ad38ab5000a02042dc8db8808329dc538803d008229642928523041e0742020c30d0012066455d403d80122aec020803c80eb1aac3c8404194e20d6c53b403d807a010423f8028808301d4538878514ca0c1c0048abb00822acc5528a8b16122a7c03b8a970196479c83940cb80ea1d643be873f155a1a1c01e80411566002455d89df121e0f8c3158ab5000a1bfa03bc78b0ae201e464b4075807a01045598663156a29c40048abb0e92436448c884f149223ec53b403d94e229940208ab3007a01d454b80091576514c03b8cef12361e2c1838079151501de54b8009157615c4095806080eb1e1431480091576010455986c30e921d643c08a650e7e2ab486b891d11c217e4524403d80122aec0208ab30d861d242f1832f068e299418380750c521dc43bb923314b2032c01e891d1236235c30a83b1151601dc5cd8a9e807b0d1c0048abb00822acc361874921b21e8c55a8789007a10dc0b3919e8197025c0048abb00822acc3a480dd21b22ad436680ca80eb29940048abb00822acc3a48075156a436406ec919109e292404cd30d14ed01d60298347090e0372020c009157601045388a8b14ee0d6c03a849924aa2a5a03ac75700821df439f8aad0bc22994538830700122aec3a68785065e1cc43c589972902246c12490d922ea2ad2020ca6514ee0c243268aad0ca22ad40048abb0f1629c43a6835b21b2246c4848a8b0932126c54b9297153d002610188d700122ad40fc8a5914e2010403a8ab32b1a431c55c4075a4320106020820311ba002455a81f914b21b04102820b0da201d42c8859715722a7c54b8129155a1a9c31a80990dcd04a60048ab51572080c46e81f914b204a43148979149104a60048ab5154a254c53f86b703f253a420e92b507622a2c30592870e6a0e5c44988890251082e1028a710406235c0048ab503f22964559958d15362ae2102c00903f20dbc04c8006840729dc42981f914b2213453841f9826e427455c41378ec213f2004c00909f904ae2bd8aa480b710241dc4011836a068c29081e9088a04ac00895d323ae3dd47a98ecd1bd20d0a00dc37d000a07e41b781ff0b0e006c09b932f0346016c0f342018e6e0ce4116917a83ff001432b41f9800a120c32b41f788ee540a06cc5e101b105b60b6928683e3001439f88310cb2468c92e83eb0efe124c02941ef840a03820f6c56f0ae230ba0f1c70b0e0e237a0f0c233117220ec2fc906d00e60c7413f83d90f8d077e57a81d90d7e07765d3930b179907660ec8c8c83b70dbc00341d996662ae20eac355180d074604b8380839b0e043c2878107e243f20e5c34b241218320e4c00506c6034455086510745071e00293ee838b12645ee41c386c6298a0e0c09704b602aa0dfc6dd0ad6060410f4069951e01a20c6c7b518d901a6034891520bd00a61078028825b07ec3ed8579070223e4162819f025a02d41488c1504023034582818c837707ec2cc87da835b2f2c1868ba2833b1e4c21e858f095906663a69294831b06340cc901d09723b9a0ccc4bb096e3baa0c6ca112051062e3c98110823f2dd40a7818b031a2ccc08f418d96ea297c0a78b330315053e5c48b44821b) (q (ReplayFast.packedGroup 6 0x2dca035c91b17960364612405d99ee533459a40598066322c620840f021e32245e581ad00b230943a9857106b61e7c48f87bd12362254420891d11ae28bc519850701b2149c84790770b6e31d409883b101ce0f3c9028c7f08e24744126832880b32ad4841800e80672ccc55a4031977a2c8c4f88b588037014460f4005800a0bf400880310b42006c55c8a5914ee55f406e4031800a047a015c011070100862418098802300cc018802b00420bf400280110ad62ce406a8b74806700ac018802105fa001400487130e8227c45c44031805600840088a770b320bf458b86c70ad600145cf879b1236232c5e68bbf168a2ee42858623170100ae01080050012004406e8c8d005631b4285803080570024010800501ba004401984c9005614046f8403381ba00c62cc8c448057164c0048005191a1d145e88b7706121cdc6368c59093a260404d8bfd0c52440a010c009002215ac1bc837d05ce008c010802b006600c46368c8d0b32164c6228c590a16016407c8f9880b32f445bb8309093a1d142858af90532080439b8a3f1486016402e846d08d648bc09d90c326950176374805d0aaa30aa02cc74506120a6447788ed112a232c427881f220a188c1a98d73295d00ae03880110042002401180590b3200ac02dc1a515e900ae35f81dd029e15ac58a802b1772164c5de8145176100ae17386bf011e1e6c48e88dd005618bc31a8b150d56576c41184cb05320aa411481a715922e7435b8608805700ac4be86ab15d501662b582e70c5216640158c6b15d601d4ac5402b8056562c48e891b11ba232c4be86ab15c60eac565402b95ea032c6214021802215ac1bc837d05ce00ac04186bf004200fc0c887850e7e18a402c897d11d619a43cd874d173a2b445c08c21168100861bc8011004600ac041856b05ce164c0108629011219cc3558ae315ce4c148ea40218022008c1bc80090056020c2c986bf0ad61e14047879b1232213c01080a7014201ac5758b5d177e016c986406b8d7e15ac3cd8919109e247446e85050b260b9c04f84610dd201ac04385551715029e5dc8ae302822e4a050cbbd15ce05045ca409f87fe14142d283b10e2a2dec5af852880431afc3cd891b112a14141be82e723e201bc91a809f15d62efc6258c3517ce050414c91050042242c23493a71a79027e35f879b123a237417395db17c62f940a28bdc811f1d343a58b9281131afc4be88ef11d622e4334879b0e962e345a98ae3171e17e461c40878cea1aac8678ad4810700ac038c0110ad62e8c5798141179500ae0048c6d00460de40158b8f006600f400480110ad60de41be82e72352290c51f8c7d15f22ddc14c873b061208cc61095ef23423d4c31486390c6e2084412815d0f0a22e441d87bd245e1414615906d063a12fc2db403d80122f42019c009191500ae0048c8b001200ac018c6ab15f100ae173802b001200441bc8c870d7a16642c986e90dce576c2308629296e2ff43c280a707fe36ac8488c3b0e2a0c12015c00900220de447788ed11ea22e444a90d3114e207c3de8c870d7a00c439f802b032231148e1859318b100c66438c7d15f2222c5bb402b8012290c008856b06f20b9c39f8191188a1d3c57c8c2b211e149c24c8507076604bc2c98c590aaa14ec29c85bb0d064d2c15582a90fb235cc13c80ac804704dc01e8ab880132ccc004401186de49241bc837d004600c4008802b000a01c401987db0cba06d40db85210c4226847cc8f451bea0234247890d1d5d00ce0118033005501c60d185010fb500ae0088023005600c41b7837d029614ac91481490fb619740ac8d83036e103c1ff842b2b962a3c07882af0db6382421d80c680570044018802306f20dbc01581b314e100ae06e8571152d00460158023002200ce0028500802300ac1be836f0022079c0cf81eb01de008c0188379067a06a40d182f307de4adc03880b507fe03b42978a510a920a243b094fd03360a2413591ab0066441c06f8e69016e2d3a015c37d06de00440f3808300610046011803106fa0044015808383461f6a015c18303460bca008c03106de0df40f48011029a05a40b187db036e01c4018837d0cba1bd417e800506de05641bc8445131218848eb906f01be42d42d58807201e3bdc8248f3f20b900461be836f03d2008c1bc8083028e4da401582cd0022021c91f85290f09021e1be836f010e07a2008c37d06de07a4008808781a22dea008c03100460de41b7837d1cba48fc297826b05121f6c32e81b702f6188470e8010810700c41be808701031b3424085510cb900ce80a89491f6500c6552801b0066008c1bc8aa5010200c40a3936900560464a418b9716ba2d940418bc12b9613c2041caeb18da569c6344081954a0de41b7837d03d60cf40d48b9680672a94019816903fe0dbc1be807103d500ce019865680e303445af403386f20dbc1be8081154a2d7c01980d1015d016ea7c8bbe80670de41be8031033605d2011c36f06fa008c0718033154a04fc0f3403380660df4011836f01c602bc07783790cae4b5c0444033811e008e02d80330016008c55a405b8066008c02d836f06fa1f6c32e815900e2020c0bd81b512562a2c0df91fa80e30df432e8071012e1f6c02d84770ad101c61be836f02b21974019802300b60de403880b50f0a0d240df906f157101c65af803385fa) (ReplayFast.packedGroup 6 0x3142ec80bb227a10d41bc802701fe06e40eb811d0236063a00bc173004251fc2808017004500860b9837b068a00841f7823b0a5217141b6802f871e008a010c379068a1de43b980cb00aa0deca0492d300ca17640708523004202e4a9294e5005e00e4345823f28f500e690d8878804350241bd90a90832104c97880eb1d5a00846f384ad087e4d1406981148043104c7568045007242a41cc84bf08a2343c03193451bbe00846c24065a81230340cb806507d610fc06e40cb80aa00ec1bd94090b4211942809091032e032c3b9877907960bcc2b5810f05ce414c02a84650d521ed42ad806f0e9a2e2a087c37b05e6015423285a121524b4c8a390570ab62454032819d087e4d14092811481db502496980b906f642a40b9840f086a02ec07685a10b6614046d58de70ee61de465384ad087e411c9a289eb022903b6a0492d306f642a400380e50362067c08a92e716210386291805281bb3b6408a40cd821e2baa063cad103ea2bd2042c49b0ade15540af4043a1060152010c1512a29002e021800b010a00840638022804351ac00580850012128c02a85a12ad641cc94b858b190e30ac0b08c8d0042534a063c5a10ad206ea005c043010a168400540c18c522b82021c009117a008c0048c45008606245d5875317a20c3404285a10f1e01540c68c2b0a0e12643a18c7d01ba4a4c59e80fd0e4212a40608411190d03061de92050c9a49b4a5f404380aa02140048c59008630aa042c00918da03043608b3d010a529c011408582ee002463680c1025e316435e8c870cfa015461588bd29a222ac36f808518f903060048c6d00460304004805502ee061445e8bd117560c340978c5903fa01ac6228b770ea6161c0938acf185603c439e88ae81830024636802300122f445d5830d00aa04bc62c83f70f1e1aa461588bd09362ddc0de873d010a321c066829b10ad02be00488bc80ab01540048bfc80f301f403c4083811e036a02acb85010622dc05786bf169201549998919109e2eb49868ada80ab22dc02a8be7041e15ac09780e117ca15cc5f140558f2a015456440af81262f9c02ac0551691024e00680c7015a008a02ac5a100aa2f945c2808316122f72041c35b1759015602a80051692020c045809301d9020e5f78005010602bc03c408397de020c057c629018202bc56d4083810e020c0298a51028502be6108bac80ab04fc906813f09461d645c280550e7e2fbc315929320e6162c5d680af06b613aa02ac13f0eb22e1402a877d0c522eb41ad92690762162c99b413f96922f8c0a48bf5027e2f720a4c75702921cfc32680550ef905265f3910112362d245c2878b17de071462440558a0a2f9c5a4878b17ba01545fa814917c615c43a591010932246c44a90cb07622e149028c4917dd05265a48bdd0e7a2f9c35f9297122a2f9424d856f1bee2e1202acb4917ba1cf45f38749027e2f8c5c2830700aa2f940a3c4a302874a4c011413f8e92178c5f3878b2202126448c90d1170904ee3a6816e826f30acad38bb0826b1e6c8898cf0826300141c0412faa22008a096c00500f104ae6408b38825353740dc410b821603f2093d507026904860c48568809301240238f188233079c011411588a201e206ec0d10db6164c322929308122a7486f80dd02aa12ac0a381e4821f4c2c5cb410b83be1c4c17481a481fb580457c40af8946564499b4095812a561a052c005011e02ba010c6dd0149003e010800e810302040074005800a003a07dc1f1001d03e60e4800e81db375400740e78dba0602006c00d001d00de01b800e8027004c00740158dba0052071c369001d037e104800e81bb1b7463240db838e003a06cc407001d03563d5800e81971b7495b40c78216003a060c207001d02fe07d800e816f569400740b58dba0cf2057c365001d02b6997800e815330cc00740a78182003a050d3ef001d027e893800e813b20c4007409ba312003a04cc789001d024e32c800e81231944007408f8d9a003a045c6b3001d022636e8304810f121c00740838902003a03ec483001d01e637f800e80eb1cdc57d407182d6062a035c58303dd0036085800c80cb1e4c48a405d8d7e43ac48e88dd105a0b0433a82bf017e0abc36e86d90121013e0e58e4a8067166404e400f956a013c1b38c8b174601c41ab8363166a1b1c999891b1082247446b89191796017462a806502f201ac63487a1115a043c644874d035a00cc2648c25001e126c29c867f07f652a439c8c7500fa31fc128918301520b1c19683d30126022a027c07519122f2c0358c6900ba31540198c2527be013c645407596e62a6c645806b18d2017462a8ba308022c24612406b956a00cc2c0806a80e3017455a80712bc62ccc6454071956a15ac035c4df191600cc0f793411911017655a946b006501662c393ea80672e8c620803319162f2c1ad805917f2017463487e118aa043c55a806b123a246c46b88950ae232243a98a2f14663094293908f01b204c41d88c75153a481459a8c7f04a224148c183b3058e036c43a406b991631a42b8911f1795017602c8bf900662f2c64581ad156a3104612805d06b6544403587cf18a901aea8894a718aa09a459a405d8ae6544462a40598066043c6448c8b156a310402c8c690ea62f2c2b08c550ae6017448d8895093a1e3c0d6806b18ea481c6128c7f00f2)))) (q (q (ReplayFast.packedGroup 6 0x7c17482ed05d625644aa80430dca2b7c023c5070a4e423c2de83d32a2d010e00e80230063420c8f8401f802e440448e88dd003a008c35f95db008500760088bbd172a1afc9858ae6802b008c00b801100a211842328055006200542cc806d003e2c8c6298b9500f608f412886e300b900560088031172a00c4008801506b62ef200ac0170062004461791011236225448e882d0e9607b4502801d08da008c2d086bf180e4a2400a852706c62c8c5de829b120229ac0588e0d14aa41da018c01708ca011a00ec01708ca01540119083002e119402a8461004607ec008805100621664036801f1646314c026801d0dc608f45ca404d83f60dbc03d804c8063005c0088c2f2202246c44a874b03da119402a83ff08c21684603908f076201dc0088c2f0e9600c200bc023007600440978c0700a201ac00b8b59185e2e541ad8d8a805b108c5914017802e0046011801100f600b402a8095007615bc9948919109e021458e8b8b109a2ec2058c46d08d616d4270815101624f5a042c01100f600b402a8095007602145c08b09168902c641582eb28a1021602a80950076004403d80850d0615bc9948919109e454c1a7402d802201ec35f80510d520fdc058803b00d602d46138bb9005a1c2205acb1d046a2ec2058c3f70f1615bc6898213163a2ec414d81e2814f15bc5c08b1715aa2f140588b44813b454c016834e812b161c8f64011812a01b4a66803b06c61afc00880a7013a3664ad98ad4814f025403694cd00760d8c35f80111b320a5404e9331014e2ee40a28b44813b2e4c5c58145168101b606886db06c607ec2cc8bff03d62d8c0fb81c100d9025635f805100aa025403580f320f600ec0bb856f0a7a1eec09a409580aa0fdc8f886bf013a00ec2ab91f9012a2ee414c8ae2813b03441b181fb00a2161c0738525071d02561fb878b0ade155c0f191f904262e4c1ad8bb880a3077c05780510d560692028c0af04c2027408f8023025e0754057878b03f6126c05a8b81066621a404a805102ca17da05ac09d016a008c09781d50936047c39b80af03f6454c14c80c300a202dc05c810d0bed02e605b80af0996268c4cf9153013a008c09781d50936047c39b87410b421afc3c581fb122602542b995870c7e190419d813d123623ac08381391a6902de04e8587004502d60638ad4812b0254057409d815e008c0fd81df013a0d5c015832f06ae00ec03d8089146e55c40ea409d815e077c3a0802303f6187448d88cb011221ec197802b06c602740ed40ad81d22f1200bc12f177900260048016814f002409b40a3801203f204ec009021502660048116811300240514087801206f200cc009003101fe004826e80f70024078407780121c52038c00918f901960048c2a80c700245d5406180122cf202fc009188901660048c8680af002457c404f80123162024c00916ed00ee5df8049189630340048b97061a01248cd803b0bc21ce424d804f00ae1d3447e891b21e22c9202bc00918d9013e0118009172e31b43a680492336126c186803b0e72178447e891b2b424d4407c4049972e051c61a8009181a00ec5ae8aeb177e0a6439d85e1093224bc636404780820152022c3f5000a035405b84610181010684180228077317c0048c6d00761afc0048c6d019a2efa01dc0830cad00e604380c901b100de04d8054805b0a6414d8ac0802f30ac5d88b4b15be305c28b8402802b00d403480170b0e00540688113159e01fc03d81691fb651fc995401580d2005400b807f00f602241c04015806a161c03480170a4a148c1c08015052248fc01b401580d200d42c38525002e0e0401c91ed00161afc02a82e70a461684017803b23362cc4078838f019e4a3491c8045008e0164a8390c3005a040409494e5002a1e6456b9197009207cc020880307ee0fe4a0140499eee38cc20a8f78808307cc40188050ff6452c3f280411c4a055c4ff94f2808302349c2817d053256ec8a98040808f068c0cd80f4808b15640ad8bbd164610445ca4039850602d401bc54101ed00d600b8069005500be0348017025e00ac0118357025e140400b850506c62ccc2c9948925260624a8680550e32125c39084a90aa65394017800b0d520d5c28080170a0a1dfc314803517262b8c09d8b20806b23045df8d8b16b900be04e877f0c52024426b8c7118be30e463e8bc516ce454c03b402183fa02b200bc01702e650240108017281204b4017801701321de43b9817306f650241f78123021214a400385a1014e00dc142828b20c241047ce84ad087e012493a83d914a65452017c773002e05cc1f5852901c603eca924021a8fe04b200bc5890ef21dcc0b98017024600ec1bd94090042158c2b385bf01c2002c0178b27006a018402b81a103ca42540a9402f86de03bc017403581fe015c59340278b26008a010c19707d60f2c84883450ef21dcc0b9801702460deca0480210ad21e4c03884ad06f21144013802302420db408c4027a68a040c02390a902ae00d405c85690f2614cc02a85450a862c441a5804f062602f49788e372ba6105498c9299045a0bbc7d54021832e0fac1e581730ef21dcc00b812306f6502420781b700be0444256837921524bc42288e37268a055c0238957244a0bbc00340178b12005c010819707d60fbc1bc80ec80430d143bc877302e60deca0480e10a46) (ReplayFast.packedGroup 5 0xfdc04780a1014e2c74aba8c168023000401d800b0ade001404d8055011e005c00987e10021004e0008017000a026c02a803b0026005200bc00100161d0401d8005013601542ab856f03f600245f6850b0fc205b424e88e901660d5c1d892150d8e11841c0890701aa01dc197807510e500560058c43179a1f841ad8ba68027000407c807a8023310c07c80a117262b8c0a080a68013051c01d8009023e0004002809b011e002c0508b4b14ea2d4c0128013005e15c4013903c8013008c0088009002a07ec1ab81892ade01ea00ac1fb0312575c000800500020624005803b0256005405480170ae241cc5fd40178016005c5e68ba70e9a108a00bc00b0f1600ec3a087370ed249645c08bc5123a246c199830704661abc4cb88e110762104465876b06360cac2fe84af0e8e4aaa00ac12b00360624005803b2526164c839850104c22fec24b82410e7a019c5d34009800207ec0c48005001600ec3b0808f01f24a4c2c9808120e6036c03d87190e4200e40298a510f0202442fd802f180a27b42b8800880230004005803b00320014568874d0046004400b8aef002a2b7a00cc05b0015005e0008082802b0004571850709322b44183800b0f16549c01b4011800254ccab090ed0106154c02a8adf008a2bba005c0010016020c057400b8016017c0a38086801701c400c80110002018c02b804903b2251441b908b107a208c18383330bce18f439d85e1007a002c3c78299109a57bc99f8c6301ae127c0469403105d0046038804900ae0054008878f0079005624c80648023000400280630ea6132439d83070bc2203447e933f11c2214441b85f900e618a4197878500d20e041ab930d0079002e024803d226a015a000c0010022013c020800a8023000400c802300220df41b782e700a20004038800b074a025400a802b065e0d1c04b8098802b0004005809500220dbc02880710e7e1d5c3269255006a1df2008c0110002002c011805100e21adc00a947b0cc252fc0e140158022008c1b185de80230004051805700c200f4038805100c601ec04e841110a613d402c400383f60d8c068859903d6257c0554001803a008c84180010046007400b805100aa000c5dc9293180a1c64390802f0efa18a498788eb0cd24d445c94003804651ac00e40018046007401886bf0022005c00a801d0046440448d8895123e1ef448e88dd0dca15c43a5806f04fa010c1788001003e06240fd95d7163900062b8874b0a0e126429385bd009605444b580471006000400189b70fde1fec0bf8299120204ca021c023003e2b04aec801c803f005c880891f0f7a246c44a891d11ba15c43a580150d7e)) (q (ReplayFast.packedGroup 3 0x2e00080a5000500260108022800f002c0568c788007008c004803b000e002c0018c2f0e9607b45ac81d500022ef400580f90059000e0008bbd011e0014001807b16b2004462b80a115ce313c01f892480231d840ea40078002001404d805503f6002c01d856f00221664001807b0f42084c68988ad092e1c0c383870f0a7a00cc8c98015002634dc08f807f0256247448d80071f3e041446b883b119603944e582f72172474413a831a802b00040028003001615bc04d80550426125c383803323261e8c48c884f00262f345ba930d15e9004e000800b0ade001404d805504261c1c00184970066464c3d1891d1a26) (q (ReplayFast.packedGroup 2 0xc0008005013e022c107807d001604bc3148029256604c41ab8093234a075400c8007093a178439d85f92c2a231c99f8b808017000c000807d0c52002c0028029041e027c9598ae3011604c461c83572c2a2ee2005c00b00aa18a4001800101be04bc03e8029041e02fc282800f0aa602240ea8ee5000d) (ReplayFast.packedGroup 0 0x8003001200040028003001a047a002c0010006001c0028078800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32087 : (runProg 6 (evenMask 217) (s32087,get4 s32087 0) p32087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 51] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h91 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32087 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3446,(R (R Z7687 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u96 Z792 96),Z4612,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u117 Z1903 117),(R Z5756 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2600,(R (R Z6698 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z171 68),Z3691,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z999 68),(R (R Z5012 u15 15) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2062 103),Z5865,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2732 53),Z6942,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,Z3840,Z387,Z387⟩,⟨(R u96 Z1226 96),(R (R Z5212 u91 91) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2240,Z6226,Z2240,Z2240⟩,⟨(R Z2911 u128 128),(R (R Z7187 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4303 u90 90),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R (R Z5429 u62 62) u91 91) u93 93) u126 126),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u103 Z2432 103),Z6466,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3101 u128 128),(R (R Z7460 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3530,Z7782,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4686 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1952,(R Z5782 u106 106),Z1952,Z1952⟩,⟨Z2660,Z6744,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z213 65),Z3729,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),(R Z5035 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),Z5982,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2751 117),Z7009,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z440,Z3886,Z440,Z440⟩,⟨Z1347,(R (R Z5283 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2278,Z6294,Z2278,Z2278⟩,⟨(R u121 Z2937 121),Z7244,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1735,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1735,Z1735⟩,⟨Z2454,Z6514,Z2454,Z2454⟩,⟨(R Z3235 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3575,(R (R Z7814 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z913 u86 86),(R (R Z4730 u62 62) u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u103 Z2007 103),(R (R Z5812 u62 62) u126 126),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2684,Z6804,Z2684,Z2684⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3761,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1151,(R (R (R Z5071 u62 62) u86 86) u126 126),Z1151,Z1151⟩,⟨Z2155,Z6054,Z2155,Z2155⟩,⟨(R u53 Z2810 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z532,(R Z4096 u15 15),Z532,Z532⟩,⟨(R Z1419 u32 32),(R (R (R (R Z5325 u62 62) u90 90) u91 91) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2321,(R (R Z6348 u64 64) u128 128),Z2321,Z2321⟩,⟨(R u57 Z3000 57),(R (R Z7382 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z735,Z4488,Z735,Z735⟩,⟨(R u103 Z1802 103),(R Z5571 u93 93),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2482,Z6602,Z2482,Z2482⟩,⟨Z3351,Z7562,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3632,(R (R Z7851 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R Z964 u91 91),(R (R (R Z4942 u15 15) u90 90) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2030,Z5842,Z2030,Z2030⟩,⟨Z2707,(R (R Z6868 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u4 Z346 4),Z3803,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1179,(R Z5157 u86 86),Z1179,Z1179⟩,⟨Z2212,Z6154,Z2212,Z2212⟩,⟨Z2875,Z7123,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z566 4),(R Z4200 u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5403 u90 90),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2376,Z6402,Z2376,Z2376⟩,⟨Z3052,Z7426,Z3052,Z3052⟩⟩,⟨⟨Z751,(R Z4572 u106 106),Z751,Z751⟩,⟨(R u68 Z1848 68),Z5675,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6669 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,(R (R Z7642 u64 64) u128 128),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3472,Z7708,(R u1 Z10 1)⟩,⟨(R u78 Z797 78),(R (R Z4644 u62 62) u126 126),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5768 u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2608,(R (R Z6708 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨Z175,Z3708,Z175,Z175⟩,⟨(R u68 Z1008 68),(R (R Z5018 u15 15) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2067,(R (R Z5869 u62 62) u126 126),Z2067,Z2067⟩,⟨(R u117 Z2738 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3859,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),(R Z5218 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z6238,Z2245,Z2245⟩,⟨(R u57 Z2922 57),Z7193,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4308 u62 62) u90 90) u126 126),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u1 Z1677 1),(R (R Z5466 u91 91) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2437,Z6478,Z2437,Z2437⟩,⟨Z3105,Z7466,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z7787,(R u65 Z30 65)⟩,⟨Z864,Z4700,Z864,Z864⟩,⟨Z1963,(R Z5787 u106 106),Z1963,Z1963⟩,⟨Z2666,(R (R Z6763 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z225,Z3737,Z225,Z225⟩,⟨(R Z1098 u30 30),(R Z5042 u15 15),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),Z6006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2756 53),Z7020,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4058 u15 15) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1363,Z5298,Z1363,Z1363⟩,⟨(R Z2290 u106 106),Z6318,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2941 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4382 u93 93) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1761,(R Z5507 u91 91),Z1761,Z1761⟩,⟨Z2459,Z6526,Z2459,Z2459⟩,⟨(R Z3259 u128 128),Z7501,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3585,(R (R Z7826 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z917,(R (R (R (R Z4919 u15 15) u62 62) u86 86) u126 126),Z917,Z917⟩,⟨(R u103 Z2012 103),Z5819,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2692,Z6822,Z2692,Z2692⟩⟩,⟨⟨(R u103 Z316 103),Z3776,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1156,(R (R Z5081 u86 86) u90 90),Z1156,Z1156⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R u117 Z2833 117),Z7077,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4114 u15 15) u62 62) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R (R Z5361 u62 62) u90 90) u126 126),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2342,Z6358,Z2342,Z2342⟩,⟨(R u57 Z3010 57),(R (R Z7396 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z739,(R (R Z4505 u62 62) u126 126),Z739,Z739⟩,⟨Z1815,(R (R (R Z5579 u62 62) u93 93) u126 126),Z1815,Z1815⟩,⟨Z2489,Z6630,Z2489,Z2489⟩,⟨Z3357,Z7576,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3641,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z969 u91 91),(R (R (R Z4952 u15 15) u91 91) u93 93),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2046,(R (R Z5848 u62 62) u126 126),Z2046,Z2046⟩,⟨Z2714,(R (R Z6882 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z353 4),Z3823,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1186,(R Z5171 u86 86),Z1186,Z1186⟩,⟨Z2221,Z6170,Z2221,Z2221⟩,⟨(R Z2883 u64 64),Z7140,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4234,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1599,(R Z5407 u90 90),Z1599,Z1599⟩,⟨(R (R Z2395 u106 106) u126 126),Z6418,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R Z3074 u64 64),Z7430,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z755,(R (R (R Z4581 u62 62) u106 106) u126 126),Z755,Z755⟩,⟨(R u68 Z1857 68),Z5693,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6673,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,Z7665,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,Z7728,(R u1 Z14 1)⟩,⟨(R u96 Z803 96),(R (R Z4666 u62 62) u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1931,(R Z5774 u106 106),Z1931,Z1931⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z188 1),Z3716,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u68 Z1015 68),(R Z5022 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2073,(R (R Z5950 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u117 Z2742 117),Z6974,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3868,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R Z5228 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2264,Z6266,Z2264,Z2264⟩,⟨(R u57 Z2929 57),(R (R Z7214 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4340 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1694 65),(R Z5478 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2441 103),(R (R Z6489 u64 64) u128 128),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7472,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R (R Z7793 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z879,(R (R Z4714 u62 62) u126 126),Z879,Z879⟩,⟨Z1968,Z5796,Z1968,Z1968⟩,⟨Z2672,Z6781,Z2672,Z2672⟩⟩,⟨⟨(R Z250 u14 14),Z3749,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1132,(R Z5048 u15 15),Z1132,Z1132⟩,⟨Z2140,Z6022,Z2140,Z2140⟩,⟨(R u53 Z2763 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z503,(R Z4076 u15 15),Z503,Z503⟩,⟨Z1396,(R (R Z5305 u62 62) u126 126),Z1396,Z1396⟩,⟨(R Z2294 u106 106),Z6333,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z2946,(R (R Z7292 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4398 u93 93),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1765,(R (R (R (R Z5549 u62 62) u93 93) u106 106) u126 126),Z1765,Z1765⟩,⟨Z2467,Z6581,Z2467,Z2467⟩,⟨Z3317,Z7518,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3593,(R (R Z7836 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z935,(R (R Z4927 u15 15) u106 106),Z935,Z935⟩,⟨(R u103 Z2018 103),Z5827,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2697,Z6830,Z2697,Z2697⟩⟩,⟨⟨(R u103 Z327 103),Z3784,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1165,(R (R (R (R Z5100 u62 62) u86 86) u91 91) u126 126),Z1165,Z1165⟩,⟨Z2196,Z6106,Z2196,Z2196⟩,⟨(R u117 Z2843 117),Z7087,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4120 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1470 u30 30),(R Z5383 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2347,Z6374,Z2347,Z2347⟩,⟨(R u57 Z3014 57),Z7407,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z743,(R Z4556 u106 106),Z743,Z743⟩,⟨(R u4 Z1827 4),(R (R (R Z5586 u62 62) u93 93) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2498,Z6646,Z2498,Z2498⟩,⟨Z3375,(R (R Z7587 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4964 u15 15) u62 62) u91 91) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2053 u39 39),(R (R Z5855 u62 62) u126 126),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2718,Z6904,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z367 68),Z3829,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1198,(R (R (R Z5185 u62 62) u86 86) u126 126),Z1198,Z1198⟩,⟨Z2230,Z6186,Z2230,Z2230⟩,⟨Z2898,(R (R Z7151 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z590 68),Z4250,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5412 u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2407,Z6434,Z2407,Z2407⟩,⟨Z3087,Z7439,Z3087,Z3087⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4586 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1863 68),Z5698,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2560,(R (R Z6685 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3424,Z7673,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7769,(R u65 Z21 65)⟩,⟨Z833,Z4680,Z833,Z833⟩,⟨Z1942,(R Z5778 u106 106),Z1942,Z1942⟩,⟨Z2639,Z6732,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3722,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1032 53),(R Z5028 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2086 57),Z5966,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2747 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1311 u30 30),(R Z5234 u93 93),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2273,Z6282,Z2273,Z2273⟩,⟨(R u121 Z2933 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4352 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1723,(R Z5493 u91 91),Z1723,Z1723⟩,⟨(R u103 Z2445 103),Z6498,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3231,(R (R Z7482 u64 64) u128 128),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3564,(R (R Z7802 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z888,(R (R Z4724 u62 62) u126 126),Z888,Z888⟩,⟨Z1974,(R (R Z5805 u62 62) u126 126),Z1974,Z1974⟩,⟨Z2679,Z6789,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z263 78),Z3757,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1141,(R (R (R Z5054 u15 15) u62 62) u126 126),Z1141,Z1141⟩,⟨Z2149,Z6034,Z2149,Z2149⟩,⟨(R (R Z2805 u86 86) u126 126),Z7040,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4088 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1409,(R (R Z5310 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2316,Z6340,Z2316,Z2316⟩,⟨(R u57 Z2954 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4414 u62 62) u93 93) u126 126),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1789,(R (R (R Z5557 u62 62) u93 93) u126 126),Z1789,Z1789⟩,⟨Z2476,Z6594,Z2476,Z2476⟩,⟨Z3327,Z7542,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3611,(R (R Z7845 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z942,(R (R (R Z4935 u15 15) u62 62) u126 126),Z942,Z942⟩,⟨(R u103 Z2026 103),(R (R Z5837 u62 62) u126 126),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2703,Z6854,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z339 4),Z3792,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1172,(R (R Z5128 u86 86) u106 106),Z1172,Z1172⟩,⟨Z2202,Z6134,Z2202,Z2202⟩,⟨(R u117 Z2847 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4183 u62 62) u86 86) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1564,(R (R (R Z5395 u62 62) u90 90) u126 126),Z1564,Z1564⟩,⟨Z2353,Z6390,Z2353,Z2353⟩,⟨(R u121 Z3028 121),Z7414,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z747,(R Z4566 u106 106),Z747,Z747⟩,⟨(R u4 Z1834 4),(R Z5667 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2504 u128 128),Z6658,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3382,(R (R Z7622 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3675,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z986 4),(R (R Z4978 u15 15) u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2058 103),(R (R Z5860 u62 62) u126 126),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2727 53),Z6920,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3833,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1213 96),(R (R (R Z5192 u62 62) u86 86) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2236,Z6214,Z2236,Z2236⟩,⟨(R Z2907 u128 128),Z7168,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z618,(R (R Z4274 u90 90) u106 106),Z618,Z618⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5419 u91 91) u93 93),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R (R Z2426 u15 15) u39 39),(R (R Z6445 u64 64) u128 128),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3094,Z7455,Z3094,Z3094⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4600,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u53 Z1881 53),(R (R Z5703 u62 62) u126 126),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2582,Z6693,Z2582,Z2582⟩,⟨Z3430,Z7679,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7701,(R u1 Z5 1)⟩,⟨Z793,(R (R Z4616 u62 62) u126 126),Z793,Z793⟩,⟨(R u117 Z1905 117),(R Z5758 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2602,(R (R Z6700 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z172 68),Z3692,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),(R (R Z5013 u15 15) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2064 103),(R (R Z5866 u62 62) u126 126),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2735 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3841,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1228 96),(R Z5214 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2241,(R (R Z6230 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 Z2917 57),Z7189,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4305 u62 62) u90 90) u126 126),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1659,(R Z5447 u91 91),Z1659,Z1659⟩,⟨Z2434,Z6470,Z2434,Z2434⟩,⟨Z3102,Z7461,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,Z7783,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z4688 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z5783 u106 106),Z1954,Z1954⟩,⟨Z2661,Z6746,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z214 65),Z3732,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1065 117),(R Z5036 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2121 121),Z5986,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2752 117),Z7014,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z450,(R Z3914 u91 91),Z450,Z450⟩,⟨Z1348,(R (R Z5290 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2285,Z6298,Z2285,Z2285⟩,⟨(R u121 Z2938 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1736,(R (R (R Z5504 u62 62) u91 91) u126 126),Z1736,Z1736⟩,⟨Z2455,Z6518,Z2455,Z2455⟩,⟨Z3237,Z7493,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3577,(R (R Z7816 u64 64) u128 128),Z88⟩,⟨(R Z914 u90 90),(R (R Z4731 u62 62) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u103 Z2008 103),(R (R Z5814 u62 62) u126 126),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2688,(R (R Z6805 u64 64) u128 128),Z2688,Z2688⟩⟩,⟨⟨(R Z304 u39 39),Z3762,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1153,(R Z5072 u86 86),Z1153,Z1153⟩,⟨Z2157,Z6058,Z2157,Z2157⟩,⟨(R u53 Z2817 53),Z7070,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4108 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1420 u32 32),(R (R Z5326 u90 90) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2322,Z6350,Z2322,Z2322⟩,⟨(R u57 Z3001 57),(R (R Z7387 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z736,Z4496,Z736,Z736⟩,⟨(R u103 Z1803 103),(R Z5572 u93 93),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2484,Z6615,Z2484,Z2484⟩,⟨Z3352,(R (R Z7563 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3633,(R (R Z7852 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z966,(R (R Z4945 u15 15) u90 90),Z966,Z966⟩,⟨Z2041,Z5843,Z2041,Z2041⟩,⟨Z2709,(R (R Z6873 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z347 4),Z3805,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1180,(R (R (R Z5163 u62 62) u86 86) u126 126),Z1180,Z1180⟩,⟨Z2215,Z6162,Z2215,Z2215⟩,⟨Z2878,Z7124,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z574 68),(R Z4214 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1587 96),(R Z5404 u90 90),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u78 Z2378 78),Z6406,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3061,Z7427,Z3061,Z3061⟩⟩,⟨⟨Z752,(R Z4576 u106 106),Z752,Z752⟩,⟨(R u68 Z1851 68),(R (R Z5678 u62 62) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6670 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R (R Z7659 u64 64) u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3475,(R (R Z7717 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4652,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5769 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2609,(R (R Z6710 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u1 Z176 1),Z3710,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z5019 u15 15) u62 62) u106 106) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2068,(R (R Z5871 u62 62) u126 126),Z2068,Z2068⟩,⟨(R u117 Z2739 117),Z6964,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3860,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5219 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2248,Z6242,Z2248,Z2248⟩,⟨(R u57 Z2926 57),Z7198,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4310 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1680,(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),Z1680,Z1680⟩,⟨(R u103 Z2438 103),Z6482,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7467 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,Z7788,(R u65 Z31 65)⟩,⟨Z869,(R (R Z4702 u62 62) u126 126),Z869,Z869⟩,⟨Z1964,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1964,Z1964⟩,⟨Z2667,Z6767,Z2667,Z2667⟩⟩,⟨⟨Z228,Z3738,Z228,Z228⟩,⟨(R Z1100 u30 30),(R Z5044 u15 15),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),Z6010,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2757 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4062 u15 15) u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1364,(R (R Z5301 u62 62) u126 126),Z1364,Z1364⟩,⟨(R Z2291 u106 106),Z6322,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2942 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4388 u93 93),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R Z1762 u106 106),(R (R (R Z5508 u62 62) u91 91) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2461,(R (R Z6529 u64 64) u128 128),Z2461,Z2461⟩,⟨(R Z3260 u128 128),Z7506,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3586,(R (R Z7829 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z922,(R (R Z4920 u15 15) u86 86),Z922,Z922⟩,⟨(R u103 Z2013 103),(R (R Z5821 u62 62) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2693,Z6823,Z2693,Z2693⟩⟩,⟨⟨(R u103 Z317 103),Z3778,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1158,(R (R (R (R Z5086 u62 62) u86 86) u90 90) u126 126),Z1158,Z1158⟩,⟨Z2193,Z6094,Z2193,Z2193⟩,⟨(R u117 Z2834 117),Z7078,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4115 u15 15) u62 62) u126 126),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1459,(R (R (R (R Z5380 u62 62) u90 90) u106 106) u126 126),Z1459,Z1459⟩,⟨Z2344,Z6366,Z2344,Z2344⟩,⟨(R u57 Z3011 57),(R (R Z7397 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z740,(R (R Z4506 u62 62) u126 126),Z740,Z740⟩,⟨Z1818,(R (R (R Z5582 u62 62) u93 93) u126 126),Z1818,Z1818⟩,⟨Z2491,Z6634,Z2491,Z2491⟩,⟨Z3359,(R (R Z7577 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z970,(R (R Z4959 u15 15) u91 91),Z970,Z970⟩,⟨Z2047,(R (R Z5850 u62 62) u126 126),Z2047,Z2047⟩,⟨Z2715,(R (R Z6883 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z361 68),Z3826,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1189,(R (R (R Z5176 u62 62) u86 86) u126 126),Z1189,Z1189⟩,⟨Z2222,Z6174,Z2222,Z2222⟩,⟨Z2892,Z7141,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z586 68),Z4242,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1605 u91 91) u93 93),(R Z5408 u90 90),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨(R Z3075 u64 64),Z7431,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z756,(R (R (R Z4582 u62 62) u106 106) u126 126),Z756,Z756⟩,⟨(R u68 Z1859 68),Z5694,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6674,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R (R Z7666 u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R (R Z7729 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u96 Z804 96),(R (R Z4668 u62 62) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1935,(R Z5775 u106 106),Z1935,Z1935⟩,⟨Z2623,Z6722,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z192 1),Z3718,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u68 Z1016 68),(R Z5023 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2076,Z5954,Z2076,Z2076⟩,⟨(R u117 Z2743 117),Z6976,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3875,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5231 u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2266,Z6270,Z2266,Z2266⟩,⟨(R u121 Z2930 121),Z7216,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4344 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1700 65),(R (R (R Z5479 u62 62) u91 91) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2442 103),(R (R Z6490 u64 64) u128 128),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7473 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3548,(R (R Z7795 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z882,(R (R Z4715 u62 62) u126 126),Z882,Z882⟩,⟨Z1971,Z5797,Z1971,Z1971⟩,⟨Z2673,Z6784,Z2673,Z2673⟩⟩,⟨⟨Z251,Z3750,Z251,Z251⟩,⟨Z1134,(R (R (R Z5049 u15 15) u62 62) u126 126),Z1134,Z1134⟩,⟨Z2143,(R (R Z6026 u64 64) u128 128),Z2143,Z2143⟩,⟨(R u117 Z2780 117),(R (R Z7035 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4081 u15 15) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1398,Z5306,Z1398,Z1398⟩,⟨Z2295,Z6334,Z2295,Z2295⟩,⟨(R u57 Z2948 57),Z7295,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4410 u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1773,(R Z5551 u93 93),Z1773,Z1773⟩,⟨Z2469,Z6582,Z2469,Z2469⟩,⟨Z3319,(R (R Z7521 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3594,(R (R Z7839 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z938,(R Z4931 u15 15),Z938,Z938⟩,⟨(R u103 Z2021 103),(R (R Z5830 u62 62) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2699,Z6835,Z2699,Z2699⟩⟩,⟨⟨Z328,Z3786,Z328,Z328⟩,⟨Z1166,(R (R Z5101 u86 86) u91 91),Z1166,Z1166⟩,⟨Z2197,Z6110,Z2197,Z2197⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7091,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4122 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1472 u30 30),(R (R (R Z5388 u62 62) u90 90) u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2348,Z6378,Z2348,Z2348⟩,⟨(R u57 Z3015 57),(R (R Z7410 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z744,(R Z4560 u106 106),Z744,Z744⟩,⟨(R u4 Z1828 4),(R Z5663 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2501 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3376,Z7601,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3649,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z980 4),(R (R Z4972 u15 15) u93 93),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2055 u39 39),Z5856,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2724 53),Z6905,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3830,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5188 u62 62) u86 86) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,Z6190,Z2233,Z2233⟩,⟨Z2901,(R (R Z7157 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z592 68),Z4252,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1637 96),(R (R (R Z5413 u62 62) u90 90) u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2413,Z6438,Z2413,Z2413⟩,⟨Z3088,Z7440,Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4592,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1864 68),Z5699,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2576,(R (R Z6686 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3425,Z7674,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7771,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4682,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1945,(R Z5779 u106 106),Z1945,Z1945⟩,⟨Z2649,Z6733,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z207 65),Z3725,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),(R Z5029 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2089 57),Z5970,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2748 117),Z6988,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3883,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1312,(R (R Z5256 u62 62) u126 126),Z1312,Z1312⟩,⟨Z2274,Z6286,Z2274,Z2274⟩,⟨(R u121 Z2934 121),Z7229,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4356 u91 91),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1726,(R Z5494 u91 91),Z1726,Z1726⟩,⟨Z2446,Z6502,Z2446,Z2446⟩,⟨(R Z3232 u64 64),Z7484,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3566,(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z889,Z4726,Z889,Z889⟩,⟨Z1975,Z5806,Z1975,Z1975⟩,⟨Z2680,(R (R Z6792 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z269 78),Z3758,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1146,(R (R (R Z5056 u15 15) u62 62) u126 126),Z1146,Z1146⟩,⟨Z2151,Z6042,Z2151,Z2151⟩,⟨Z2806,Z7042,Z2806,Z2806⟩⟩,⟨⟨Z520,(R Z4089 u15 15),Z520,Z520⟩,⟨Z1410,Z5311,Z1410,Z1410⟩,⟨Z2318,Z6342,Z2318,Z2318⟩,⟨(R u57 Z2955 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z732,(R (R (R Z4416 u62 62) u93 93) u126 126),Z732,Z732⟩,⟨(R Z1790 u39 39),(R Z5559 u93 93),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2477 u64 64),(R (R Z6597 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3331,(R (R Z7545 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3613,(R (R Z7847 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z944,(R Z4936 u15 15),Z944,Z944⟩,⟨(R u103 Z2027 103),Z5838,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2704,(R (R Z6855 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z340 4),Z3795,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1176,(R (R (R Z5136 u62 62) u86 86) u126 126),Z1176,Z1176⟩,⟨Z2207,Z6142,Z2207,Z2207⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7114,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4184 u62 62) u86 86) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1566,(R Z5396 u90 90),Z1566,Z1566⟩,⟨Z2359,Z6394,Z2359,Z2359⟩,⟨(R u121 Z3036 121),Z7416,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z748,(R Z4567 u106 106),Z748,Z748⟩,⟨(R u4 Z1836 4),(R Z5669 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2505 u128 128),Z6662,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3384,(R (R Z7626 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3677,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),(R Z4993 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2059 103),Z5861,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2728 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3835,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z5206 u62 62) u90 90) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2237,Z6218,Z2237,Z2237⟩,⟨Z2908,(R (R Z7169 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z619,(R (R Z4275 u90 90) u106 106),Z619,Z619⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5424 u91 91) u93 93),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u103 Z2429 103),(R (R Z6446 u64 64) u128 128),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3098,Z7456,Z3098,Z3098⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z4604,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u53 Z1888 53),(R (R Z5705 u62 62) u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2583,Z6694,Z2583,Z2583⟩,⟨Z3441,(R (R Z7681 u64 64) u128 128),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3470,Z7703,(R u1 Z8 1)⟩,⟨(R u96 Z794 96),(R (R Z4641 u62 62) u126 126),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u117 Z1907 117),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2606,Z6702,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z173 68),Z3696,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),(R (R Z5014 u15 15) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2065 103),Z5867,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2736 53),Z6947,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1231 u86 86),(R Z5215 u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2242,(R (R Z6232 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 Z2920 57),Z7190,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4306 u62 62) u90 90) u126 126),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u1 Z1663 1),(R (R (R Z5452 u62 62) u91 91) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2435 103),Z6472,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3103 u128 128),Z7462,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3533,Z7784,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4696,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1957,Z1957⟩,⟨Z2663,(R (R Z6747 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z218 65),Z3733,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5040 u15 15) u62 62) u126 126),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2123 121),Z5994,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2753,(R (R Z7015 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z456,(R Z3935 u106 106),Z456,Z456⟩,⟨Z1349,(R (R Z5296 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2287,Z6302,Z2287,Z2287⟩,⟨(R u121 Z2939 121),Z7261,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1750,(R Z5505 u91 91),Z1750,Z1750⟩,⟨Z2456,Z6522,Z2456,Z2456⟩,⟨Z3257,Z7499,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3579,(R (R Z7817 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4732 u62 62) u126 126),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u103 Z2010 103),(R (R Z5816 u62 62) u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2690,(R (R Z6817 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3763,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1154,(R (R (R Z5078 u86 86) u90 90) u106 106),Z1154,Z1154⟩,⟨Z2159,Z6074,Z2159,Z2159⟩,⟨(R u53 Z2819 53),Z7071,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z541,(R Z4110 u15 15),Z541,Z541⟩,⟨(R u96 Z1438 96),(R (R (R (R Z5338 u62 62) u90 90) u93 93) u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2325,Z6351,Z2325,Z2325⟩,⟨(R u57 Z3002 57),(R (R Z7391 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z737,Z4500,Z737,Z737⟩,⟨Z1805,(R (R (R Z5575 u62 62) u93 93) u126 126),Z1805,Z1805⟩,⟨Z2485,(R (R Z6626 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3353,(R (R Z7565 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3635,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z967 u91 91),(R (R (R (R Z4950 u15 15) u62 62) u90 90) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2044,(R (R Z5845 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2710,(R (R Z6877 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z351 4),Z3806,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1181,(R Z5164 u86 86),Z1181,Z1181⟩,⟨Z2219,(R (R Z6166 u64 64) u128 128),Z2219,Z2219⟩,⟨(R Z2880 u64 64),(R (R Z7127 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4220,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1588 96),(R Z5405 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u78 Z2383 78),Z6414,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3072,Z7428,Z3072,Z3072⟩⟩,⟨⟨Z753,(R Z4579 u106 106),Z753,Z753⟩,⟨(R u68 Z1853 68),(R (R Z5685 u62 62) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6671 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3413,Z7660,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3486,(R (R Z7722 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u78 Z799 78),Z4656,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 Z1914 117),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2610,(R (R Z6712 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z180 1),Z3712,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),(R (R Z5020 u15 15) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2070,(R (R Z5872 u62 62) u126 126),Z2070,Z2070⟩,⟨(R u117 Z2740 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5220 u62 62) u91 91) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,Z6246,Z2253,Z2253⟩,⟨(R u57 Z2927 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4324 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1689 65),(R Z5476 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z6484,Z2439,Z2439⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7468,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7790 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z875,(R (R Z4704 u62 62) u126 126),Z875,Z875⟩,⟨Z1965,Z5790,Z1965,Z1965⟩,⟨Z2668,Z6770,Z2668,Z2668⟩⟩,⟨⟨Z244,Z3739,Z244,Z244⟩,⟨(R Z1101 u30 30),(R (R (R Z5045 u15 15) u62 62) u126 126),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2131 u106 106),Z6014,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2759 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4064 u15 15) u91 91),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1367,Z5302,Z1367,Z1367⟩,⟨(R Z2292 u106 106),Z6326,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2943 121),(R (R Z7289 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4390 u93 93),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1763 u106 106),(R (R (R Z5530 u62 62) u93 93) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2463,(R (R Z6530 u64 64) u128 128),Z2463,Z2463⟩,⟨(R Z3261 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3589,(R (R Z7831 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z926,(R (R Z4921 u15 15) u90 90),Z926,Z926⟩,⟨(R u103 Z2014 103),Z5823,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2694,Z6825,Z2694,Z2694⟩⟩,⟨⟨Z321,Z3780,Z321,Z321⟩,⟨Z1161,(R (R Z5087 u86 86) u90 90),Z1161,Z1161⟩,⟨Z2194,(R (R Z6098 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7081 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z546,(R (R (R Z4116 u15 15) u62 62) u126 126),Z546,Z546⟩,⟨Z1461,(R (R Z5381 u90 90) u106 106),Z1461,Z1461⟩,⟨Z2345,Z6368,Z2345,Z2345⟩,⟨(R u57 Z3012 57),Z7399,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z741,(R (R Z4507 u62 62) u126 126),Z741,Z741⟩,⟨(R u4 Z1822 4),(R (R (R Z5584 u62 62) u93 93) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2493,Z6638,Z2493,Z2493⟩,⟨Z3372,Z7584,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3644,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z973 4),(R (R Z4960 u15 15) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2050,(R (R Z5852 u62 62) u126 126),Z2050,Z2050⟩,⟨Z2716,Z6899,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z365 68),Z3827,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1192,(R Z5177 u86 86),Z1192,Z1192⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨Z2895,(R (R Z7144 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4246 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5409 u90 90),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2402,Z6426,Z2402,Z2402⟩,⟨Z3076,(R (R Z7433 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z758,(R (R (R Z4583 u62 62) u106 106) u126 126),Z758,Z758⟩,⟨(R u68 Z1860 68),Z5695,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6678,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,Z7671,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R (R Z7731 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z811,Z4674,Z811,Z811⟩,⟨Z1937,(R Z5776 u106 106),Z1937,Z1937⟩,⟨Z2634,Z6725,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z193 1),Z3719,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1023,(R Z5026 u15 15),Z1023,Z1023⟩,⟨Z2082,Z5958,Z2082,Z2082⟩,⟨(R u117 Z2744 117),Z6978,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3880,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R Z5232 u93 93),Z1302,Z1302⟩,⟨Z2267,Z6274,Z2267,Z2267⟩,⟨(R u121 Z2931 121),Z7220,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4346 u91 91),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1706,(R (R (R Z5486 u62 62) u91 91) u126 126),Z1706,Z1706⟩,⟨Z2443,(R (R Z6491 u64 64) u128 128),Z2443,Z2443⟩,⟨Z3211,Z7475,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3550,(R (R Z7796 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z885,(R (R Z4716 u62 62) u126 126),Z885,Z885⟩,⟨Z1972,(R (R Z5800 u62 62) u126 126),Z1972,Z1972⟩,⟨Z2677,Z6785,Z2677,Z2677⟩⟩,⟨⟨(R Z254 u14 14),Z3753,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1135,(R (R (R Z5052 u15 15) u62 62) u126 126),Z1135,Z1135⟩,⟨Z2145,(R (R Z6028 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u117 Z2782 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4082 u15 15) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1403,(R (R Z5308 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2299,Z6337,Z2299,Z2299⟩,⟨(R u57 Z2949 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4411 u93 93),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R Z1787 u39 39),(R Z5552 u93 93),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2472,Z6585,Z2472,Z2472⟩,⟨Z3321,Z7535,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3595,(R (R Z7841 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z940,(R Z4932 u15 15),Z940,Z940⟩,⟨(R u103 Z2024 103),(R (R Z5833 u62 62) u126 126),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2700,(R (R Z6838 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z334,Z3787,Z334,Z334⟩,⟨Z1167,(R (R (R (R Z5113 u62 62) u86 86) u93 93) u126 126),Z1167,Z1167⟩,⟨Z2198,Z6122,Z2198,Z2198⟩,⟨(R u117 Z2845 117),Z7093,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4181 u62 62) u86 86) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,(R Z5389 u90 90),Z1473,Z1473⟩,⟨Z2349,Z6382,Z2349,Z2349⟩,⟨(R u121 Z3026 121),Z7411,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z745,(R Z4563 u106 106),Z745,Z745⟩,⟨(R u4 Z1831 4),(R Z5665 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2502,(R (R Z6652 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3378,(R (R Z7604 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3651,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R (R Z4975 u15 15) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2056,(R (R Z5858 u62 62) u126 126),Z2056,Z2056⟩,⟨(R u53 Z2725 53),Z6910,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3831,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z5190 u62 62) u86 86) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2234,Z6206,Z2234,Z2234⟩,⟨Z2904,(R (R Z7162 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z595,(R (R Z4254 u90 90) u91 91),Z595,Z595⟩,⟨(R u96 Z1638 96),(R (R (R Z5415 u62 62) u90 90) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6440,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3092,(R (R Z7443 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4595,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1871,(R (R Z5700 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2580,(R (R Z6688 u64 64) u128 128),Z2580,Z2580⟩,⟨Z3427,Z7675,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,Z7772,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z4683,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1948,(R Z5780 u106 106),Z1948,Z1948⟩,⟨Z2658,Z6734,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z208 65),Z3726,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1039 53),(R Z5030 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 Z2095 57),Z5974,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2749 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3884,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1313 u30 30),(R (R (R Z5275 u62 62) u106 106) u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2275,(R (R Z6290 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u121 Z2935 121),Z7234,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4359 u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1729,(R (R (R Z5497 u62 62) u91 91) u126 126),Z1729,Z1729⟩,⟨(R u103 Z2447 103),Z6506,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨(R Z3233 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3568,Z7809,(R u68 (R u65 Z63 65) 68)⟩,⟨Z890,Z4727,Z890,Z890⟩,⟨Z1976,Z5808,Z1976,Z1976⟩,⟨Z2681,Z6797,Z2681,Z2681⟩⟩,⟨⟨(R Z277 u86 86),Z3759,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1148,(R (R Z5058 u86 86) u91 91),Z1148,Z1148⟩,⟨Z2152,Z6046,Z2152,Z2152⟩,⟨(R u53 Z2807 53),Z7049,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z523,(R Z4091 u15 15),Z523,Z523⟩,⟨(R Z1415 u32 32),(R (R Z5312 u62 62) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2319,(R (R Z6345 u64 64) u128 128),Z2319,Z2319⟩,⟨(R u57 Z2956 57),Z7362,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z733,(R Z4418 u93 93),Z733,Z733⟩,⟨(R u103 Z1797 103),(R (R (R Z5564 u62 62) u93 93) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2479 u64 64),(R (R Z6598 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3337,(R (R Z7551 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,(R (R Z7848 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z947,(R (R (R Z4937 u15 15) u90 90) u91 91),Z947,Z947⟩,⟨(R u103 Z2028 103),Z5839,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2705,Z6859,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z341 4),Z3799,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1177,(R (R Z5150 u86 86) u106 106),Z1177,Z1177⟩,⟨Z2208,Z6146,Z2208,Z2208⟩,⟨Z2859,(R (R Z7117 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z563 4),(R Z4196 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1568,(R (R (R Z5401 u62 62) u90 90) u126 126),Z1568,Z1568⟩,⟨(R Z2370 u14 14),(R (R Z6398 u64 64) u128 128),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R u121 Z3037 121),(R (R Z7422 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z749,(R Z4568 u106 106),Z749,Z749⟩,⟨(R u4 Z1837 4),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2506 u128 128),Z6666,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3385,(R (R Z7629 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3689,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z989 4),(R Z4994 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2060 103),(R (R Z5862 u62 62) u126 126),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2729 53),Z6934,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3837,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1217 96),(R Z5207 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2238,Z6222,Z2238,Z2238⟩,⟨(R Z2909 u128 128),(R (R Z7171 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4291 u90 90),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5427 u91 91) u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2430,(R (R Z6448 u64 64) u128 128),Z2430,Z2430⟩,⟨(R Z3099 u128 128),Z7457,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z788 78),Z4608,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u53 Z1891 53),(R (R Z5707 u62 62) u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2585,Z6695,Z2585,Z2585⟩,⟨Z3443,(R (R Z7684 u64 64) u128 128),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3471,(R (R Z7704 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u96 (R u78 Z796 78) 96),(R (R Z4642 u62 62) u126 126),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2607,(R (R Z6706 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u68 Z174 68),Z3707,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),(R (R Z5017 u15 15) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2066 103),(R (R Z5868 u62 62) u126 126),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2737 117),Z6957,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3858,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),(R Z5217 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z6234,Z2243,Z2243⟩,⟨(R u57 Z2921 57),Z7191,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z4307 u62 62) u90 90) u126 126),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u1 Z1672 1),(R Z5453 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u103 Z2436 103),Z6474,(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨(R Z3104 u128 128),Z7464,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3534,(R (R Z7786 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z859,Z4698,Z859,Z859⟩,⟨Z1961,(R (R (R Z5786 u62 62) u106 106) u126 126),Z1961,Z1961⟩,⟨Z2665,Z6760,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z219 65),Z3735,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1088,(R Z5041 u15 15),Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z6002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2754 53),Z7018,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4056 u15 15),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,Z5297,Z1358,Z1358⟩,⟨(R Z2289 u106 106),Z6306,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2940 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4366 u91 91),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R Z1760 u106 106),(R (R (R Z5506 u62 62) u91 91) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2458,Z6524,Z2458,Z2458⟩,⟨(R Z3258 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3583,(R (R Z7822 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R Z4914 u15 15) u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u103 Z2011 103),Z5817,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2691,Z6821,Z2691,Z2691⟩⟩,⟨⟨Z315,Z3775,Z315,Z315⟩,⟨Z1155,(R (R Z5080 u86 86) u90 90),Z1155,Z1155⟩,⟨Z2161,Z6078,Z2161,Z2161⟩,⟨(R u53 Z2821 53),Z7073,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4113 u15 15) u62 62) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1439 96),(R (R Z5339 u90 90) u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2334,Z6354,Z2334,Z2334⟩,⟨(R u57 Z3003 57),(R (R Z7394 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z738,Z4504,Z738,Z738⟩,⟨(R u103 Z1808 103),(R Z5576 u93 93),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2487,(R (R Z6628 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3355,Z7567,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3637,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z968 u91 91),(R (R Z4951 u15 15) u90 90),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2045,Z5846,Z2045,Z2045⟩,⟨Z2713,(R (R Z6880 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z352 4),Z3808,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1182,(R (R (R Z5170 u62 62) u86 86) u126 126),Z1182,Z1182⟩,⟨Z2220,(R (R Z6168 u64 64) u128 128),Z2220,Z2220⟩,⟨(R Z2881 u64 64),Z7137,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4224,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1589 96),(R (R (R Z5406 u62 62) u90 90) u126 126),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u78 Z2389 78),Z6416,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3073 u64 64),Z7429,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z754,(R Z4580 u106 106),Z754,Z754⟩,⟨(R u68 Z1854 68),(R (R Z5691 u62 62) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6672 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3415,Z7662,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R (R Z7726 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u96 (R u78 Z800 78) 96),Z4663,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1924,(R Z5773 u106 106),Z1924,Z1924⟩,⟨Z2611,Z6716,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z186 1),Z3713,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R Z5021 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2071,Z5947,Z2071,Z2071⟩,⟨(R u117 Z2741 117),Z6971,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),(R (R Z5225 u93 93) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2254,Z6258,Z2254,Z2254⟩,⟨(R u57 Z2928 57),Z7202,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4336 u91 91),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5477 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,Z6486,Z2440,Z2440⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7470,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,Z7791,(R u65 Z33 65)⟩,⟨Z877,(R (R Z4713 u62 62) u126 126),Z877,Z877⟩,⟨Z1966,(R (R Z5794 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2671,(R (R Z6778 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z249 u14 14),Z3741,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1129,(R Z5046 u15 15),Z1129,Z1129⟩,⟨Z2138,Z6018,Z2138,Z2138⟩,⟨(R u53 Z2760 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z493,(R (R Z4066 u15 15) u93 93),Z493,Z493⟩,⟨Z1394,Z5303,Z1394,Z1394⟩,⟨Z2293,Z6330,Z2293,Z2293⟩,⟨(R u121 Z2945 121),(R (R Z7291 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4392 u93 93),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R Z1764 u106 106),(R (R Z5544 u93 93) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2465,(R (R Z6532 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3263,Z7513,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3591,(R (R Z7832 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z928,(R (R Z4923 u15 15) u93 93),Z928,Z928⟩,⟨(R u103 Z2016 103),(R (R Z5826 u62 62) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2695,(R (R Z6828 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u103 Z322 103),Z3782,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1163,(R (R (R Z5088 u86 86) u91 91) u93 93),Z1163,Z1163⟩,⟨Z2195,(R (R Z6100 u64 64) u128 128),Z2195,Z2195⟩,⟨(R u117 Z2836 117),Z7082,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4118 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1469 u30 30),(R Z5382 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2346,Z6370,Z2346,Z2346⟩,⟨(R u57 Z3013 57),Z7402,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z742,(R (R Z4508 u62 62) u126 126),Z742,Z742⟩,⟨(R u4 Z1825 4),(R Z5585 u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2495,Z6642,Z2495,Z2495⟩,⟨Z3373,Z7586,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3645,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R (R Z4962 u15 15) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2052 u39 39),Z5854,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2717,(R (R Z6900 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z366 68),Z3828,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1195,(R (R (R Z5181 u62 62) u86 86) u126 126),Z1195,Z1195⟩,⟨Z2225,Z6182,Z2225,Z2225⟩,⟨Z2897,Z7148,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4248 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5410 u62 62) u90 90) u126 126),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2404,Z6430,Z2404,Z2404⟩,⟨Z3086,Z7435,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4584 u62 62) u106 106) u126 126),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1862 68),(R (R Z5696 u62 62) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6682,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,(R (R Z7672 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R (R Z7732 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1939,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1939,Z1939⟩,⟨Z2635,(R (R Z6730 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),Z3721,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5027 u15 15) u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2083,Z5962,Z2083,Z2083⟩,⟨(R u117 Z2745 117),Z6980,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1310 u30 30),(R (R (R Z5233 u62 62) u93 93) u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2268,Z6278,Z2268,Z2268⟩,⟨(R u121 Z2932 121),Z7223,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4350 u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1712,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1712,Z1712⟩,⟨(R u103 Z2444 103),(R (R Z6492 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3230,(R (R Z7478 u64 64) u128 128),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3563,Z7799,(R u4 (R u1 Z38 1) 4)⟩,⟨Z887,(R (R Z4722 u62 62) u126 126),Z887,Z887⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨Z2678,Z6787,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z256 78),Z3756,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1137,(R Z5053 u15 15),Z1137,Z1137⟩,⟨Z2147,Z6030,Z2147,Z2147⟩,⟨(R u117 Z2785 117),Z7038,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z517,(R (R Z4084 u15 15) u106 106),Z517,Z517⟩,⟨Z1404,Z5309,Z1404,Z1404⟩,⟨Z2310,Z6338,Z2310,Z2310⟩,⟨(R u57 Z2950 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R (R Z4413 u62 62) u93 93) u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R Z1788 u39 39),(R Z5556 u93 93),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2475 u64 64),Z6586,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3323,(R (R Z7538 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3596,(R (R Z7842 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z941,(R Z4933 u15 15),Z941,Z941⟩,⟨(R u103 Z2025 103),(R (R Z5835 u62 62) u126 126),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2701,Z6852,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z335 4),Z3789,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1169,(R (R Z5114 u86 86) u93 93),Z1169,Z1169⟩,⟨Z2200,Z6126,Z2200,Z2200⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7094 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4182 u62 62) u86 86) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,(R Z5390 u90 90),Z1553,Z1553⟩,⟨Z2350,Z6386,Z2350,Z2350⟩,⟨(R u121 Z3027 121),Z7412,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z746,(R Z4564 u106 106),Z746,Z746⟩,⟨(R u4 Z1833 4),(R Z5666 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2503 u128 128),Z6654,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3380,(R (R Z7617 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3674,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R (R (R (R Z4977 u15 15) u62 62) u93 93) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2057 103),Z5859,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2726 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3832,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1208 u32 32),(R Z5191 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2235,Z6210,Z2235,Z2235⟩,⟨(R Z2906 u128 128),(R (R Z7166 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z599,(R (R Z4258 u90 90) u93 93),Z599,Z599⟩,⟨(R u96 Z1640 96),(R (R (R Z5417 u62 62) u90 90) u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2425 u15 15) u39 39),Z6442,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3093,Z7453,Z3093,Z3093⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4599,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u53 Z1879 53),Z5702,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2581,Z6690,Z2581,Z2581⟩,⟨Z3428,(R (R Z7677 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R (R Z7775 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z4685 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1949,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1949,Z1949⟩,⟨Z2659,Z6740,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z212 65),Z3727,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z5034 u15 15) u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2099 57),Z5978,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2750 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z436,Z3885,Z436,Z436⟩,⟨Z1346,(R Z5276 u106 106),Z1346,Z1346⟩,⟨Z2276,(R (R Z6292 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 Z2936 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1734,(R Z5500 u91 91),Z1734,Z1734⟩,⟨Z2450,Z6510,Z2450,Z2450⟩,⟨(R Z3234 u64 64),(R (R Z7487 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3574,(R (R Z7811 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4729 u62 62) u126 126),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u103 Z2005 103),(R (R Z5809 u62 62) u126 126),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2683,Z6802,Z2683,Z2683⟩⟩,⟨⟨Z281,Z3760,Z281,Z281⟩,⟨Z1150,(R (R Z5059 u86 86) u93 93),Z1150,Z1150⟩,⟨Z2154,Z6050,Z2154,Z2154⟩,⟨(R u53 Z2808 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z526,(R Z4092 u15 15),Z526,Z526⟩,⟨(R Z1417 u32 32),(R (R Z5315 u90 90) u91 91),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2320,(R (R Z6346 u64 64) u128 128),Z2320,Z2320⟩,⟨(R u121 Z2974 121),Z7364,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z734,Z4480,Z734,Z734⟩,⟨Z1799,(R (R (R Z5570 u62 62) u93 93) u126 126),Z1799,Z1799⟩,⟨Z2481,(R (R Z6600 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3341,(R (R Z7556 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3629,(R (R Z7850 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z956,(R (R (R Z4938 u15 15) u90 90) u93 93),Z956,Z956⟩,⟨(R u103 Z2029 103),(R (R Z5841 u62 62) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2706,(R (R Z6862 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z345 4),Z3801,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1178,(R (R (R (R Z5155 u62 62) u86 86) u106 106) u126 126),Z1178,Z1178⟩,⟨Z2210,Z6150,Z2210,Z2210⟩,⟨Z2865,Z7122,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z564 4),(R Z4198 u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1571,(R Z5402 u90 90),Z1571,Z1571⟩,⟨(R (R Z2371 u14 14) u62 62),(R (R Z6400 u64 64) u128 128),(R (R Z2371 u14 14) u62 62),(R (R Z2371 u14 14) u62 62)⟩,⟨(R u121 Z3039 121),Z7423,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z750,(R Z4570 u106 106),Z750,Z750⟩,⟨(R u4 Z1838 4),(R Z5671 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2507,Z6668,Z2507,Z2507⟩,⟨Z3386,Z7641,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3690,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5000 u15 15) u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2061 103),(R (R Z5864 u62 62) u126 126),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2731 53),Z6940,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z384,Z3839,Z384,Z384⟩,⟨Z1218,(R Z5210 u91 91),Z1218,Z1218⟩,⟨Z2239,Z6224,Z2239,Z2239⟩,⟨(R Z2910 u128 128),(R (R Z7172 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4302 u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1649 96),(R (R Z5428 u91 91) u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2431,Z6450,Z2431,Z2431⟩,⟨(R Z3100 u128 128),Z7458,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z791,Z4611,Z791,Z791⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5755 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2599,(R (R Z6697 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3445,(R (R Z7686 u64 64) u128 128),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32087 ok32087)
