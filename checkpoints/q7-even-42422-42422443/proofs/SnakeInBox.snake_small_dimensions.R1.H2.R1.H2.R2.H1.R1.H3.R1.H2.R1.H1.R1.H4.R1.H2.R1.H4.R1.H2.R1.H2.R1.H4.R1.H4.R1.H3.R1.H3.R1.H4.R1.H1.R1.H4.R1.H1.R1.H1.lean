import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s38758 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7852564565) (lf 6936723447322287325198) (lf 90117)) (node (lf 52231030431759) (lf 3285391) (lf 7674692301558441803812) (lf 52231030431759)) (node (lf 9224227823600260169882) (lf 9372080991117006307372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038939215151174) (lf 124804502323220) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 7379454317793767374980) (lf 2089087) (lf 738671709728833556) (lf 7379454317793767374980)) (node (lf 125906229502117) (lf 1026919680013271092) (lf 936852081955274808) (lf 125906229502117)) (node (lf 13356277955) (lf 9372026953419035902006) (lf 13356277955) (lf 13356277955)) (node (lf 139103053766861) (lf 1022420480512458788) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 5570207763) (lf 3244321) (lf 8191093041535610290198) (lf 5570207763)) (node (lf 103915460010125) (lf 688135) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 131955220676686) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755045) (lf 1022425980218163268) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10404368998033136959498) (lf 3457357) (lf 7969849208440028119066) (lf 10404368998033136959498)) (node (lf 31339638464533) (lf 9297978755151535980574) (lf 31339638464533) (lf 31339638464533)) (node (lf 113813078204559) (lf 139654889193596) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 846753699786588172) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1597575) (lf 8523800631) (lf 7674701296663068655630) (lf 1597575)) (node (lf 122606218076311) (lf 3416479) (lf 6936768496512700645414) (lf 122606218076311)) (node (lf 1548469) (lf 1080962874132299828) (lf 1548469) (lf 1548469)) (node (lf 9076798002144061571270) (lf 792716004433461270) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 11476885643) (lf 3162371) (lf 891794094777892884) (lf 11476885643)) (node (lf 15503515811) (lf 1080963975053443126) (lf 7231979464182001549372) (lf 15503515811)) (node (lf 112713432342723) (lf 119859250413626) (lf 112713432342723) (lf 112713432342723)) (node (lf 12913148743045081579550) (lf 1022431475763118118) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 46732801155093) (lf 3326247) (lf 999881586957025302) (lf 46732801155093)) (node (lf 16040468623) (lf 1080983766262743130) (lf 16040468623) (lf 16040468623)) (node (lf 51132458688525) (lf 1080983764853276756) (lf 51132458688525) (lf 51132458688525)) (node (lf 893003) (lf 999917871176597592) (lf 893003) (lf 893003))) (node (node (lf 120409073901723) (lf 3359063) (lf 8191093047033168429088) (lf 120409073901723)) (node (lf 31339772796967) (lf 125354929586206) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396576851988690042896) (lf 138001326563388) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 62129856913489) (lf 5682263785514463297550) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1613957) (lf 66528440295481) (lf 6124994653782087483412) (lf 1613957)) (node (lf 1297054836638023696) (lf 927828393717252126) (lf 8117450189224807006246) (lf 1297054836638023696)) (node (lf 12819325087) (lf 8855473082258443518004) (lf 12819325087) (lf 12819325087)) (node (lf 136354006220952) (lf 1022407285701640218) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 9961593089371192508422) (lf 3244301) (lf 855765300040679444) (lf 9961593089371192508422)) (node (lf 11879653541) (lf 1135009369739460666) (lf 7969876249829001691198) (lf 11879653541)) (node (lf 127007486189767) (lf 113263388508236) (lf 127007486189767) (lf 127007486189767)) (node (lf 1144036915261587614) (lf 103360737280056) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 118208171532435) (lf 3522871) (lf 8117450180428713984022) (lf 118208171532435)) (node (lf 11216124826914660876304) (lf 16912449541) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 130306155323589) (lf 136353804124246) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 7231790286609372577804) (lf 2056431) (lf 2056431))) (node (node (lf 14832377997) (lf 3539291) (lf 87967910002720) (lf 14832377997)) (node (lf 100617327796375) (lf 9371756731943835041836) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 1022424876948422668) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 7305586271203111387150) (lf 958547) (lf 958547)))) (node (node (node (lf 598057) (lf 1007675) (lf 693635713455046676) (lf 598057)) (node (lf 8338730055520019054755) (lf 11543830572) (lf 855780693203468336) (lf 8338730055520019054755)) (node (lf 140200551833759) (lf 12214501430) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610379350171) (lf 1130500274231050272) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 5436088337) (lf 3211543) (lf 8117261029244364079126) (lf 5436088337)) (node (lf 33538124898341) (lf 981897977524863054) (lf 8191291225207982391364) (lf 33538124898341)) (node (lf 5436416069) (lf 8855464088253328293964) (lf 5436416069) (lf 5436416069)) (node (lf 130307497435301) (lf 1022431477239513148) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3825475609) (lf 3359043) (lf 8191075029336124031002) (lf 3825475609)) (node (lf 3691405347) (lf 1135039056419192944) (lf 3691405347) (lf 3691405347)) (node (lf 44535523106831) (lf 9372063002007264231514) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 6493974566855176880140) (lf 8389500973) (lf 8389500973))) (node (node (lf 52229017165851) (lf 3424615) (lf 936836690403262496) (lf 52229017165851)) (node (lf 11511308765289750265880) (lf 1144008871808499756) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51133264076821) (lf 1022420479036063758) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023635) (lf 6051252710184853962766) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 155659) (lf 16712114405) (lf 7231916388498450808846) (lf 155659)) (node (lf 86441664369572064459407374) (lf 3424627) (lf 7231979450987862016036) (lf 86441664369572064459407374)) (node (lf 68723570860077) (lf 9371765743541136310324) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311441748167) (lf 1022425976996937748) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 2885787659) (lf 115457101795695841518534718) (lf 8117315071340380995604) (lf 2885787659)) (node (lf 8412526040113556504708) (lf 1144013270325116980) (lf 990896377800671288) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 8855355991966666555450) (lf 14161600707) (lf 14161600707)) (node (lf 138553297944780) (lf 1022431475628900388) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 10403094675) (lf 3359011) (lf 8117315072439892623382) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 1026938371710943318) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214411) (lf 8486529207877977800782) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243881) (lf 1022439174357893188) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10671579275) (lf 3457359) (lf 891797395594592282) (lf 10671579275)) (node (lf 93091568025198314593337364) (lf 112160789856286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131406606491791) (lf 9298240002412830916708) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194343) (lf 7231970430594467725324) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1335443) (lf 17114800375) (lf 7969876223440722624526) (lf 1335443)) (node (lf 105014031999119) (lf 3539325) (lf 990883183661088806) (lf 105014031999119)) (node (lf 2072765) (lf 119858847760436) (lf 2072765) (lf 2072765)) (node (lf 9076798002144061472918) (lf 1022420479572934678) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 9887652990688889487364) (lf 3326211) (lf 999880487445397524) (lf 9887652990688889487364)) (node (lf 2751782949) (lf 102260219002885) (lf 8191210156016643063868) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 126456320278586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122610245099679) (lf 124806381371440) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 12147925139) (lf 3522861) (lf 7305757412386998288406) (lf 12147925139)) (node (lf 16040583311) (lf 15301927012) (lf 16040583311) (lf 16040583311)) (node (lf 51132458639373) (lf 16107044948) (lf 51132458639373) (lf 51132458639373)) (node (lf 909387) (lf 124809468772446) (lf 909387) (lf 909387))) (node (node (lf 12684894363) (lf 3490135) (lf 7010510433512864399392) (lf 12684894363)) (node (lf 31339772698647) (lf 138549069316126) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595533) (lf 1022398488668962828) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584161841) (lf 6936642382528994508814) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 319495) (lf 8120901689) (lf 7010438369321756573716) (lf 319495)) (node (lf 158331889188880) (lf 10604306462) (lf 936845484885475376) (lf 158331889188880)) (node (lf 17114325175) (lf 9298239976024551850036) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 846761398985261082) (lf 1794139) (lf 1794139))) (node (node (lf 13892706443) (lf 3162383) (lf 8191291198819703324692) (lf 13892706443)) (node (lf 3959791659) (lf 927853682484691020) (lf 891817186803892286) (lf 3959791659)) (node (lf 127008023044291) (lf 117661435084876) (lf 127008023044291) (lf 127008023044291)) (node (lf 811075) (lf 124807723647032) (lf 811075) (lf 811075))) (node (node (lf 7895918115861830975622) (lf 3277113) (lf 8191291199919214952470) (lf 7895918115861830975622)) (node (lf 1450129) (lf 17046741118) (lf 1450129) (lf 1450129)) (node (lf 130306155323533) (lf 9150611998930776129622) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 6493929530858903093260) (lf 1859755) (lf 1859755))) (node (node (lf 14832607381) (lf 3244383) (lf 7674701306558673305632) (lf 14832607381)) (node (lf 855784546461073558) (lf 9371765739143089799212) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6107619411) (lf 1022438071088152588) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 675618016410648590) (lf 974899) (lf 974899)))) (node (node (node (lf 1384583) (lf 2056379) (lf 6936696429023057936404) (lf 1384583)) (node (lf 55528894275619) (lf 1135001673023848492) (lf 882802290967740464) (lf 55528894275619)) (node (lf 12819243169) (lf 119858981978166) (lf 12819243169) (lf 12819243169)) (node (lf 9224371956933029675210) (lf 1022421579755667488) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 11879456911) (lf 3326231) (lf 6493974572352735019030) (lf 11879456911)) (node (lf 33538393350157) (lf 1026933973664432206) (lf 999906876395864132) (lf 33538393350157)) (node (lf 7047094345) (lf 9298239989218691383372) (lf 7047094345) (lf 7047094345)) (node (lf 1099004218327990436) (lf 1022438074309378108) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10805780631) (lf 3227973) (lf 792718200571035674) (lf 10805780631)) (node (lf 12148170915) (lf 1144052852273938439) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929465414) (lf 136354743648356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177933) (lf 8117288045344570212364) (lf 16175177933) (lf 16175177933))) (node (node (lf 34636831121423) (lf 3178857) (lf 999887085186564128) (lf 34636831121423)) (node (lf 34638710399003) (lf 9371927868729675431980) (lf 34638710399003) (lf 34638710399003)) (node (lf 102762974726248130400632852) (lf 1022431474152505358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 6936696425724523053070) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443547829) (lf 8191147080333092323342) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 3252619) (lf 8117450188125295378468) (lf 88521357582479)) (node (lf 12685107373) (lf 112162266251316) (lf 12685107373) (lf 12685107373)) (node (lf 122610110881943) (lf 1022439171136667668) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 5033385995) (lf 1148555359906676926) (lf 7305703368091958116372) (lf 5033385995)) (node (lf 10846928731713944436742) (lf 981884783251111990) (lf 936857579513495608) (lf 10846928731713944436742)) (node (lf 46734412161093) (lf 8855364999165921312826) (lf 46734412161093) (lf 46734412161093)) (node (lf 52232909938719) (lf 124805576458276) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 12013723795) (lf 3227941) (lf 7010555464011580047382) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 1117010364258517078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 9372081009808703979598) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738633) (lf 1022439174492110918) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14698111123) (lf 3244369) (lf 8191345245313766752282) (lf 14698111123)) (node (lf 134702322458773) (lf 9371873817837565493278) (lf 134702322458773) (lf 134702322458773)) (node (lf 8781650092566125297806) (lf 9150666050922397696102) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 882782499758440460) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1089541) (lf 17114783975) (lf 891790798524825614) (lf 1089541)) (node (lf 7010483411371519295630) (lf 3441023) (lf 8117414160427787976742) (lf 7010483411371519295630)) (node (lf 16980091053) (lf 136351522422836) (lf 16980091053) (lf 16980091053)) (node (lf 66526426882133) (lf 1022424877619511318) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 13758472331) (lf 3178761) (lf 7674692292762348781588) (lf 13758472331)) (node (lf 3288670245) (lf 12483338298) (lf 8191237177614407335996) (lf 3288670245)) (node (lf 1630279) (lf 139650460008506) (lf 1630279) (lf 1630279)) (node (lf 140202699579599) (lf 1022424879364341808) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 47832447049751) (lf 3260721) (lf 8191201127926667378710) (lf 47832447049751)) (node (lf 1071961176731369614) (lf 16107044869) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100344827939109294114947084) (lf 1135032458745249876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 614443) (lf 7674485122781442850828) (lf 614443) (lf 614443))) (node (node (lf 14832328853) (lf 3277145) (lf 7305703374689027883040) (lf 14832328853)) (node (lf 30239992635415) (lf 9371972897029367824414) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178579145) (lf 1022407284762116108) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 5903633721598635327502) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1368199) (lf 16712122612) (lf 7969669061156398088212) (lf 1368199)) (node (lf 1319057) (lf 810742499986800684) (lf 7231970450385677025328) (lf 1319057)) (node (lf 12819325111) (lf 102266795671606) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 1022431474957811738) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1140973581) (lf 3326223) (lf 5903651740395191353366) (lf 1140973581)) (node (lf 11611234443) (lf 1026932874152804428) (lf 8117540274411494113342) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 9371927886321861476428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 15234564152) (lf 1859779) (lf 1859779))) (node (node (lf 1253401) (lf 3391803) (lf 6125039693076896153626) (lf 1253401)) (node (lf 16174686381) (lf 1080989263820882020) (lf 16174686381) (lf 16174686381)) (node (lf 8117504253868195217548) (lf 126458467762266) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 7674521151578461880332) (lf 7584194661) (lf 7584194661))) (node (node (lf 990895282853200020) (lf 3375461) (lf 7305793446681575456800) (lf 990895282853200020)) (node (lf 1107989974220062870) (lf 9371783753541599313964) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14698569923) (lf 1022399588314824718) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 693632411698937870) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1384581) (lf 8389369917) (lf 8117288049742616723476) (lf 1384581)) (node (lf 88253503491431971867082756) (lf 927840488210939956) (lf 8117504237917893689392) (lf 88253503491431971867082756)) (node (lf 12752224416) (lf 131953610063926) (lf 12752224416) (lf 12752224416)) (node (lf 9224371956382669815962) (lf 1022435873407041568) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 14026940557) (lf 3277083) (lf 7231844335302459260950) (lf 14026940557)) (node (lf 90673421238057828838834188) (lf 1117005966212005966) (lf 8191345275000580702288) (lf 90673421238057828838834188)) (node (lf 14564270279) (lf 9372081008709192351820) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 124807187071036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14563942553) (lf 3162439) (lf 7674638252865355120666) (lf 14563942553)) (node (lf 12282388627) (lf 9371720695450234617886) (lf 12282388627) (lf 12282388627)) (node (lf 114912858300559) (lf 136354877866086) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676909) (lf 738667311682322444) (lf 15906676909) (lf 15906676909))) (node (node (lf 34636696870935) (lf 3309929) (lf 8191147092427720228900) (lf 34636696870935)) (node (lf 94905178124558541550600218) (lf 136350985551916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1761367) (lf 124804100063246) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8117288046444081840142) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597573) (lf 8121147479) (lf 78072305352718) (lf 1597573)) (node (lf 122606352326799) (lf 3187075) (lf 8191345250811324891172) (lf 122606352326799)) (node (lf 139100906021045) (lf 9371873829932193398836) (lf 139100906021045) (lf 139100906021045)) (node (lf 122609976631447) (lf 1022405086409916438) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 13624254603) (lf 8523817073) (lf 792714905257377812) (lf 13624254603)) (node (lf 12282306727) (lf 12214919222) (lf 999917870841004088) (lf 12282306727)) (node (lf 97926090784102505085681668) (lf 1080966172667183162) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364418639) (lf 1022420480646676518) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7748434236364146507923) (lf 3211559) (lf 792716004769005590) (lf 7748434236364146507923)) (node (lf 11879637135) (lf 14630821978) (lf 11879637135) (lf 11879637135)) (node (lf 14698504331) (lf 1035945568885194836) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205487591464) (lf 114356189421648) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 102815008776339) (lf 3375445) (lf 738678303577374752) (lf 102815008776339)) (node (lf 1098977826827436180) (lf 1026907583170641950) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62127843434573) (lf 9372081023002843512934) (lf 62127843434573) (lf 62127843434573)) (node (lf 2089199) (lf 8191345237617185357836) (lf 2089199) (lf 2089199)))) (node (node (node (lf 565253) (lf 16577781943) (lf 999877189581914126) (lf 565253)) (node (lf 8191210140627843072142) (lf 3309953) (lf 7674701309857208188966) (lf 8191210140627843072142)) (node (lf 69823216705567) (lf 8855464075059188760628) (lf 69823216705567) (lf 69823216705567)) (node (lf 136903762043081) (lf 1022438071759241238) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 1171471) (lf 3293449) (lf 7231979442191768993812) (lf 1171471)) (node (lf 7046832169) (lf 1080966174076698682) (lf 8191327249606954909756) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 9298239979323086733370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144036915530088654) (lf 1022435874480783408) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 100615985504407) (lf 3473717) (lf 8117423158830949711894) (lf 100615985504407)) (node (lf 62125695672361) (lf 16643981317) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510062301387) (lf 119861129461846) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 5903624713299868942348) (lf 2056429) (lf 2056429))) (node (node (lf 10805747853) (lf 3391835) (lf 792721502327144480) (lf 10805747853)) (node (lf 93696104730989123407855654) (lf 7527082324569524437036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855378520966094717072) (lf 124803965452300) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919390896) (lf 675618013189423118) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 204817) (lf 16712106200) (lf 5903651739295679725588) (lf 204817)) (node (lf 11208532131) (lf 963864887183458348) (lf 846773493948710960) (lf 11208532131)) (node (lf 17114325179) (lf 8486421108292781178934) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 124804905369626) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 2214731789) (lf 3277077) (lf 6936669408524805292054) (lf 2214731789)) (node (lf 12550758563) (lf 1144026464464650316) (lf 990896378606223422) (lf 12550758563)) (node (lf 4899528773) (lf 136353133035596) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 1022424880169648188) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5972893719) (lf 3522875) (lf 7010483408616565243930) (lf 5972893719)) (node (lf 3691421747) (lf 1135033558861054054) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 139652607492186) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 6493947545257412608012) (lf 8389501029) (lf 8389501029))) (node (node (lf 1302559) (lf 3506533) (lf 882793494874718240) (lf 1302559)) (node (lf 66524279136309) (lf 113261241024556) (lf 66524279136309) (lf 66524279136309)) (node (lf 51132995625029) (lf 1022408384407977998) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007251) (lf 7674539167076483022862) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1646737) (lf 1139548161054703804) (lf 6936714443421567451156) (lf 1646737)) (node (lf 99517413499043) (lf 12080021509) (lf 990888682024828976) (lf 99517413499043)) (node (lf 1597507) (lf 8486529194683838267446) (lf 1597507) (lf 1597507)) (node (lf 68725718605901) (lf 1022408385884373028) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1204243) (lf 3490079) (lf 8191075027137100775446) (lf 1204243)) (node (lf 103915728511141) (lf 1144027563506122757) (lf 999917871512141912) (lf 103915728511141)) (node (lf 1663051) (lf 8412679181188222074958) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846534) (lf 1022435875420307518) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 50031738740763) (lf 3293511) (lf 846761396367982618) (lf 50031738740763)) (node (lf 1482805) (lf 9371756724247253647390) (lf 1482805) (lf 1482805)) (node (lf 131406606508239) (lf 138554572243056) (lf 131406606508239) (lf 131406606508239)) (node (lf 9298240007367613317292) (lf 7305703363693911605260) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 52231030431771) (lf 3441003) (lf 936838887815708708) (lf 52231030431771)) (node (lf 9224227824150620029098) (lf 9371981911925203976236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232775720983) (lf 1022405086275698708) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131061) (lf 738668407972724750) (lf 8121131061) (lf 8121131061)))))) (node (node (node (node (node (lf 286725) (lf 7852564533) (lf 7010510423617259749390) (lf 286725)) (node (lf 86440483642843358226989070) (lf 3482023) (lf 7969840206738331500580) (lf 86440483642843358226989070)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 846758100450377748) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1138699) (lf 8523800639) (lf 747678905762365460) (lf 1138699)) (node (lf 6641602578041397330052) (lf 1035926879268028468) (lf 972880879511109688) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 9298276005921082507318) (lf 13624713411) (lf 13624713411)) (node (lf 14832853197) (lf 1022421580024102948) (lf 14832853197) (lf 14832853197))) (node (node (lf 1812127763) (lf 3277089) (lf 738672809240461334) (lf 1812127763)) (node (lf 130304812884133) (lf 1106004) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107553867) (lf 136353267253326) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498697) (lf 1022431477776384068) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10404369013426501148690) (lf 3490125) (lf 8191210137324945391642) (lf 10404369013426501148690)) (node (lf 64325255864341) (lf 102265185058846) (lf 64325255864341) (lf 64325255864341)) (node (lf 122609439694991) (lf 9150621013826612281444) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735143) (lf 990868890009927692) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1204363) (lf 7986798679) (lf 8117423154432903200782) (lf 1204363)) (node (lf 105014032031887) (lf 3441021) (lf 8117360117232259432486) (lf 105014032031887)) (node (lf 16980091061) (lf 1135006070466052148) (lf 16980091061) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 1022413882503069718) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 7453250302387237781643) (lf 3195139) (lf 936830091722686484) (lf 7453250302387237781643)) (node (lf 15503646887) (lf 1080963975187660854) (lf 7674701321951836094524) (lf 15503646887)) (node (lf 125907840311491) (lf 9298140900131284402234) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913288357382309134366) (lf 1022438072832983078) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 10182836929063844724740) (lf 3375405) (lf 82470351863830) (lf 10182836929063844724740)) (node (lf 11476983951) (lf 1080983766396960858) (lf 11476983951) (lf 11476983951)) (node (lf 51132727140421) (lf 1144034160575987796) (lf 51132727140421) (lf 51132727140421)) (node (lf 892971) (lf 124809066119256) (lf 892971) (lf 892971))) (node (node (lf 8043618172539877081226) (lf 3408215) (lf 738678306798600224) (lf 8043618172539877081226)) (node (lf 34638441930791) (lf 126454441230366) (lf 34638441930791) (lf 34638441930791)) (node (lf 12396716465226540220432) (lf 124807724097604) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584210993) (lf 5903624714399380570126) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1105927) (lf 66528305946681) (lf 6493929535256949604372) (lf 1105927)) (node (lf 158331889238040) (lf 963857190736281630) (lf 8191291208715307974694) (lf 158331889238040)) (node (lf 17114325179) (lf 9150620987438333214772) (lf 17114325179) (lf 17114325179)) (node (lf 1117012018962432152) (lf 1022408385213284378) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 9961593097067841052678) (lf 3260685) (lf 882786897804951572) (lf 9961593097067841052678)) (node (lf 96768366002340) (lf 1144016568389681157) (lf 882809987549134910) (lf 96768366002340)) (node (lf 127008023060679) (lf 9371873843126332932172) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859683) (lf 124807186710584) (lf 1859683) (lf 1859683))) (node (node (lf 118209782145171) (lf 3178809) (lf 7674737329858134196246) (lf 118209782145171)) (node (lf 1450157) (lf 16912523388) (lf 1450157) (lf 1450157)) (node (lf 114912724033677) (lf 138552827412566) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 8117234002149041668108) (lf 1958091) (lf 1958091))) (node (node (lf 14832607393) (lf 3195229) (lf 7010609512704666730528) (lf 14832607393)) (node (lf 105015642742935) (lf 819749695819005996) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167571) (lf 1022425976460066828) (lf 5839167571) (lf 5839167571)) (node (lf 1007735) (lf 7674521152677973508110) (lf 1007735) (lf 1007735)))) (node (node (node (lf 79791760605869320014184452) (lf 2072827) (lf 6051252713483388846100) (lf 79791760605869320014184452)) (node (lf 1351717) (lf 1026915281966759980) (lf 7305793455477668479024) (lf 1351717)) (node (lf 17114325151) (lf 1035927976699134006) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439131) (lf 124805307629600) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 5436219409) (lf 3227927) (lf 8191048005539336503318) (lf 5436219409)) (node (lf 24741897609229) (lf 13825515598) (lf 936856481612562500) (lf 24741897609229)) (node (lf 5973286981) (lf 9150611993433217990732) (lf 5973286981) (lf 5973286981)) (node (lf 134705543946405) (lf 972880880249536572) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5972959257) (lf 3490115) (lf 720660609754202138) (lf 5972959257)) (node (lf 3691405331) (lf 1135039056553410672) (lf 3691405331) (lf 3691405331)) (node (lf 61029271347279) (lf 9372081016405773746266) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315497005) (lf 6936696424625011425292) (lf 7315497005) (lf 7315497005))) (node (node (lf 18144022421519) (lf 3457383) (lf 8117540257918819696672) (lf 18144022421519)) (node (lf 11511308765289616048152) (lf 117659287601196) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48933972254741) (lf 1022421578547707918) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 6125039686479826386958) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 286731) (lf 16712114357) (lf 7305703364793423233038) (lf 286731)) (node (lf 88521357615255) (lf 3473779) (lf 8117423166527531106340) (lf 88521357615255)) (node (lf 68723570810925) (lf 837768492375031860) (lf 68723570810925) (lf 68723570810925)) (node (lf 119311441748119) (lf 1022431474555158548) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 5033271307) (lf 1148555360443678942) (lf 792714902036152340) (lf 5033271307)) (node (lf 8412526040113757855876) (lf 1144013270459334708) (lf 999903577189630008) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 9298077849736501100602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 1022435873675477028) (lf 1826911) (lf 1826911))) (node (node (lf 12013707411) (lf 3424547) (lf 8191102048734865047574) (lf 12013707411)) (node (lf 8707655931444491223180) (lf 1035945570965700694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980291) (lf 9150611994532729618510) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 124807723941956) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12550660251) (lf 3490127) (lf 8191291202118238208026) (lf 12550660251)) (node (lf 93091568025196665124454420) (lf 9298077834343338311710) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8781650092566125297862) (lf 9372026978707803340900) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114734831) (lf 8117414146134136815628) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1597587) (lf 16712130791) (lf 8117450176030667472910) (lf 1597587)) (node (lf 122606218043535) (lf 3359103) (lf 91266444886054) (lf 122606218043535)) (node (lf 12685058221) (lf 9371927873127721943092) (lf 12685058221) (lf 12685058221)) (node (lf 9076798001593970114710) (lf 846759201572618262) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 81370840236052) (lf 9887797105876965343236)) (node (lf 3288670247) (lf 963872583764852794) (lf 855787290273235004) (lf 3288670247)) (node (lf 1026930679425286276) (lf 131953878499386) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140202699612367) (lf 846773493613166640) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 12147957909) (lf 3178801) (lf 7674692293861860409366) (lf 12147957909)) (node (lf 855780697633505422) (lf 15435874309) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114947140) (lf 16643981396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909355) (lf 5903597691702104670220) (lf 909355) (lf 909355))) (node (node (lf 14832378011) (lf 3178841) (lf 8191102054232423186464) (lf 14832378011)) (node (lf 65424767508519) (lf 139648580960286) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912858316945) (lf 1022399588180606988) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129454063665) (lf 8191020979543525720078) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 581639) (lf 66527500640313) (lf 7231799298206673846292) (lf 581639)) (node (lf 1319071) (lf 1080950781048127518) (lf 990888681219227696) (lf 1319071)) (node (lf 1564831) (lf 9372026952319524274228) (lf 1564831) (lf 1564831)) (node (lf 52233044189211) (lf 1022420479841370138) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 13892837519) (lf 3211535) (lf 936830093333495828) (lf 13892837519)) (node (lf 1417387) (lf 981896877879017548) (lf 7969930293024530235454) (lf 1417387)) (node (lf 127008023109831) (lf 9371909871923351961676) (lf 127008023109831) (lf 127008023109831)) (node (lf 811043) (lf 124807857881144) (lf 811043) (lf 811043))) (node (node (lf 7896026202252887867526) (lf 3309881) (lf 936831192845123606) (lf 7896026202252887867526)) (node (lf 1974449) (lf 17046683655) (lf 1974449) (lf 1974449)) (node (lf 121509793800333) (lf 9298194958719975735382) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 675616913677795340) (lf 1663147) (lf 1663147))) (node (node (lf 14832607373) (lf 3318163) (lf 8117423164328507850784) (lf 14832607373)) (node (lf 1107989974220161190) (lf 837764094328520748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698602707) (lf 1022439170599796748) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 5903651735997144842254) (lf 811091) (lf 811091)))) (node (node (node (lf 1646727) (lf 2072701) (lf 7010483405318030360596) (lf 1646727)) (node (lf 55528357437477) (lf 1135001673158066220) (lf 7674737344151785357360) (lf 55528357437477)) (node (lf 12685025441) (lf 9298140897932261146678) (lf 12685025441) (lf 12685025441)) (node (lf 9224371956933029675162) (lf 1022424878290599968) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 14026940559) (lf 3162395) (lf 720658407509721110) (lf 14026940559)) (node (lf 33538124849165) (lf 1035941172919189582) (lf 936857581124190278) (lf 33538124849165)) (node (lf 7047159881) (lf 9372026965513663807564) (lf 7047159881) (lf 7047159881)) (node (lf 9003074083391570215076) (lf 999902478013808700) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14563877015) (lf 3260741) (lf 7010555466210603302938) (lf 14563877015)) (node (lf 12148170899) (lf 6715389548831227346974) (lf 12148170899) (lf 12148170899)) (node (lf 100949364581849158054887438) (lf 138553766936676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175177901) (lf 8191075021639542636556) (lf 16175177901) (lf 16175177901))) (node (node (lf 52229017165839) (lf 3211625) (lf 747687701855387684) (lf 52229017165839)) (node (lf 33539064487963) (lf 125355869110316) (lf 33539064487963) (lf 33539064487963)) (node (lf 102762974708232082422267924) (lf 1022435872199081998) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859763) (lf 7010483402019495477262) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1138821) (lf 2023543) (lf 792711606722494478) (lf 1138821)) (node (lf 105014166282391) (lf 3408249) (lf 7674737337554715590692) (lf 105014166282391)) (node (lf 1548475) (lf 8855355988668131672116) (lf 1548475) (lf 1548475)) (node (lf 135804250415303) (lf 124804502716436) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 9597722763) (lf 9408965512754617893054) (lf 7674638249566820237332) (lf 9597722763)) (node (lf 10847144904496058220550) (lf 12214255621) (lf 999907975236206648) (lf 10847144904496058220550)) (node (lf 55530505183301) (lf 9371873833230728282170) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364451407) (lf 1022413883576811558) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 14161207443) (lf 3260709) (lf 7674638250666331865110) (lf 14161207443)) (node (lf 11879669927) (lf 1135024762768031830) (lf 11879669927) (lf 11879669927)) (node (lf 14698537163) (lf 981902372551442516) (lf 14698537163) (lf 14698537163)) (node (lf 66527500738601) (lf 124807858159686) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12550627467) (lf 3260753) (lf 990876587396923418) (lf 12550627467)) (node (lf 846776247694688404) (lf 963857187447930910) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8781650092566125265038) (lf 9298240003512342544486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 891789699013197836) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 106501) (lf 17114783959) (lf 936826794798612494) (lf 106501)) (node (lf 8191075032088930599054) (lf 3473791) (lf 8191201136722760400934) (lf 8191075032088930599054)) (node (lf 1564735) (lf 138550545711156) (lf 1564735) (lf 1564735)) (node (lf 12691760790363645214744) (lf 1022425977131155478) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13758505101) (lf 3211529) (lf 7969840197942238478356) (lf 13758505101)) (node (lf 3825541157) (lf 12482723847) (lf 8117504244514963456060) (lf 3825541157)) (node (lf 47834058006599) (lf 8486529196882861523002) (lf 47834058006599) (lf 47834058006599)) (node (lf 122609976598687) (lf 1022425978875985968) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 84022336846697872777953286) (lf 3309873) (lf 846759200297549846) (lf 84022336846697872777953286)) (node (lf 1071961176731336846) (lf 16107217008) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939107644646129676) (lf 1135039055815114836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 8190993956846249820172) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12684845197) (lf 3293529) (lf 7674638256163890004000) (lf 12684845197)) (node (lf 34638307581975) (lf 9371981904228622581790) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178579089) (lf 1022408384273760268) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507124990160) (lf 6051207674188580175886) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 1630343) (lf 136905708437720) (lf 8117243013746342936596) (lf 1630343)) (node (lf 1335331) (lf 819749699107340332) (lf 7674692308155511570480) (lf 1335331)) (node (lf 105015911309471) (lf 9297996782744185028662) (lf 105015911309471) (lf 105015911309471)) (node (lf 50033349713947) (lf 1022438072027676698) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 2214731791) (lf 3178773) (lf 6125012669280108625942) (lf 2214731791)) (node (lf 1400995) (lf 1080976069681348684) (lf 8191327250706466537534) (lf 1400995)) (node (lf 8486466157489772093574) (lf 125358016593996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859747) (lf 855787289937690684) (lf 1859747) (lf 1859747))) (node (node (lf 1677910037) (lf 3440955) (lf 6493974574551758274586) (lf 1677910037)) (node (lf 16174686377) (lf 1135032459349426276) (lf 16174686377) (lf 16174686377)) (node (lf 8707800064226900869260) (lf 131956025983066) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 8117243009348296425484) (lf 8389533805) (lf 8389533805))) (node (node (lf 990895282853200012) (lf 3391845) (lf 7674728328156437577760) (lf 990895282853200012)) (node (lf 9076653868811560468630) (lf 918828887621337132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569875) (lf 1022401787338113038) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 6936669404126758780942) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1646725) (lf 114852565098911132447113276) (lf 8191075026037589147668) (lf 1646725)) (node (lf 88255274414891845003001860) (lf 98965106884660) (lf 8191291214212866113584) (lf 88255274414891845003001860)) (node (lf 104466222547104) (lf 136351656640566) (lf 104466222547104) (lf 104466222547104)) (node (lf 1810525) (lf 1022438072430329888) (lf 1810525) (lf 1810525))) (node (node (lf 11879587985) (lf 3293467) (lf 7674566193072293806102) (lf 11879587985)) (node (lf 97318390292621) (lf 1117005966346223694) (lf 990906274210873424) (lf 97318390292621)) (node (lf 14027399365) (lf 13825114190) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 1022424880303865918) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269787) (lf 3211591) (lf 8117360110635189665818) (lf 1269787)) (node (lf 12550824099) (lf 810734799982854174) (lf 12550824099) (lf 12550824099)) (node (lf 122609573945543) (lf 138553901154406) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484301) (lf 6936723446222775697420) (lf 16980484301) (lf 16980484301))) (node (node (lf 52228882915351) (lf 3342697) (lf 792723701350400036) (lf 52228882915351)) (node (lf 94905178115550791936065562) (lf 138550008840236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106587159) (lf 675621314609987604) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389599349) (lf 8191075022739054264334) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 1138823) (lf 8121147447) (lf 7010609502809062080526) (lf 1138823)) (node (lf 122608365609119) (lf 3219847) (lf 990882084955062308) (lf 122608365609119)) (node (lf 12685107373) (lf 981883680853753908) (lf 12685107373) (lf 12685107373)) (node (lf 118211661586583) (lf 1130491477466808342) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 10403045515) (lf 8389599345) (lf 846758097833099284) (lf 10403045515)) (node (lf 15503532199) (lf 1026920779524898870) (lf 999920069864292408) (lf 15503532199)) (node (lf 97926681079912863791333380) (lf 1144016568389894202) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 52232641437727) (lf 1022421580158320678) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1220629) (lf 3227943) (lf 846759197344727062) (lf 1220629)) (node (lf 16040468647) (lf 14630838362) (lf 16040468647) (lf 16040468647)) (node (lf 1679437) (lf 1080981565829988436) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 124808529248336) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 120407194820755) (lf 3424597) (lf 6936714450018637217824) (lf 120407194820755)) (node (lf 9002857884217955877012) (lf 117658348077086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 44535523155985) (lf 9298276037806919712880) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958095) (lf 990868890815528972) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1155205) (lf 16577650871) (lf 5682272796012252938260) (lf 1155205)) (node (lf 8191210140077751713934) (lf 138547391594503) (lf 8117423167627042734118) (lf 8191210140077751713934)) (node (lf 69823216672799) (lf 9150611980239078457396) (lf 69823216672799) (lf 69823216672799)) (node (lf 136903762043033) (lf 1022439171270885398) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 43432789811215) (lf 3326217) (lf 7674701299961603538964) (lf 43432789811215)) (node (lf 7046897705) (lf 1080966174210916410) (lf 8191345264005464424508) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 9372026955618059157562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1004422578034032798) (lf 1022438073504071728) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 118208171548823) (lf 3522869) (lf 8191210135125922136086) (lf 118208171548823)) (node (lf 62125695672337) (lf 16644087928) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724082829) (lf 125358687682646) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 6051198665889813790732) (lf 1941707) (lf 1941707))) (node (node (lf 12684894357) (lf 3440987) (lf 846764694902865952) (lf 12684894357)) (node (lf 93696104730989123407855638) (lf 810742496564248620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823360118928) (lf 846753702403866636) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507124760752) (lf 6936651389728249266190) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 335889) (lf 1024123) (lf 6493947549655459119124) (lf 335889)) (node (lf 11476967587) (lf 981879285692973100) (lf 7305766433879904206896) (lf 11476967587)) (node (lf 140200551866527) (lf 9371864823832450269238) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584816600607743361050) (lf 1022407286104293408) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 3288473613) (lf 3293461) (lf 7010456384819777716246) (lf 3288473613)) (node (lf 12550758539) (lf 1144026463994478599) (lf 8117459212916736180292) (lf 12550758539)) (node (lf 5436416071) (lf 138552156323916) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 891816086956720188) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2214797333) (lf 3195197) (lf 7231844337501482516506) (lf 2214797333)) (node (lf 3959857203) (lf 1135033558995271782) (lf 3959857203) (lf 3959857203)) (node (lf 1695823) (lf 8486529214475047567450) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 693631312187310092) (lf 7315693645) (lf 7315693645))) (node (node (lf 18144022454295) (lf 3539301) (lf 891800694129475616) (lf 18144022454295)) (node (lf 66524279119897) (lf 9371873825534146887724) (lf 66524279119897) (lf 66524279119897)) (node (lf 51132995624981) (lf 1022413881966198798) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007219) (lf 8117261024846317568014) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1384601) (lf 1139548161054572732) (lf 7010501419716539875348) (lf 1384601)) (node (lf 125906229436579) (lf 12080685108) (lf 999895881279586352) (lf 125906229436579)) (node (lf 4765294659) (lf 9150611981338590085174) (lf 4765294659) (lf 4765294659)) (node (lf 68725718556749) (lf 1022413883442593828) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1543675923) (lf 3522847) (lf 720658410730946582) (lf 1543675923)) (node (lf 97318390243469) (lf 1144027563506122759) (lf 999920070535397468) (lf 97318390243469)) (node (lf 5302231115) (lf 119860592590926) (lf 5302231115) (lf 5302231115)) (node (lf 1108016365720846502) (lf 990896378270679102) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 50031738707987) (lf 3342663) (lf 7010609509406131847194) (lf 50031738707987)) (node (lf 33538661834773) (lf 6863008537417445982238) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609573945487) (lf 139654083887216) (lf 122609573945487) (lf 122609573945487)) (node (lf 1957999) (lf 7674638245168773726220) (lf 1957999) (lf 1957999))) (node (node (lf 34636696838159) (lf 3457387) (lf 990882084149461028) (lf 34636696838159)) (node (lf 9224227824150620029082) (lf 9298239971626505338924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48934106488855) (lf 1022407285298987028) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 6936714440123032567822) (lf 8389566565) (lf 8389566565)))))) (node (node (node (node (node (lf 90119) (lf 7852433461) (lf 792711603501269006) (lf 90119)) (node (lf 86441664369572614550798358) (lf 3359091) (lf 8117414159328276348964) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 8486322028001467220020) (lf 33539064504365) (lf 33539064504365)) (node (lf 103367511432038389123694614) (lf 1022420479438716948) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 1006739467) (lf 8523735103) (lf 6936723450620822208532) (lf 1006739467)) (node (lf 8412490009117514285188) (lf 1080962875541815348) (lf 990895278289027128) (lf 8412490009117514285188)) (node (lf 14161584323) (lf 9372080996614564446262) (lf 14161584323) (lf 14161584323)) (node (lf 16980353243) (lf 1022424878559035428) (lf 16980353243) (lf 16980353243))) (node (node (lf 5570256915) (lf 3293473) (lf 747680005273993238) (lf 5570256915)) (node (lf 130303739076749) (lf 14362386518) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107521091) (lf 138552290541646) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642343) (lf 1022435875822960708) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10404369013426501148682) (lf 3359055) (lf 8191237158922709663770) (lf 10404369013426501148682)) (node (lf 33538661720085) (lf 9150422816960100646942) (lf 33538661720085) (lf 33538661720085)) (node (lf 131406606491847) (lf 9298194966416557129828) (lf 131406606491847) (lf 131406606491847)) (node (lf 7449927759) (lf 999876089398886412) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1335435) (lf 7986798647) (lf 8191210130727875624974) (lf 1335435)) (node (lf 122606218076303) (lf 3473789) (lf 792724800862027814) (lf 122606218076303)) (node (lf 1548461) (lf 1144013269855010868) (lf 1548461) (lf 1548461)) (node (lf 9076798002144061571222) (lf 124804636540950) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1155085) (lf 3227907) (lf 972858889278521364) (lf 1155085)) (node (lf 8486322021408760414342) (lf 1135007170581987382) (lf 7969849227131725791292) (lf 8486322021408760414342)) (node (lf 125907840344261) (lf 9371927876426256826426) (lf 125907840344261) (lf 125907840344261)) (node (lf 122610245099727) (lf 1022439172344627238) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 10182981044251920580612) (lf 3440941) (lf 7010609507207108591638) (lf 10182981044251920580612)) (node (lf 12819193999) (lf 1135026961791287386) (lf 12819193999) (lf 12819193999)) (node (lf 44535388872717) (lf 15301640276) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 1022439175968505948) (lf 909411) (lf 909411))) (node (node (lf 10805797013) (lf 3424599) (lf 747685502832132128) (lf 10805797013)) (node (lf 34638441930775) (lf 131951999451166) (lf 34638441930775) (lf 34638441930775)) (node (lf 12396716465226540187664) (lf 15234719848) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584194609) (lf 6493920524759159963662) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 122887) (lf 8121032793) (lf 675621311724306452) (lf 122887)) (node (lf 158331889238032) (lf 981871589245796382) (lf 999890383721447462) (lf 158331889238032)) (node (lf 1564855) (lf 9371981916323250487348) (lf 1564855) (lf 1564855)) (node (lf 1117012018962432152) (lf 1022413882771505178) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 113810124972175) (lf 3293453) (lf 7674737328758622568468) (lf 113810124972175)) (node (lf 1400875) (lf 1144016568389681159) (lf 7674737351848366751806) (lf 1400875)) (node (lf 118211393151171) (lf 13690896460) (lf 118211393151171) (lf 118211393151171)) (node (lf 827491) (lf 104460248924216) (lf 827491) (lf 827491))) (node (node (lf 118209782210711) (lf 3211577) (lf 8191246163922941165590) (lf 118209782210711)) (node (lf 16174686381) (lf 16912449543) (lf 16174686381) (lf 16174686381)) (node (lf 130306960662733) (lf 139652339056726) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 8191020978444014092300) (lf 1958059) (lf 1958059))) (node (node (lf 12684796045) (lf 3342685) (lf 8191201133424225517600) (lf 12684796045)) (node (lf 135802505322647) (lf 100067101294636) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107603027) (lf 1022431474018287628) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 8117243010447808053262) (lf 974947) (lf 974947)))) (node (node (node (lf 1187975) (lf 2089211) (lf 6493974571253223391252) (lf 1187975)) (node (lf 29140078338083) (lf 1080958477495304236) (lf 7674728336952530599984) (lf 29140078338083)) (node (lf 12819341489) (lf 117659958689846) (lf 12819341489) (lf 12819341489)) (node (lf 122610245066907) (lf 846764697520144416) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9731956877) (lf 3277079) (lf 693636812966674454) (lf 9731956877)) (node (lf 33538393350181) (lf 13825064967) (lf 972885278631592004) (lf 33538393350181)) (node (lf 7047028805) (lf 9150621000632472748108) (lf 7047028805) (lf 7047028805)) (node (lf 1099008066820260036) (lf 1022435875286089788) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5973155865) (lf 3178821) (lf 6493992588950267789338) (lf 5973155865)) (node (lf 12282405043) (lf 1144046255204073479) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784527) (lf 126459138850916) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177957) (lf 7231844329804901122060) (lf 16175177957) (lf 16175177957))) (node (node (lf 34636831121431) (lf 3506535) (lf 8191345248612301635616) (lf 34636831121431)) (node (lf 1531963) (lf 9298122878036193493036) (lf 1531963) (lf 1531963)) (node (lf 51132995510293) (lf 1022424877082640398) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 548875) (lf 16980549861) (lf 7674638246268285353998) (lf 548875)) (node (lf 88521357615247) (lf 3506547) (lf 8191210142822503530532) (lf 88521357615247)) (node (lf 1423205656064114732) (lf 102266661453876) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 122610110881991) (lf 1022435872601735188) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 1812062219) (lf 1148555360443678910) (lf 6936768486617095995412) (lf 1812062219)) (node (lf 1368103) (lf 918834388467810358) (lf 104460584468536) (lf 1368103)) (node (lf 1613893) (lf 9371864826031473524794) (lf 1613893) (lf 1613893)) (node (lf 52232909938767) (lf 1022438072698765348) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 14161191059) (lf 3178789) (lf 792716001547780118) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 1080981567239487574) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698520779) (lf 9371981930616901648462) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227529) (lf 138001863475268) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14698143899) (lf 3178833) (lf 936833391868379162) (lf 14698143899)) (node (lf 103915996995749) (lf 9371864810638310735902) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191291231262545068174) (lf 9372063007504822370404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 8191201122429109239820) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1597603) (lf 16712130775) (lf 882783599270068238) (lf 1597603)) (node (lf 122608365592727) (lf 3383707) (lf 7010609516003201613862) (lf 122608365592727)) (node (lf 139100905971885) (lf 125356405981236) (lf 139100905971885) (lf 139100905971885)) (node (lf 1777753) (lf 1130506870629826582) (lf 1777753) (lf 1777753))) (node (node (lf 9887797121270329483268) (lf 3514795) (lf 7010609506107596963860) (lf 9887797121270329483268)) (node (lf 3825541159) (lf 981886982274367546) (lf 7969876248729490063420) (lf 3825541159)) (node (lf 1026932878448541828) (lf 136351925076026) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 122610245034143) (lf 1022420481317765168) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 810731505810817156) (lf 3211569) (lf 7969840199041750106134) (lf 810731505810817156)) (node (lf 1071961176731369638) (lf 15436128358) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344237589254090412032012) (lf 16912449620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 811083) (lf 6493893502061884063756) (lf 811083) (lf 811083))) (node (node (lf 10403094669) (lf 3211609) (lf 792721499105919008) (lf 10403094669)) (node (lf 34638307680295) (lf 8486529181489698734110) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595529) (lf 1022401787203895308) (lf 132505178595529) (lf 132505178595529)) (node (lf 7583965233) (lf 666610817155891214) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1171591) (lf 113643491687329514818043960) (lf 7305586274501646270484) (lf 1171591)) (node (lf 10805829785) (lf 1134993976442454046) (lf 999895880608186416) (lf 10805829785)) (node (lf 2089151) (lf 9372062981116543303732) (lf 2089151) (lf 2089151)) (node (lf 51133398278171) (lf 1022424877887946778) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 7600770206283894702214) (lf 3244303) (lf 8191345242015231868948) (lf 7600770206283894702214)) (node (lf 11611234467) (lf 13691297868) (lf 8191291221909447508030) (lf 11611234467)) (node (lf 7896134315035445444742) (lf 119860458373196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876195) (lf 124808529051704) (lf 1876195) (lf 1876195))) (node (node (lf 7896026205551489900678) (lf 3326265) (lf 990874388373667862) (lf 7896026205551489900678)) (node (lf 11879686313) (lf 17046757502) (lf 11879686313) (lf 11879686313)) (node (lf 130305886822541) (lf 9372081014206750490710) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 6936651388628737638412) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 846764701211852940) (lf 3342687) (lf 8191210140623480274976) (lf 846764701211852940)) (node (lf 1107989974220161174) (lf 102266124582956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14430134467) (lf 124803965845516) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 6125012664882062114830) (lf 811059) (lf 811059)))) (node (node (node (lf 1187973) (lf 8389566573) (lf 7231844334202947633172) (lf 1187973)) (node (lf 55528894308389) (lf 819754097153851444) (lf 8191246178216592326704) (lf 55528894308389)) (node (lf 104466222547104) (lf 125356540198966) (lf 104466222547104) (lf 104466222547104)) (node (lf 9224371956933029609626) (lf 1022425977802244128) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 10805715085) (lf 3195163) (lf 6936696430122569564182) (lf 10805715085)) (node (lf 90673421238059478307651620) (lf 1080977169192976462) (lf 8191345269503022563398) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 9298276018015710412876) (lf 13490512069) (lf 13490512069)) (node (lf 65427989127239) (lf 1022439173821022268) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10805780629) (lf 3293509) (lf 7231916395095520575514) (lf 10805780629)) (node (lf 12550856883) (lf 94568603549726) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644900102929465358) (lf 139653278580836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 720652913172807692) (lf 16980484325) (lf 16980484325))) (node (node (lf 52231030448159) (lf 3228009) (lf 792723698129174564) (lf 52231030448159)) (node (lf 94905178124558541550665770) (lf 126455380754476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 102762974726246480931749908) (lf 1022438071222370318) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 7231844330904412749838) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 1204357) (lf 8523817079) (lf 846754799298215950) (lf 1204357)) (node (lf 122606352326807) (lf 3449251) (lf 8191246171619522560036) (lf 122606352326807)) (node (lf 16980091067) (lf 9371864822732938641460) (lf 16980091067) (lf 16980091067)) (node (lf 119311441649815) (lf 1022401787874983958) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 10403029131) (lf 8523849849) (lf 8117360107336654782484) (lf 10403029131)) (node (lf 88859811120682653817520134) (lf 12214902838) (lf 999913472794427448) (lf 88859811120682653817520134)) (node (lf 55531042054213) (lf 12482936890) (lf 55531042054213) (lf 55531042054213)) (node (lf 52232909873183) (lf 124805710282790) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 12013756563) (lf 3309861) (lf 8117360108436166410262) (lf 12013756563)) (node (lf 11879669903) (lf 1135024762902249558) (lf 11879669903) (lf 11879669903)) (node (lf 13893197963) (lf 14362001492) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 138001997692998) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14698111115) (lf 3293521) (lf 999883786651680794) (lf 14698111115)) (node (lf 1098981675319574692) (lf 981871586225848350) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8781650092016033906830) (lf 9372026979807314968678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958119) (lf 8191291194421656813580) (lf 1958119) (lf 1958119)))) (node (node (node (lf 172037) (lf 17114783927) (lf 8191345238716696985614) (lf 172037)) (node (lf 8191210140627843104918) (lf 3506559) (lf 846767996390572070) (lf 8191210140627843104918)) (node (lf 34638576148511) (lf 139650057355316) (lf 34638576148511) (lf 34638576148511)) (node (lf 103972048106303450790821912) (lf 1022431474689376278) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 13758734477) (lf 3227913) (lf 8117414150532183326740) (lf 13758734477)) (node (lf 7046766629) (lf 12483354682) (lf 936852083566051388) (lf 7046766629)) (node (lf 56630687948871) (lf 8855464078357723643962) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202699579551) (lf 1130512369932877872) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 84023517438318590189256710) (lf 3375413) (lf 7305766419586253045782) (lf 84023517438318590189256710)) (node (lf 1071961176328683662) (lf 16107044871) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100344827939109294114897932) (lf 1144046255204073556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958125) (lf 639588119879991308) (lf 1958125) (lf 1958125))) (node (node (lf 14832328845) (lf 3342681) (lf 8117360113933724549152) (lf 14832328845)) (node (lf 65425170161703) (lf 9372062969021915398174) (lf 65425170161703) (lf 65425170161703)) (node (lf 1080978823360118984) (lf 1022413881831981068) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507124990128) (lf 6124994650483552600078) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 139271) (lf 136905708437720) (lf 8191029990041315360788) (lf 139271)) (node (lf 2617548835) (lf 918828890909671468) (lf 8117414165925346115632) (lf 2617548835)) (node (lf 140200551866551) (lf 9371783759039157452854) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608357357961290) (lf 1022439171539320858) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 3288473615) (lf 3195157) (lf 6493947550754970746902) (lf 3288473615)) (node (lf 1532075) (lf 1135019265209892940) (lf 972881980096708670) (lf 1532075)) (node (lf 8486466157489704943750) (lf 126457528238156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1022421581634715708) (lf 1876069) (lf 1876069))) (node (node (lf 2214797335) (lf 3473723) (lf 720660606532976666) (lf 2214797335)) (node (lf 16174686353) (lf 1135032458745249799) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898132620) (lf 136354072559706) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 8191029985643268849676) (lf 7584194637) (lf 7584194637))) (node (node (lf 990895282450497676) (lf 3424613) (lf 7969876233336327274528) (lf 990895282450497676)) (node (lf 31339772813353) (lf 112161729380396) (lf 31339772813353) (lf 31339772813353)) (node (lf 981902380672499858) (lf 1022405085873045518) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056437) (lf 7010456380421731205134) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1253521) (lf 139104664527069) (lf 720657311219318804) (lf 1253521)) (node (lf 88255274414894044227608580) (lf 963869285229969460) (lf 936845486496284720) (lf 88255274414894044227608580)) (node (lf 12752126112) (lf 138550679928886) (lf 12752126112) (lf 12752126112)) (node (lf 51133398294605) (lf 1022439171941974048) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 14027071633) (lf 3408159) (lf 7969714098252183502870) (lf 14027071633)) (node (lf 103915460059301) (lf 1135020364721520718) (lf 999913473465630800) (lf 103915460059301)) (node (lf 14564270277) (lf 1080977167783460942) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 1022431477373730878) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 50029859659795) (lf 3227975) (lf 8191147086930162090010) (lf 50029859659795)) (node (lf 12550824083) (lf 98966650126366) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967751) (lf 139653412798566) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484269) (lf 8191102043237306908684) (lf 16980484269) (lf 16980484269))) (node (node (lf 34636696870927) (lf 3359083) (lf 855774093315080228) (lf 34636696870927)) (node (lf 94905178124557991190806554) (lf 139649520484396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232775721031) (lf 1022399588717477908) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131109) (lf 720654012684435470) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 1204359) (lf 8523800679) (lf 7674692289463813898254) (lf 1204359)) (node (lf 87421577519247) (lf 3375485) (lf 999889284209819684) (lf 87421577519247)) (node (lf 16980091067) (lf 12080283700) (lf 16980091067) (lf 16980091067)) (node (lf 122609976533143) (lf 1022407285433204758) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 11476787339) (lf 211114689265784) (lf 855765297222058004) (lf 11476787339)) (node (lf 127005875314855) (lf 1035927978779656246) (lf 120953259130936) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 117660227125306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825364418591) (lf 1022424878693253158) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 46730922074131) (lf 3260711) (lf 936831191234314262) (lf 46730922074131)) (node (lf 12819243151) (lf 1026940570734198874) (lf 12819243151) (lf 12819243151)) (node (lf 51132458688581) (lf 14630469716) (lf 51132458688581) (lf 51132458688581)) (node (lf 909421) (lf 990910671921840216) (lf 909421) (lf 909421))) (node (node (lf 102815008776331) (lf 3473749) (lf 7010501426313609642016) (lf 102815008776331)) (node (lf 1098981675319459988) (lf 8412679154799943008286) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 62127843418129) (lf 9372063014101892137072) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 999876090070286348) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1220741) (lf 2039929) (lf 5903633724897170210836) (lf 1220741)) (node (lf 1318945) (lf 810734803271188510) (lf 8191210143922015158310) (lf 1318945)) (node (lf 12819325111) (lf 9298185932829023305780) (lf 12819325111) (lf 12819325111)) (node (lf 136354006221000) (lf 124804636934166) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 9961376916589078724614) (lf 3178765) (lf 7969849205141493235732) (lf 9961376916589078724614)) (node (lf 11342766245) (lf 1116994971229945914) (lf 990895279094595644) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 9372062984415078187066) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144036915530088606) (lf 1022439173015715888) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 118209782161559) (lf 3408183) (lf 7674728322658879438870) (lf 118209782161559)) (node (lf 1369121227708629008) (lf 16643981319) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 112713566560397) (lf 126458199326806) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 6493920523659648335884) (lf 1941675) (lf 1941675))) (node (node (lf 14832378005) (lf 3473755) (lf 855771894291824672) (lf 14832378005)) (node (lf 93696104730988573316399126) (lf 8043591158634331406380) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1080978823360086160) (lf 1022420478901846028) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132506990543024) (lf 7010438366023221690382) (lf 132506990543024) (lf 132506990543024)))) (node (node (node (lf 598033) (lf 1040507) (lf 693635710233821204) (lf 598033)) (node (lf 12013838499) (lf 11543085061) (lf 7674701315354766327856) (lf 12013838499)) (node (lf 12819292319) (lf 113261912113206) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825607806998102042) (lf 1022408385615937568) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 5435957261) (lf 3326229) (lf 7231817313704694988822) (lf 5435957261)) (node (lf 1417261) (lf 963883578881130574) (lf 891820485338775620) (lf 1417261)) (node (lf 5973286983) (lf 139651667968076) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 1022425979681292348) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3825410069) (lf 3350935) (lf 7674566195271317061658) (lf 3825410069)) (node (lf 3557187619) (lf 1144040758115811430) (lf 3557187619) (lf 3557187619)) (node (lf 44535523139599) (lf 9371972930014716657754) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693613) (lf 8191048000041778364428) (lf 7315693613) (lf 7315693613))) (node (node (lf 18144022454287) (lf 3359079) (lf 8117504229121800667168) (lf 18144022454287)) (node (lf 11511025036863824265240) (lf 11543412780) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 46734814781461) (lf 124804099670030) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 8191048001141289992206) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1646745) (lf 1139548160517701820) (lf 7231862348601457147924) (lf 1646745)) (node (lf 99517413531813) (lf 12080021511) (lf 855787287454646328) (lf 99517413531813)) (node (lf 5570650179) (lf 9150620988537844842550) (lf 5570650179) (lf 5570650179)) (node (lf 1567303803656110156) (lf 124805576065060) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 1812111379) (lf 3178785) (lf 738672806019235862) (lf 1812111379)) (node (lf 103915728511117) (lf 688133) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996995) (lf 125358150811726) (lf 5167996995) (lf 5167996995)) (node (lf 9076870067985174806694) (lf 1022439173955239998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 50031738707979) (lf 3375437) (lf 8191201130125690634266) (lf 50031738707979)) (node (lf 33538930286629) (lf 100066161770526) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405666967695) (lf 138555109113976) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211047) (lf 8191147079233580695564) (lf 7584211047) (lf 7584211047))) (node (node (lf 52228882882575) (lf 3506539) (lf 7010609514903689986084) (lf 52228882882575)) (node (lf 9224227824150619963546) (lf 9372026947921477763116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 65427317907527) (lf 1022408384810631188) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389566549) (lf 8191093037137563779086) (lf 8389566549) (lf 8389566549)))))) (node (node (node (node (node (lf 155655) (lf 16980582645) (lf 7010555459613533536270) (lf 155655)) (node (lf 86441664369572614550798350) (lf 3391859) (lf 8191201135623248773156) (lf 86441664369572614550798350)) (node (lf 68723570860085) (lf 9297978767246163886132) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610110882003) (lf 1022424877485293588) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 1812045835) (lf 8523604031) (lf 7010510426915794632724) (lf 1812045835)) (node (lf 8412526037914533249156) (lf 1135006071070359604) (lf 999902477677985848) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 112162668904506) (lf 13624729795) (lf 13624729795)) (node (lf 16980353229) (lf 1022425978070679588) (lf 16980353229) (lf 16980353229))) (node (node (lf 10134659219) (lf 3326241) (lf 6936723451720333836310) (lf 10134659219)) (node (lf 6936768500368374268044) (lf 14362402902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107521035) (lf 139651802185806) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243913) (lf 1022438074846249028) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671579283) (lf 3408207) (lf 882790196339834906) (lf 10671579283)) (node (lf 93091568025198314593337380) (lf 9371783745845017919518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609439662223) (lf 9371981942711529554020) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735119) (lf 7010609501709550452748) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1597579) (lf 7986667575) (lf 855762001505796110) (lf 1597579)) (node (lf 122608365592731) (lf 3506557) (lf 846767993437749286) (lf 122608365592731)) (node (lf 16980091053) (lf 117659824472116) (lf 16980091053) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 846759199962005526) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 42334217707533) (lf 3260675) (lf 990873288056438804) (lf 42334217707533)) (node (lf 1384489) (lf 918836587491065914) (lf 8117423179721670639676) (lf 1384489)) (node (lf 918844288368394372) (lf 125356808634426) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140202699612375) (lf 124805710676006) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10182981059645284720644) (lf 3457325) (lf 7231970436092025864214) (lf 10182981059645284720644)) (node (lf 12819161231) (lf 15301910628) (lf 12819161231) (lf 12819161231)) (node (lf 51132727140365) (lf 15435874388) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007727) (lf 124809334554716) (lf 1007727) (lf 1007727))) (node (node (lf 10805797005) (lf 3473751) (lf 6936723457217891975200) (lf 10805797005)) (node (lf 65425170178103) (lf 136350046027806) (lf 65425170178103) (lf 65425170178103)) (node (lf 12396716465226405969936) (lf 1022395190134030348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584161873) (lf 666610813934665742) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 188423) (lf 8121032761) (lf 6936651393026784149524) (lf 188423)) (node (lf 1297054836638023696) (lf 10604290078) (lf 846773490995888176) (lf 1297054836638023696)) (node (lf 12819292319) (lf 9150666023434607001652) (lf 12819292319) (lf 12819292319)) (node (lf 136354006106264) (lf 124804904976410) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 10671480971) (lf 3326221) (lf 891794097059708948) (lf 10671480971)) (node (lf 3020251171) (lf 927853682350473292) (lf 7969885257028256448574) (lf 3020251171)) (node (lf 127007486173379) (lf 1144026463994544204) (lf 127007486173379) (lf 127007486173379)) (node (lf 843875) (lf 124807320944696) (lf 843875) (lf 843875))) (node (node (lf 6715326495144419672198) (lf 3227961) (lf 8117504223624242528278) (lf 6715326495144419672198)) (node (lf 1450153) (lf 16912539772) (lf 1450153) (lf 1450153)) (node (lf 121510062301325) (lf 8486529212276024311894) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 666609717644263436) (lf 1859787) (lf 1859787))) (node (node (lf 14832279693) (lf 3162463) (lf 7231979448788838760480) (lf 14832279693)) (node (lf 135801968320663) (lf 8855256905078282829868) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933395) (lf 1022435872064864268) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 8191029986742780477454) (lf 974931) (lf 974931)))) (node (node (node (lf 1253511) (lf 2056411) (lf 720657307998093332) (lf 1253511)) (node (lf 55528357404707) (lf 1080958477629521964) (lf 8191237171017337569328) (lf 55528357404707)) (node (lf 12819341473) (lf 9298122883533751631926) (lf 12819341473) (lf 12819341473)) (node (lf 122610245001371) (lf 1022420480244023328) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 10805715087) (lf 3293463) (lf 6125039690877872898070) (lf 10805715087)) (node (lf 26941055082509) (lf 13825531982) (lf 8191345268403510935620) (lf 26941055082509)) (node (lf 5973352521) (lf 9371981929517390020684) (lf 5973352521) (lf 5973352521)) (node (lf 1099008066820260004) (lf 990895278759051324) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10268893333) (lf 3195205) (lf 6936714446720102334490) (lf 10268893333)) (node (lf 12550840499) (lf 1135043454599921784) (lf 12550840499) (lf 12550840499)) (node (lf 52232104501263) (lf 131956697071716) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980517101) (lf 7674566187574735667212) (lf 16980517101) (lf 16980517101))) (node (node (lf 52229017165847) (lf 3539303) (lf 990879885931806752) (lf 52229017165847)) (node (lf 34638710399027) (lf 119858310889516) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632900) (lf 1022425976594284558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 720654009463209998) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 286739) (lf 16980549813) (lf 8117360104038119899150) (lf 286739)) (node (lf 122606352326811) (lf 3539315) (lf 855774096133701668) (lf 122606352326811)) (node (lf 12685107381) (lf 9371783757939645825076) (lf 12685107381) (lf 12685107381)) (node (lf 135804653084887) (lf 1022438071625023508) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 2885902347) (lf 1148555360443547838) (lf 7231916391796985692180) (lf 2885902347)) (node (lf 56627600613411) (lf 918834388602028086) (lf 999906875724562488) (lf 56627600613411)) (node (lf 55531042021443) (lf 113262180548666) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364451415) (lf 1022439172210409508) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 10403111059) (lf 3195173) (lf 6936768487716607623190) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 1117010363385823237) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 9372026966613175435342) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227497) (lf 1022438074980466758) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12550627475) (lf 3211601) (lf 8191327230915257237530) (lf 12550627475)) (node (lf 99517816152213) (lf 113260301500446) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781587041621250719886) (lf 9372081021903331885156) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974511) (lf 8191237151226128269324) (lf 1974511) (lf 1974511)))) (node (node (node (lf 7158066364012550996100) (lf 16712130743) (lf 8117459183229922230286) (lf 7158066364012550996100)) (node (lf 122608365592719) (lf 3408255) (lf 7231970444888118886438) (lf 122608365592719)) (node (lf 16980091061) (lf 131953475846196) (lf 16980091061) (lf 16980091061)) (node (lf 48934106603593) (lf 855766399216762902) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 11610988683) (lf 3383707) (lf 7231970434992514236436) (lf 11610988683)) (node (lf 7046766631) (lf 12482723845) (lf 8117450201319434911804) (lf 7046766631)) (node (lf 1026932878649892996) (lf 138550948364346) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140202699612319) (lf 1022421580829409328) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1237015) (lf 3244337) (lf 8117414151631694954518) (lf 1237015)) (node (lf 1071953479747289230) (lf 15436144742) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344827885064449117683724) (lf 17046683732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811051) (lf 6936615359831718608908) (lf 811051) (lf 811051))) (node (node (lf 12684845205) (lf 3227993) (lf 7231916398394055458848) (lf 12684845205)) (node (lf 34638307680279) (lf 9150611968144450551838) (lf 34638307680279) (lf 34638307680279)) (node (lf 132505178595473) (lf 1022405085738827788) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 5682272792713718054926) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1237127) (lf 136905708437720) (lf 7674521155976508391444) (lf 1237127)) (node (lf 1319065) (lf 810742499852582956) (lf 96764003024944) (lf 1319065)) (node (lf 17114325151) (lf 9372080995515052818484) (lf 17114325151) (lf 17114325151)) (node (lf 51133398212635) (lf 1022425977399590938) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 1187857) (lf 3260687) (lf 999880488116797460) (lf 1187857)) (node (lf 12550774955) (lf 13691314252) (lf 936853183077679166) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 9298140910026889052236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892579) (lf 124809065988152) (lf 1892579) (lf 1892579))) (node (node (lf 7896026205551422750854) (lf 3359035) (lf 999881587628425238) (lf 7896026205551422750854)) (node (lf 11879686289) (lf 1035953267547095140) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 125358956118106) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 7231799293808627335180) (lf 1941613) (lf 1941613))) (node (node (lf 990879889287708812) (lf 3514795) (lf 855771897110446112) (lf 990879889287708812)) (node (lf 1107986125593821334) (lf 8855274919476792344620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14430134419) (lf 1022398488803180558) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 6493947546356924235790) (lf 679987) (lf 679987)))) (node (node (node (lf 1253509) (lf 8389566557) (lf 7969714097152671875092) (lf 1253509)) (node (lf 55528894341157) (lf 918833288956182580) (lf 891809490222497840) (lf 55528894341157)) (node (lf 12752224432) (lf 126456051843126) (lf 12752224432) (lf 12752224432)) (node (lf 9224362949183415074970) (lf 1022431475360464928) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 11879456909) (lf 3244315) (lf 7010483406417541988374) (lf 11879456909)) (node (lf 90673421238059478307651596) (lf 1080977169327194190) (lf 999907975907491910) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 9372062994310682837068) (lf 14027399367) (lf 14027399367)) (node (lf 65427989127207) (lf 103361073143868) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14563877013) (lf 3342661) (lf 7305703371390492999706) (lf 14563877013)) (node (lf 12282388643) (lf 9150359766565317345310) (lf 12282388643) (lf 12282388643)) (node (lf 122609573945547) (lf 131956831289446) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906676941) (lf 8191093036038052151308) (lf 15906676941) (lf 15906676941))) (node (node (lf 17044242358287) (lf 3260777) (lf 8117360116132747804708) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 131952938975276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 102762974726248130400518164) (lf 1022439170734014478) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056518695862450) (lf 7674566188674247294990) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 1335429) (lf 8121147495) (lf 999877188910514190) (lf 1335429)) (node (lf 105014166282383) (lf 3473785) (lf 8191291207615796346916) (lf 105014166282383)) (node (lf 12685107381) (lf 113261777895476) (lf 12685107381) (lf 12685107381)) (node (lf 135804250415255) (lf 720658410395402262) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 11476770955) (lf 8523849841) (lf 8191147083631627206676) (lf 11476770955)) (node (lf 10847144912192706764806) (lf 12214255623) (lf 114356189265976) (lf 10847144912192706764806)) (node (lf 55531042086981) (lf 1026922976333430842) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364451359) (lf 846767996055027750) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 14161240211) (lf 3162407) (lf 8191147084731138834454) (lf 14161240211)) (node (lf 12819243175) (lf 1144031962022789206) (lf 12819243175) (lf 12819243175)) (node (lf 14698504387) (lf 1026938369496236116) (lf 14698504387) (lf 14698504387)) (node (lf 108807751456828358694338600) (lf 1022438075651555408) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14698373275) (lf 3342673) (lf 6493992592248802672672) (lf 14698373275)) (node (lf 1098981675319574676) (lf 10603888670) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1712209) (lf 9372063008604333998182) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 936825695286984716) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 303109) (lf 16577781975) (lf 990869990327156750) (lf 303109)) (node (lf 8191210140627843104910) (lf 3539327) (lf 7305766428382346068006) (lf 8191210140627843104910)) (node (lf 69823216705591) (lf 8486529193584326639668) (lf 69823216705591) (lf 69823216705591)) (node (lf 12691900403601495359512) (lf 972859989528608790) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 7527046280383705464964) (lf 3260681) (lf 8191201126827155750932) (lf 7527046280383705464964)) (node (lf 3825606697) (lf 1026922978548154426) (lf 8117540273311982485564) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 9371972912422530613306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699514015) (lf 1022431476434206768) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 84023517546404981246148614) (lf 3424565) (lf 7674701301061115166742) (lf 84023517546404981246148614)) (node (lf 1450033) (lf 16107233392) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 1144052852273938516) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 5534689831825006821388) (lf 1941731) (lf 1941731))) (node (node (lf 14832607387) (lf 3359067) (lf 8191147090228696973344) (lf 14832607387)) (node (lf 65424633159703) (lf 9372080983420424912926) (lf 65424633159703) (lf 65424633159703)) (node (lf 941365585509941392) (lf 1130500272888872972) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1085498367919390896) (lf 6493929531958414721038) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 335877) (lf 16712122584) (lf 675621314945531924) (lf 335877)) (node (lf 87650737709102135901454371) (lf 927836090164428844) (lf 8191201142220318539824) (lf 87650737709102135901454371)) (node (lf 12819325087) (lf 112162400469046) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 1130525562596212762) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 5435957263) (lf 3227925) (lf 693636809745448982) (lf 5435957263)) (node (lf 1400971) (lf 1144026463994478597) (lf 8191345265104976052286) (lf 1400971)) (node (lf 1646665) (lf 131955086458956) (lf 1646665) (lf 1646665)) (node (lf 59930430971941) (lf 882808887701962812) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 3825410071) (lf 3506491) (lf 6936696432321592819738) (lf 3825410071)) (node (lf 1466419) (lf 1080990363466727526) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 138553095848026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 675616916899020812) (lf 7584194605) (lf 7584194605))) (node (node (lf 990895282853150860) (lf 3457381) (lf 8117450185926272122912) (lf 990895282853150860)) (node (lf 31339772813337) (lf 9371864818334892130348) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133264076883) (lf 1022407284896333838) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007267) (lf 7231817309306648477710) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1384593) (lf 1139548161054703836) (lf 738671706507608084) (lf 1384593)) (node (lf 125905424130211) (lf 981883683739484212) (lf 8191345257408394657840) (lf 125905424130211)) (node (lf 12617908384) (lf 139650191573046) (lf 12617908384) (lf 12617908384)) (node (lf 68725718605909) (lf 124805308022816) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 14027202705) (lf 3440927) (lf 8117288050842128351254) (lf 14027202705)) (node (lf 95119232770189) (lf 1135020364855738446) (lf 8191345279398627213400) (lf 95119232770189)) (node (lf 14564335817) (lf 117661569302606) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 972881979761164350) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 50029859659787) (lf 3260743) (lf 792718203792261146) (lf 50029859659787)) (node (lf 6863008549520194945170) (lf 9150395795362336374814) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858267791) (lf 136355548954736) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906480301) (lf 7231916387398939181068) (lf 15906480301) (lf 15906480301))) (node (node (lf 52228882915343) (lf 3391851) (lf 882795691481956388) (lf 52228882915343)) (node (lf 105016045559963) (lf 8855464070661142249516) (lf 105016045559963) (lf 105016045559963)) (node (lf 65427317923927) (lf 1022401787740766228) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121131093) (lf 6493992582353198022670) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 1335431) (lf 8523800663) (lf 8191201123528620867598) (lf 1335431)) (node (lf 105014032031895) (lf 3391869) (lf 792724797640802342) (lf 105014032031895)) (node (lf 12685058221) (lf 1026919677798547508) (lf 12685058221) (lf 12685058221)) (node (lf 135804116066455) (lf 1022408384944848918) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 13624270987) (lf 211114689233008) (lf 882786895388934164) (lf 13624270987)) (node (lf 12282290339) (lf 1035927978913873974) (lf 122052770775096) (lf 12282290339)) (node (lf 97926681115943860034904068) (lf 9371909862027747311674) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69825364353055) (lf 1022425978204897318) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 46732801122323) (lf 3309863) (lf 990874387568066582) (lf 46732801122323)) (node (lf 16040583345) (lf 1026940570868416602) (lf 16040583345) (lf 16040583345)) (node (lf 42336231399437) (lf 1026940568519524436) (lf 42336231399437) (lf 42336231399437)) (node (lf 893027) (lf 1022438076188426328) (lf 893027) (lf 893027))) (node (node (lf 120407194820747) (lf 3490133) (lf 7231862355198526914592) (lf 120407194820747)) (node (lf 1499191) (lf 119857371365406) (lf 1499191) (lf 1499191)) (node (lf 12396716465226540220488) (lf 9372081028500401651824) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584211049) (lf 5534689832924518449166) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1351813) (lf 66528440295513) (lf 6051207677487115059220) (lf 1351813)) (node (lf 1297054836638023696) (lf 918821194328277022) (lf 855775195645329446) (lf 1297054836638023696)) (node (lf 1564859) (lf 9371972909123995729972) (lf 1564859) (lf 1564859)) (node (lf 119311374549144) (lf 1022405086678351898) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 81605370651179753903570950) (lf 3195149) (lf 8191210134026410508308) (lf 81605370651179753903570950)) (node (lf 11879653543) (lf 1135009369605242938) (lf 7305793463174249873470) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 9372080998813587701818) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144036915530023070) (lf 124806381764656) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 100615985488019) (lf 3424567) (lf 7969876227838769135638) (lf 100615985488019)) (node (lf 1369155862660448272) (lf 16644104312) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 121510062301381) (lf 131955757547606) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 6936642381429482881036) (lf 1958115) (lf 1958115))) (node (node (lf 12684894349) (lf 3490139) (lf 999887084515164192) (lf 12684894349)) (node (lf 105015642841239) (lf 98967589650476) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080978823225868432) (lf 1022421578413490188) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 958563) (lf 7231799294908138962958) (lf 958563) (lf 958563)))) (node (node (node (lf 598041) (lf 1007707) (lf 6936669407425293664276) (lf 598041)) (node (lf 12013854883) (lf 11543814188) (lf 8117423173124600873008) (lf 12013854883)) (node (lf 17114325175) (lf 9371873831031705026614) (lf 17114325175) (lf 17114325175)) (node (lf 122610379350227) (lf 1022413883174158368) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 3288604689) (lf 3162391) (lf 7674539171474529533974) (lf 3288604689)) (node (lf 26941055131661) (lf 963883579015348302) (lf 8117504248913009967172) (lf 26941055131661)) (node (lf 7047028807) (lf 8486529206778466173004) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 936852083230507068) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5972893717) (lf 3547567) (lf 8117288053041151606810) (lf 5972893717)) (node (lf 3959873587) (lf 1144040758250029158) (lf 3959873587) (lf 3959873587)) (node (lf 52232238784583) (lf 9371981937213971415130) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501005) (lf 693631315408535564) (lf 8389501005) (lf 8389501005))) (node (node (lf 34636831121435) (lf 3408231) (lf 8191291205416773091360) (lf 34636831121435)) (node (lf 94300641405253634983526424) (lf 1116987273641623596) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 51133264076869) (lf 846754801915494414) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 693632414920163342) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1646761) (lf 9335178535360133824700) (lf 7674584206371291693076) (lf 1646761)) (node (lf 125905692598437) (lf 12080701492) (lf 882808885621522488) (lf 125905692598437)) (node (lf 97322144410151951708749891) (lf 9371981917422762115126) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1567320846287716428) (lf 846766896543399972) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 3422724115) (lf 3211553) (lf 6936714444521079078934) (lf 3422724115)) (node (lf 130304007577741) (lf 1089620) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107537483) (lf 126457662455886) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 124807321288766) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10404224882845061103626) (lf 3440973) (lf 7674701303260138422298) (lf 10404224882845061103626)) (node (lf 33538930286613) (lf 8412535039611866890270) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609439695047) (lf 139654620758136) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523751535) (lf 792710507210866700) (lf 8523751535) (lf 8523751535))) (node (node (lf 52231030431767) (lf 3539307) (lf 7231970443788607258660) (lf 52231030431767)) (node (lf 9224218816401005428890) (lf 9372062976718496792620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232641372183) (lf 1022413882368851988) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 738668411193950222) (lf 8389566517) (lf 8389566517)))))))
set_option maxRecDepth 524288 in
private def p38758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3ca0c545b905e2142372c6cd10121b92a2cca0313ad030602280c08187011406154579206091aa2ac7830de522d650888b500c550262d2940900c5514e2108396a8a3275450a8a22a847508c31b544fa836214aa26c9ab11bf286446f4a079442281c3e8542184825084471544b81be0922a24c9ad11ab286c46a5447880e4d02a22c4071799510e5e0840717a151064808248a87f19e4567543d9a3a19ec666543b8cf219dc6625439809a0144197543781f604d2a1ad4351a0e1a346a254358d1e1a4c67b54339ab250c667d86991a7150be03188b5142224bc19f542d9aae336c33a8d2ca6d705ac0a348bfa6d622faa15c39d0659321640e88251909301e1ad835f180d24fe50a893ea853200c504ca1514121f424d7ca11135d509e47e88c994322322a12c241284726bca10ca111201507e4808240a70f208c30093870de5263e4c7941d943622faa0dc17101e60202a0cc34b0f69505e2048407149d505607a8080a8271f74a08c7d510a1503e45f8a1b11c12c7e02388e102692c7658f8b1d010133e6347869319f117a64cc85e8a81b2c9c5948080a817254449e48b780c622dc4d85409916a28444c85407809a0cd2488ca11122150160758080a8070d2c23a540186aa0d4c04053ff859210241f853fd868a4fee3c78330a7f3055c0b2860285a34f6c337874d0ba6174416893f7859a00ba997c18b265d472e0d481b723954fd61ba83730a154ea6432879927514fce42f835f02f24c8432b93f192b2257c4e053ef90ca20c43c8888ca7b3209c9ec53c5a78a22324d2ca15134927de3c085990e6627dc2b453ed81ee02029f5c95f12b14fa61a1832c93c7280c4f1538390c210dc9c153e790c20d7c21a83eca7cb1b144e8897d0dbe0bac29a53e389961be29f0d33514394f5643493d4a7bf104c0cb93be930b28b44c253898d8e4e229eec0e901994f6e3a387e90cdd4f6609883bca7af12d437953d587f21f6c43c53d38ece21e29e8c5a90b1d4c1e434930507fe4c1c1b9837527414cb6434887b10fa1f6c99648eb943223aa9e7c903279b22dc031530590d21d2c16c82db26094f2e48089479422251a4fbc9f71442261a4a5c9cb12954f262e48602a78f1da43d953c58fc60fe29e1c78f0f7127ee4fd8732a7831e2c445539f90d21fb41b98375273e19c250fc8690cd61fb420048ab9156287a9dfc86905aa10fc1fe53bd85aa1d329ddc0cb0b214eb69d689a4a76f1ddc9db53b9859e106c9dbc0b5061926de51689b6a76b132c30753b3883a21a43b9868710f94ec63c588908c83043c0a7463d8c7a01f43204629907605141e946238c521f8431153af8f1a1d329d6ca151461145628a8511005d1bde36386f6a75720cc44553a988b222329d3c45f111927d615e86e6915f22bc4fa8732a74b0d2c23949bf937e4c249a148ad915a26fa9d1ca2113714e8628c939f8a2e00ba285c50f0a1600ba9cec5990a6116ee2dd89b8a7371bfc37a53998da21b4c01753978b961aa43385395944a26065018980a727171433a8654a72320ec0a283cca71f1fb4315538d86da104c3a049e1942a2782988d3110e654e2e2139346a71312d437b538793c6280c4d347418e8a1d0421e83f8a70b1ccc4de8a0313f54e0e1af83eca703170c300537f8b9620ec35481450c554df63d687a724f54dee4db8a2d14394de63ca82a4a6ef041c09653758f2a3e029b9c3e100c6252445bca01116d4dc624084ce873b00fc15e8259050d0e4e1c987db07394dbe0ad80fd0246090c9b6c8d526d7286c47f41858b9619aa0c1c1850012060a9b4c0d9047d0436086810b0fdd4d9e1b383f8a6cb051c41d8148a6030d941e6460f90724c02303c6070c1e1fba9b1c7ad0b494d869b091ad057646e29b0c2b7057247029afc2590509121e02984870a1213329aed3590e9a219c0d151d1a3a2476c26c91d8a3a3137c27291d0a5ff4bfc9ad84d309a215cc240854ea6b713b4277854ea5ff15fc97f535990d20b3c3a653578a121d329a8c05126a14d56333874ca6a714343a65351854a00b426851e18f521eb48f0534f8d9e219441887eea69b06e40df839a921f286c4874f81857a014412c82a49eb73d6c8bc81a71f013d6e0df81a91eb5000600680050002018c25b88b112e328644b8534b90ca20a49a4494f90b6253c4ab88af115a28744df86570cb21f043908872a6931e64226888ca68f218c3b6880d10f14d162228470a6872174410843b11114d063fe885d103e170c99fd33f10e62874457894f140a0fb439787d0a67f1c7c391933d8fa20fb499dca09142a254a99cc0750c7d4cde3cd85948337066c0cf802ea66b28b44a7533385320d1c19945bb915628ba2dac5b500f216ea981d3030ce14a8e9508f870a4a4a8a998c869265f0b3c20883fca62b1b14401875d26294cb639e83f8a6571b34372532984c60cdc176532790ce1434337532590c61dcc286887f0fb219ba991c4f5109d4c860bc83f4a63f04c4102531d90ce172c35285130cd14c6e43385cb0d4a144c3385319945e25465108950a62f1b1498ac26f0dbd4c4e4648a1913194c4651089f6a61f217c2e286770ca94c3624084ed101212aa985c85f02f20fc2515ca2d14554c264568a34a60f19bc3f683fea60b19bc981c5d10ba600ba980c6cf0f2a0a8c37e52ff890e135297ec8351125) (ReplayFast.packedGroup 6 0x21ca990c797111516363a1858ca617120426849ed89fe27b2168c86705a14c263ae93e493ef13ec4fb530390b64cfa97fc2c9261528e63639386945b10d49f94a2190ce4c0a50dc82327ad286643293c4942b014c97f4a1189ce4d8a507c86126412836363930894171f84a434a0590ca4e9a501c86928c92806023943693ff1b1ca2a49fb8ed6522a4f9c82d292927be43093fe93db217c9c943f190c20fc236dc6c50db5048e01a81228de71b1c3794273806e09ca138c03704e1126e01c849a893300e424c449d80721272054c033015102ae01980aa815b00cc0564137808e04da09ac047026904ce0238132817b011405e40bf808a02fa149c04905250a560248294852301241484127806a049a24fc039093d09d601b8274852f012414b4125806a049225cc04b097112ee02584ba896f012c25b44bf809612fa25ec04b09791bd636386f493a728844e94961945a258245dca2d117522e651688b893bb28b44ee49a1945a2682453ca01114d25ae500896a923b280448e49139402244a461ca011185273e50089ee9263280449848cf9402233a4c9ca01132525de5008976914b28444524975942227b24b4ca1112d1246e508891a91c7284447148d79422235a4afca1112e925064af89409277257c49d492992be24a247dc95f11f511fe4e7847e9353273c4d4499f939e267a4c1c9cf130523e64e788f893ab280c4fd4257942a095a49bca15126d266e50a899a939b28544ea495d92ba27324e2c95d138925be4ae896e93e325744f949b592ba26d24cbc95d132d25ee4ae897a9397272c4f84933939624ca48fc9cb123d24564e5891493fb272c51c48a39436228a4e1ca1b1385259e50d896692b7286c4ad48ed943623b2450ca191141271e50c89c6922f286448b47d1941e1f424fcca0d0fa1258e50587d092c328143e8473393fe1cca485c9fd0e6524264fc873288ff258c23f48bb92c211fa12bc90b04ad22e6484825680c722ec03148b39172018a458c8b300c522a64588062802322a400848a7914e0042452c8a50021228e4518010a97b125c3ad88010a66029418782630dbd25664ac895f146e22229cdc77d0d8e4e6a4dcc697087205e41f787cf10ba0fc439887c90e5622245178a21137219721f6c86107d90fd643083f487df21841f743f390c20fca439c85b10e54cce222933291132174444465990be196232ec85f0cb9195642f86548caf217c32b465b90be196a36ec6c50db91b7e36286de813f013404f54998da252629b5c04f26d552064329480a8c72194a3153dd809a4f72a2ec6cf28b9524e2d49492a91f1da4a4753b98eee4ee2997c869265d4ff616593fca76321949d853d390c64f4a9e0c86527814eae43293aaa6cb013c9b2537980a24de23a0c36d0e8127d636689f4a6ef00f49bb537180a64dc2320c04f0c814e5e4339396830b219c0c2536790d24d9a9afc2bd26bd4d264329348854b014415244d180a6134226ac05309a9133e02984ce899b014c26644d380a6134a447c865111d2236432888c91232194448488b90ca222a449c86511254bf643292fc850b00fc142466d90ce19b2335c8670cd5100643484008ce3219c338466990ce19a2337c8670cdd4c96340932490f7218c43d42618da60982245c6d109151bf636786fc8293013c0a4414b809e052a0a7c04f029d0536027814c819b013406640b7807602da096c03d0259051e02781468dcf1b3437346e98d9a1ba237dc6cf0df51be636786f8850700fc141428b807e0a2a143c03f050d0a2601f82888953010425444a78082129a256c041095912ae02084aa895f010425743f990d20fe21fdc86907f50ff643483fc87ff21a41ff46eb8d9a1baa43fc86310fd21f6431887c90f3218c43c487790c621daa56c04d2959328e42d8ca2a94f216ca53515b807e456aa5dc7650dc951ce3b59472a7b7219c9ed530d80824c32985c40902f2253c98548a191420042a5cc4d10da212243f754b78fde0464a5954b58e920b6c16c87ef0b9f17342e7802ea9671d243a380a3273152c691092470752443aa57c1d703a2025405b53098f061bd24c5c85d0f0e15b44449309131552b60758571013f027c06654798d9e0a8ca3c4ca390be218465154ab8eba09bc17654a99aae1a5c5d454a790be21746b154a5905a1e349f1c6cf27c5361636286c71b09528e40e881f1a95528668286991a85527e4168625293b1f64429549b859e106c0d3830c90b334143498d5690af215c3e98858a93313c427a848aa92f05ac42954958c76189aa49c78d0a121642a48d1a120e60e048df515b80d2007c14350f1809e01441e94fed9fda43c40f7915aa2bf457c87b81ef1fe1523e3c685a90f7151864179460a91b092c23a548b86a20c42a44c15d26e5521e3ec860b10a552163fd87590d8a216c4e88935143a1b7c1c585e510e5520e3679478a90320a4a31547f9272249e5018926a8fb140c987547b807a00fc7028e8107023b0aa3cc82b28b951de3c487b49313280c4c4547586ee1fbaa35c80b28d551c601e803f28e1275e4eb8a03127151ce01d803f068a0b2c185547188420e4aa37c9d5142a2492a36cfe707023e8a99dd33b0fa151ae01e803f06ca0e62a34c26f1d01519e1548ea6a8cb0c5418e8400a8c71e2c4465461888e0f2aa2fc44708e951763c486faa833)) (q (ReplayFast.packedGroup 6 0x183c6c84c9990f21dd44e093eb185e32ac4dc840517dd28b69a38863101e56b439b8775196a32645168c7106ca540265ac5c5196a5404a278c70aa0320ec3f78397072a186401e935f079d513e4df8caa996b171442f835706ca31c4ab689bf100232d29f1c36d087a0fe29a2c793106e4f8a69ad3451a6a31c29a2c4151b3b0db421e94f29a6b217c3398d7b2ac2540265cc26f10061b725fdd3471376217cad688790fe2201c6ce950110be34d46c58c4b0b8a1b141ac8a08979f2f3c5fd4c498e620fd25fdd54b0ce6561432b85c51a512f3e5ef954b115a289c4e093eb11f62f3cab18d78979f076432495550ce62fec5e78cb91b3e26e4201934498431f244444bcf83b2192435e883b268a100c21284212a6a3084222861110e60f34391876106ae56845e74bfb8c920764aaa86890ce6070c0de95b3289e32e46cf8c4913721014aae8bfaa89f08f40ec86490d7a20ec610944f10a61f6c4048445079a04bcada8cab02f210e410255b59976312c6c58407267d513e0ec86490d7a20ec31c8611088a0f3423783d10fb60afc0288b33289d56ce1b294e2ab3f10f42078470aa9707643249555087a0db420983fb035611c2a9ac83b2afa214c610880917ee21ca68dc4112a693246407887897bf567c1cf86490ce607645ef95492a9632443588cab02f2346c32b4c918ce63242aa5c39f03b219245ef89c127d6552c21a835f02f20fbc507840305924d243e988790eea2fbaaa5c39f03b219245ef8cab2a93110c20a95492a9621e2ad8c80710a556be40b8a08ab5b203c2118878ab571c8c43955a985960c32ad3c2cb06615696165874cab47036405655a182f20fcaacfcc7119eb20d49a44c9199ea05e464c93f3192156760bc8c88ab3709bc1c34bf78eb21d845fb55998b8a195aacbc4970dbd5656140839a99eb195c32c85c50a0633d2516c35f086a28b2aaad5551af1562e28a874caaab354c5d295952b1631c4339882110b632ac69487fd2aa95656ac58c712ac2216c3399501985e54046945593906e1fbaa96c7932a595646408932aab1f1cb432a55698ffe1d84ab4558bab1635eaaaac5c52aa95636414888eab172f7ca695589812600baac3c799111556160bc8caaab0720ac37e55818f06559c518934298431ffc3fe8c20aac310fcab0557f868611caabec82d2ae13676410881b1b3955ee3c39342aaf31d7c4395577826255d63188602aae71d7ca7555719016214aa95c7452a552f7e5ef8ba4aadf059c0a34bdf97be35e2516c9c1115a4fac51a8a0f0e564d0a4dfc179145a195c39589beaa0317144108359100a55b4a80865497bf2f7c6a954b585021b9a5efcbdf0d7a529c6bd956b18e234a44108b37166619cc3fe85c52aaa32aca5a8c2f06b255b498795018e521cb4a809342aadb20844dd88ad141228d43929342aad722546bb5569881621caab3c6c7104a2822a5ac41310d220b44058367296a0e5c0d883feaacb0d9c1fd55639aee22546bd556185aa54aaaafc2c908124f9aaaac17906be5552aaec0b50eee556e165834306194f3e4b08a1c97bf2f7c5d252ffa79e08fa6cdc8b511992f7e5ef8d529b270d7c9ec4d3380fe01ec3234bdf90be11349f7867318e21a24aad835f02f22f7c6998d932696171436388251b36195c3fb94fe97bf05e41af843510be219497f879926924d2c40987df10661aec68d8509145a195c162872f13761d3450487770fe61ff45ef555b889a32ac2099546aab31b1c41294feaaaf542c3015555945a195c39794feaaa71d2c1864d1b8b92171468d55518262209c9e4554f86be0fbaaa6c16b0299552e39a873d143155263e987db111a1d141fc55478f320b5450c554586ce0e5aa7ec41b29f90c0e181874caa8705a40a3554191aa22c2a9fc2810ee21baaa9ec0750c8d54ee3b784aaaa431434a905539832e54caa9bc2c906b60fcaa9ac2cf07f154ce28686830cdd54c613c8308aa5f20aca8b552d8996162aa95c40f26cd54a63f79527890a129aa92c8310f22222aa91c43f29e554863bb80b50aa9547e4028a08a75b4eb4301551d88264efaa8dc02506ed546625886f8aa2f1e5437c551590564ffaa89c25d05054c1e0cb8413260d544624084ccaa1f125c2f3852b2a1b26044ce550b935227e2a82c8072a09542624c896f00c5541e3b6880d10ed12963b784a526555416214868510f5540e42e843906b62224a80ca07145d53fe45689f8a78b125c9e254fd859e0ffaa7dc41707fd53e62e48631261e53de30089a5137553d649988b2a9e70b541fc54f1a9d619624acc43912b226e2a77c70126c71d6c9b152f99092211494f5299a5f24a629e2c675278a27b2a76ca2f274627b2a75d37b10e553a63b08872a9cf104c1fc54e59146232aa71c80b072d538631d8856a9bf026c9ee54dd81360332a6dc42910f95366414888aa9af0d241a38080a9ab1e649d554d3889a53463cc8890a99f10a443d54cd8db6532e2f394c9933e2762a63c429268d53163b9868110ed530e3b98878a9831e5c9d552f9908e4be2a5fc687292b1dcc43e548b8ee6521e3438876a8cb172433c84ff0ca9515615b9372a86f0b0414553ff900e21429f9c5c527cb140c32a53d7869e0d3404053c58bce266c4dd53a78056051a9c9c10f028d0d06459893306814e1e2e58668a6c7125c36d533f8eb2) (q (ReplayFast.packedGroup 6 0xc64ae75713809e043c9cc8189028d5c467028e7d1d860e14700570f81a637a2b86c30f2ba20c32b85c97109715c261bf815d02455c1e0a996f781f604ca672c3a307b930ee37f8ce498731b343678c3718761c1461c56f3ade63c2c2708f1aa8cf5bdca338e90ab7b0e14ade570591b20492b81c03f00760c3ab80c0d92dff021c05455d18d9a1b4cae856fd82de191ab7dc0e301aa37a2623cc4718855be61c28c1e9c0b5be4702837d1bf55be61bf83811d015bde15a82af1cf15bd601c80371d095bce27484e51e055bc606c80e11b8957d645a88b111822354afa56ef806a00e470356ed8f560d02749ce931d7e0aac7534e9385720abc74956bf89e25afab75ce090bf637d2b74c0d9010e5b82b73c9d512aa0fca623c6ff188d5b9606893ccadc7232405e56e181525b7e45f8240adbb5b6c6b2870b1add5b6e38087051acd5b6699a8934adaf15dc26756d58db239aab69c15502695b464b588e4ad9f012c0238e329a331b343678d190e02345ab66c7df0fd21b3c36886270c4a15cc26756cb8bca307ab64d6c9108a211c76756c99da2212479156c78e62196aa66c75b092e5332b62c57b2bad5b0e36686d109555b064e588b2ad7f1b3c368860d09a15af62e49566ad770ea470c56a7807a5a9ab5cce911c260e0476856b789e603c42a185bead6b28bc4a883ee965b00ec59656b39cfa1b647644b2d8e8e1b343678041165a2c9c59985570dfe2b347938dcd0a523c2ab10c0f12c4153d6a7a833cad633c6c3d68ebead5f03c42db56ad8d322e3ab55c69f19ed50c6440943528615aa67318e5b070237e2b53c109012a4e62b52c7d710ed5a8e3578ba6ad4319bc6aa569f81ee16f2b4ec80d10fd5a6e0ca8191005d5a663cb86b725f952d640894b4916f22dc31956978e6a1cf419856958ee24caab49c16b0c2a052ab48c16b0c2a13c4321568f890212aab46c96b13615a2e30d861f0fdd4dde0b39376aca3096414142d986e60b641fc47f58fea5942b3ec8292cf95a267c6920705ce495a3d7c7b10f5e1d3211dc04f009a08ea9cfc7ed273d0b6e3a582d905b62882b30c4972cc154b628485a92a595a1e2868668ad0b089c35f4c9188323242ab9c82f07991ef6a3286792ae51eee3de87350f755a0e3638a1aad03201c9e9530583f63fa2332c1690291197e3f6865f0cca4c14200567f8f4e15a2b3ec443111959ee419888eacf31a9c449539f8ce214649cf56778b961882b3ac4cb106e1882a20c8b5288159ce20a93e2ace304c4892566f81b60cf4054966da83a24b2b35c36d07f159a64ea8962accf1dfc9a15665a8b226f2b31d65f0a65598636d852b2cbf260c4ec565d86b22582b2dc4b51471596643288352caf0d943f7565585920fb298fc43b263d594e3f18394aca31c2c36d564f86d604a41cb564d8dfe1b6ab25c82f260159262e59532a96b1dc4a5a564797ba2f9c33b8bf2ac8b044c08887eeac2b14243cd9614ac8712dc468c97b11a1590616982a12c7f1e5419645598ab21cec2a8563d86e60b641ff563b824658e61ee96379296236ab1ac4d908f60494b098498ac671bc414956318ee21b9a9abc4ab094e1dbc9ab562f922e0a42b16c03301ba22a2b15d5e7116158a640886eaac4f25ec474459382360e042f18399183d16362c68592ac4b1e444495623abf62432b10c5470b7d587e07885bcac3b584c092561b831a19aab0cc79908c62242b0bc7350e861552b0ac7772b49584e4b788dcac2305c4322560f80fe01dc2de560d8dfe126ab05c1c7061d582626f88b4ac0f0d94ae7538f907605149c78628ac0b20e43ca82a30df5580e39d874b061158063ba83d1901e21fa1e4c3d10fc60f22affc15f01f617ec09b55fd89ae18faafdc9170525572e07295ca822b04543f755f981f60492afbc25d050d57d60918009015157ce2f8863eabe354d409255ef81fa0492af6c5730c3a1332af5ca012bd32384af3c8d50249579600480aaabc7245446d55e18752095414a55db810a576aaefd41d1195577609195b7026901d603a85b68183021406055db817e576c46548e38206060409a88e311dd576ea0e80aaabb3021c054818111d622f2aebc09301ca0332aeac7eb0fbe0f3aae9c5130d5a19c2ae8c2c1050d573e41783caab9b078c0aa95c1020623344718134ab97024c05b55c99a4e19dc6a855c7a11a41e41738f3e98cf206c40c8c66ab8b0d7c98155c3820604caae0c08d017d168e01a8039006e41f22cfc59f00ba168a4cac9cb132956fe2f0812492bb2574474530b89da4c2aadec25504e156ee17d82848aff15fc330951c84cb0d74132838a88a30db422855b982d20532adbc8d511c156d60f78feaab670d64ab3438987b20e222bfc57f1aa5567615a93ccaaf31ff4abc55858886104caa555558b8655daa74c7fd29d1552e1fd83fd0fc61d1444655478eb6565aa9ac8c311b1114622882d50801540627f8532a89f30bc6b3826f17dd364622c95469a6b20bcab84cb5821e052264cc35907752fee41a845511192f7e3ba8878979f18b4427457f97be15fc5e74a2d8eea21d621388788aff34d4339857f0d0e34a42e289ed2b3a195a2bfc1d90c921afc35e8d3510c619cc4e088ad27d628d42148d7b145a32643eb880710ea30bc5fd8c71195605e421c835b07ea0b14395879b11121d3440e88150afe) (ReplayFast.packedGroup 6 0x1a1c43e5811a7e20fcac07c42927a56036404945ab0171ad4b12580985820a0a30bc61702950ee6503893d0771601e277857309a560162fd8103026d600e3cd95d6b00317d42af84b6ab230a0cac88284afff202437357fd81d615ec11294dcaff71e6c2c755bf81fa057cadf57f98576059445a57f58ed61eda989d3130b415fc63a2874b0b295fbe0f5823eadc30e0409351278a52576a050c0a1224e139489951299ab222546ab40a1814244a426f9132a25b1cd43a283088907120c2534e2d922a24124e2d7a5024d231e49889028cfb20b431540a189ae120405097ef0cfa129cb4785430a7e150489788c721b25b8482385e1225a1b9c986864702e2075a463d7ef09ae1204253853f0a8605cc0ea84d72fde0284bf88481094e1504b4786e702de4c34323467dafde120402e8e2d21b244cc275912d2ece44c4b118f4d010e5e7c28d853f225e192c05588c7138a19f2bdec0f12f7938b671690472dc3135cbf780a12dc25fc689684eb22655b86084848102de129cb47812d0a8220443734e2dafe23d3489984eb225a5b84bf780a121fe017c02e97f521da5e7c28d97f91182235c71657f9af7202ac7dd80830aee08340664e2d9c5a049abfad7f11e9a44cc275912d2dc21204bf797672262017c02e97f52e4a090400488ff283a02acbfbc51b2f3d5fd60ec81eb1f7615dca6e56e189025fbcbb39131014243fc02f805d01ee03d4075910f21da3eec17381eb010a5b82bf9c2d3005d5d7607a85beac47150cbcf4e2d8702446a370c2552c465cb22cfc369005d15d64cb859e81435fbcbf8848100a6010426b8e2d1c521b84bcf853f0a6e5a3c371913309d644b4bae85752a224dc430487ef04ba0284017810d022a0752050c4d71c5a38a40508fbb01d602743a687890b7902867148e2d01725fcc05087950e995fce16b80a28aeb120489984eb225a5d9c89884d72eba5a3c371979f0a365fc47a68053008201747168e290ab615d42bb93571f76096cbfa802f01425fcabface2d1c520454bf9d0d903ee576a370c5410dc212a2bf8c48109ae129c2a197efa26613a489557ed84825faeb7188fcafd303ac2db57e78f1a1424bf2c7690e995f8e3af84ff0cf214aaa0ac16928290ef61af83bd28160fb2bf0c83328c51bce398872b1312278c2b487a70de55f7e34383d0ae87064c0c79398a9271da4284974329255f7627d852aafb713bc267433381a62334061432b86661d1419547c38f8a1f0c39957d990f6201c4078c30afaf2e3c35a8cf6afab2e0c35b8c8ead3b1db4b4e57d38cda19bc2e586c0afa322646bc57cf86da10f468d573382d25ccc0a485d30cd154eea9d85548aa315442aa876f2d1d59363a8964caf9b039ca6e573382d25cccb9f866eaf97172c3538668a93b1f84a4e57c9896a1c0451c53878d524e1abe3c6af111d57a607d95e8af8b138423d855f2eed57e60a995f8af874f34be0c9b10c6d121e2c6930b2f3e121c3c98590af7f129cbcf84830b15345e36c8d16af7b150c05b56f787be5bdc0994117899a5d7c2684115822e0452bddc5272f73021406880aaaf6f0bdc3a657938abe5e4abdac03909c24f32b6fd6df01555ece2788080aeab0234baa57b183ea5d52b62c22b2d895ebe277857709995eb62c382192bad5eae4bd8062af53043c0e656d189ee5b42bd3c2cb06115e96b1b83e2af470e041f1431182e2191a183c3070e7a0c42bd0c08500ba507446a80ab09220492b68c17101ea5dcab4ad627097557fe2f1847b2bfe5b4424e40ed82e203b2b46d68d0c65579e1419695050d508ea1182488c6b18d4af389aca6db048c9b6823eaf3f120427684a6af3b150c2db579b82e25e6627a863eaf2f021c055579582b6079cbbd579389b612dabc8c15503b6508409a578f889a1b02bc6c157057604cc1f096f79296239aaf4c1532bd25bdabc5c20b19695e26042978781a202fabc2c7650f695e0eb228148af0308fc9e583e0aeff156c2d0577d89e21332bbdc0fb2e495de610e974caeef17fc25b577589ee1912b04c04b2c115dce00a801d01015dc612e8376aedf004c00d8080aeb70884bad576d8a5202aabb5c4f701ea16dabb4ca0713be1bdabb3c4f70ae6183426657658a96129abb1c82d10561342a84c04b08f65422bb0c1e72da55d7e3c986faaebb184c985882b0c7902660ad95ee812f025c04c874caeb71844ba6575989ee05ac308863eaeaf15940f580beaca30af4b2857558ac202faba9c07700fe02dc01384a6aea307bcae0562b806a58aaba7c47b0de212e2ba6c16b196903b601d80ed01015d2e2b8857d0e995d2626c847b096e1264ba3c96712e55d163cb8892ac0314243cd858aa9831ac4a60543d885a5802a1dc485095950b6a1d943d285950eea1d942cae870c54190874cae8303f42f29634ae7f088465a573d8bf604d2b9dc0fd0702048a672c2ad19c95ce60b5861102915cde0aa810303b65084099573581fa057c2f09449824a512431957338c32044c0a45731821e4daa99cc07926715cbe22486bd0d82144c337572d85520954139572b82a603ec0f995eaae5316f42db97278ed2155ab92c24126da0492b91c4ed0b0e5442b90c08d017921d63ba87d710e95c7e6fe86f11c115c762fd8e3cae37274c4ef571981364e62ae6c0d32b995c363a4970cae2f013c02895d4ae2b)))) (q (q (ReplayFast.packedGroup 6 0x640e3a387eeb1c70d7c3fe98e2a7430da49d059018b3e1fbac7fc12b308163f63fe885b31f7170cc4e47cd8e5e1f341f658e38b86638ac7cc8a1117963de1319596b1eb1a34a3e58f38db2126ac78c6772b31615633b9854a9f70d9ca7d58ef8fb219ba229c4972fb906860d08452b1db13a42d058eb88ae0ff2c74c82b0df1631e24b98c6b1cf1f6c3f18854b1cb1dbcbff58e3904e4c0a37ec05100a61bf2c70c74b061538b67168272ab8b206cae258df8cee637634a93f2b11f1714c4758db89fe14c24c7c98f0b4163663be8705102e1bd2c6bc0bf31ab509c12056df810e0364b6f58d38ede4caa9b6c0fd02b64db2c68c035007217b2c67c6a3138e2632c39c17930e5612e41186c70a061a3425a984b12156276363989cb19b123427c80a50aad632e015802d28e95fce16b97f2b1931664bee5607a6be581aa64d4c90dbd631e2f69501318b046c05281ccb187125c40086c509fe19d43aa9459130227549b187a10a55630628c85170b3e00bc13c8394a3c7178c8f158bf8eba1b6ab2fd65f2a0162f62f3899f13f162ee363878513a962e62e587eeb16f1e1445755018cea5402c5ac4a3265562ce1b8802eb06f60ec1699836b1331fdcc4c58b18f36144c3a647f5892e1fd2c57c4ab0ab162b615183cab157123408d85ecb153125cb3187f4b14f1fdc24b87f5314b53242f658a38bda029408d81d4b0236044c3658a192a6196c3968a08b13f624cc36589d90462822c4dc9cd121162663638817309909861b48260b12f0b144ea5895821204b2c49c8611376270450493eb0e5e0fd2c48c4f5094d61b633a986cb11f140c32d53858cea13fc9c242cda3d23fd40fe90fa84c30b34130588d8e761d2c187588b807e00ec183445f8f32117c97e5575903255d2c44c5090aa9621e01581a2ab2b2044aca53538ed24d4ac42c675076d620e8da900f03c64452c40c0ef016d61fe1c98397058220441425385a70a61b2c3ed1b722a607cc874587b8ec62752c3ccfe921da07f48e25877b0ee44c40f58fbab0ef079c0f1901eacd759acc3b427d84fa0e4ac3bd1bf21d607f47f3566bacd644840f58fb8b0eb40f483981fd1f4561ce2e286950a0619729cfc1eb1f6d0b6e16d939f07fd61c63f086708a7b14f42a6874cb09f0294c2743b79002125c1db986d8b8a61b2c37d459130252f2c36c4ff0cb561a633a9868a48325844e843b7acca1b7a1d8c5c510021b1424b867509fe4504920865b076e0ec4a7f586b89ea12aac34c8010ea21c2c2e2849709fe1b6cb32865ab0cf20ac37d586583ae03bca57586384f600bac30c8092a5e1b9c37484ed09021dbc253585f82de04b2c2ec053099200bac2dc16b02916166809856724dd58fe151963eb06f60dc33453a780fa4e9ac2bc7051b0d61562e2865ab0a7013c0268238943f287c3a5866cb0a30cb49ee8334b09f1d5c177584d90be17145035769904e1b1c25a976913f20eccc25c9a90c0961260658236b08f278c37b445386da114c20053bb8f364eeac22c2d508ae1002c21c3512fe9594e3e99652aa630b34a985841820e0522aa7c35f02f2172499d954eb07f1e3cc1ec3450ed61ed29d0c7ed06d64e84338583bb0765a6c335866d0ba61464017583b8ba2145c33458398a1a02d43bb855684c309e413058378fd21d32b73c76728c61f4c43c4bfb90c25b9a22acbfb0e8a1152c1ac829111960ce165876b0e9953c627f867929e160c643e887b0e6a1f4c446582b880a60aac17c775059e4f52b2ac35b080a5952c16c80312aa254ca2c89370dba211c1c3582b86b60b241f68955124e52ac19b846eaed31b1cbb4433383d20ccabd0c15b2f415e3e117978eaef70554bbd463582be18d2a84c4d92a115bde0ab96f6ae4b056cb92582989de18fab1dc15d2c7553e640c94f8aaef209cabb556d90ba55b2ac0c85d2b0152e602994b893ef1d544fb57f989d65fe2893c0d1224d5e460819790af63035cbd855ff89ba57fa98fc69d263d555627985b6a78b209caaa49bf8d2e26fa4acc69712b14be640093c4a5334be494c536f806a4dbac10c35f304160160ac9804b0031374c0056e182ba5b82a0ac04f28295cee0ae973aaeab035cbaa575781ae5d5aba7c4e52e9d5cf60ac973cab7b0aa4ade4b2d8e6e2cb2c13c15b0249576e06895daac670abcb19457f8d1615faab5c8972ad522ee36488ba84af1b2c12b48b98d9622e223fc6c908fd286e3c28a1a9423038c508580b9062602a30bc16b0c2d5f7e21797deaecb05c4bba570d89ea5d923fac7510fe95b8e39b970cad071e14b4155ed89de57b2060c0d1018156ee16095ba97ef1d4c5fb555d884a5572abdc69f2af5283640e8a0c9403054c50049ff903a27fa495c0d5067e5b8c495568f89da5a3ab4cc4612d31609627a96c2ac4b20c4b12553f902254faa88c4ed2a214dc62769370a6bf00fc9af58238f36032c19a5821859210dc1f6566b83c6079c80b445588aa59aa2cfc36b0b3d607e28593f5031e0ffaa24c15f28914fde05a86cd0a1a0b442ab874d0322065425193f6b03b0d14ad4581b886221f2c0cc50d0d0619b2c0bd79f0df1604e3498658a717604c692938b17ba1d843ab8d2d1a522034c074a1988862862c0ac83326914e2e9c58d2d0ea634a43a79418a717604c9c58d24b0271d3c3ae875b0eb22f746628d2d084e) (q (ReplayFast.packedGroup 6 0x223c78e83e51aae171442f8d73102e1b1c68287f7186665dc1ad86b5140e350c4ef96829e3b253c41a8449111a1e5c68293ef1ae665a46bc836508420f2c238828d049663645d489df274661ca4a7c445129e226c44a92f71e3a11446584f1d906a3c7297bc895129e226c67a883d2ac64bdcacfc24b28054cf677b933ca79f1e3c43387692fe54bde97b8d45103218c42e1883d0c7a216c3fb834b334e30d4203835b2b3e4f3ca478cdd0ebe21cc511989d331d4f3e6a285c31756216c68386c126661a6c5fa8f21279e53a2acfc78f16922d3443386730cf633742868769291e1b04c1b549388126554a7452f786964bdc9c6d31d263606dc0d58472a5ef0d2ccd38c35080e4bdc9998bf529d2664450e5333884a657a97bc34b231e1e3c5a48b4d10ce19cc33d937f19ba1da4bf987b92ffa16c42d99332a31f093c23a494f888a225444d894f231e643c65899a51955463e44a889b107a4bdc41a883b1ab22eac6a286bd196218f431886912f9e104c8c792b917ea102c61a52f7b3523c74ab18d59196219dc434836d2f9e104c5fa83fb27c605cc3a4918f186a55a450e89b731be63c4c368d070d16524c66e518f88260b641b683fb2f9e669cacf81a530fd3c76a31888d271a32aa4a7c8951136216c3fb883d129e18f48c7824b25ee558c6ac8d453356171433b863110322fd4cc1840929d230d45118a1d06b6266c4db997d1412179cc7a86c51e3a12346838d6d0d12072c3b29924a5ef20d4a3193ef2d3265ec6a9518f907a253c31e8895113666b4ab18d591756351435e867702f218c4348918f25ee06ac0db93a4b35b20d4446888f0f2e1aea4a7c895113620f441d894f0496051498099352ac6356461a8677080e0d6ccd58bf5059255a450e89b7266a0fcc0b982350d161acca3e8d06b35710941a88472929f20ec44a889b10b61fdc41e99a919ea558c6ac834b0cee05e4cd38c35080e0d6ccd5988d31e2253c45683f3144e56aacd5c5c519ea1fdc9da948f1aea3374aca89bb30d966a65d594631749669e210846eb34b20d4a3159a38d5a6122cd0c34b0655643e1b6990eb33f032c11c599d8ee20e72ccdd31d03564c6acccc7450619665e3419686b32b1d9499559638d1619c214fc29f079561460ca85190ce14dfe2e581850cd260ec0ca874b0e860a7cc284311a6fe1aa4cb1818d028a0c42cc9c76b0619657e1a8876b27fa0b2ccaf5991a66a0d6c20385cb10b60b243b083f302e64c6ca998d0719ba13ecc5b998fac0a35d2c5bc6c7316d66363a293b6b3170b24cc4d55d17e9643e209990eb30f104c6ce59858f061bda999d3330101660e2108470b3031a3c5cd4451832e1142cbfc50d2f9565f63fb85c30c6220647718a08b0731a0cc1c597b9a0234fc6b785030d1a53e625a94f8b2f30b2c1a1963eb2ef328c3fb8d57195e30cc5d48d051ae617141ad98732b2a26eacbac75113a965ce4a995a0b2e34cd4ad0596f83a2075c04a81a2b2db039c066596b8fae1b349af8394b2d320d42249462b2cf336c68285991af15866b0c8c10b2cb065ca7e59639076172c0a286a90c4965861ce832eb1670dbcc595957831a655a216c80f0eea10b443c595fabae0c32caec74b0a2e1464b81802eb2b71a14a1e5619985e166460b495d8d5e5862350c95d0d41656628986ad0cd9655e3548184b2ab4f844f759539b022ea434f8d04b0c7644cc3150f1871a1fba596c86721e21fbc36886d327b62cb4b4d595192a21f34988594f8cd206dc338594b8d0a21ec3ec87db32956536be58743325d652e0cb868507fe1d2c3374311846a13c41885679906659e2c4bc173263561060b39840b02f1e24c0b54bd93025164362875b312e52f2ca4c89917dd605ec0b932aacc7032c19555a58eb6125c3b388630f1e0d14ad282cb09f2580c1868263014a598cacb59478d3a34e2ca2c6c50eb64904acb58a5892e1d6cc529596b2871a04a4a5941913230ba9f9c69327e564b69d1958ead5b21844a8992c907320e4a2e56abad561a74b5656abad562e6a2ddc5bb27c964feaca8952b11b6234c9f869f0d2e33eac9fcd590d2a341ac46cbab173e1a4c5c753bd8f1e4ef242cc8591b0109861308259311960ce3c79832b27b1b1c28198b6a927524ca47593b90ca1e649de593990661a9c44759378d564c82230c83508c25f1ac9ac6b5111d5f7e3b997dea98b203ca6259338b6212aac98c7d710f164be35393aab25b1f3450357d78d1634e4a3e97d6b2570634c0c57f38a1a1a0ca9993db0ba2174cbf9874cb2533194c7a8c5cb24f5f5c5c786b117355f5e0ec86b72fad11661b3841708b1628e2e2986d092e05ccc519500b24b16a42848552b2470d14c90c2cb276d647e1a293b6b23b0294183591b82f261b2c8cc6b72e8940160f1900488b31164a79565d90365972ad2c77510ea5692c8bc4f5095d2c7e4518153163d642641987993211118e23186b72c496456303863cb2131ad4c84589f8b8a627ac89c041007e1baac88c68b0ca9618ec3186e6b21f062c1fd590d8fee125ca6587f4b2171e64c84c46311254be62e292f8b20f321c33a8ca0b20b07849b658ab8a1a1552b14ca25092e56be4c0852aab2b1b1cad75329a6521b9a140c2812c5262acaca568b93921a8a2e7c0530b9e5a2c08c48d791ae2642298c5970a61334633d867719a1) (ReplayFast.packedGroup 6 0x4fbcbf093b1195218f464e868b0c624b44344851b0f92268c9d198f5261e323c28385050b5200442ba92ca8f9318c4345835f0f921f3cabb8601096a5f52c8ac3112a5a0d5c41e8c7518a219dc1ad8c030842226c44a8c7118ee518c9d888652fc21f4c3ef991518ca18c496892a508120fac5e29181a30206accd556c7ad8e0fd2a96cca106be31a242ccd810d162164347952d1a8566e620e818b07f966de43082c930f713ecc3d59b58b8618c477b8a08b367100cc1054ef8fee53bacd8d34326320fd2b3ac837099659d4cd7d7310c5566b634b99a9886a0d7c43085c502f24d9c32e99a78e621cb499d8a0eb34b1e5c35b8890b1270d7c31885c310361fdc21a95771dee542a9b3c43506be05e4c494c91913232aa20cc41926ce1cf464859918696523acc7c351291d662e9af83cea8df51bca55597d86b60e2acbcc33708e965de44c8d6cb2b7108c9a349d793ae0e2aca5c68b02e619c2b6cc35b059209bc1f996d907154f0e21c9654930b0d2c9e147b988721ee4b2a872526751ee621c869d2d5a28bc44445e986961e3c3dc853f265515b63fb85c30c6225842f443118ada22644c283110852367421499771955643eb4e93251acd62966a98d4f101a4f4ab3cc41d329526162b68899130950f62239390930b2614b3c85c5062210a42b6881510ba1fdca1e8687314a643ccad86c532f22cd45988c2f07b60d6c5f789610eea2744b2d5979862210a4cbbc44532e70d2c237595b8852359c6168cd332b610cc21c94951741656e1ad989f02f22e84125844727496296188943d0d0e19cc4c296790b8a10a43fb8365101e4f4c1cb839519ae046c131990f314a359aa1ec9852cf2171418884290ada1fdcb4e93251ace2cd4598943d185e0f6c5f798f78eea21f2b2dd55d06860b2c66b83090eb663da1edc40507b550f621493252d3a359c2e283652fbe203ca1e8cd7072e276424b86750236267c2f649858ada22644c2843306221a14214969d264a359c43e887b0e9e1dd44078bef30fe30baa1ec429264a5a746b383652fbe203c1e88cd70e9e63dc1ca4b2d859227524c2c56d11320c4434284292d3a4c946b38985185e0d6c43d887d0fb21cec3a787750cde2fbca27817305921014c1683f2930b1a1421493252d3a50f41b2880f165a0f444c2873b072a06349af866f0fc2596a1e8c42f07a165563ab875517a9643ea638310b1ff28244dd8654acf315b4b3c98df9132354ac62c0cb0f3662a69dd874b066159e6188856d088a59e2c53c75b2b2e098c89687b4b0ff0d6c202965504de60b2b3cc429268e353c3b395ad185259e4c158be7306f0d44237567988722e7ca4ac24b27491c4e42e871292771d9cad647138d8e1e0cb3443db86b60b2440a885d0d8a1d7413789630fa25164493893b197252ac17883870e261c4406d83db285d4ed69a38d6ca71b1d5427f85c530d2629cc548173318915b6188856d088e092c21484708adb11142b6537f88525252992c76710f94bdea5f8cdc8adb33d418884290ada36746584f218852203c4068c351ada1d7413793b3265a337433983b68adb33d45d5831108521fdc43092f71af63c84342969d1ada1b142b68d450b8620644c28c3506b625844e887f5292a33724c2c4290d0a5a741b2880f32b60e5c1ca98ff26be0f222b6ccf506222eac97b8f21165a30d46bd8685263a341c3c084292d3a35b43a8870b0d8a21845a48b4d26fe1a2c9928cdd09f61fd42cc89d113ba2614457887d271a15b4162873501720cd2992c35b08521a14b4e8d6d331655749928bf502e6101465c83f325734cd44e84b2d8b9620ec3428365101e2cb2790ccf506222eac43084290fee20f46ac85c502f24ed431e8d450d7a18c440c869125723c8496983e713f222b4c36865719ba19cca4a53b599ea2eac6ac831125ee35ec41d9837107605e42e28cf506224bdc6bd88610fee59e49da986d1aea3374bef998b2aba30d45fa835b080a5654cb95837975635642e287f71a0e61ccb3cc9c127d626f44f189bb10c24e34b2d8c3506b656546ba997917ea0b2420295a0acb70d941e5538d851a0a8cc6c8d74a5ef10a43b395ad268e21f461a8d6d0ce61a143438d5919ba05e43ad83b704c609bc5fa8351335607041834f1d8d0a3be6407842f10f5253eb3c87432f951dee4308ef73126282432e895318910c462228f1d129e0c442288cae88ab1e1c44443119e3a253c22a8d81113235e440a87f7107a1dec1888d430b86092ccd58bf30592063442e8b4716860d2c9e799a3334e336c6828c330ec613ec3c3835b2cd21b1cb028d728ef73c74433894f08aa360444c8d79102a21743fb883d175210e43bd8c3306b64bdc31e8d430b8618c434e8ef925a63bdc3608a090a26254cb2a983317e54bde4a7877b186611546c08f1d113235e440a92f6a66707ac80d52f786964e346c08ba908723414ca993330f0e22245f98a2f12a259523bdc94f08aa360444c877b1af13c76222894f1e3a661c6574f1d8fee253c22a8d81102a355c2e288991af21dec619959f06b6355c5d494a9087205e4c49865d0e521cb4a81477b8696669a22ac94f106a1124cb4888d111e4fbc6bc877b0f2e1a2c6b987051a0a1154c9c8d430b8618c4b2d4455929e3c74657841308a93c764a78d57106a1124446879727de35cccb48d790e0a))) (q (ReplayFast.packedGroup 6 0x28244db958e8e3b092ccd58473080653a44398bed17b21c74bb447b78d161aec5d1834b2ace523c4dd9465171115ae5cd8d3d2ab25f5a122c3110712175c3fb881b086a10dc5d58d811ab215ac3e4424384860164122456b8cee0d2c2b587b729d221cc5fa875f2aba33723dbc403049611ca2b5c34b0f1e19dc2e2835f10c228945118a1d1312559c50489b71aea1b1439687251ada1954c2a87650d1605cc3db8597049608dc05c80cb1a0e50d42b588372a31175e18885d710b2319c63a8c650b8618c467b8ec5913631c267bd3b127de1a2c3558c6f18ba1e14be48a1b18d9319e42c85d7086a319c4ae8ba898cf1fdc430835f086a319c44d895d1749319e9d893ef0d161aac3578ba317362e3c2e18aaf8f0a5da242cc3110712175c21b8d811a8a1f242e18437086a2eac1af881b0fee218442c8a2314121b146b68a1b8eca506242cc34b169a2d24125818d335611cc9e78bf50806337433d94e88baf0c442eb8c75086a10dc5d499091b01175ec9c87c906220fac21a84372b3e2eaa1d7c361062232bc628885b0bae286c65085c5155e1e2c9d888592fc21a2c1d78c9d2aea268c9d198f513da323c64385a9278d2abe5578cae9437216cc9c8c9d155e170c1888c5110361fdc9d893ef0d161aac3578ca9191e2e0c3c284b52ed255dc1d69847134d175e77d8cae8adb20dc37c438987d631d21b1c951115656ac1f6436186c220f41b18caf071218f464e85c30c62226c44a8cab19621e2c9d893ef0d161aac6548c8f0f0a12d4be492c7194e601c3b287b287130d8c657836132723bea1b1c361062220f443083630ada0e2463a8d811036175c31e8d4311324b2c6bc89531462319c34e8ba9049666ac50d99b317e5319e318831118ea206c430989311124b4c5d487870d5a341250dcd430d3a2ea4300c24b08e1175e1c4856d1b0222646bc86010bae2fca300c3890ada360444c8d79062231d440d8363059218046b98837230234143c38c6719b6286c2018421304230cc4aa83d91d8a66da50dccdb1b0234143c38a1b336e1b147698d6b080a1d94c0b88111865286e6c08d050f0e286a633c5cb0d06665ca9999570d1605cccd88ba88c0315b41c48d81062231d41b186c70f0618043418cdb18ce100c0db982126362554cdb8d0498cf15b41c48d81113235e4633999b2749319e1c48363062231d42b68d810c021a0c66d87830d8e22646bc881b1a0a66dc50dca3311125254ca946018f061b1c16485cb263a655c6828ba92af628cc51799b712a2336ca9683f4871315b41b1860107121f2641e889b2ac50e2644a8389217a2fd21c4c40907123b4c2108c3507b23b122ebc4253356092cccd995e8713206c43087f7107a0b2420483ed12a64fac49b8a09145253a42eb85d90bb61f24210838918691f2695292a1215a1dee27a96fc8c0315b418883ea8adb0d8c43083110fee4fbcc9c877b0ada31d46b98d4318ce170c50389a313be1f246bc87051436341435594d28adb20f4c9c863d27de1dec43087f70c02206c44d856d1ade34fc2e1863112c227444cc8cf717de1094952840710e230bc96885e70d06123466b953f29de359a67bc8610592102499e456d90c2180440d993927de518c9d887e10d161aac3578cf70ada42f6212983699ef20f431e877b10c21fdc164840907da25544a993eb259628245148d3d19ee53a43c2987b0bae176c66492a5217a06bca994601b2724fbc3bd83110fee31bc63288170b8618c450389a3113631c49d8868b0d56180425a8c5caa5b05cca9952cb8fee66d28c0c5cb0d4a4c6c0c696748adb20f431e886117c6624c5b6436386220d7c63a836332720fae44a8c7686c70c441af835b1806108441e863d18ca18c4952889b081221c41f58c71178a4604968436186c2328c1b1856d195e328442c8efb912a32c242cc5c5195e1fdc9f78ca9313256544d189bb10b22abe44d8caa90b31714bf093b1193a1a2cabb98f52fa915b61b1881b06c2328c3fb856d1aae17144fc8d81335a22645d48d79049666ac5f992cb155e54b43638efb1ae62164344552d8b8a28244a99821080611c2557cd57335a171455752cb9752092ccd58bf3059236046ab881b285a2abc325885907ea64fc6b94aaf9752092ccd58bf3155e30ccb2a895327d6282451b8ab38e4a2222557cba9049610849d249f98b8a206c3fb93ef1ae662644d189df14261f246bc870531b24d24a6988330d16350c3189575075221323e4d3ef1ae6206c41e97e12762350c31e868b0c62624c3008ba9096a1adc682456d90361fdc44d88950ada35ec6ac85c50cee4c0c2018409306e2fd22b6c81b0fee4fbc28285c50cee4c0c20184090ada2fbc6b7959512a626ecb638179174a092cabf456d8b8a1fdc40d867726061024203840327de5f849d8868b33521dec2b68bbf16ea092ccd5477b907a18f43638ef70c6234f22b6d3b10d16518c3f187d30cee17143fb89f9115a51f4c93856d0aeb046c1cb4505a7de206c3fb883d1aa63544bf093b10d8e18f469c868b0b8618c4c4989f9173e26a435b8601096a33ea1b1c36119460c443fb883d18ea31a462885c5113622546388c7727de5f84a3193b118de18f463288130d16565431889bb0ef664a40bc86b716f90d86188952d107a64541b1835f06c232bc5578ab30cee226c44a8cab1962) (q (ReplayFast.packedGroup 6 0xd842b584291036091421987f7191e268433992d50896284c5d54c8f877215aa3fac245089a0d842b587f50852268434298df1ab12686122843310f621f4407874f0eea2684647987f32922fd2647d941186926869a39977321d1fd621494bf048a10cc3fb879d19ee1d9c99298a5199a56b4339875b18525694c3f8be686c315ac21494bf268e329c64389a11942641c42f85c506c232ac44c87f5271a643465889d1049618c44db8b83193a6374a608c8e86c34d1c65386c5048a10cc3fb876727a656b43e98c0d06c2597465489d129dd26862b58429297e321c9a38ca7048a1a1467b887b10fa324465587d30e6a113c3fa888b325e2e0c4e8868b193a26849e2456b848a15ac968844d23014b561af885f02f24d9cc5096c6a303192440d82450fee1f248c0942d276a4b529e3c8fd04854ed61af85c51036091421987f7112a571466e84030812627c5fa817906a22eac9d9c24b08ed46063e4881b048a1fdc8c092d59b0266b42258ba8a303171412284330fee19dc44a95c508061024c918bf48ad70914226856aa2531aac2899871326d2ace1a88ab28ad74b441229129089615aa559c76b0d8a4904c5349a5a67a0fb22b5d2d50f920d7c430881b048a10cc3fb93b31b022ea48c0856b1a86268c4d285c30d3a28c45598a06a303286c66d8d6b230260fc5f951818d8a0d7c122843306220b249da8d05263646040b98d7307ea4ae4a7753b58f0e55eccdb8a32a7671fdc44a8bab19ba19ec3af937f307e2fd29bfc4092abe4cf69f08872a6571e24bc252f7969a22545a352d58f924b4e3b49418a5a309146578895089a32c285ec4250d0a63da2b5cba90ad6350a648cc9119611066cc693f687d724dc1c342458622091420c83eb18ea552463b8899217a31c2965d4990c5604ec32352a18d0a4c1a1f5c24507d63c862098d9087d70c441f58419848a104c20c4d3d80ce04b220cc2451b22091469e8415305e10641228d3d082a3c843ed93d31af6530c66e92a107fa4b1e39e8878a54310641228d3d082a05cc0cb8d5930d24ed2790c41917ea091469e841507f20fec39e8173032e35647908878883321741228d3d082a206c3fb84192542171444c982f268e4ecc85e8c2f1ace513c66b8359328942f620a90bc9a731a5c69c52a1848a34f420a8899265a1a146a990bd8ece0b549ea4419848a106469e4efb86a24ee269ec7c9048a0d2c209846e9a7355b432b4b35898a122a3e4c7c92fa2360251cc77f0f0e3402509c89917491416027804d04610eb63238626848b0eb41888245166a31dc5098c690b8a605463286310a0a31c42148efb30624d1c62b8673321a31b2509c3ad0622091459a8c7713f310a469e494f885221e21d6c245298e0eb2447d32b2f3e545a1d6c3ad06be206c59a85050fee20f44a7888f0c7a28e46b68d671a764fbc3188d652db6626496a89df142627e4c6c4a39911e253c2e283ad06be206c59a850510c209143fb86c5309a25844ef8a1313a228e49f78d391df710a434398309a7320f431e881b0fee34e438587f51992335431898d913f24b5251cc5c506be1fdc430881b0d8a25844e884291471223e4a7881b166a0eb43fb8efb1ada20ccc9a888f17421a2ccd44efb929e17141d6835f0fee218440d86c512c2274459a8505048a10a4c0a8a399af61fd497b49f9874621324a7c3ad06be206c59a850510c209143fb84291df6253c6ac8d4f30621b143438ccd0fea27444b098151471253e1228429075a2cd43429831129e10d43008baa929f2cd412284290d0a60c46b683ad06be206c43087f7129e27e485e8d4519ba170c92087f4a17b0914342937e929f09143428429166a0eb44a78d6d0ea221ec43e880f0eea30d4c3f8bf49df710a46bd8d531a7b1a14c184b358a0a0c4477d8899048a10a412293470a0a1fdc1d688151a7a354c2e2835f10c209146b386c512c2274459a8bef0eea596a59ac5c506be1fdc43088150d8a25844e88a0912fe254c59a8b310eba0f6cc108c2f2fbe335c24b954705d6540269ec505062234f477dc89918e115b62b684c986d24e84264819a9def172cac94ec58b2e14d269ec245298e141444c8d67075a10dc1228685085221f443d8775101e6524c158c2e9a73359c66b94ef1add33de34285d698cf0d44c534427884e60da51cc5c50b8634e24fcc83d0c7a1b1477b86311a75269e1a594768f6f59545ea45d788524c921d6c5d727de32a43db8cab302a32744fc94d30c62170c3be87050d8e0c44628881b0fee1a2c51c84b5191e5f5435595771942269c4d189e3309a0eb4c6c49f98bae4fbc65487b719561c14c0a8c9d0c6220f431e92d48f6f09142eb84292dcd1c763c787b48baf32c42828c908ad71a749e24505848a0ee63b3941886c30c44628835907b2206c3fb836107710ebe339995686c30a34a2e424586220d841d785d7048a141463a8ec5062231a43fb93b127de5f843458c6f18ca15ac35b8c5d0a0653e22b5cc650d1631a433b85c516fa1aec0bc8657069626eca4798fd18ae0f9c3de450586c20ebc12285d710c20d7c28289f91aad14161b083af0a0a10d412285d70ad64fbcc84889b29a6354c35b997a8ad7226c5d24505886a0d7c40d82450bae21843fb879d276214149f797e10d1617144fc86770ad61edc35b885906961c7242cca23143a) (ReplayFast.packedGroup 6 0x1fc43ec82e110e619ccc94867b1aaa3364983953304fa32b40b9818d17e22e9c21c89ee85c3202c2108d2b145e4e8c1c898f70eb2637c40787f110e20b846aa93f31a0666446aa8d2b145e4e8c518899b1466260434498a319b10b86c7b8871101610846958a3328b228acc6f83910fe264dc66c84972a8e0b845f8876b18cd0b8642d86c508120b849848cad29f2165c0cb8d0329f61e3439e87b2b26f202c59d8b3f31ee1f64a9c827d195a10245f845818e96160419a5935a982340ac94c6771a55649e3488d40b24b51f433b94eab23f20844445915831a54cac89c5c5092e19d42f64c2190ba1e1c27d89d512aa28cc61083ecad8313fc33a85c50eb6125c42e86c5316227b497c89bd137651644c089d513364d8c299852b0f0617b415a84e901ba057cb60565f892e597caa3533b90ba0d7c99d9382b21f111423758dfb1be202cab598f6b17b111cc5e590db26e3552c6fd8df320f1f4c9a4555790c20d7c09888272aad63de407880b1af963d637f92e2b1e705e4c3689bd28b22604be3427d8fb209f4a9958eb8cf64d8ca288872b18f1714c6358df901635fabe3c49726c61e9cbf14811889e5f1a1c8c80b102235a412288111a4909f63418421016a5484c1c84f304fa075c1c8812b27ae0c1a13ec421049e094413e4b9982f22e629a9c78f26a5518e2269462b1b3144c33858ad8fb61f4cc5658bd8496660ab38c6412ce15e9e02580492f4d105e3ed87d9082e065c1ff874b0ce14ef63b493bcb16b4f344a483dc85c70b8c29956c1ad821c62c58c9ed2cca551ac54c6832639629627884d0b143144c3558668b13f1094c8f589986a2664ac49c10f0136068ac3fc5132ae961ee34294daa90f201ca4355d3831a574ac07c44f29014e3e41788528c53201cc0744c5828a20ec35980cb08ba08e4c3d84c5053218a431287ed079918a60b8808109e213dc2c644c588ba1acc9c786293046131416b98b2b0f7032c3cd80f501e662a29d5c6b5275561c604280bcac8b05340a3882d2c8961a63b39863900e21dac24d363092e597ac23c5090b52153ac1bc8a711e205fac17c2d5031663aa9fac769308a1fac9fa93bc87d755a4205826f07d6288ac16c5c90d1a4f92c0dc68d0f794ca63b29329265521363458aae8be717cc426562b81f658aac0bc4ff13a91b8615486e0b0171faccb557e190be64f29dec8692779565e4009596afaf1394c7957d58ede62d2be8c86731614d4e4339352af630234bd84d3d903e34f2be4c8670fe954863419520aa8f2004aa357a7903a6612bb4c83332695cbe3b49924a6c720049b14cb98eba32e2ad8c82f2b61086e10d972eadb710941a18476ad8f092c9d256ad86865e9ab3ac7cb17f559b63808d8aacbb20c49a4565b8cf6638aabfc4252afd577615382928987113c35793b086ab1d9441b8789268a1ed43d986f906aa130c2db53a588964e92ae2c4f70b6d56ae3ba981a8e3f171433b885910e61c7c3908a0913764c3a96ac5c50cee4b52ad2c503059259a29bfc76126fd567e21494beab2b101460055938f16610aac7c2c108ed562e22793eeaa1b54342995577886a0fd2a9ec76d32251886210824f0c411066c4588670d0610621edc18d272e145c3a1874b0e76108435485cb30a2092c1a89703287254c422583db005d01e603c953caaeb032c99b556d889e602a96ac43525a94d763b5878d0a26172c352931b30a205cc0c6819107ea4e64162935caac703ecaee4c4992a24e8c62455598f062752a96c24b08961accc24551981b24bfaa7cc78730f553b6b36833c87131aa41c454998f1a562a624cc490cb9513e125818d03a14f1643082c90eae27529dac5c132c542f632e8731141d109e21393b490fb53b444445bb9dee1a4c2dd442791324f1485e887d278a4d1c431889906c2307469484050ece4f4c5ee87d7084e0d4416589850f1e60cc2258309295a658243ec899278a21f485ec80f29f121f644c887d06c234a243ed0bd10fa4f14a5f934706be4c9433983612716331460e8bdd1a4a347427f8427289e26e42258b96a89f0d444aa982d1302098c4fd912d014a14c4c2150bda78a0d7cc10934706c2307485e8d2490fb4f149a38899086e0d7c3428cf729f221f43ec87f10e761dd4337817307de254c49b949907b2513c1c354f986c25252a4cc361183952569e98d28a8cb239c09a545d8196112c1a1879b2b4d4fde9f58a3712ae22b42e4868f11121ca432e53e188960cb29e2c429276b0d849c6c8951a594b46b568a2ea30366dc4aa50bd84de1d74c164ef78f0e1a4c4444d3d8f0e1a644444c9d85960cba64cc73b19231d0c3da4ab38ed2261213ec1a504fa0202549c10930bd18861a5847689931b1424b98bc87b7061c0a082348713172c43388370fea1324310431182ce052a122c24508520e22122c31106c209141ed844d18ed0f6e1888361071252fc62b934718da324463485c510be2a4c54b82450fee205444c8c710ece56b4601843f18a20d6c1ed8ab31789324618883610712324463b934718da650c62b875b048a55246288433217a1a145e2887b101e61fc6014c9187120c441b0889919ee31c21c4c245089a0d841888388991f0f6464c4a139022618a2b6c6a910ce15b43fa49a18a2619a23fac6cf1ded0d861b0843f048915ae00e8d3c86c3091422687f50b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c27d890aa55710cccd24c6798ce48fe0c785e91959319e618818f195a319c9848d7d30625b9c9a393ef1aee35a46b886ff30564aac91f8bf1073a1dd4516920f0fa60e1444690c10e8a582a984cc67031e32b4618835b10c2101c3ff930917e20b24b2a895319ea4d24a688c73102620cc9ae83bd1a82355409896a2a6130d0c2374c67851a319c5f88f8785964e1a633cc3118ce063c656965512a610141ad8861305635a49a38d7d0ffe33d4639934910664d746a08d5529a21abcb388ba698cf3b14618934918ce65cc6bb4c67906235c43f0818f195a59549f58a2912a625542028ed306b621843be93c509f260ac6b493471afa1ffcab4935d0ce65a820c7c18f2a39195e0ee9014831f063c0cb8d548947411c0f18fa889174c24419992688b3406c8e181e32249064e80a81e32235063ea048cd926222fc432b8d7f2a9235f43b08443167e2cec0c5818f0326104c5d382d9005e142cc948f87014a34ac3fe84591862319c205876f2faa128c08e87d30fb2154c681848b0ae65d127c3c4132a9235f422193a926222fc49f492a7036a3e1aa4dc1a708d9502632b8d7f088655246be867908264ea4a4d9409254d526e32b8d7f0c92552428d8688a8134c445f893e98816116461846578cae1a5c0c58ba68caf104c21f931117e2195c6be87610326063c0b98b3f16760b6401794f30fb60d9c6188c6708161ffcbea94f119b1319e6b482d927524c445f88c310512102c13791fc8caf05cc9888bf1083a195cb4e8d6918ce52fc69598b119b1319eb4e8d6904de5f6232bc41d10be4ea49888bf1167a2ce4339868718ce195c66c89bd1a5625f43b193471ad2200424b98b105c2630cb604657936e28ac32c86570e521f1c44453898f0a4e229ead3ef1ae14ea69e78ba7275235fc21d998718e54ea69ea87e327514f5621982d529cd4f3e0c5951c9433140cc09478b8f1628629c3c79927d14d7641988311a825af46b8531188364c42997c441265d4c4621f82cf262235f43ba93d4a6230b3c1fe8d911afe55ac3b58351293611ca984c68b0d2a5d1468152fd8b8a34e2965c095005d319e33995991a552cb643398b8955f0634337486d88721a7c44446f786be216c3e8933b27d635fc1f685e990c210cc9f78c67255a35c43458ba70d8e1abcbb486b71aaa350468185030b921e1467a8c7306be2abc3f885e91afa21b43fd87ff10de35a461893e5296a26f45968bf08bd31e1425a88230b92140c3638861145a2fc416485e91212612c4f083b30ded17a65168bf10e9e1d743ab876310ee35a46bb85e919b1261e3c284b50d8e242498889e1130e59fcb4152ad886a3b1667a8c7298cf10cca68456d8ffe101c1ad8cd90ebe15b45e4c873172b19ec695456d886628742b68d7f087210dc5d38c730496668c68184fb0ebe2184ab599ab17e20b24c5b8b93ac0a35c22b6ca251312288c21999391a8215b45d386af2c4a35c4c7e8d2a8adb10ccc9c8d410f3210d4639996925fa35dc34586ab1a0613ec3c085990ad212c425a860f1ae10e261c493491afd0e2659f8b3b279e55aa0cfc0a7007e00f41cc419b814e20dcbe485cb071215b41b5836927421d0c0cf819b30ba4b2a509c519142526561b2943c901f11249804391a166179495640a7814e09141c84711892a1c4436d4391901e0e443e994631a51203e4ca880e93f717240bc865c901f203c69649959136029a4c8c36108122f22405c1ab08ed17be3b5981c8b8f153c0e5855287230e440538533848a34ba280c20d2f9913f664a842718c1105e20b8b950d1e2e4a20bc6970d3a344a1f3c2f101b60bb21c8c0a7048a203c6968895014d0b8e0da854e84fb14343419386814f641c40580a71afd047634a9924814f029c96998de814f0e44c7b875931be202c3f88d2b19b219ec24b8421014e0d4408e8873144a51644c0954704c627ec89680a51d8a5fd208ed8df014e1dac21098f7101634ac66c867b16722cf442d879d07221fc408e8d5509fe09f45d3869713da5b044de872b297909f640598df014e1dac1c898f710b634ac66c867b0842099ca2e8d0284cf13fc3c393f3297a26f208ed8df014e1dac21098f7101634ac66c867b04fa216c1c886c50fe21f6c3ec9965195a04745d395d307b6340c6a0878709f6207c2e18d3d297a0f9c4b1411d9016029c3ed9965195a637c1a8842119b234ac13e839131ee216c36287f118ce274408e990f18e5047699a843916762cfc410957b06be340c4b0935d0b863502053d8f7101634ac66c867b07221d643f88bf1014e21cc20495611959029e4058bf11a560e4466c849731ee19ec13e875910b6637c3ce86c50fb22894a2c89812a8e4d8c170826b05c614cc681872909fe3554ae98ba7014e10246568451082e31cc3459342814f202c1c886c531ee216c3ac8a251a56336433d849717e25164aa382e31a06637c3ce936313020b84135853309fe355427e850104ce098c511899b124e108459c8b3d0fe2047405385c702360e4a2e3c80b16722cf469587f10bde17b427585c32f8635040b28163333646ea08ec53505de13a407185a52812264445285c7023a17b2299c98113aa14ac299878309d2037438c89950b490b8e4c084fb05c653e2633c76b06a2107cc5342e18e620b8a13ec80b16762cfc6958a2f115625441c898f70eb2) (ReplayFast.packedGroup 6 0x2e9c29ad91b0f81118e69585351a82107c6be8267133e260c456846318e6265461888050d2a2fc43ab84292b3e092c9a38cd91ad219d4c36876d82e6631a34ac5351a82107c6be8a2d0fb650f2231c18f195a092c23182c917e2112cabf446388c635fc410818f195a0d7c3bf8d2b0b8a107c6be88610852567c9a38cd91ad213fc3aa86c5100259a232ec5c52a3d14d62318d7f0d1e099c456853519b227b46954535883e142eacf8d7c88c7107c6be818f195a2184285874f0eea1db43b3877317e235a46bb8cd905921b1427f865d1a061a546a085350b922e9cb4c846318e624241af8827141220046954695b26a197620f8d7d0a161dcc66c84ff0eda35a4362818f195a1dd45f882c90ece35dc39a8267115a1e04cdb895510de35049d58ba702f21a5432e87cf255a0fd2437c50b083e35f43b98cd904ce22b4c1686751a55216636299748a17107c6be850b17e221d4431885909fe140c66c96151a0521662858bf104ce22b40c78cad10b2340c442841f1afa099c456982d0ce656aa42cd4c10a6a2e545d345359a82172413388ad031e32b40bc99270cb9142e285841f1afa063c65682c92b5a30c41ad840510b214d44418d0310de254cad083ed25562e9a441c18f195a099c4568883110b3504c848ba730e634aa441c41f1afa099c456982d0ce6536a437c18f195a21843cb94c11a8217245048813104e22342248c7290b3107c6be84ff0f83567c66c4535883e35f413388ad0d8a1b1c3e58d691ae2541ca9286733221142e20f850b1af9118e3c0877d1a06118c6b8450bab5a30c44028d2a891702c42ab441f8f82107c33c9310883f122c5d387c1083e109429a850b1afd14d62278c668917063c65687c1083e30c4203835b04ce22b40bc8535143a4cd4ad089b907de1cc46bf84330916196229ac18f195a05e43e0841f1862101c3ff8267115a21cc390875f0ea6196466c8d770d2a14d23e0c18f195a21845f884090f82220c639835f10b234ac3fe85c529d24dfc5118ba72ace35c42278267115a20c4ab699192612350242cc88318e62fc442c8d770f821d840c78cad059222140bc864f0c9a2e9c22793d5031e32b41af88610d8e1df4412886f2cd122160c78cad110631cc5f888591aee1f043b084090592534c0c78cad06be0fcc4a9893f04ce26a447c88ad167a2ce434588851a061adc3588ba71a8210d42e488272aa204c49ec83bb0c0a081410482ad27f213740699440910b140c3c096750cb9220e5f88cf50f8121660c78cad059210243e0996918e60d7c42c83ed27d628a444194e91a55220e3e0818f195a65a4639835f10b20b2420483ed12a62184437935d2691216691f87c1b2521f023e1c7c31ded1f062f48d771afe063c6568267115a216450c8d030f8213fccc88cd88f831d8420482c90cb619643e087cf110e269242cc5e91aee35fc3b0818f195a1024164886102f22e9c12593a5084230c41ad87ff2ad226945128883110e221442c87cb0ca6275229ad98f1a05107e13388ad031e32b420f8ba72aba05e466c84ff0cf214d432c86971afd107e20f9311aaba336220fc24b083e14d42f493a51aed4c26c168d028a6b14d45d3867904ce22b45ca8d03305a64246a04b95889e669229ac267115a063c656991b1a5514b629a87210a5914c6ab583510ed61ffc0c78cad080e0d6c1338983084a648c66c875f172a26941628731061a02942988984972b1094ab599230bdf2e5466c450baad61dac1338983084a648c2f7898519b202942cb875f0cf2636a130cb3f16761234a9f8d69092e33643bb80b50aae09842854f1d891a125ca9f8d6899234f2c12443af875e0f6e78e8d7c875f340c1b28c73174e35fcabd8a2f12a20dac1b487eb10ce063c6568b3f0e5e55ac5f8876b083e6574c19419b875e1aa42e5818f195a2cfc59d992b031a336469595d3272e1d7c3fe8d030e8e21cc5128a1d266a324461880a703364e846b88b2d0d8e1e1441999b71afe2fc41ed956a99230634354992b031e32b42b6965517e264246bf8c912ad52f263fe8d2a93cb17a450d8d7692172894a2c8cb88e5f1024c1045e9912e35fa133c18f195a2f241338d7d2ad635fc2f4840917e2100c1a1844d08dd17a61338d7d179255ac6bf85e917e20b2c2269387051a1cbc5e48d7713ca4d249f787d3102635c47c0939b2c6235a22f4c9572612063c65682c907da1cbc63998210bd11cbe5e482671afa33d4ab58d7e84cf4c446bf9309179235dc4ec818f195a218448582c50e5e1cc41648bf1085a1dd421895ab186234aca5f93470ce61a144028cd91ad23554c37826726c617144b18d030dfe207c6b893451a81242e5e48d77262235fc3bf89d9031e32b443084292b3e4d1c66c8d2b1ad21d543629547121613fc6aa86852b565f641378bf0a6232f246bb89d90852567c9a38cd91a5635a49b186ff26214c260c78cad06be31cc9848cf51afd4c260c78cad06b630c4053835717922764ab58d7d2b5a5f7c211876d19b20e546b482632a8e34aa2f4c5e91afd2f265e492d319b12f265e48d032752063c656983f17e20b241a588610ec613ec984890b1ad21b1c9958d70a7531e1c3c28d7f262359746b84bc9831e32b4c1f8bf10696289ca478cd90ec650643b287671ad235f43fd8409179132461a8876b0b96324433853098d8a)) (q (ReplayFast.packedGroup 6 0x60f45f842d18842029c2f48d77083e355405d8d2b0ffa1a0c66c867304ce267c1b28397023617b42468497332a35a2102c5e91aee107c6aa80bb1a5619cc0cd8ba708c6219c0c78cad167e2cec0b98191032a0812130c41f1aaa02ec695867303362e9c231818f05a232b2104c41f1aaa02ec695867303362e9c231818f195a08246bf82611a821a6c68182d1a25264340db81b10fa61f8c41a8c7331c6101c1cb8c3084c31a2c10494d51afd0826345841f1aaa02ec695867303362e9c2318867031e32b459f8b3b11021a7434f85e91a82340c6bb85cb0a264c6cc288173032208169cc949330662fc205dc41f1aaa09840c8817303362e9c231826711f2063c6568b3d16720b445f889ef12a624fc05d8c3106b6124c67a8799071231ccc978d031a82053c34d8131104e0eec102820907ae0f5406994412692113426b84b31062134c89a449384c205cc0c78cad03362e9c23182d117e227bc9f580bb18621ffc1ad8a3712a624fc4aa94590ec2107c6aa826711f22cf459c8d7f2ad60d2c2988c732af62084681931d291e350466c81310d3a4c7c1dd820901a605841ea8a1b288235a424993168a630d2c222846188de0f6e0d484748677207444440bb84c205cc0c78cad03362e9c23182d117e227bc9f58a3712a624fc204841f1aaa064405d85e91aee10841a5990f084235fc0cd8ba708c6107c6aa826711f2063c6568b3d167231cc310835f2af620840a38d03263a350409893d90d3a4c7c1dd80a10412034c0b082ad288102ee1308173031e32b40cd8ba708c60b445f889ef12a624fc204841f1aaa064413388f9167a2ce467a879918e664bc1af8d41029e04c441393d907760ab41c48d030d36082410280bb02c2510421080a085a32cec59f841f1aaa09840c881952732219c1688c3107b60cecc198d770bd20e26c5087e132190cee6818b3b167e107c6aa8261032206549cc819b174e219caae842b19b20f6cc198d770b6a17a42cc97cb19ea35043208c73026244ac438914684c3107c6aa8b3f1676098419d8c31014e0e241edc42b014e146428b873b068654c4b27802e8677107c6aa82610a1a1ffc1688bf107b634aa168c19b174e118c2308379084a1134633426183362e9c231841f1aaa099c4d4818f195a2cfc59d866d0cde1a2c2e085d30b9634ac6a0833b17e214c4639814f0262209c30282611862101c23098e3225219ec6818cd9096a1ddc6b8879105a1098620f8d551a56174caae842b296a3364130943b0cf64502298c33b17e2107c6aa866f1a561ff42e987ed0b821f64133899f0a6230c4aae842b19b2098433d85750bd914c619d8bf103362e9c2318cf508c314c46bf433b883e35543378d2b0ffa172c2e087d903362e9c23182dd07120cec618846118e5118e0c78cad08724ab46bf44619a82063c656835b10c259544a9989d17250f6e0c78cad06b61d8420482c9083e355466c856d0cf6269219dcd41031e32b41c48c3106b62f245f884090592066c5d3841f1aaa10d49f3813126fe209c4a9893f07760f5c1ea833b2a6617ba19dc18f195a0b242048ba727ce255449389531a8204c421a839f0ec2107c6aa8861167a2ce42e085d30bae6274695863d029e1b147138e2f1c6e35c46b4846508ce18bc9948e211c2e510419d8d7687132f245f88761031e32b420482c903362e9c20f8d5504ce26a459f84631a820e242e087e11a56118429a83db0cda5ccc34586f718e604c49bf88270bae180c71385e1037637ca37bc445260114d6230819b17e2063c6568409174e0b243b0846307121f843f685c11a822f2420f8d551ad214d4362850d2e66175c639842133160e522ebc18f195a102416486f688c3066c5f8818f195a10245d382c90ec2118c1c485c11a822f242308d690d8a175c63986f7904e1bda2ebcbf10336063c6568409174e0b243b08463071211843f087ed084207441ca9841331514d66b48d2b031e32b42048cd92876125c33d8421255d118e20f8d55031e32b459f8b3b0b964c740c295330cde340c34586a719b2145c28c8d7f0b3e10e4be48c210d8e35c2230cbc917e2066c0c78cad08120e2420f8d550ba617046a0818f195a1024164819b174e279467a8c73029e04c441386f70842389a1edc5d10ba61cec5094389883e35549ed818f195a0b245d38b3f167654cc335866f19b2144c28b85191a061b042cf9659269e31cc6b893e70d8e1e148c0419b83360e245e48d7c8713107c6aa818d08c5066e20f8d55033630c41ed8389033630c42f48d77049610849d24389883e25746aa419b9a56107c6aa818d08c635f40c78cad080e066c6a0846132b214d42eb8d030fc210945f888111afe1abc1c4856c8d5f595434ad3191a79118620f8d55031e32b4203819b1a820d6c0c686730d0615b49a098e31afe118463945d7883e35540c684631afa063c6568407033635042e1824b06b6656468184710866113c6bf881f25a234f229ac41f1aaa063c6568407033635041ad818d2a6619ac66c856d0d5e19ec9a08d7e88c71a14c3d84290e7663bc43d441f84ce267c4c188ad083e35f469584631aee24ec61888050a6a2e9c2eb84292b3e092c9a38cd91ad261b43ad876c8baf118c6bb841f1afa19cc2eb4535883e35f46958267115a063c29a8cac88c734ac20f8d7d04ce22b40c78cad08c6) (q (ReplayFast.packedGroup 6 0x2fc436686d30da205cc0da97132d36529c4ca84071b1e33c46b183b11a6d265665b8c8d194a0ec464d49918fd6548c249ce2f197e565462740c993521fac3eb839517f21b4c36687d70fd60e544ca828500f601fc4f2899117e21b3c3eb87eb072a3e041cb819f0fbe1cfc3f487490da235f4b279399065e4ecc06484d3170e133c6c68131193e21442494d8d9c3e38f43788e3293231f5c3f58395132a27945f886cf1f020e5c0cf873f0e9236344c881092732026c1974d8d8fae1fac1ca89e52765348e39f874927c126464ca87eb0fae0e5c5f8873709a626445b8840910f22eda4c8cbf10d9e1f5c3f583951f02357c36986cd132a0a1403f87e902f2264469197df2a66358a691cbf10d9e1f5c3f583951f02357c0bc8397033e1f7c3668d2306c240d44288d8c9a471cdc3eb8d371a461a1443f50359abe05e439b87d7206a21e46b150358d9a1b4425487df0fd21fac3eb8b39031e40d40de86851b2a33c40ed84971c6126461f28bf10fbe1f5c2048851132126563a48737068626541864d5f9c8638541d48e46932b1fac0cf87d713292fe65f886cf1f021cfc3a486cd0da601a4026828516bf0d0c1974b5dad7639724d4c6cf195a36645f887eb0fae26a47618ed508962d745af839730162ece269918096bf1b3c5fc86cd1b0e1b4c144946918892d763678bb31d861faca918ca916ba2d7c5f8873f0e921b3439b86d30da21f5c1a18309061a3e0474c832f0752575c0498e29005e134c08783971c960a1c0bc807b1abe4c6c0a649a98d9e1faca918ca916ba2d7c3a487370fae10242038bf9188a0d0c4d451819c520ea474c5135ae3e384a6cad1351cd9286650c86cd0d9e02ecb368d94a26b39743788e76a25313942758f04a06b1b3c36884d10d4a133a78ecf010db23a1a70bcdc11b8e178c6d44d8b833261120cecc211ced06660cc819d2731312e4008e16967f2cfc75c49b99b1626e46254d7d8e921fac6be4bff9d8a2fd25f0cbf118ed26465ff8bd113222f82765c92905e13b1665c92b92ca9279636686d313c939e66e085271e0538dea0e95a29c5f510c2058409181d38866de8ed90a4a3b8270bc75931d537ce6d78e5f05ce396a6cbce151ba6078c71f4d7dae860ffa5f8cbf1069635f26c9c2b3056e39ea6bfc445280535f66818bf09aef1f7c6b8c7d710a135a674a86f11d95355614c82c29a831b3c368861509a134ae73c86d91d39340e39f87370f6930c63ef87eb079a0c5caea4c21adaa396a600c1b9034a52ca5f8c7d71af630c436686d318420de47688bf110ea0a24748837d08523bc25f8ced118420de45f887df0fd61b3422283cb073a3a44600837d084a3bc2610cc21085230845f88cd98842313a610c7d7184232b639b99309803363c1378c0098e70e04b1d4c678fd61f5ca294c4d806e0acca20448b8e8e1cdc2454c31a8b62862610d45b0f212fc65f8886b0f212fc63eb945a96731b4c3688b3897931df43c08d0c974f0d6c203838697270d6c4b04b3f9bfe178c7584b3d8e6e1f5c0df81c110fd2cee0e0854e94331b3c50c4b39ad364f6a50cca190e161bfc6cb4a198d9a1b3cc2b8d8c94271f7c3f5831d06320f2a17cc6cd0da60be44f2c2c1050926e61378bfc93530c344cad64f015e4e624aec7df0fae2154b6480ba91f3043cb8c48ab888a11d2442c079110713dc2de486f8a6602ea408cc4d187e1c0462247458e7a1d143da47f581b21f060ad823e8f231f246bf47758f9202ea3b6c24527191bf627b94048def13bc04046a7848a02ea2e9c7d30fb2174a338d2f1206a1584976462f8b965a1a310c78d00a6013428493d08c071e4441886fc8bdf13c427b858a8bd34eec1409574899b13c4b498615005613322ebcd3f0d1e354a2e9c04f00a618aa2bacaef15da00ba2b6d4e5017d14d602985cb10ce1fbc3fa86d1273201cc2674531810a635a285c5270aca576a269c1072add12ce02997b28927051c1d64463843e5cc2217d2af216a178c95b42ed945e254451889371466249ca2c875d05920d6c202880304de32e49c182ed070e0f9c1c586df09ca0ae4a44441f886e638a1d7c4351b250d560ee902485a31a3c2e493f718920fd4517872b11110a0627784d084cf4c644f7426186b61ffc4d24209903e1a74444420590464e220cdc0a710ce1d1c28c9900831f219cc8186708177107c6aa818f195a066c5d38463017635f434295ab2a0e2fc46b4875d040a3364104965504de2554a2c95971a55082620f8d55017635f43428c31085e5f62102c50b0177107c6aa82611a8202ec289931b2982081205dc2611a82082420f8d5501761a0c0cd8ba71a06099c6bf85e91aee0a0436286c71ad20d546b8428199b21d7c231818f195a50643b58bf1059210246104267883e35541308d410d4e5352130c41f1aaa02ec3418cd91a5619cc0cd8ba708c6063c65682611a060a04168840704ce30c2168c18f195a638c76242678ebe099c4c1818f195a10245f88f1d2fba63242cb95931aed0a0668184fb0b861d7c3fe841f1aaa063c656886104ce267c6bf85e91a7a1e1c6bb8a33145e22ac4398403080e10246188bf1075e1daca5e82811ad1098605d8d2b0b8619cc0cd8ba708c6063c65682611afe0b44618838986b6511a168c5e91aee1e3405d8d2b0ffa19cc0cd8ba7031e32b41688c7326fe) (ReplayFast.packedGroup 6 0x3847588de51b8239ac0df95bb16763b6474282dd2b793006070824897f303841204bf18be21b3c36885f90bfe3c14c528f00951f012415788b0951308540a646f7943231ea001c2ad051a012436686d3189e00f46568bf917e230046228e6b01e605b454786f715120f7c71889431292237c48b8291000609549e68e85058256ec6e080d11bca01344d486fd0102393478284ef300a3c02622c28d189e2fe46008bf1195a0ab402486cd0da60f844a18949122e0a440018255279a3a1406c95bb1b811bde6278167009e0a345fc8c0117e200f415680f3151e2a241ef89431e16245c148829704aa1bc47428f0105821bda600cbf10fbe1fac39b87d702c239ac0de8f0710ee11ac2348ed9079621c46bb8c8297f332b4627803d055a01243a387490d9a1b4c1cf83a9074638c4779804f020e134c9cc8c0103b208a410f80a31cd6379472695bb02c22fe4b9096f51b352a2678187eb0d9a1b4c3eb8a8906f2311407080dd1cd63704add934c995b0a343ef86cd0d9e1f5c5f88d611c6257541d48f0b10a231ec3818c7c989f326c62783a91c6232b46b0cd231e1532b664d8c4f07463bcc6568e6b17f2381c742838102ba5bbc1568049279a25246afcbf107c52fe60698bf89a47135c89484df19b335047804cad9936313c7038e85070205741568c0101f22fc4bd2812299371fac3eb82f9072e5742627ce0702ba0ab4742825507020a4448b8bff92860f72544c2ad2ba23a1412a8291122e250c5ff8e6b151e2a24703815d07b92a26ae88e8517fe39ac54782ad04aa0a4448b8943051a2a2462787df0fd6134c23483ca951357445ff8e6b1936041c1088a88993757447428bff1cd62a3c15682550522245c4a18c4f9c62055c1ee4bff9e0603840b08e8504aa5bd415680490522245cb7988a8951f0de4ae88e8507022ffa544cf030e8e1cdc0dc81bd151237042aa8f072e2e149c5474c45855a01241ef89431292245c1488003184b5bcc9e64c01873e0ea41d18e311de605a4109814697ff0df470381bb1db12fe618e8de496771d1c39b8b3b2b952fc64238f0a97c3379404280d903b25fac0b081d926d12f0604286cf0da25d5cbc38f030ab6159cbed8f0096f30ab41d4829096e306249cc4b5d910e0322545c0d301be376a544c03d1801286638080ba934b28640ed81dd1ba1204671181071bfd03265f080c915120a3440889a4951303242198bf115162a2436d948c951720447534a898d9a03245f08bc117f22a242198bf117fe2de45458c2516ba2dc2612cbf1019210cc5448a8b0e921cdc6124bff81922a242198bf10e921cdc5458bff184b0d0c212830897ff2fc4064843315122f045f084351516303c3668bf916ba2f425fcccb7086a2ec25e0c0c908661d243f594e6976f1cfc3a48bb5809a014419a4a8b8e7e1d243678f812ba20cb2544ca8b0e7e2ecc3ef8a8895170324219834308422a2a5d9c7d70e6e253a5aec26f10223a42545c73f0e921fac3eb980b072a279419649a59da20e8c75340c981922f8236dc6cf0da60afc15241998332014436d499596ba398a36dc73f0e92115ca0381998fd6362a064c0c908960662064c0c90333204477f40c9819226540cc885b08061b34367843f10222a2c2108c0f1782311461f8b7906be1d8416487fb2abe26944aa895328b2559c36d85d918492a2e21280c8833326540cc8cd90191286670c81ef1ba926564ca8a1895131cdc3eb88510f6a1e4250cc37901921f7c36686d30fae104c2128cb705122f441378e7d07b2214465e49a9807a1b4c368809b021200ba4cac8110d9a03242128bff1ad920463ef87370fae50644288a1887af0d7c1d8c2c91349066621480c99352032476a8ec307620f5c0cc947b1af906665f881991d860ec45448d7c83331fac3a483ff1d860ec436787d7033e0e541cb81991f022eca1ebcec307622fc43f587d7102238a41eb819f072e134c08381d9042608a49cc8e671bc2020c0b0892b81a65fb21ebc3d7186920461eb8ec317e21f7c3f586cd0d9e1f5c1d48e991f020e54778885110210f5e76183b117e21b3c36983d507ae2a2c74c82a5064e0c5c7c0807b1bc23ab474097111de22654714892b1c965a9c6de8b8785ce0214b37492b8d9a02340f7892b0dfe112c5d84995820e2652545cec307b20f5c1bc8bf10d9a1b4c1d48e291516265403d8167050e3812545c3791d861f7c36686cf0da61b443eb8107021e381472582871de201fc3788edd099e13446a08141263621545da8d6102f232f24cac14703b2087c10982291c96399c6f080d313236354b9044a991fa08fa1d8c04f00a24602064c6cd01920ec400e806722b62a2c0969710876303244d4882517e21cfc3a487eb0d9a1cdc36786d30da232b44c897032dc6548c1a1830904c63e04143832f1a4601fc03d80932bae00bc1d88c3f189e303c5bc87fb132a5a6c254499596f22fc43a387e9132a071c269866f1abe05e461549958d9a30fc3fd8b7917e21fa43f58119029a4c6c254cc2b25aa30921d8c0a50e6e1d24b818bf10fd21fac36686d1016a12a41d88995080e32dc6468759176e04640a6931b170d2ede3668cb7014a1d1c3f481c70cde2e1e64d965f194926565f886cd1b1e32fc5db899509a640d469b4995976e2fc43f487eb0232053498d8d6302f237dc1bf8e468763)))) (q (q (ReplayFast.packedGroup 6 0x381c0dd81af038a39ac7268dc101b25cda5f0c22714252f06ae48d72976f2cec05d40a38006381c051816f1781028e0018e07014661047188227007a3c145db8b3927b6014c0d28f011cd617ec5bc8b9a9783000c70380a3308238c4113803d17822ce4035863e9783000c70380a3308238c41138f070e8e1cdc3eb863f09ee153c43b942c976f000c70380a3308238c41138f070e8e1cdc3eb8bb71cd62eee0dc81bb17e12ede0018e070146610471882271e0a3c1c00387370d9e2de45cb8b9f173619d42fd8b89142a3c02113c0031c0e06c411347118006381c01e86d30da22ce4b4d8227837a39347358b790e21028e00380031c0e00f43a387e90e921cdc3eb8227009e059c083973f04564e6405180b1038e0714783866f17c1089e718822717763932113c0070006381c01e81090312089c5db939897772f040018e070e8e1cdc3eb8bbb037a06e40dd8f0717e3155c5f0c87f28592eee0b98bc103b2001c0018e070e8e1d243f587370fae39ac3888f0717c2071476c83ff10fe2fc45dd854f28593096026958897775cdc0aa80070006381c36798071e020904bc889010bf6251c7828bbb107a3b243fbc39f02aa1b3c1d487f71d3a0f8c7c0837d1d092fc636780e101be034c7818eb11bca601c1178f011de60c6478583e91d3a1bc46544be19cd6001c6e080d92e6e3b241d28be1045e3bca388c1550e212f060ec80031c0e19240c68e4d27b6040c0e481bd038e3b647358dc101b209c4aec4bbd89ee5bf25ddc16f2ee92de60018e0703b6078c72689311bc92cee36686cf2db92a3e0839398923b055c1d48b7907c224744a44a138e6e5a92003cf09000e3c1c5098e4d0c961d1c3f486690d9a1cdc3698a8f10ea0f4459d4a8f8e8e1cdc0038a8f0aae3c1c3f4866928592cee1448e851a9e30a41378be6951f3c240038f071426393432587470fd219a40018e070e6e1f5c0e28ed910fe21c46ab4a138006381c50981ad1b81284e0018e071262379478481a51cd607ac5e088c9278d26a60aa8240926301344d442818d9e1b4414040078006381c00381bd1cd5001e00381611d91236ea0e96fe800f3c240038e4d03c21c460018e070392071c76c8dc12dd209c616e82eb05d23a144f28eb0801f18cc1228636800f000c0d88e068007000c764811b056e0acc7588c9b1d09000e3888f031d9205740018e3101f6003c6e0827102462364003891301c62cec7588e9d060330c436d42719d921b34369837907020dfc7428ed906020a22007c0031c6203ec02387111e063b240ae811b006a1b3436980dd000e048c1bc83811d0a326c1448eb11e165bcc5094007808e3b240ae8035184a2362001c7111e063b240ae8035009e236c49888d90006001c6f28045116250744878a8f1d0a0e04b9d81231c9a03e4007827117723704bdc82eb1cf2311476c4bb98da61b4401d92ca951f1c447818003006a236c764815d000e379402288b1283a24c446c804f02361fac36986d10fae00fc5478379072e048c07c80fd005e393404a8dc1189e5ee2547c11b19363ac40228ec902ba00d436686d305123c2c509c2dd2dd9001e3888f03000624c446c88db009e3b240ae80350d9a1b4c5098eb1000e3a1401f88f91c9a03f4091837906fe0e741448ed91d3a3c2c16e8301151e3704a0e8a50800f24c446c8a131d621c44781800311b6013c764815d006a0e04b9d81231c9a001c00788f9116200ec4878dc105ce09c2509c04f1d92057408d8c9b1d0a0e04b9d81231c9a03e447c821d00de284c0a340039d92038c06b8eb11bca000c5dc49318e223c0c489893101c6035c59d8eb11bca2ee618c8e9c94fb212c05d4931806a1c4478188db1d9205749e680491d3a001c76486cd12620e74742838114f924c608d87eb0d9e1f5c1bc83992c760e7c7c048db89ae139c26d8cd91e091c463888e4d01fa3b240ae893106f2048c46d894b02361fac3eb8399072e1fdc367963b073e3e0474e8ce51de62ee42338e6a97731c4472680fd1d9224c41bc811b0fd61f5c1cc815d0246235447f8c9b28963ac2498c7111c9a03f4764815d1262048c46d894b0fee357a528c08701b602a2498c7111c9a3b243fb815d023600d43ef87e90fd61f9436686cf0da61b443eb838106fe3a1476c803f19360a1c8ad8289073a0c04758807f1e160b7474e8dc101b60124b7f88c1116a58246918f012dae52da388cec90e2239ac498837f03523b62498c7111cd6046c3a387eb0e6e1b4c36887d7126237046b08e8507322fc476c96e305d6294452781ab2d363c1c2ab8bbd177619d45dc4d618e2239ac498811b0e921b3439b86d31936358414481a9061935863f5811b0fae0e5c5f8c7111ac124c638881a71cd51c46764815d02361c4406f80d901a63ac46e08de5193600ec0d9804d2ffa23e4b888f091c622fc40f395628fef0aec78547119d9205741248ec902ba046c6d186c31202240c4a3893101fe3a1464d8eb1056e1c441bc8d5e8e233b2408d8c9b1d620adc36686d305120b7419e40ff9202251c47f890f11aa057401a82b307025b8409183e307ba001c007810101fe206c3fb88b504e209cc4b0875d13a21c426b1c55b096d35860d48e6a995b149c0564c83870a048a63dc7470e6e0bf40e5854f2b95313e73c8c45836e3c1a59dcf030d9a1b4c07180d701ba) (q (ReplayFast.packedGroup 6 0x17400186cd0bca049446988d912e225ac5ae8d1f1a6219e424f4b5d8006123478e974f1a552a2e71e8e911d3e384c7788f1303ce17fc501c3852ac521d6094804d0076024c9cc818727b91fde001848d1e3a1bc46954141809a00ec049939902520c6436986cd2b7601543ef87eb0fee21d49ee831d14062f2c17e8a8b2d8a0504c858e8f16ba3a0a545c0f900061d1c3f487eb0d9e385408c8e1d1c3e38cc6c681c704aa11ecb198ca90cde2a2c48c42fd8d9e1b44bed414180062f2c36c809310ea04a49ee804d00764e6418c87df0fd21fac36686cf0fae2a3cb628141031e642c14080c905fa38446fe8cb31c110bf604993dd0fbe642c06487eb0fae1fa40c780030db20764026803b273203e418c86cd0d9e325c1c282fd1dda3a6476e8cb399f21bc46ad42fd80061b64026803b01264e6407c831900b2017406781cb05fa02dc28d8cb312da25bc48f88dd024a17947518f0f04aa58ca659c003093e126c2f2847b1e1d325e02c805b0d9a048c46988d911d6244cb9682731c863a940058cf903012f2e094809310ea0c749ee87f70fbe38f477f96c532162d7479448758fee013401d8093273203e409486d30d9a56ec3ef873f0ab615ec2bb887517960c744498b5d1dfd2f2e36981290d9a56ec049804d00764e6407c87f70ab615ec2bb8875192e07845e54c978632000c7218e411c9e5d3c12a8979123e58ca5e5c6d302521b34add855b0af615dc3f587df0632016c001848d0e7e1d24367831d1126100406580c9179634ac36c8f1d2e9e3a0c37889791952247c21b829697971b345d04a8b800600e436686cf04aa1b64451817d1ab521d63f587d70fbe1fa40c781290632015400180390e921b343678ea51d1e395471d8f111e52095443a847b0db21bc4ba78bad1ab625cc11488a3080205f4659487583be0c7477e47f78fee07640ed81e72bae15ec72a4417882e04d2408c47b096d1fde0948093009a00ec9cc831d0d4203e4094831900b204cc3fb83b307523b1a3fbce9b074a3a52350c8df278d0f46097805900ba000c2ad857b0aee0f44787813508f6105e4728977096d04a606f80e10fd21fac5458e691d6e0134049803b2732204409781291d7606d40e381188253037c5458e6901c23adc4088417009a00ec049939901f2016400181290bca37fcb538e450fee156c2bd85771d7a3acc32585ff0d4204d23fbc0df01c23adc00181290bbe3ae427b85e51bfe05bc7348a8b009a204420b803b01264e6407c95d710ea3af411786471d5e20f475f87f71d5104a606f8e691516038475b88110252105e0ec81e72bae15ec75e41298ce62044097804d0076024c9cc80f90e7e1fa43a487eb082e21d475e97fd045e391408c84011d5e0cb43a486cd0e6e07140948ead073a0fa473d83091816325c1378bca90eb090c47e88df2da617c42ff82811d65105e01d804d0fbe1fa4aeb8b390af615dcac38ebd0c56105c0644811809a00ec04993991022388c11396c51c8a3af40f088750132235447f824290eb388c11387eb0fae1f7c3f496c5031e013401d80932732204400185e51d76151cae588750d113a7e72c8df12ffa3ca274ecde72d7e37ba749c0d9013254d4bcb4e8589be4f3273ec31d1de939e636686d31d2656eca334a8f809e2a3a056d4ed015939ae6c982b11cf9231e12488c7067939a606f80d91b692cee3ef87d71676213c05d4e4d81761ecc44687c89c97012c0248e9e9c8f34a4718c89b1a59381e0b08ece9bef0384b874c479a4e1c046924c41848a307261ccf232e3a3c4a50cc6cf1872311c50c870b188137967348e5b0632397412a80f91bf21fa43f58e1902320ecc0d9962f1cce234c6414dc18fbe1f5c73b8e6310a2211c05d4da38f4e5ac2001c003304a25726cdc89718e9311e3678c471871363e10898409b170134a004d618fbe1cfc234888c9abf0aac174966e9a473c6c2b08f1299cb10dc064442b88560a1266cc3a92c75333e2ad94309917370c2b38dca96e3061c5b84c4f82a658aa471c64b0bfe238a622c1f508d236fa5f0c40910e52e2e42480ba8fef0e94bc643d19e4a3c3c2ff8e3884e305a4bc54227809e043c5dc40a3abbe02a2003cccf191605e45c540038006381c00380a30be21fdc78282270c3a3c0426e83d1036207240de81c71c9a3b647358dc102c609c4b8088c10e2326bc00743d18006381c113810702ce028c3fb8bf1007a3c1c59c83d0844f028c3fb8bf10fbe1d1c3f487370fae38c431382270e223c1c5f0887f285a153c9ad96cc97c31fdc1138f070006381c0518bf10e222eec73585f1035e07145f08e4c97e31f7c3f4804f00a6189a3fbc7f700a23a7405180070c2238c43ef87eb1d920f3c1d48a9897c337045bcc0d92f211fde05180070c2238c438882271e0e000c703816f0be20f4407c8bbb1cd62de43fb815528c91fde0018e070146001c3088e31044e3c1c3888bbb1cd605bc5f887470e6e252c5f0942d0a9e155c76484f7038a191c76c883d0fed2f8605180070c222f847184bbb8e8e1cdc3eb8bba87a300f439b9399025a122c1e8942c97e3028c00386111c621c441138f070006381c0b7803d0e8e1b3439b86d30da21f5c5f88ed910fe50b42a7848b0aae13dc01781b901e202d432380f9025239ac0408289107a2de41538e851d920df4b7b4bf18006) (ReplayFast.packedGroup 6 0x1546d787df0e7e1fa43f587d703b2105c6458da7042e0834449818f199e0322009c0931b5605046d380131b8a038c6da83191b6636a407d80551b5e016c2358c9b1b725c4466c40139b9601546d781411b4e0864026809300b2017406787df0e7e1f9439b97fd0af6033400982550a360b8c27b85bd28c65fcc35f42e39b5636a407d8003091a385cb1a42558af636ac6d480fb0962000c24687df0fd25dac70b8dc70c4e37342fd82279a3218d20a0c0931b52000c23d8dab00ba03546da8dcd0282089c6e482550db2326c6d842558006179424e896f11ba57e2113c0551b5e03546da8da900b206ac0e18dad1b7a3114ab18379070a57446d8414181ae371402a8daf0be217ec6e3812982e204fa049cdab00aa36bc0b680930be217fc2fd8dcb1b8e04a46d380d71b8a04fe27b863e825317c402a8daf0e8e1fa44988227043237140de80e30cde36d46b086bc8127000c24687470e6e024c2a98dc501ae369c0718db5063236cc02a8daf1b56000c0de8dc90a4636e461883a918ad024e02a8daf007a000c23d8dab00b201740498da701aa36d46e681a51b5a040c622813511ca23a44bb89b509761bc46d98051057e52ccb68800f1b8d024e02a8daf000611ec2588dab019e1f7c3f487eb0fae24c46d681030126105c2ad81291b9618ac0c781bd000612343a387370aae3724bb5864b1b8e177c6894129809a00f4001848d0fbe1d1c3f48219037a5ca459c84f70c4e1aea049c9311b5a013401e81d903e207cc6df8dcb0af606f42268b390d7d015602e800301b2034c09480932de2369c18c8dcd1b660f446e1847b0de201546d5813f1b5a040c0ed8141044e12ecb1396d2844f0f446e185f10bf6371c27b816f0c7d050604980d900aa36acb7880d31b4e04a418c8db31b9a0f446e186f10fd61b3c3eb8da9193636e41cc8c311b620e041d48c04827f000c1e88dc308f624c4bfe8da91b96079c2ff80c7ad2a280202ac0d9012604a4b788dcd01a6369c18c8db307a2370c37880c7009a23e402a40c780061b34367803f018e2d3a02ac09301b204a40698da7063236ccb788dcd07a2370c37887490fd61b3c6d680551b7a0ffc65483e9063a36fa063c6d91b61015602a803d151e024c06c812901a6369c18c8db32de237341e88dc30de2000c17c8db10db211946d686cd0d9e36fc0ef80c71759015606c80931b5a04a40698da7063236ccb788dcd07a2370c378804d00061f7c39f87490fd61b34367814105f236c436c8055169e0c749cc8dbf0802077c6548bad045604fc4498ce518f1015604980d90252034c6d383191b6636c412a80032de2373436c8da901fa0f446e186f108f6015402e80390d9a1b3c041831d1b7e077c00888a7175a25ec478822b2e9e12ec0c0868d1b95050611e81cc812704a407080cf0006123436686d3007656ec0a08df718f63a24026809306323b84750822705c6394424f8a8f063a382c77a838503be4dba171c6d30d9a56ec7448003091a1d1c39b96a71c1656f416e82e3016d127e07081411c6a39440ed86a101c205040948df7009a00ec049939901f20c64750805902660ecc73e422781c2050400186d302521b34add8e891bee0c647508255009a00ec049939901f2123463d8059121a244c46c849f1c6a089c73e449f9dc200ec5478c831c15089e02d83b32c5d050636981290d9a56ec06980030fbe1f5c0a08df11bae1b6424f8de70b2621d46f5884f00a21b6c18b839f1bc62a2c1138dd310aa37744b581df1096342c5d784b5028a3522545cde31bd6379c11e80030fbe1fa43668dd10c4e17ecaff81e51b9e2e74b538230909f034c0a088751bd6127c6f38003025237c436986cd2b76375c36c87df0d9e1f5c6ec86f11516213c6c14a8b908a37c24b5cdeb1be21f7c36686cf0fae21546ee884b1b0521d60698141093e379c00181291be21b4c36695bb1bae1b6436788751ba20c046ec86f1186237741d48c7890eb13dc2c9800301a6050424f8de708f604a46f886d30d9a56ec6eb86d90076017406787df0d9e013c0b580811bba0afc6ec86f11a1216b44b697d70a3616e4bac93c112f237bc0648699097516b612a805d00b6247c48a89cb052a5cb41ec87168b27034c0a0849f02521b4c36695bb1bae1cfc3a3859510ea5d6401d81410da604a436695bb01a6375c24f8875009e156c6f380031be21b6402e80cf0fd61f5c6f585ad12d6376415f80811bba059c2c98dce92d7000c23d86d92e9e25cc48789672e5a12741bc85e326ee373a2d6c5ad01a6050459d8df090eb156c0698de701a637c40698dd1000604a402d83011bb25d3c3788979123e57846ee441780b2017420b449f800604a406981411be21b4c36695bb1bae1b6402982fd0ae6127c06981290282000c6f886d30d9a56ec6eb86d9050213bc17e857310ea35046f5800312d6178c0e38dce92d71b3469248759bde014c00186cd1bda4c7424f82271a82374c6f5864b0bbe347a24fcdef047a1b346e881e71862377436d8dd907522dfc1198187177105060a083d18aee0bf20a0c737025205040d987d7036a21fc001804d2d4e1fa43a397fd0cd2089c0b9803b01264e6407c83190da61b34add80d300b21f7c367862b10ea156c54583d1093e37d47088dfb1bfa382436c86f10bfe351a1e8ce391e4a079c1e8449f80b2))) (q (ReplayFast.packedGroup 6 0x2bfc04043d396921a7c57143d1901a54f217ec23b01022c6411d808105fa0c06345845f16910bf634b8a4684771a2c22f823b16990b8e028804d0e961d0c19a423b8d160b8c17e830108ba08ec1e88adf0d1e063457043d18d322c1a180c30114861a6452043018d3a1a7c56f42fd80a60144027868b107618ac3f685cb07a6117417cc2f90d2e1a7c57042f994821a4c52242e380a60144026868b0f364cdc28997f1066a117452482818d2e2c6a12ad7b90ac2263a113c47b00c625ecaf984b6841b03ac27785770b71067e01980452dc90326af1973a816307d4b9040938eb65982009c05500061fa43f586cd0da61f5c00980931c3207040dc81a7037e38e46fa81191c52179410b8dd101aa388c71e95bb1c3a4d3436c96f8815f15cc17e40938026024c02a81b91b81024e009803b00aa016402e80030126069c0d981b51bf239cc07d85e5024a234c4b880af1cbe03540718dd51cde01341e897fd16e239b473a95d708f617fc6b140af80aa399c6fc8013000612343f586cd0da61f5cadd8e5b0736089a049c01300aa0164001848d0fd21fac36686d30232085c0498df91baa38fc07d80d5134a397cadd83011cb6067472e80af0396399c1c281232bc65cb2057c30100aa37e40018e730bca2654af440938fd21fac08c8093002600ec02c87470d9a1b4c3eb8171038206fc59e866f015e035c06a819f09ee18fc2f880b12b760c049a680c91c1e394c7748e8d03de280a064c003091a1b3c5e0942d0a36122c9cc8053226a014c00180fb0bca58d45398edd070a3a1a058c0031c8a3aec6ff810303de1794af540af8fd61d240df83ff0fd21d1c0e0866f00062cf40b8821700b21b343698dcf1bda374c07d85e5015e56ec6ed96fb09ee50b431f851b0be258d4b958e9c815f000c10b81c11bda17940df8de1167a00ec3f586d30da21f5c9a680af1bad024e009803b00061d1c3f487490fd61b3436986d10fae0324add820d04aa046417181c1037e2cf49a6866f07fe024c6f58dcf1bda37846eb85e3015f0e145398c0b1836308c01784090cf202bc0588bd281271fac00980c9041a095417181bf03821f5c36986cd2b764d3459e800301ae067c0498f231c1a3a2c7728f1f0db20e14b65419f8fd21d1c3378003091a1cdc2a7942d1e2d024e36980130d9a56ec00180930502067c7078dfb2dd6384c2ef8d16833f000c24686cd0bc6067c7898edd1d0e3c74b7c419f81f6067a171c05500b2000c7388df91baa38fc2f180fb01ae26940928e6f11a6024c14088df2e7a39b212ac6d30d9a56ec001848d0fae01543f581a7036639c46fc8e5b1cce0e6c2f18227870a067460f420d8da6004c36695bb00aa016402d87e90fd6085c08c81a7063a3792064c0550192397c7388df901aa038c07d8dd51cde0f44736819f8bf60832064c0130fd21fac0d38119042e067c1138deb0bf60322113c5f101ae035475b8eb9050217ec75940c99bb6379c06496fa833f01740cf80d51b9e03ec1068dea842f00ec36986d11849083602e80030bc651220cfc003091a3ae46ff8b3f01f651220a0c9b5001d004e009895c81271f7c3f480930c4d004e3ef87d7002603740a080db1d6e03446f483191d4238d43668ecd18620ea478d819f10a2211c37b419f8026037406d8eb701a237a418c8ea11c6a000c24687470e6e154c36686cf1d9a30c41d48c7918b2125c6314141819e13dc0cf81411a0616f20a0c19f0026036c0688ddb07a205040b884f70fbe1fa42bd862b0c7d067e0a081710026034406780030d9a067c1e88dd11be230c46ee86db1bb20ea410684b30582375c36c8c6c841b000c366803f041a2a6a0cfc21718621b6c6c6819f044e37c46f386f11bb1067e36d87eb0d9a00fc01e819f04aa1fdc6b48a8108d6381212ac7eb033e00f401f8ea72d723b441d48a6c842f13dc3f586cd0d9e0c046188217044e00fc01e8b4f033e2a7454196b90006123436c8d2b2d660ea470e4227809a05c427b87df0fd21f5ca0d88512c2218ac6c5857b2c1d085e61880030d9a1b3c6e88df11bb237741d48a9f18f22a7436c941b0582375a106c6d91bad050600980db01a201546ea8e5f07a20c6472e8d951cee38643ef86cf0fae398c61888510752211c63e40c98502024e27796cc802701546d78003091a1d1c3f48013037a06946e4866f1775004e0098dc30d9e1b440498dcb01920a040a084d48193000c24680131b86024c6e596bf1c2e36a40648daa8283161c6e280d71b4d03262f880fb00aa36bc02c8003091a1f7c3a387eb0e6e1f5cafc88d311be04d40648dad035606a42ab8dc910fe50b40c88195263a14d2064c1f103de36fc6d383d11b8a038c18e8db4812736a40098dc31b5601546d7805900ba000c3ef87e90fd61b3436786d30da21a2c04985f10c4a05c427884cf2642666c06481410bca191c6e481ab038636b46de94e303e65b8cab18289070a36c20a0cda901f657e446988df026a1a5c68e40939b5203ec001848d0fbe1fac3f286cf0fae52e46e684f11c2e371c2fc8226802736ac00187df0fd212c423d80931b5203ec009868b0bfe18ac0a0820d042e369c0fe8567082d085e2ff800308f6016402e80cf29ba156c20b84b703fe25ec6df88e9064e04dc6d983a91b7108360a085ff1b5a07cc5cd41418bfe1a2c001847b0962) (q (ReplayFast.packedGroup 6 0x2c8200cc0150db6225c599807100de01b40398019002a2bfc2ba86db00821e3ca3994bb069650641f483b70b8a19dc34b8693082208ec54a4411a8e6297a11dc6db10421cf457f80150ffa21741eb823b06b255a4511890d2ace26545a7423b956200ec36d843f2ac25a5c11d80cb14790ede00a9473008215d4a5d83e900762bfc3fe86db00de01b4038807315962a4452d8b1d0cf60f5c24b8aad148a558453b403ba8e215d402085e9076e52ec01d83d187a2005457f8a5f14f62b345938401892e29121e8c01515fe19ec56643b7802a21ac200403f892e19ec522403d8aea26d44048874806315d40188b5115a6202437540318aea0104a5d94190ed22b4200bc015112e1b6a00ac01527be005c5928aff0b8a0054208801714d25584543803116a609bc402843f0db600f401f8041082660bca8e8d9d2a4629340b98aa506ae34e421d907b0bca4822018c575007e0104374401787a22c9c00a84152a460d5c2ba880710f21dcc21f932d0ce64efc0b982d52ce62bfc36d88012cf260bc00b8a8d15964bf451f4017802a1054b3c8575100e21e43a7843f265a19cc9df81732ac2005c018826f14f500c657f83b71631005e2088a5e802b2ac400a8017154a17a453482c90aea51ac543835b15fe2014520844500e201bc0368073003228ec41e86db10ba00c421187db101262b45a98b5905da20743c1888908722934a1e824b162611d42e1989d066e2494a554423a8b615d2200c48b0db5005e00a8575100e516c54a40158aea17a400a8017080229a4b408a6488032bfc20088010d8a1a0436d8821007a00fc1648423150e1014137933b148e177483c44238d022bfc2ba803f0082201c43c93d30ee62a14569840504de125c8ff44018aea280c1e8880727a62d4200bc0150bd215d400b84010852280a200c4030db660844a9835f10422bfc2ba885d0d8a200450485c308522d84589882d28321da456a8497148e0dde0538850802f00542f48a690772299200ac4230bd20e7c00a80170d020ddc52f82c90d021b6c3bf879d086e208457f857510ba295c1e8880710f221ec3b98401111228cc51789512caa2a0453798c30d0a29da200c575100e21e43b9873b0e6e1cd4431806f00e6100431f885688031a2c2ba86db00da01cc4168b2d0fde214c30485bf0b16100252bc6810db610dc2ba803f00822a1c202965512aa249c5318a568d0300f401f839288471b6c3ce86810846122a340c5e90aea00fc02086810852295e5a986e990121ba2340c4030db6295c52c8a5f15fe200436286db086e20841649821267625542e2892714c62a1c3408a7694c70b2476287a92955296621b8a6f14aa0b24c108ec50f52255449394aa94af100c36d8aff092e10a4523ca69150e608495c93148dd700fc020876f0dd50f5e21b840907ad2916ab494512629290e3b994868917122c5a14a418aea51ac54384031b3a2afc20283ff14d1280e0208b5329762d824dac575007e010443a94bb0dd61dc453249958aea2adc5a88ae9087e0d2cc7483310aee1eea4c7c047189d00ee01d80410a1a1a0cb93487590ea298a4b5c82126751a063b9803b008214343408556926310a4b634913892e09bc90845938b26155a486c6c5285123e62e4950b2aa1224e17491f090eb51cc5a8441188220ffa427c75f29e120360fb81ef21f11fde7f981f31f611fb68cc838523751bde8ac95b521dd1b6e2ba934b16911a860db931a8d331754a3a4635a3ae478c8384625900e533a2f4c42507fd16e61d290508b2714242de45758d4e2bfa1f4c7590ec2298a1d8c7610761006600c83e88a6b1b144578923295510062008b1885fb2004a66423b94e21a4c53b41a18eb609bcc42401983420bf40a2845d0d160064065824b0471006611d808105fa06840a2845d003215d426785348aeb0a8c1e445359076051422e868b0c561fb49c844018d262b8a0d0c23b01020bf40d08b0500321a2c22f840115b21a3c34c8acb158e61fcb0284d0880308ec0408b050d16117c2008b490d322b8a200c2fd0476020400c868b0a1214d2180ccb9080a51ba0d0c2fd0476020400c868b2ede5dcc0d083010802144c29ad6050bd110061e880410d16117c29a8b171626100458694bb112a2c42200c3d1080114d6345845f16920f4400b801900821a6457a88970aea52ec44a8af086032c14345845f06022d220d0c23b01021a2c22f8b4903422c14180c68f16310686345845f0476020417e96051692217400c84d130fe0c0456e8b09161613ec24b875b0a6a51cc52c81a1316e2744a779315162251ac53a41a1858a0b240d08aaa8a6b2c2c5848add0a3601042dc8b0d0b3263d2180c68b08be08ec04082fd2c0a2d2400c84d10a36117401d80410d32170c5758ae9092e20041808aed0b721bfc9718f9125ba149c2fa94cc86031a64574849715d60064268804128e6295c18085f50a6a190c578870125c914d601f804128d629c4137888724110c0624b8041110e4afa17ec23b0102291c17e823b01020c041f443ef86b6201433d875f07dd127e41d80a706ca2cb2200c89716250f4e24b9314860300ec020868b08be0f4c180869d0d4e2c14a35931b263a29ec402868516861004566972f0917225c5994401968619cc0b9875f032e2ac421c835b07df101c99e83ee87ff0d0cc4543e98476) (ReplayFast.packedGroup 6 0x2c460da931c961b11bc1608394961720ac584c80910a120e627785772fd11806225860086771e0c19d437b8d8a0e141bd92410dbd025e04b80b6853b0a7441c4b0590be605a571c0f7094a16f2554c3a92e6d29e6221948094bb110ca95967c8f9f100c2098421084a2c1452e8a790ffe55a451189370f9e2b8c5544b0588522d02571c7ff15c51f3e01b80350f9d2bfe511887295eb4e544394af1806600e433a84ff0eaa543456f49ffae3627fa297c4fb0eaa16642974aed8d3a04c49d68ae8821b0434c2f4aeb90b61714a7f947c95d31a749a14ae3806e00d4203997c93af275c98a4ae1806e00e440186de95bf1714c684add871651fc17847cf933624dcc6887cf07152366345862e820304042ed81248dfb23645024015802a1bf20ccc01503312b6600a8d7c95ab005459c419b802a066a259c0150965131600a84c495a700549fa42db802a0b6a568c01525412b3600a98b28b9f00542e74acb802a5fca563c01531812afe00a985c95730054c324ab7802a60ea559c01528292ac600a981e8b3f00542cf4aad802a4c1a555c0152d35197e00a865e954f0054a6b4aa5802a52ba550c01527ad2a7e00a941a953b0054a004515802a1452510c015144100be00a802e810300540404a9b8a4a3d4a54ac4d9044d1f9e3fd933e86e700543f3837506e60b3ca4c4a91802a13dc9f64a8f80fe150cba9827f095d1c7e42d871e8cbb217c32e43d78ec20f5a01dc85b00752a3606c89a895170914723491d855a2472130c40704c10b4640f82d088a71d6c2294a8782c2092208ec7fd02390b8639182e089fb091427e43eb8ffe0faa542c7fd32492a0e3fe92d48aeb012c2ba45698b3215a2180c2c906012a063ff8ba694f7165c6d14a778ec22f823e4c8810f9121b63c3886c94eb2004c8945818f361602539c75b309129c63ad965e949b10145264a6f8eb66212502c153140929b607e97088bd703ac2f5481189b22042534c6ad30fd203e41a880e8b9b173459a4a65889a3e1a52fc0d130e1296e053954494b3029cb274395814e0e521cdc0a707350e5e053839694af05bc42b4299888a0d1c14c832a94ab2184aa744c99002132220cc76f08311c4e40e871294a7217c9c24a4fad864d5a526c8032db1291e39d995c9483217cc614a3f8072542251ec755319128eebab94272fdd281607d812290ef0d0c9d942f985f221dc029804d0b1a1af428997fa9407225c5a3487f900e21fa4eac1dd1f8921de17c8b4d009a014c43b8b370f1a163c3a5834b287121de026805313aa019c027806b112e21dc5a349db913202ea1d6c80700ce014c027806b075921dec318877075b1f4c3ec83ac93ab1cd439d858e85f30be45a649b58f1e26141a5873d287126560f481fb21e521d62f280fb02a658d2338c7d30fb2189a312cf6923ba14948eb42f985f22b9c33886c10c4a2c0a3b9c82d0c4d18962e586248ecb3d3c293913c8c4b1a9c3128a49168e1d943b98b470d4e00840358acf094e21d424b8b292976225c59b487580a6013496f902b0ac24b6a3b9d5212a724c9c5308ab502e610e4a49467194921a7c3388b030d4e18945a38765912e19ec59b8ab3159d19f6029804f0b9619f217cc6bf169a0be45a6806700ca007c034806b16362b9c3388773168e56ac77c95070eca29841428a7f281a09bc90b4773912e50fc5598b368ecb019c0328053003e0134034806b2b563be4a838a61050a29fca06826f242a15847fe467180a60134338473393da59949b14589877e1fba2c1c5890b061d321ccc0a707311bae308954c8db7509400746518d4e2e5a04ed4ad019a16f42db809d0f1e5f922bac4df0ae90fd62e288210efe10dcc2687d12cd228bc9f588890ca20fd208bc4f52d225a3cbcf84812ec61854986876f13ea045a25bc1db026900364678977017e003425b468582ba0e041ee468188f6136424e460989c200e40708161116117ae2bb80cc8bd311e425345dd806a00cc79c456989f61e042b4458bab4e0cac9ba912c8aeb00dcace453582b204d2290c307061a096c143451f8f2a619c28ed65130c1122e3b297fe8847035c2b080c288230e94b8344018ffa19dca75985487ff226c05d43e98702465a1e8c83514090ede401959a84771e9cad740738eba14d2036c80710f1010631685ea807b201c516403b88161d7c362826f007a4c540209569144a249c01d89d4808314742948ecb0e6500f6205875f13a2276c4e688af1252288c17885212ad100ee28f82f080631e24c74401988264f8a00bc7fd0d26649200ac017002a4b4c5994015802a2bfc36d80190076225c018806f08061a0401e840b00822a1201ecaff002a006401d803100de100c34083ff13da26ec36d806d1042225c2e2885d007a293c038c3591219010657f8015003200ec018806f08061a041ff80410aea52ec1e840318db6005457f8019007601b441088970cee1ff442e803115a61d64a398a5507ae2a9cab08a6f06b2102c38f406d8076006400a8aff0db6225ca38806d151a2a84536806f28e6102c529406d8076006400a8aff00da2b34037c6770ffa1d7ca7589ec80db111400a840307fe3674237941706962ae201dc03b002a2bfc2ba86db00de01b4020807100e62b2c33d823b152251ac53b8897164251cca5d8a5b08022c7211dc01500761b6c1cf83b7112e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c4279979c9483146c7494a3581c2079c2938a8d11fa23fc46f941d2bca5d824e0c0fb2ec121f60b8863e901b077440648599f9e454c0f190d490171b141ad8861104649045d746f3896a281c4d19380854b1bcc4c3425f84be0a923a7c12f22be076c0f18fda8d33474c2948f668d270d6c1af8c088cb34c64c1041a186b60682074c0e9010118a635e86bb0f2e60d22f7c5ef175635143488d58882b0fd420a86290702432429390cc8c534a6c2939294882b485c293921887eb3d147c283811edd007e214801e87a7013c02883c883430d646284115903a197200fd505003d00f62e1896a803f06849a38d4f007a068400f8b71022a298c31483d3277e32821e9c26f080a0b24b2a8ec512aa5164493954729561ea4690403d834200f45f341a1822a4efc9a383f5194e0684531801f2caa255c45683f507a62dc440388790e6a21ec33993471ada13fcc1a94d9089e1a2c4f68b990cb10fd61e981a1003e298c40386c507ea0d6cb2a885112a6204c414865d1a5d0fd664a81a1003e09bc1e98b71100e21e439a98b10d16536465843d383422dc400f880710f619cc1e983f5100609bc64a85c516c218b442b43f583420f4c9a38ca687a7298c00f965512ae22b44aa82c906b62dc440388790e9e21ec33993470c52516427f885f07ea20142e289ed27e61c4c34783d31a7633f49a28d6487eb3494694877f10b106865b89347007a068420a83f52b6218b440543f594c6007c5b881a107ea10541ad803d0c524d1c5f586c5100e1a4c410869913da2f7234cc9bb0cba2f72349cbc717861dfc592881310f910563478697007a04543498b6d2a5a2f8a1fac03d1799068601e934b17e9007e00f803d177e007c6148115277e007c31481a1185d0b96a6c868b164906865b8801f268e0684616801f183a1b14164885f003e201c43c874f0e6a21ec33985c51002125c520899d137a179c4f6862d0d1656c4a6c8c03186a0b861af83f48343007c6064115834205cc00f880710f21d3c43d8673268e530c314803d05ca2efc6088c2f185a0b845ae811518690b86362877f183a61b424b8a6f14a626f44c082e0822b215c00f880710f21cdc39a886302290b965d681a1900e21ec42b81b1268e530cc8b8173003e298c43c8735007a0b9434594d90d32105455481a11a3a27045f341a194c6201ca618415268e00f434781a10c0320b442841a19a2a34ec0d08be285cb201c43d885703624d1ca6199170c5a05cc00f8a63007a105434c880b0c020b9468e89c19a9e09bc24b91ff20fa0dfc8fb42e594c6201ca61841510f619cc31484ff0cb2270445693eb146a595417292f9192a2d6463142e594c64d1c3148ca716ba2d641724c639a52318464a8b972cce2d72405cbeb17ce4be45ee469985160b044054115905260d422494d90d32045422786bb0346546c3034aa996ba298c40394c3082a4d1c6978aa918c61014164965512aa51641ad981107a63572631ccb70342329234cc829306a113ca6081150346009c0128698975b007c61442e598da34941728d6696e3007c5318807298610546084aa9807a2fd2449c801100a30fa2f7c5ef328e2e7a2f7c6973301094e129968885cb1dfc410887c84a7094c17282eb1ef9094e4498f6e803f007cb2993fe803f2964a82880710f60de49a394c310f200f441e935f16e20e5c0d8812b037a071c2388477175a0b04016801f04a612b4a2d93ff10ae20a44168617152218fc2f78601063a1af45548c8918c603846458f85251e59ac2928b8899170aec0b08c9107c5322687c91ab123a46fa554d1951f3a453c8f49245253e4bd406e8aa899070bac63ec6d917d531ee63d87ad0f52463263dd1710f4e45da63cc0cb2d2d31ce3d4927298c74a548a4891d248531665da8c59096a319421b8d4498b3317421b8d06976b31bc21b8d748bdf1a2c39d87350c7217bc6224a63900e21ec2198471035654743008a6310f21cd4c1a8b9b973631dc5d5843519612e6e5cd843708762e0a5cdcc5108722df25bfc73d0e6a2ed2531c80728b51edeb28828b068e0cb220ac03d14c628bc4a887b7007a2f54a8a8cd514c62dfc5199459175e321c20a934719a52dfe3148c89082a2dfa568c6ff1d89298e6318c590c522b44202965512aa249c66b8a6318e52d66403841516b12b46314880719ae321c3bf841510f21cf4b398c57104222245688ccd0d2e2e6c5c44ad1959e2b42639d4c719a5318e9a58cdc98b300f45ea4c4f85665222622d435286530c68e786d9238d309686086d92171308e8de919d070241aa349c69317b1306e87181e31fb901fe03f807b0c7d302e86083812519301662a8359181d2f8619294ad0e992f4e8fe927d070242b25e5c36905092ee615b94408337145c0cd4baf8dfe32e25d6d58f05092e9e85b8381240d2e76856909b074642125cdc44133712d7620a8b5d16ff548c5b8c7e327fd2d8624b94cb2a8d2d76aa4886e96b34b1cb394b538826548a5a8c42129c524361ad890c969f1a3c6ab4b4981fa31ca5a1c0fb2e112cfe2a184a6967b00cc06d93cc96771eb407185a69673056431b944d0a692cd636384b513ed1ca6394872531fd2cce16493c512aa0fc2593c6cd10121fba592cbcf25f12c863b897fe963b0d941ca4b1982de5e6258bc611042a6102589c1030bf212da061c5650185) (ReplayFast.packedGroup 6 0x142434446e78a4e3d3217bc76f0dce634c17b853c9b47368c7658fc89ac3424c01a8d60816f025405b450f8ab2009c287953a87331984344425f9f02097c1cc454f8e6e1d1c2a745578e6e1d1c2ab4bcb872e2f2c1c94ed9a1f647a40f991628623041c1884ed580d6019c31f4ecf971216645c74da9808e36a2766c4f509053b2e0f390389d931d3c8704ec782d63572721ce4303ce076c8ba430f857e097a17fc7370e920c3a179c2f305fe1d32761c73b2aa537f639a999899bf1c2c3828cde9ba7374c6fe4303a0ae0e9485542f585ea0c0a75ec2c917f5361e36286c71b0d0b0e161832d04b7096c1444bc98efe2f2275dc3d31aaa020275cd7732ede068a759ceb3259d163e28a858e9d674a5c1d2914a9d631eac95e4c0b9816483a6eecddd22253abe88d927d0766489a182c3052f6d2e1639d98e0969347cc84c91771692493a5bbd17f259a07dc8104b6f96ee2e142028b6e9d5b159c8934ea582b64bfa711c15b1c453a8e7488e131cb22d247684e2382c2388a750c15b02c2428a74fd85924f51fb63f6906320ce0df48344e939d3e3a4c858838124010fa683283e923593a7e749837f06fa41fa74ec381024d308e6119491040251b47f04e9b9006593274cc1612f013a4e8fc90a3070a4a02737c0251cdd3a2601a803900663d02719d5e72bee38ca6f1cde31d113a3e0f281e320413a360aa8161224536a60258da89bfb37f481e815720cd3a2e3ce96189bc7037c6f14e899bc6038c06d8f669d0f00d401b80331e753a160f290be9cf7009cc434df39be6076c0f0914e9be743940f39194833b06746f98bea9b6b000c1838db51d5a3afc6418e7a9c17382c8d64e83a4e6079c8894e1d9c3a0acc15d921a9cfb037c0698ff720261b648044e75874a0ecc9144e73874a0ecc8d24ccf874a5cda37bcccf0ded39be01481a29cdb0234c6b4e69856e0aac8414e558da2632a729cda31fbd3946070804702aa5ed4a2b4cb39966076c0f091489c9f3f5c0f190dc9c8f07ac7d749959f86265489b45918b22163428884d09967462c0f390de8def1bdc6598fcb03f64342722c3a321cd390e86a81e1222d39060ed81e503ce460a463c0df118d374e0ad8dd29c7f03f4b924a8d83ce2a3270fc08503c65fb2705cf61235e43a48dc91b51c163f94019815709ca387a71dce3924d213649374e3989ca137c9314e35819e16fc6f14e338da61fba714c2b3057647ca711d08b0f5642aa4e2c2b30702271270fc8b5010a2304bb64e1da3f60ad494e4e0b808e382a70bc051057e0202707ce0f21fa0e1488d47ed8fda0dfc1c0919a9c2b385485582b520ed385615982bb210138467b88fff2206078c2984e0f86fe0e0487f4e0da36645c40ed91129beb07d40f791109b6737d46d94e0b808a3ec2704d4c10f2138160f791189bff0ffc5d44dfd82ba056c0a990ea9bf7138424e40e9809a03a26fbc051010137d66fa81dd03b63e7a6fad03d03de3e8a667ccb3199e07a40f28fae9bdf4f2c1f14ded89ee16fa471c1f311c537ae3d391189bd30b041c94de59efe1e9c7bd4de39bc603640708f7a9bc73d8406e91b29b87370c7f280d11ec137866f08de51bc5375e6eb8fee9bcb037406b8f2a9bc73d9c0688fee9bc3036407080d31e61377692483a524b9376e3d390fa9ac349d46b0926a9bb320bc1bb4dd7932a47226eac1e303ce40426e9c16102aa41126e8c04d01ca02026e7c80d10b1372e8d987a72371372684c87a72125371e84b8fa50ace42426e2cfe521d207f48db4dc381b2034c7964dc18a365ee252ac82714a929ae3a9875714d536fe04d81cc8b27164c2df4db988ee05c412880809b17056c6c549c582ba27126d9cfa120b2078c81d4db19fb236b60f190de9b574634865990525e936a60228fc098fb0b9c63e4d7d81aa036c79540a381be415c7a390811f5a35f417381e301465e226d3c0fb026d368e0f581e3229d36760f581e320a936360f18f549b17057c0a990f49b0705540b190509afb3eb40428f469ac71b4c39b87eb2b220e626b0c04b1d093576087814a9ab703c42df4d498f5a3e5a4edc0bb113631d23c8c79d13b61e426a3c7ad2195049e0ae9639024d35063b498469a731dc43724d31a8320d2cb4b4d2b940256dcafc458990ca219c35e43c5820e0f14c20858909a5154e39b87470aa50f161e286168b134ddc0538588871f029c1c787ee9a431b8c2574d1f85f6620268ccd191a3e0ae4155922a9a3f346490f82af249d346615682bb056e489268bc37f070a47d2626c1611899344e15997a29a1717ecb9e96270979105e23d841695db207c5764d098d4e34a2313c8370c4d340ecbc830099f31ea48724ce58f523f7a66ccfe922ae07bc8764ccfa1b645640f18fd4996732cc0fa81df03e23ec2659c6f703ba076c7de45898c161622406c7f7101a076c0f08fc68fef32cc40687f699673f2c86881fd22c1329615582b722090cbe39a873d065d21ee0de81bb10f5325e466978888ab1a2c22a4c8b8fc61f6c4284c898f322232631c5c929ee60b2628c2cb0d9a1dc43a64c098cee63c49bd94e8978f10945ea4bc3814e43c200ac04d00292eb623d895f12d2583425c4b9989b65dda17bc2f70507096c1414b71857600d40ae960896b31d1c39f858e964b1584bd888d109712aa67b282e7233d298e01a95f494a7)) (q (ReplayFast.packedGroup 6 0x2ac2161cd070b323372051c82d1ae2007c7a7879d078a4c74a6080a30c220fdc0758ded0842104c212937731263cb41f481bf08ce0b0c7978f3103f2464c3d491728587007c98e989326ee1e740758ded0a3620b431d8015161215f430a86110ab620f42f88851268a1f545e082c309560c8c2a08f2b0a7645a482d9165138a45b229dc5750c961bfc6a744abac8e4ddc3d48d551f4214ec2ba918720c212ac8c445758c9607e46058c288a7748741738f9c85870af416143e98afa20b4a0883e889571794ba443f78146185430883c50c721e741fb84ab2eb90fde7a78639078a4c74a6080a30c2a18441fb842126ee1094209801f105a20f442888090aea3dc43e7853b03665cc473d8e6f1afa0e7cc3582891e6216ac3d48e39212a492c62791ee8b57479c0f590368a771e740e78d5b0a764cda2bad42d0957142499b43f7803e3cb2051c3c5105a028c2bd85770c561f6442843e988ea073c2a48be08147109420983c52982007c7a784031e5a028c0df80f50352119c1f48e0d0f523b621f4d4c1263a007c416863910a21f6c3f883cd268a2f0423083e907ee37d48b490d5074a45aa1fbd0071f6e07c47e743e9904a1df44168b09263a591ca60879d0f521e6c195969706620a342c982c50dea12347a989df13c21a2c4a889d314624f9cc5f9343196d028e7a7801f078a530479680a30e9e06bc0d98d7d1ba63e6a0e2c901150d028e7a7801f078a4c74a608f2d0f3a50b42d580a32d6e07140d98e4f1b6617946978227912e34b2051c639263a007c7b7882d0c76020458482a7084a591c7a7855b29823cb42098421107a4d141f481af1cf639bcc3582891f2a3a246e98d7d0c1a36a40518e0b155247443d4822723b5028e6d48e890492510438389011c763c244a380a31a2638421f4cd7d105a18e40e788591b9e12ac3068e4f1b5200e43d48eed1d1a0924a2088fd09b223247c980c120610f1600f882d0c7220f47a7879d0b6a3d04b0f960f1b86146c1e286490b9665fc31793270c1a18440d783f7084210943008809051611d42198f2d1d0e374c6d48d7d2a2e231c7888ad120ca465c8d890e907d215d437e4ad195a238a4383d4410e1a1c1c6b24ad1a00a4432463cd7d0f523e5c46393611eda3fd45c391a2918f1ea47848249056e231c47f89011386251c33f83e3112e35b46ba8ad1196111866cd8c7687ef0fdc23043c5a6960f127d0d64526d62024015986a9f37620c7cbc7a9206e3e6c8f38e1f22990f161e287d50c010f167a786bf0f3a3d046e1801f08ea3e5c0d783c51b9e3cb27cbcf4f0f3a18e4b0f8dc308ea073c7cb84452e613e5e3ce8dc31e9e1afc7a0801f1f2b0b347964f8f97522e7c33b8b96864715f400a974b17c20c8c1614f878472614c087802e8c5f4c7431785b49e9f3d3c0df8f449ef7251c1f04f71809601148174b71a09e450c88e8b7122953d3e7a781bb1e893d3e1258f4f039d3d4e4168f5310a13dbe5818b470cee2c6a7b4d5272f3e18aa7b3c0bb09fa21ba7b2ccdb112e33727a9c82d0fb24c343154f4f83523d1622584749c174d847054f4181d6220a79dd145229e1bc48854f39874a0e8c8844e299a3259447144f31a4ee1ea497d4f2fa5b21ea492f4a0394062d32639d37d18e64bd2796cba91d43225c5d54e2389d21c5a66fcf2d25e23e6429292e69877388c750469999be30ea29ec48d00060ca4192853c8c4b1a643124f2d9e5a3e3c2918f949e5b149c29492e09e1f1cd439e832c8d333c3c34c4f2ba4da49348ba9277212e499c0ae97409e4b034c06c8f2e99c70b046714b2185825944a89946084ff09fc5904f1f806a52225a4cb4924c2493c1d2911899c72f2c1454c3b9876338a76cd03725b207d48c944ab86ee2c24c2f802b0955370e07a8882938b17944e24da3a3d23fd42b391da859b370c3d48da3059937ce6f98ed899f333e486a4dd5a4d21eb49714dc998f6378c6e44b998abe2e626e2c53f03ad370e6ea8dc49afb35f46e14e5389fe10026eacdd5273e445a648cc9107c1373e40687f71b9e1ea47294f1d9c8661f278bc4f70ab13c468dc911903c6404a787c5270a463d92785d01d03c644aa784d01903c6448a71fce3f22253c1e3d387ad24b13c1629185270f4e3e42781c0a107c2078c1d490009dff334c7628c869deb2e5c5d4867b17113bce4148c8881ff03fc124471f8ffa1c7a6cbc1cf08ce07524d2c9a51b2d35f606f8d7c9dcb4d2c31e4dad9dca3bcc0ee8dac9de73f640ed8fc29d9f0ab491a4eb79d9e3adc7e14ecf83ea07bc89b4e059d9e1e9c3d68e0520252f7e4038bde9ddb3fd48b181ef21f53b263448eec9c1b403c88a81ef22e537966e58c7b03b637946f5c7ad1bd537966e58e0d0f523b226a4cde50f52352271fc7a9229537266e58e3f1a8f37243d48d469ddb50b4774cef51de5393e7f68e4f03ba076c7df4db190b23bfc7748eed1b613c0600f86889deb1eb477a4ec99d9231ea77fc7ad10b13bf680687a920653be63d690069deb1e9c93c4ef3a4e21ea49794eed83ba076c3d68fc29dd31eb4772485990b23ba40ee81db1f6d3ba67f281ef21d13b968798fef03de4572764c1db229527565858f808e9f3b243a789d522bd3ade0f8902094f75ac453d87a91d6d372e8f08dca9dc307940f48fba871b0e34a894edda1ee07ec7f84ecb8a26) (q (ReplayFast.packedGroup 6 0x341588e3b065200046be8851014e0fdc3f8833924f607ac80943398672012c458806312ce25ec20b43f7a4ce07ac8044339856a0aec68c839d23d9000630a8e3b0c760054153879d1e82156c2be86110c2a0ca40ec86390be21fc400080d91b6e2f8423a400180963a2400088b10ef250740558f768653076475a926d03d607b480585e924b50ac674486150c2218ec31c883d0f3a100c2f880df0f521e9419487a307ee154426c847b0d421fd419c82ab0562568c46088c512be25a44fe84bb0932126c40086dd13a227344ee8a23141a21cc44e47f589b2012c06f93cd0e13240ca2546a19f3a07ac79a4551a5d207ac81643f79e8200542be855b054e1de40ec8f0d25d22f840f692c28653076478a92ef03d607b481885e92591003628d879d0c72022c16f96210466185430881c9001a0fdc1948f7f01b21c2474f95db20250ca604581c90466184430a879d0c720b7cb10851b001a0fdc29f8e3b0be215446be832902b63cf48478dc71f4a2eb464b432980963a243508f7708f60ca412346a1848223f447f8971283a259cbdc84172011154630a8e3b1d1218ec3ce8f41002a156c15386a10aa21fc60ad816121151a867bb8bad1202090a2a8c04b2a310fde7bc909102b65b7c0db916e801b14fc28d879d0c72588430a86110c7617c406f87a90d421c24006805f02b63d1c8618fad219e11ec2b396432f1100363d480df1d120fdc7ce8f911e6a13642b3800d28ad0fde02587a907ee203426c85511f5a159c86745518fea15443f888fe901b4ba42b3902c87ef1ea406f83f710221de44b987f1867238da1fbd0c307ee40b2384c53f0a3618e4b10863b1e8200542ad82a70e121e8e0ad816121551c2674487790e123e423bcc04b15291c26b6f81b7230d1a868638f9302b65b7c0db91888cff1a8434445e99e8215f45f0455181be4bfa23cc8ff0fe9105e23d960d09750b7e04582df079b06dc40642df8116072411986110c2a18e42f881cb18e6351c0ad862d1a92378c12088fd120625c41e6851b05be105c93a926f0a4a5e4c2f48dd4882f1e9c6b0926b00c21c2425d847908f6624493242df9a8e056c6f1824111fe507447e88eb120619cc3d487a30f5a4bac0db804b1e321d546f18d491a8e056c01a8c7b1b56372404380fd14a20604402833905be171458293cd133a13642f343cdadbe06dc63d432989ca23fc4808967116a1c3c24d4233811606dc04581c90c721e742f882331b960f3420b85510f5221641948f1c8aa337cc1948eec882f1e746e59621082e3d848a9906514022384472941d119e25dc2a880cf1afa38d4441853f0ab615dc8d7881123611546bcb851b1bda16d4075855b2ea23f9220bc4170f52458a20bc4b701b6105a25bc7a91ed9105e3ce87a91eda41d450088e111ca507446797970a3637b452f80eb1fe90f3687d87a921d108ce04586390f3a1de411981d9082e0f340ed81e703c633947a080eb065215f42df8e411cae15145f043cd8f3a105c67c81dd0f520f3220bc8590652390a1e6cdf306523f22119c79d0c72022c3bc96210be208cc06780d901be35f444185bf0cfe3d642ad85770a7e040c7bc84171eed08ce04581c90f3a18e43bc96210be20f3425b851b046512de25b855102aa09043e7c8fd11fe237ca0e95e5026908ce6f685b501d61acc119477981161de40e58de28ef3143c2f8979118f50f362f883cd096d154667c85512dbd12de33f84b72f223d6225bc4b70f523d7a33fcf490f523d5a1e6c639011617c433f8155079a2de482d942114010f360aa879d0be212dc70f8779079a33923bcc4b702aa1e7470f8ce501d616fc3438f2c896f05540819421096d19fe045879d19f21544b6f851b0b6a4c6c780455182b6410c3d490568a1f37ac71f40a3820612da045c08b14f6022c509879d09ee028c7048003091a587c2ab85b48117022c21498150f210f36a608f40865315ec7a04185951602ea04fc5cb264d022e045801f014618e47a78ee90652027c308861518e611d40df81a904a231ec0c28f8f1d9207dc0fc850f2c02033477c8b768653022c0dd8474813f022c2128421003e028c31d882d0c723d3c23a8851037e06a412887d90fb6202463d83cd065264e498e93272fa6027c7028eb71e590ca67748ec91ede585c2ac8081111a61ac153802d0512118419487a70f5a2d22194ceb30f523772045c7cf082610942108467003e028c31d882d0c723d3c20188510faa202440681af03661fc404584452725022eca6931d1bc635246e58c3b101a05cc77484330f3a092447f8901283a270c0458779322e15441948e8318e61ea40f3914a865318343338b7103c63bf419283290e9915463d38f050c963bfc745408b8c92146c28696172b4619fc05585510df2225c0458bc91b0e2ccc65847f18fe23b22406cdcb18f637940f0861118e51fc60d98e7b315d1f3e7a7801f26963cb2383cacd07990dce3f583728dfb034cbf7469381c228ea12ac4db04a90fde0ad83f68d0b61dcc3c464b81ba32b2317c173101918ae0ae8d128b9f1a4c60245cd96224c6a061c0d7018516ae0b18b128b33109443b44b782aa12da2bac2b30d090aa615495e08a83054c6d3453b82b6360a298c4f3167d144628885cc895700a42e7425581ba09521fbc0d90a610fa64338aca878b029c56343238e96) (ReplayFast.packedGroup 6 0x50aa4e1c2b72cdd25a62799526890713cc24141f191d607c2489c365072d0d5648981df06a9244e8c181e91fb923ae4758e4121c607b486d490d83e607e487740259a3e0bec012980891d7077c0ed913a8b5f07742d742f383ba076c7dd409781de0bcc04b48c79b3a3eaa462c8c5118d23967b58d8d1e65233e812913b03c64732463c8570f4910be18c83c887230e44217469bad5635145d5869b1a0d231600f9325112b02ec43788991a112216a1395c091072fd45e284371799130641584c12a2d21de2228472884f109c634481186a211da406c4eb28811fdeb47851f26151fd66198c35112e30ba3f8c7f50fe2102ca2247f5986630342048bbe8fe32fcc2028cae87230e442ef85e1215d1e9605d86a70a891e8e89f81e320511e4617d8ce283e345840f890f88ef33ff488081e323411d8eb28828330451c4e57185b48dbb029cb2b46a18ffa1fec3ff8c1e8d2755c43f194e28cff1554a16465190c22432317c66f0cd6144c36045e9858635ea2eec2d326a516ce44a80ba8b6316cc2d8808080eb01f403a45af81a639b22cbd0bf25160e04906459581d657122bec76b275d1556001848d016a155a04ec0eb0139154686b8fd103c6455229cc5391dba472a2a2c76d1a5d14e629c81e503c6408a29cd13903d23f12262ce8520a9122e3c6859488a70ae415b929e87ef13dc3dd43f189ea3c5a1c6c00309ca1364789427d9ace125c66b406f80de1f5c300406f84fa0d2c0374329809a014c2c6427d800201bc31d8639166e2a9a08ac7ff183901be9a5806f0f76104c2128421003e000420181150afa32ac6178d291af22fbc66b87ff06b619ec1d883d7087231c45d2824b28bd045620984250842007c00084030afa32ac6178d291af22cdc5f787ff06b60454c548d530cee0f5c1d88c71087213145d2411580022fbc3b08d29195620b42018d01002e354c13e83f72c922e94345860d02e610e41f840779502098cbff406f88261094210801f0806165c2a2806f065214e403b878d294a122cbc2942d022a30745ee8cc5192a349469382c90f0600ea08ac551022a2efc5f58bed17ce0d6c36287e7103a1974511411590ba1d8416494e9144a288c4c08115071a353c6b284ff0d8e55621c6c03f092e5f8c61441159822334c6668cd506b61b1408a4077a826165c2098425084220b431c85b72ed601dc1c68453183a2f746628cf3192a349416487870075114e20984250842100c2a8855517b22f1c5f5867b08a64e543f345558aaa19eca748a25130216bc60b8453185916be3fe867b07ae00fc6bf8c6c8aab3044669835b04de521499a872f1afe315a2a8cc87181a2f3401f8ca68a730ca42a2806f08261094210801f0a725714a52848b17e6007c6198d5719b634b46578d7306b6201427f85c50ec60b243894539865215140379413084a007c416863900ee16bc1c68bf310ba104c210801f1a0a30cc66d8d2d195e35ac3c384fb0ec6125c16486c531364c52194c54500de504c2cb8425003e20b431c8329091616dcbb58077071a34bc6c085510a722fd22a8c67b19b914e62108d2f080653a451289810a72305460c8453187d14e62128421082634bc29c8c8d181e2f4401f8cb6891719fc98e43298b2e104c212801f080650b42aa8cb1065257143c697851a5e122c5eb8be917d61d7c27f96290fcd122e2108d2f003e50b420182c929d2289450e8981266a122c1ad83f30a72092c2a881791ab115465c6803f1761122e60a8c2b187e125cbf143298842109400f942d0652504c03b838d322e34bc1458cdd186a2fd44898d6c871b122c40494bb071a54a229cc2c90ec21544130406f88261094210801f0002100c2da867f263a50b42be85391956354c6178d2917de335c3ff835b00de221c1d8457d800235ea2a2d2d30a89155600f8d808a8b104c00084030a8a092c6e1999b268a35bc6bd8783103a32ac6a98959174915162098425105a000420185450b960fdca99868b0c1a05cc6bd83f10aa310cc23a43f199562fbc16483f127d628dc19d95171add15160008421084a104c416885108ea2024219853917ee32ac6a98c2f1a522fbc164867704c114e600f8d78800310a400044b7a6361a220fbc5cb329d0006c0a80010f22280c31c81f689331d0c39a81b3036e155220bcd07112e34121fbc5cb0a1a653a0fbc63b154d022e0fb8fea8003000453d808b1aee0002063c4db018d0f3626d8b24867302ec1228cc4865310a434442f5811a1a4a16fd291218a0e0490942b181d637b2119c47b09b212ea060c9710975003631787f71836079c7234001801a0004045c08b0f3a13dc03c85bf110a53043438790801b0004045800d039607240ec81b7038602ec1228dc8801b022c0e1808b00020f3432840018116070c31d882d0c72022c3ce85f10466182c30886150002372c00681c90f3a372cb10851b0a8a14e429f86e523a20ac40608f61237246dc8d891af1fca159c5d688c12f71030625b87a923b647647fa8da31022257c46680c08563372c3ce8f41002a15f42ad82b11cc246e48d891af2e9611ec408897312ce5f5c8cb8bc305ea096a158c2a70bba12dc06d87a920ea476c8ec877902ba4702000c08b0f3a0b7c000800d8b6a007c33f40018f3a18e404582df2c4208cc30a8611105a072433985f10a36151429f86e51d12)))) (q (q (ReplayFast.packedGroup 6 0x3fc2a784f70a3604646bb86cd0d9e311c02a8d770006191c0b58e131c7a1794bca88751e525afc789407980f235dc36686cf188d01e608c80ff00ea35dc31e8079031e3c6cae2931d1abd063e6bb80030a460ce208cc0751aee1b343678c471e4d03fe6bb86cf0d9a311c03a800300721b3439b86cf1e4e39dc791805509c6177c0b18d2516022b5468e8bb31a5a50b433f86792c8e03fc97f88b7147e1a442f88f13142a3ca207fc6cd0da60a9c13582851d2102be026805316b201d4001848d0a9e3c6c6f885231a462b2203ac0751aee019c035864700ea35dc029804f0d9a1b3c5f88b070e0230e203ac7370fae02bc43c8074815f10a403ac0af00ea35dc3ef873f1116085a057c0750fbe1cfc39b87d7111603fc43c80ae81ff01d421487370e7e1ed43ef888b033902be3da819c80eb063c0e480ff1aee01d45de895c80eb063c64d80ff015e0e3468f82e708e20c5c157807518fa35c434c40758d9e11c418b82af0e6e1f5c43c8c9b2e22319c057838d1a3e35dc39f81b50a8e046418596c5045a2864c1e988100465ce468c96c90d12310c03a8d9485cf063c6bb87df0e7e1194214888d042f0d2c3ba40ff831e03fc0e4c1bd03860b9a07fc7370fae072443c818f01fe0d0c4f240ff831e072456c80ff038e1fac1ca82ff0e7e1cdc3d987f10aa503fe64d8c672e2203fa08cc7e90fd6004c68181190fca085c4d2430b9de239dc7688e911c26396402a8d710566283207fcd770e7e1b0c39b87b31432369473b8ed11d22384c02a8d7101fd0b9e6bb87eb19360e5cb888c0a839310a40c78d770fbe1cfc39b84651c99063e0c781bd08ee07240c7427d8af65e3a0c7c18f0e6e1f5c1738878831f063c1738ad90e921cdc0e0830d0fd61b3413e839b1b6a1fc42da42e78386063a13ec7eb0d9a1b4c1cb8288833b35dc3ba418f88ee063c0e596bf1aee0674699842a833b1cdc39f87b51ac20e346bb8003091a1d243668d17061606745db8d711c263afc7488f132d72373402582e714c501d602a87e503b2269413e8147029e173403a427d800600e424686cd0d9e0e7c1e18ea3316a5acc6b48c36831f063c6bb87df0e7e1cdc3eb88790f6a1dd4226888c831f1cfc39b87b504fa072c0db81c3085235dc0018bb70eea3c8c7098dcd1cb239dc0c785e3148109f639b873f0f6a000c246874714f6171c13e4bc3aad62f0a34cc00300720154a2045538aa635dc001848d0d9a1b3c7108d831de21a6467043b188120ec2681c38d055e340c7318d091cb5360e0018e810db23bc2157cd8305760abc74a4d839da20ab475344b7896e57123f2c0030072360a13ec27d1a5110ae001848d0fbe1fa43f286cd0da61f5c2158e329b0735c497f427d80061b3413e4d7182b605847004d1f9a3e0c647254c83ac6e18aa63ec2ff00061b3464145b580061b346de8e8118fa3bc20c7c7df0fd21fac3eb86890b6a1aac0c74d6180aa397c06d8dae9abf284ca164d5b86861fc26a4c61d0299345e7358d169a3334647038e709a3f012c0228de69907396c7338daf190639da68cc16502c6398a68bcd931d51344e03580650b7d311e05d8245188d1c0605d8b290e022cba684ce5d1c32004c00180392d9e22cc48f8d950551340e6818e6302ae3862681c15502c2389230cc83b0dba18649804835906a4c0267cc9db18e133b643393548aa315446768fe703de43aa676c1dd03b63ee2674d1bd075246a2672c4ef19a9064e0c991ba99c743640f18fd299ab151cb574c85990a495265bd01b224a07bc8bd4aa9b2662aa2656c4451ecd133e9ad84ce992f37fc5d24c859d624aca2c1c3250b052cee78392b50f52494a4cbc9971675205e40d881698ff01bc4294c7b909218da620cc411d5e44941d4922c9407280c59b4c7980de527a631d2f7017531462b395c0989f0aec7674c419d5e0e941d19106987739d479c911e9857411484183b32139205e40b8c7e8a77057461541598a760562615c157208d28ee0a28447047105666c58a3b02b240f22d3c7ab0b4d306e31d86390101305672290ea981f345c83d837d21391dde3bb92829817310405d4c0589ce18da3bbd0b30702480a290c7770a412fde137875d05e12fb61648861316d2ec65d88ec497d359441e44be1953a11ba252c80909492f2640493231a71122e026805309152f1e4138070978733a444c8cec854b12d41524bb18866340a5d6cc85294636625d3c2391aba08da14dc29b30cd2e1e4d7863695c72b8ca974b7989f61d549ce4b77939e1c5a5b8c5c30ca1206622793b08d1b172440c868d096a4f9463189bd13c62114b414ad387fe32aa22bc79330cd06660cc8457277a0b8c5694b4981ae4c4cae04b3f946228bcc96865c96671c2c65c45198a32145c171802e964b007c44a42d186b60b42589c34b130a183c151883906551c7663c871c96230d2cbc241158ffa0452571d5111a712156415880910a92b461f8816f0c892b36413835f14112b2e3c79842958f225c6554ab1974e4a1a554c50d2e4d2a569458a95227510be10e842e952b0ea491e4a878e761d0c3d948eb814e0e5c3f188508fc31f643f0885083e307c447591cc94db24348ac81ff21a11c1e1e9870694a302146af4a3b8a76362c8374a0d806a55045364553800612342a9465f8cbe19ba4e9c03500663cfa4e2cc510596) (q (ReplayFast.packedGroup 6 0x34a414d86be822b09346978b971a3a1a5c02a8c95044e10fc21d8115112e4aa44278d290d7e6644662429d80aa4f3c64a424d80aa32549a582d508261e2c28b8d28844f0154ab08c9480ab09346948227053a31849a580bb10360b5c5cb843506be09346948861075e0b24c0a934929a63454418868b0262349c38280550d5634740bc85c9141e31244a9893d1346559c1dd8843279101563458d1505922e5c14e8c61049a34a402a8c1d10c233cc35d9683166a277c6628951298a557c69643afa69602ec1268055183a029c5ee8a2d15150b5e1268d2926961a3471880ba853b0a7402a98bd18390a7614e824d0be50a7622f8055183a2194224880f0c3261041e5424d875e5b1c14e8d2f302a0a746979969172e0ebc1268055183a0b5c22784090b622f72227c29d1a5e65a46308d15026210d41d7844d22490ebe02a842118390a761d78055183a2c0c210834b0c02215c03f829c875f2204126886b0f49093669680551276307202ac6c31a5201545cb824b06963d1202ac0550be6015469784c31a2a1a7421c8afd160209343b6834b0f1e5e1469283af1a4e0cec176983f17b90ebe02a8d2f098634541268d2d0f1e1e94a419479307a0a346308bdd075e502c397424d889e0934693444f889e33dc68e424d80aa0f9400f8f670ece2c0c12644c380aa0f9458184c31a4e1b0c69486f51a5a007c3b3824d1ecd1bd637a84c31a4e1b0c6948789106e01546978afd160221ac3d2876d16125294692983d19e62f74176886c8deb130c69386c31a5201546978821102a3184a3c80ba8d87015411344c380aa130c2f9c2271a51130e2278d1d00aa34bc40e8439307e2f74b2a93eb145228dc4368cf3263a19ccab485f2889f0154697881d0f0607641f28959080e10146968bdd10c6007c656872880ab605402a8d2932d2318468a844f172e10d437a444f9a2a0154694996918c21b0c69388250d8e0d6c430938b089e2064261824b301e1adc68e99ab017633cc2e48bdd0ff21e14ad246f580aa34a4cb48c6103b204c42d88bdd2caa254c49f934b0e0202ea2d8c8650b611b0e02a8d291062518a2f9ccf71a5901569a5879d0176015467a8c61086a2e5c3468a8a80ab02ec3fc835b10c24d24c0a94d319ea204c4188d1518c2349c363877d0e0a17cc37a9683051a33cc53286b70d562f745cb8d1d080a0152113cd2f0f3a2c9411346b5905a1b0a346c0bb089e562c5ca9909085260c44fc8d2719e63454339868d1a39145e05d95490f3a2a2a057c0af0a2d151635486b51ab21acc683854501761a2c00f8d811a5e1ff433b947d115a289c53b859917e915162a286b5107a24c444a4545848a1ad42a2464d8f0a1b1c28188610ec20b2475e8bed2cd228743268a768e6f172c0cd93968c771d8cb2882c12cc5183e20e96808b63113439442d7829e044439b429d87ee36e2126c29d06962614222860f2c7e0a8c58982d7065616c42f5824d1afd17ce4f18a1713ce25044ef87f907b21c042f98a0686d318e4037863b17c109e61b482788e7f1e044574601814e18021e5c42112250d5655388aa85cf1f6c1e541f183e20d54173473789a60e5a2abc76b0aad1ca65658607295a4ff213cc27907291c9e4048771111d1c0640d8c8e8dbb05e43fe835b080e21cc2008a1d0e6265c2215ccf1085633aa32cc65906751b6ea7093928da703aca6e4003800633b22c1c0030b0518660018618812f000c04b438f80060e3a2eec0030bb915f6001857c8da3000c36e46cf80065e0a17bc00305ed0c160018304821b000c08646cd80064ef204ec0030139127e001849e8d87000c59644ab800612aa34cc003327519fe00196148cbf000cbe84607800660ca2e3c0032fcd16d600187ae8b4f000c303455780064d622aac0030e99154e00187ee8a9f11ec25d4517967e4d0a262d8cf0b49120e4e797c0885f009c01685171441103e2078a5a8857226c677439b86ca0f3a1c6c82305490dee463987485cf07c41738a6d1c82436a1b9c4c520e50d560f68a6c8117022c1aa81f903da08047e5435581160d548b081f51fe5022e1b9837b011645621bdc1e103d63f521b9c35523990ce627485a686170c7421742ff8cbe287a173c1e112190abe1af957685371dac1b9426b902a205a12dc7950535072629b8482833b209c47c418f90060dea0c2c1630db504667c3823681ff096c3db40c19006202a057c7270e5101d63fe8aea80ab10d452a404389ba342a009c80116c1000e6bb800300d6019c323895c800701d40098a130005004e009804302e235dc27b8646800701d456a8119000612342a7942c808701d450980550086046403a8ad5002635dc001848d0e8e1b3439b86cf0da250b428d85571a82069c2678c4700063c8c7098e591e26057cba0405580ea35dc5098184808701d456a81190026000c2468bba80271b3c02a805100a6004c6ca8b2e802701546bb86cd0d9e1c0402a8053071a013c009806500a2010c026806b00ea000c01c848d0e8e3c9c71e8df1015e05540f180ff0ab60304b9440ff809e38f40268df103c6055402880751e4e014c1c680130086000c01c91271b9a030673c92fe80f30304454405580ea35dc001848d0d9a1cdc36980ff023201e42a784f70aaa5bf402a8d331bf256442f28e771ac63084b548c1e80ab01d403c8003091a) (ReplayFast.packedGroup 6 0x56041ac835714fe2d440de949d0cdd014e172801f168e1ff400d8b070b860c2400e80550d3a01a42218b2f0f061b1c40f845107362ad4a818a7e80430064184801b160e007402a869d00d20b942218b2f003e2d1c028804d009e1bdc219833b146263f41ab8021153220bc1e7402180d20b942218b2f0032006c583801f168e0c2400e80550d3a0cec51898fd06ae0d7c5a98ab4803b112c220401b80ce006c184888110d6007433e8c62803b006c184886b0ba62204501801916363dbc2e2801d00aa0a040108a2f27464c3c9f284f909162b9a010c309110201a44358c6308862cbc3c1934328b62a6200ec01b0496112cc29401b80a618b400e801b075a092c184888100d20194010806b18c6006411886a50b7619842db81a714362aa2118c68b004201ac35f8b1b0c422b3c25392f929762ca2029c3ad06122204029804f0ce2318c416885280cf0eb45a3401b803600761848881075a280a00dc01b00ce05cc3458309110201a41d68c63088600740cb818d156a0154aae843903472d1c5978a6104ce0cea00ec309110201a400d85a900ce5a143a3401b80d21484032806b0b6e15bc689806700361acc00e86a50346155c2098869075a0c244408399154a15ac05383670b4e55f46314067846216ec02a855d061222040338053009e01ac3238671075e522c63143af809a013c1d683ae8abb16ec118855d00a916ee034806500d61a94b2485b68abb0c2400f804d009e22041d786bf0c42280a118c04d009e08c421984470d660eb435483091ede2a644108b1b15ce0c242dd84298b8a00621d6c0692b3e0eb421493d31a25110e032805300d600c42ae84428c073f8c0f791508abb1e4c2de452180ca01ac2db878d1a25110e02980512b050ffe16583450f1e50e21e8d869036e5a021cdc82f07350a9636382a512c50c2618482e486531d6c2904309a6962d32171c30903962e12034c069136a04545014069936a014c02683ff0e9a0ca457387970d561ac403482e300ce01ac0ec80651d720f442ae804f156a2c1c58d8a9902f204c422690da87ff26d42ae860300a60134226934b26921d245bf87d3129e2cdc1ff84430d322d6a35bc24b00a91a6637890270ac24b3a221d2c50f4e4b22171c44305c51576219855d05c70b8c5bf869886532b9c02a86b706511576219860310ca014c02682e316fe1e6464494d12ff615543e9883310521a2c16282cb129e1d8c5b18b5b15822bdc58a8b6714d61c1443084b525d640c42ae89868ec710cc644882905c6014c02697fb0ec61d9c55d889b15791d9e21982e30f3221945bf855505963224414881319ea180c05d876d0ece102444d8a668edb226c5ab47678fe610cc44d8aa314ce10d41af8a4b0c9a1104591476395de226c579474980a6014402687488ebf04c41dd439b80a2013c1cd474d8b1a2b9a282c67b00311106125818d0a09062e026804f049611040c582308e93400c91b856124711d1e028804d33411d062e58867105a2c9a0e9c1d31526075a394c4211639167e053859f0aa51356029842f09a9183e40298fa8bbb134c0ea45218b8a13fca874419aa4260e427980b52c1e5a7c20c852088ab037c5dc42f99bae3a3c4ca40af85f2163a03ac8050b8a20841ac80ae80ab045402a8b8314922ea400c82e50ffa4d2c5d5807516fa2e6c410860f16da1024c1083d71d424fac3398f8f1dea2e9451b99910bba2e3c22a8ab68c1f0b949a58bab1752225cc1f8ba480eb0b949a58bab1752111444b8ba51bb2504c3c78a1b1afe0d2c39480ff049e094442b83f71d75015600c82e50c1e0154209807514f22e92307c2e51756183c5d2801f0e91183e172860f1752104c9df8197173e05cc00c87410e8e2e2477d8b6d18126644c4647478ebe394a3a0cbab032e2e7c00c87fd0b8a21743a08b890e8e26ecab08b7508162db4be783510ed62df4a3b95b317451d0677d8b6d081655845ba40758e922eac5d482e50032110cc1a8a5d2b1a4fbcaa587970e822dd43458ba3032e2e3c5be83590d8e209403a8b9e8e93225c5d4474782e6065cc368b9e8e03043caa1436b86d60e5a37ac4db25fd1b9eb5b878d2d5d1b0e1bf97a516851aee0b7984109a6041c9bb93650c161b4228bc5470a2e5882346d6432b8105561d481552b85197604388e28c47058c27592fe8c3315ec04e4601860e37f476189c485eb034c44286fc82b7056c17a42238a4e168446b8124830f57c4bdd409b813615dc9b885eb2a22088c0c39641157d17ce2b995108b63185c30585528a2f52b430395ca8987215c94c80ba88bf0d0c9dc445b8cf655e2227ccc90d222e32224c75f083b1a8443943d99f0209649bc98e88267040c1d98132879707a449543bba2561b9c897436196de0d841ec8b72875f1a24a16874e8007000c73742e581760b5e1228018853b525c367429b81f61794092424daf3e3da431c8622844f19ec3af87fd06b6101c32e8afe822b0064122806d803e02ea02ac2450176201c4148055083a59e4521806d268e2e7c5c4873505ca2e8202ac45b03161074aa54019849a34bc02a8c95003234b420e801f2a4602ec3ed88992929006602a8c9505aa045400c8c60822b21ac14e8b97049a34bc1138c1d00aa325416a8b03087610fc209951d27be0fe40b98d1d0d2e04542058bdd2aba50b4344889725ae))) (q (ReplayFast.packedGroup 6 0x4c658418f892e200c36a89bd137622b4a2c899b144e551c2f683850891057e0098289012630d464685c51006217c0af89bb2f9e316c1ac956719ce063c675876b06a251da0afc15f059e21a440186c52f9e4cbc62d8b8d06b26374661819d19ce1bfc6758351193215f20cec269309a268c5c685c510be1e4c9a28ccb089e0674318813119de181425898e884d320944138ce7268a332a0afc67705f9004e1448093186a200c32480130dae09a450e815f198e10646788cd1080e21ca0afc269143a26644be809300261b6461a826d0dae00dc1ad828905ba200c36a84ff06ba34bc2e286752a0229d40af85e70a5603741c284eb065222c4a0e96ff01520224c08432988322da2134cd2f186a024c144801319ba13fc4db86d904d21b5c01b835b05ba200c36a86c510be171433a89ed30da25840bd817d068a0e1c2fe85f711760ca42f3899d13362604511950106ba0374b7f8b6931f10e1e1a28c3501260a240098cdd136e61b40be817b06b6200c362885f0b8a25844f6867509fe1b6413486d7006e0b7436a83870652179c274899d13362604511950106ba0374b7f8b691182257c45288bb0abe1bb425e4387986a024c1ad80130dae1b6466e89b713da200c362885f0b8a25841a2991b0cea13fc36a883f070e14ac4c08a2507710e1e04984eb186a004c136803710061b541c3815f1336288c1dcc35d1b010e1e31b89ab138e1a8c2cd8514868b10641444013986a0a2432480130e460d14663841919e2334436e859917190d161a280130e621c8c61a835b05120b740498803070e34ba1dac8a72e090e1e362885f0b8a125c33a8a6f2a8e29c4c588961088227642fb883f1306267c295815f01ba10bc6024013885230d41ad88030d8a217c1a2801312c10d161448c3513a20d14aa38d2e86bb19e42038448868b331c17882fd883233c2178c35b080e5212009cc3506b60a2404988030c924cd40098cc7083233c4203875919a20fb443982f114460e9c49b8a80802726dc04986c510be13fc3ad88af1a5e125c33a954714e262c4c8d801313b213ac2fb89830a5603743d0856309890bc63248cc718b61064678875919a21b745c6960519ce1bfcbf08ceb068a330a14bc2bb06b622c445488a3122e0a5c45c4289812630d440186c510be0a2469785c505fa2b6c56b8bd7191a1d74137835b080a0b241dc838729560f9c17882b904ae0d74055812111820e2c526891b127224d40bd9459266a258436f9655091e229445c83b5052d0e1e202835b04de1d742e28803124a249c4e689370ca2289436f838b070e204c2f288412ad233bc9ff8cf084af0b24202835b04de1d742e28803116a22a446089170862047c22882f1124a248c4e689370ca24cd41c383f32caa05f41d382970dbe095c24788a0852f1bbc14b445186ba02aa218c2c9080a0d6c137875d1006293456e817d01550ee62e284eb09ca1c342208ceb0cee0ee4678435d880a021c283845c85fb34bc61a8bf505fa14cc0364289986a1b543248cdd16ba104c228868917ea09bc17e8d3708160a2217ec03f1b010a2690282892c7a05cc218418f88323d92049c09319b905fe34889fa812705fc61a88030d8a217c27f8d2f0b8a2bc424b867514e61ccc9b182fd13a227644db899f30da29d4043811f01261a442fa85f708fe25841ad835d169660da049cc3502fe34bc122885f0b8a29cc399867505fa200c27f809301ba139c9b189d1136e61b44ec899f14ea057c0c78637136627f444e451596965f0a0c7c4970ea200fc44d8c4b2dfe063c46085f7170d05fe697817f19b9122e485956882ff171461a88030d8a217c27f84970cea1d6c539873326c60bf404989d113b2139c4db899f30da29d40af8087023e2d2c24589b111e2003c34885f7172605fa245c0dd0066264c46185a50152158c2af88af08fe0b1c453415f8b8a19d424b8a7502be179a22ec5c505920d6c52683f312aa255ca2c88ad262a179432d40758d2e01d2228c6750031110e2e186c710461bca220c8012992179a218c0191ada29bc66e442f91b626b220cc43117be0b921ffc83b0da10d16165834508ba032c9fd43e990561c9a1e9c16b0645006e00d859e878b006c20c43af80361cda1b4c01b06d10d5600d8354875b006c217439b8036163a1b3c01b18350bfe00d82fe8647006c54840ed803603b20cdc01b03350b6e00d82da8613006c523428180360fa2133c01b078908c600d8ab68347006c191418b80362ab2040c01b155501ae00d8aa680d3006c550406780362a7a032c01b1539014e00d8514805f006c017405180360202027c04f1ce633a2027cc1521dd00863d191d4803b434c0f18fcc8037007400d83091102013c5838b1b0d1e008454c8051156a062c02a86bd026210ec21f913a80a3008454c801b160e0c2400e8b1b0d1e01a41728443165e007c5a3843706be0cec518804db1fa006200ec01d1532008622283d2803b0194184801b160e007402a869d00d20b942218b2f00a600840cb8ab508720cec517895102e6007c0d18051009a0abc162879b16bd0196184801b160e007402a869d00d2014c010817305ca007c2218197156a10e40d1806500d60ffc2de405380ca01ac289850d0b6d0086184801b160e007402a869d00d20b942218b2f003e2d1c00c8ed50b861ff401080531532) (q (ReplayFast.packedGroup 6 0x377c6dd82110382616c773826b00560dc42f28ed709ea6244321853d2b9d047e1cf8ec1024e399408f805f0d8e1b1431e887d107a135c1f08eef16ee252208fc1271cca3b040bd8e03006a0e7c02f86cb0d921b1c2f886151db6012c1498ed709b212ec4b9897912ce252c13285e51dce06ac0e083dd1c9236ec08f808711450a4e27a82931ddd0a5e15f8066852700d40b5826904b225e4067894b00a215d415e8e7e84b3185476d804b00be09a426f97aa824f0f0c769817b1d82380c0b5839f04da049c76b84f504b2184477581ed0f8223f44b8828984d23bba12cc16b052e0a24321412782d609b40938ec107863b4c0bd8e03006a0e7c2f28ee704b20a5c74c8293107a012cb488eda852f07640ef8cb51c910a4e136805f03f24bfa136c0e101be3b7c75582bf064509660bd8e03006a017c6d08611028a18547758edb03da012c26c92ff01c203640698edf1b76377c27b8516824f3b040bd8913078e0f04701816b073e3684362826d024e0e0473f82590aa62c9c37196911dde3b5c76d804b0d0225944b389710c1209a4bba8ede84b30af412c816b0fb2182cbcc95e6851320f474c426d873e0e7474e8e7e84d7017caf742698d921b1c2f886151db6137c25d42658d921b14118c49d03f31394777417ba6ee08fc760839f00be368436586c706f205ec74b8295122e250c1ef883d0d76051431e417b963a08fc0bd8e65162e3bac08381bd1dce36840d28e4907860f1c12c8ed30da208c40fc81b90c1617546dd8d8f091212146ef8edb1d5a3b5a11fcec104170aec777417ba6ee3b040b5839f00be368436586c706f205ec48b82951d2e0f1c368860b07ba1aec4a381d9120205f611f80e102fa18fa0bdc3791d820e7c5ff805f80be39940b08ec080bf05ec02f81651c4e054c0d28e0282cb082c380405f82f6016402f86c91c923b040b2815d02ae3b8c7018e27162e134c1888eeb03b208442f886151bbe3b6c12bc5670d1905ee0bd8ee302ca3b020bdc17b1c4e055c76041a3810e06760dc8dba833302340c7c1a51c9105ee0bd82111bbe0854775814503b23b040ae8e03037a06e47738dbb10fa142c0bec4f71dbd05ee0a88da102f619949b2860b0da23b049bb815d1c0505ee0838e0302ba3b020bbc6cb0d8e0a4a0bac6290cde1d0c28998350d81057e00f958d0cd617bca1692d6823b20b4053836910a5024e45f8bf8811f1784afc4071a08a0df481f4013802601c4cc88071002604740098d2f00e2024c047815f0daa224c6c0875910e6100c0ba8bf5049620420bad5691869057e6c09989186a102c3ac86d51126288c4cd8adf143a4cd44db8937144a249c2e28d07311e30d45a5817304de122c5228199092a123c658865106b60b24b2a817b150205f41c583e7074e057414b408f9a5e01c404985c50daa224c009851b0c926234047815f031e306457d8b9115f234440bc817702ea1d64649845f17b6102cab4826f091629145128a23143a12542478927126e26dc32a873117ee52ac1f380ab0572230445a88a5024209920c7c15f1a5e01c4049808f02e61924c4680131b021d64542955d2a3a38ba0afc07100260476343986910dd024e339867710de61a46c0408f80e234bc009808f01260f444374093986a1924c469599115a289c36a88931b021d644399569080e32c422f8bf4811f01c46978013011e1924c4686bf23221a1c0498403092658f40d186cc81271924c469599115a289c3f38d80811f0b2cc4f4071822a30d40498d2f002601c465d808f2aba32fc33b87510b8a217c5e884932ad2122c2008a230dfe140c6548c932c0a4d1462a8bc7193d023e65f867719761d445628ac30b8a1b5444986c510be55745e8849304de55a42458a451446287438586ff091e24dc65e8ca910561e54b0286f918aa173c5e3838b193e047c2658c93023a057c04782c7306d01c6009845f1b021d640c78c351a5e54740b98071033a2f6a038c1730cee1d6416a85c50daa217c137840b2ad210045128a230e62140ca2c89272956343c5d783371a1a1e54b02843f18be03fc198835900e214041f583a708da06dc905419d8a0610042058bf4831f360442f86d51a5e224c2e28c35330e004c0c786772ad2288c5129459033a35d463b9345178e35120cecbaf2b6632020c7c8690cfe2fd2049c0931869057e42f85030e7d024e0af8d2f0b8a1b5444986c510be0d6c0498bfd13722d943ae8405059204546cf867710e6122c52283eb07620bc45128a23092a0aec4b08927126e21041d383e71e3e0e2a049c35b02be0f9469785c50daa224c009851b0d8a217c08a84931b022fd45a58677031e024c4b0418f859209bc3a8835b13a2248c49a948515c232e41f3838b16d21c34387812104ad057eaae8012815319dc36e40938ea221cc5118937144a249ca2c835b04de0b2424583eb07622ccc1f3838b0e1a1c3c1d38f1e802734bc4378289002610646c040138512004c0af8c350b8a19d40c7986d02e653f43f187db1006125c04980a9179e179a054c41b059e106433a84970eb613fc2e282dd10061b1442f899d133251644c0986f136e551ca80852b0e6a1dacc36826304da029404380dd02e60c1c05494fd266223041ab87e306da25d44b083170df609ac0ce86ff104a32020cec75b09fe19d424b852b09d23664be387188027) (ReplayFast.packedGroup 6 0x3b7c071811f00be07640028165043a08847328ddf1dd66354061400583b2032475580791dbe038c02f8e49000a3bac10a822b1cca26446ef40059c9201e476f80051dc6139c0ec807b1db602c41088ddf0aca5fdc5a440b19c9201ec76d80791dbe0014771868b09ce07640648eab01c6047c02f8e65016208a46ef815b0aca023470180bf062223342f8871081633b7c27381d91d56038c02f8247120226bc00785f1318a544203dc0791dbe001477184e700be1b24c0085f512e226ac007400581923aac03c8edf01c6047c6d0807b1cca02c472480051c06041c18893772d26185c305838f1db63b0473f804b09b63132058c1d900f23b7c08f86c92eb6043c763821d1dd65a4c2f88ddf1db65e4c4688422800b00d403d8e6509ea05ac0ec80c91d5601e476f80e300be02c4002808d010e377c6dd8dd1054e4bfc26d81171db502c607e807b1cca00d427a816b03b201e476f811f00be1b2c36480b11bbe2fe447e88a10096012476d8e97099a045c0628df6816301e476f805f02b60f2c775822d1da501ee0ec80791dbe047c36586c90d8e05941098215042239247698eeb1bbe0f34022808d1db6030cb4988cb01f2041c45180351c0501e60648eab023e13cc03c8ee300f639945598165054e392405881d90422377c06a808d017a23344af8911123605dc74b82bd1d8239fc777817d04d20c4470140b182ca13cc9b584d3005614c4253853f03a901ee03c8ee3023e08f403d973126d6134c0158531039901ee0ec80c91d56037c03c8ee3023e017c6d086cb0d8a01ec70181070622185c30593771d820de41c782b7048238b473f407b83b201ec76d804b01923aac06f80791dc605ac08f805f006a090447e89710512052c6ae82970056392429880871b7501ee03c8ee302d613cc30a863e80f313cc0648eab00be02c4732807b02763b0403c80e92c463b6a074c0df009613745dc407981923aac27980b100f604ec0748ec1056e399406f805f1b42053c6ef81671db6012c03c85f50c323baa0b3c14f1bbe02c408f84f300f604ec07484d31b7e17aa0a7cdbb01923aac27980b100f604ec0748ec1056e399408f84d301be017c02282c7029e17c403c8edb090257b477581eb00a901e636486c709ba01e209dc0350066380c6dd816701e20142074ceef09d6032475582b903b201ec0588e6501be13cc0748edb090209cc09d805101d6377c022862284e7017cbd78ddf008a4bfa0a2c2b71d8103a602581d901be047c02f86c90d8e4f34454890312e212ec2f883110f82380a03dc0c91d5602c4732807b1dde076406f805f1d8205144ba941e80f701ec08f9393028e03a40a6417b811a2282058c4f3023e2acc0b280b12b72550c074c4d302223b041538eef1c06008c2f88e4909e6368436486c709d605144f489eb12e2235448784bb2b7e05f476d8ee71cfe12ac29f8d208163047c0b28e4901923aac10982111da6377c06a80b1119a25d40bd8ec0819303a4760811f04e60c4470182931dc60f4c76382a7058239240648e7e852718b47608eef10ae29f2139c0e91d8213cc14982731dc50a4e07b816b07a6385c15382c11dde3a5c1498e7e84e717c40ef826b09d63bba135c05f001d077e4d989cb02f507162f880f700be059c0288e171d823bbc15382c11d2e39fc1498ee3109613ac241814481d33b0413980e903be17c47328edf1dc6139c0708ee31cca017c00789af0389077e1398e651dbe038408f805f0d961b241888e03006a077c6ef804504d603e40878e49011a077414a426b83be377c022811f0622380c01a82731cca3b7c0748ee301c23b0402f814f03b2507cbfc8eee83bf047c1888e0304e6399476f80e91dc6139c0708ec1063a3b4c0ef814f04d63b6c065951083bf00d408783191c923a5c0ef8049055a3a92163c0a52f510a5e36586c90296053407c81d9052b228425440e984e639947608edf09ea3bbc0b580e1023e017c36586c9057613a414a8e7f0582014407480ef1bbe36ec02280332c5a021412c88a101f2052a14ac2bb023e00dc12c8ec70622392470180c9819205f2139cec1023e1b1c36282731dc613d403382971dde313c1608e971cfe0a4c1888e0307021b82149c0370d8e1b1413482590b5a25e2139c0f302d23b0476f86cb0d8e09cc70b80511d2e0a9c77781452bf627a2139c4e702d2047c36486c709da3bbc76d814513d225c425d98010be22a24775426b9dc63b7c07081d904563bac2fa8184847f138c093417d8d961b141c0827282f73bbc0a2c6c70d8a212c15d84eb0e2d047e760811f1dc60e7c02f86c70d8a3bbc42582bb09d61c5c4f8894d07c1049e36486c50bc6127208fc23f02f6380c01a816b073e017c36586c7023e3a5c0248295122e049c732814502fa377c06995fd115105f60a281271cca0e7c36586c7023e3a5c14a891711fa2464024817b1c0600d40b5805f0d925de472480fd1146021c6dd826b03b205f2135d7791cca380c01a816b00be616c01581d12e1a3b5c09f8edf01c213844544145824e0e7c36586c7023e3a5c14a892112f605ec36485f10c22051430a8eeb1db65e4c25f8edf0ab6159c6ef95d70da60732093c39f0d961b1c08f8e97052a24844bd8289073e1b2c363811f1d2e0a5448c88d5009205ec701803502d6368436482711c9203f4451808d010e))))) (q (q (q (ReplayFast.packedGroup 6 0x389a04bcec100f2380c00786c90d8a025c77385e50461025e36486c5001e025c6dd80d30a3607e424d40d381b203a476f80051c4e01e470180fb0072034c26c8edb1072377cbd08478812f01e470180e91dbe13dc01c805f036a58842a38cd51c92156c04b80d309b23b6c41c85af1bbd034e1058116812f1e346d080df01a63aac6ef87b10ae2025a08bc0051c4e011c75240e980f2380c00786c90d8a13846fd849b0bca14947738dbb1d82070473280e9000a389c0ed81b51c9103a607086c90d8a003c270849b0a4a36ec6fd85e51dce001471381b51c924db4b9b83d51ca101e603c8ec081631ea438a40798162399436486c5001e3bbc272849b02de00e40028e270d8e0aec0748eab00f23b7c27b80f70646385c1608e971cfe211c154871713e2248207ec63f105a191a058c6c50d92003c77784e5093606e46dd8529016103a60028e27008e017c22a40a39dbe01e629285231b76071c773406383b6078c0f38e491bbe5ff4775400f83f2003c732896511be25bc01c80051c4e01e477180c900c6380c0b780e904da028c74b8e4902aa3b02074c03912de003c73280c912ce23fc00289a91c4d035636486c701f9018e01c896f001e3994064896511be0014713804700be035403181451d5603a476040fd8ac212e2074c0051c4e0ab42088e97062e3b4a06ac00f1cca25bc46e896d122a0014713805f00b6037c06c80e11d5636ec76f8a0505363b041bc8ee702fa151c0128e7e81930014713804700be078c0f28ddf1da60c7475580df00c60aac1938e9680f3003c732896f11ba001471380791c0603ec2f19826818b17ec11940a381b206b46dd4079807225944b7800f1cca01e4724800f1cca259c47f805f035a36ec06c824880f3237c0028e27008e017c36586c90146076c08185ab0bf622847758edb011a021c6ef8dbb0b0e575c1178ed302663a5c18c8eab1dde037c15c8062801f259401c8079001e3b8c2f180111c05003e0fc896f00720014713804700be003c06780f300c6030e0a28eaa801f030c76f817103f225944b88039000a389c36486c7018a3b6cbe2823309723bac2f8855b001e3b9436040c592de25b40028e27008e017c36386c509e212cc153806301c63aac70b82c11dde3a5c76085ad1cfd030e0b8896d03f2272c36386c501ea13dc0288647054e02fe41e87171ddd02f674b8ec1055239fa03cc96f11ba001471380792bf2380a03cc965007200460028e27008e1b2c36481b9034a36ec724808702062282007c0051c4e011c36586c9041e08647248ddf020605ea002c05f0d921b1408f80051dae00447018107062217c403c8edb2d263b8c271800f2d1a1272007c0111c06041c08f80791db65a4c771800f000a3b5c2ef80b1837a3b9a03cc00f023e004470184d30422377c18885f103b201e477581651c92001476b86c909b2095c068819c8023047c00781651c9205a40028ed700721b2c36480fd016207641088ddf008a023445088a312ca232c11f8ee3002221f409f84f11dbe5d5476d4011800a3b5c3648039023e003c0b28e4901fa02c41088ddf008a1b2c04688a112ca08fc771801112f61b1c2f8861504663b6a058c11f001e059472480fd000a3b5c02f86c72b7217c4058897304663b6c30a8ee30bc6587411f40b1823e003c0b28e4901fa001476b80390d961b244b3823f1dc618541328edb0bca012c77388a300f7021c0e08dba80f3003c0b480051dae047c36382151a92134cadc86eb1db6380c2f88ee309ba153cba38126801f01e408f800f1c92088477580b11c060c4405e85f100f63b6a058c079001e39241108eeb043a377c0028ed701623b8c2718e6500be049c4b388ff0df9003e0028ed701623b8c2718e65001e380c2f181272c260262007c0051dae02c477184e3023e017c36383110be2003c05ec11f0622399405e80df01c23aac76f84ef038902f608f83110c36187c03c81d91cca017c6d086cb0d8a4ddc1bc838f1cfe3b041598e2d048d003e0078edb135625c42a740b180f239940028ed70072047c02f816b0162357472480bd1dd608ac6ef804501a6023414b40bd82d6047c0588d5d1c92399403c81d9000a3b5c02f80bd1db613342ad82f50196377a05ec05f0d921b1c26c813f1dbe2fe42af970b11f902c603c81d91cca001476b86c90d8e1b142f886110c2a3bac76d84d90a9e25cc4af8967119a272424d851b00f639240588ddf04523b4c05e88870d4502f676d855b0abe165476f40b181a6314203dc0051dae1364363854f12be01e4732821d043e377c7698567066501e6732811f00f23b8cb9886eb1c923bac0f0805480f3047c2698e03000a3b5c02f84e30bc6049c4b3896f135a237431980990be21904724400580f23b7c0648eab0d8e1b1400289cf1dde0ae427487ab0e29001677789b1000a047c03d95b90be2134c701803501923aac03c8edf01c6017c15c82591dc62114602407b81923aac02f8e650e12001403c8edf023e1b244bb807b2a9a1bac2f886151dd65e4c76d407b823e00142698e031cca00d40648eab00be3b8c03d8edb01d23b0203dc0791dbe3b8c273899300f6047c00284d301923aac05885f12a22156c50840b19dc6380c72497351dce5e7c2a581cc80f7047c00280791dbe5cc43208ec11dc617c427381df04d500160648eab00f2) (ReplayFast.packedGroup 6 0x3840078ed7000a389c02f86c9016e024c775807b1c0603ec12088fd120625c446f899317325b4c76d85f1012d01ee76f80791cca024c77580991b7601ec0078ed700723b8c0028e2703623b9c51a85f11631024e049807b044a015405bc09300f2399401c8edf001e001471387c50e4a1efc3e581e503ce3b4c18e8eab016e1eb41728019018e20f42f38905133227f45158889113d031e03c8e6500be512a05bc09300f239940028e2703ca3b4c18e8eab013236ec76f852701c2017c600890313260ce4777409980f6024c03c8e6500723b8c0078ed7000a389c6d080e5013207640f281e72bae3b4c775853d0b0602dc3b8991681333b7c03c8e6500f6003c76b8093035a380c0028e2701f6038402f8bf911fa240c46f89932da65c1c2f880991db6025ea88979f0ab6146cc768eee812701ec03c8e651dbe00147138ddf03c6024c70180fb019202146dd80051c4e03ec03c8e651bbe078c76f800f1dae00e477184f500be36845fc88fd11fe25c446f88d52da628142f88379018e3b6c04b863c818f136c06a4097aa224c2cbcf968f261a121c2c284570a9a27d417b409380f239940028e2703c63b7c02f81ad036236ec77380932f7501ee03c8e65000a389c7248edf01c200e4771800f1dae031c0438dbb012e2354476807b0ce65e442f88b1903a1026676f80791cca017c07080051c4e011c37a81451d560c7418c8c4080f701e473280051c4e076c76f80e1001e3b5c01c872d0f7e1f2c773854b038e5e7c7018edb013201ec2f385ff133226dc99a865503063b0466787cc818f00147138103008e1b2c36488a3012f23fc03c8e65000a389c0ed8edf00be2fe203cc00f1dae00e477184f51dbe0014713804700be1b2c364817100f2392408180971b7600cc06e80871146228445e80c71bbe039c02882a71162136cbcb97f71db5031e0028e27020607bc064408d800a389c023805f0d96040c01a86c9076a02346ef812511a625c404186c71a565cac0ec8eeb32da5eb4051c55b097e3b6a04bc00f1dae00e477181c11dce13d403c80971d9a645ca93969d0cde50b204bc00f1dae00e477181c11dce13d4076807902e21b1c2a6887d0c8e027c43f825b178101e60078ed700723b8c27a80790be221f203cc0051c4e003c76b81a51c0603ec01a8edf008e1b2c36480791402238445181ab00f63b6cb47979f0ede069c6dd9889010a14046ef407b8d921b1c063407983563b9c03c800f1dae00e477184f5000a389c6d08eeb03fa07fc6ef8ed30a020c943cd8a4f2f7e1204b004079801e3b5c01c8ee309ea3b7c36486c710fa069c3068dbb1db6037429384db04aa12ec6ef89710a022634bbf4039800a389c01c8e6500f203ec081818f1c0501e601c8e65012e3b7c27380051c4e011c36586c900f201ec72480d31bbe09ac4d588a1010a028a069cedf0072399403c807b1c92034c701805f034e14046dd855b01ae06ac77340d781ba139c2f0822280f7034c701809709ce01ecb9a8ee680f7139c0028e27008e017c36586c91d8231ec4d5807b1141034e04b84e700be00444d58c7b1d81025e01a8033033a380a03cc0790072399476f80051c4e025c6ef81ef1c9206ac773805f034a380c2f081870147069c6dd40798072399476f80791c06001471380a30206063a051cedf0072399403c8e030146377c04b80d3034a068c7244097800a389c2fc80971dd5034e0028e27008e1b2c364853511c2034c45140a39dbe00e473280791c06028c06480d380660672064c0d7001e3b5c0028e27008e017c36586c911460314470855b0ac204d476d85f12a21028e03c81991c0501e60078ed7000a389c023803501f601e477580a30be217ec04b8edb1bbe544406b855b018a02140468dbb034e3922062c6cb0d9215b2051c0051c4e139c0514079800a389c07d84e70bf22ce44248ec080733b7c27380051c4e038401c8e0300f23bac2fc81e7019101e601a800f1dae001471380c51b7601e406485fb1db6034c2f0979f0a963b9a069c0052ef6389a064c0051c4e028e50080a311d101e60028e2703b2078c0648ddf12f6575c03c85871db503160028e27006a031406981e31bbe025c05140d3800a389c07d8035008e017c36586c9048223f446f88a11402021404b8dde818b017c48380c90481028e02f814080733b7c27380051c4e00e40ed81e303ca39246ef8ed303620c747738eab035a36ec0198527132e032204bc00f1dae001471385f10bf65c8c76d403980723b7a03cc6c90d8e17ec25d403981c2139c00c824501760614316800f1dae001471385f10bf63b6c98588552d1d003e36486c5001e01e477184e3047e126c70180a300f23b8c36286c9001e138c24e85df1dce08fc70180051c4e1b1c0d88e49020606f47328063012e00e476d4097ae7a589c0624039812e003c03c8ee3047e380c36486c509c6126c28d849d0bbe3b9c0de8e6500c6001471381b11c92040c01c80470d9620e46728ddf1b76023445188cb14bd025e00780791dc608fc70186c90d8a138c24d851b093a177c77381bd1cca018c0028e270362392408186c70ab6010c76d88390ae6377c77585f92b9901e600786c90d8a01e470180e91dbe13dc04b8e6502e203d40fc849b093a146c2f2975d0c8e18fc7739681035612da04bc0e91dbe025c031c00500c6)) (q (ReplayFast.packedGroup 6 0xdfc046840f1b2230d4047c43b00a90236235805f00ce0dfc1a1808d26964d243f18397181a10d41b0408d873e2e6a033c39f08d6019c041c1652b724efc038406788d6017c0ae83a5073e11a462080a10632023c7dd809321fe0acc03381a71e9a067c4a4862b108e44ca033d0d903ea015202fc469073e019c0b2846b0496550c08883fb2b7201c4234909d0106025c2358b9d00ce0e7c12580bb08d20594235954302220fecadc805f10ae007c0798367069a1fc2041c39f00ce05a407984691c2e020c84e80970176092cadc863910ad020e1cf806702ca11ac234831307fa092cadc8071b02a2e6a033c39f08d2020c04c846b011a023c04980b1017e20f403385b92149019e04182bf00ce05c419184f509e2135c04d8e1506061e9c04e903f00e2412c82686d908f61c6c4f5890f12ce09d424d82eb0a463cdc0e09052813b1e9c1d280a320ee427c85086d9017a1c6c85489e9016e232482e97b1013902fe05f90450176211c82b40bf873e11a4041809901461ada05ec8872f8a157c2ff895f2d1502de1078054816318b41cf84690106023c049809908d60234189824b00aa10d40519045207e2e2c1be98e707f23032051c3a503f6027618c8fa68137428c1d2904e81330afc2358469213a41240ab808f012601e483d82b3012e0f8c05d8949139e215c0338171064613d426b90bb218230943d3871a812f211c860409386865942047c2bf08d611a41c9825f06960d0c9af93ef32b62c2c3ba408da13642b41d29046810730ac041908707524122041c3a507464102021cc3b008501ee1fd83752a8501e66078bd280c71f4c173405f89a60dacaa1405d97ea225c5f940578f3a0832021d23b187644e41d49288807320b463f403380de55f2013c4f101266292008d84109a60ffc9bb400f8cf62fca002c0390022380c0138ee300ae010c0318e65001e3b9c2f080051b76069c0468e48800b009c77180111c06003c77385e10072010c0318e6501ea017402b80051c4e03ec019804700be1b2c36486c7011e0ed44698083010a25c46ef85eb01460332007c039001e3b5c279804300c6399429f80f50b6e156c0138ee300ae001471380111c0603ec01980470d961b2436381c11b7601e476d84bf12e6228c04381ab1c9101e601c857300f23baa02ec1d90087001471380111c0603ec0138ee300ae14d4470800f1dae00e4363805d0ab6010c76d85731dd601e4b118dba80bb1b2436580051c4e004470180fb0066011c45188d5004e3b8c0078ed7007213cc5298dbb011e02147738ddf0a7e5fa2013c011007201ec04b805d1bbe009c0078ed71b8a165203dc09700ba377c03d8edb004e36ec0078ed7007213cc0028e2700be3684bb58501013a14fc72482191dce19747754097807201746ef80eb00f63b6c0028e270022380c0078ed709e61b2c36486c70ab615ec77585ff097e25e44bd891f11d228044e081ff1cca3b4c0b8832700a2577474b405d80f63b6c0138dbb000a389c0088e0301f600cc02386cb0d9202144518973012e156c02e8eee812f1b2436580051c4e004470180fb0066011c0138dbb010a228c4658a5f0072001471380330022380c07d80271b76011c36486cb010a229446080631cca3704bb5407b804e36ec0028e270022380c07d80330072003c76b80470d961b2424097671dd601e4bbe85f100f6377c04281fd163d01ee04b800f1dae12040138dbb00725d9c77580792efa17c40028e2701d6555428d807b03b207cc3698e48812f009c6dd8039001e3b5c24097671dd601e46d080cf01b2036c06895551cca3aac6ef85371b860c542da407b8022380c0028e2700be28043e788e1151a507473297970a02392203cc0051c4e004470180fb006600e4023855b0aee377c068808503fa031202ec6c90d8e137c25c4027801e3b5c01c85430022380c27980051c4e14c425780272f7a01744bd88e900f228040318e6502e203b413f864680f300e40078ed70a62009c2a184f3095e5ef43b881c91b4217c4373863d060a5ffa02ec00f1dae00e4b118edb1dde137c36486c70972156c5294011801e3b5c01c84f300f205bc0088dbb0a8603c429884af00a200acba994b530bd00460078ed700f205bc01c84f3000a389c02f86c500f6004475580f70646385c16080991d823bbc74b8e7f1232247c26f83a9121e239c76d972d30520de42f8812d01f204da008c07b00ba003c76b8079006600e40028e27066e3bbc26f8edb09025e7cbb3851b1dd6025c45e941d002223fc5468e64812f00e40078ed701565ee40438ddf0136392203dc07b00660014713804700be025c48b80991d56036c45989cb1dde01ec36386c50161026603c816f001e3b5c01c84f3000a389c36380f70646385c16080bc812f01ec03c800f1dae1b1c36289e9017e1dea03dc07902de00e41538323018501e61498ee280af17c401c800f1dae001471385f90bf63bac2f98eda8067003c76b8039006a380c01b8e7f006636ec02b8ee30a861b1c59584f3000a389cb118969095e3b6c3138eef0bf63b0442a884b161d015e07884f302de2a3c0284039801e3b5c0028e2700be1b1c3628edf00723b8c27a80791cca038403d80350066015c7018dbb02de06b472481db2f222fe42f889010c8625d441e8e231ddd024e41588370c8501ee76f80791cca) (q (ReplayFast.packedGroup 6 0x2c640498f5d2322461406d82e90a5202b2049c6bd0bde61040b68f551f3221c409182dd04a6019c7ba83a90126061c0bc818482db0ba404389c281931af42f781bd03722c640b680c88417092c0d281bd0372007c58c816d041608342f7821301931914bb28ad107ee0322109c5ef16320054107863e84233e348be92bb250e495c958913101b614a4bcb81571ef62302107c4f707e2337c6398cd68417082c10d420d8cd6082e3f0863c8193337c06441ff87ee225208ac1f31a01023608a808c81930454064405d822a017202fc11500bd019608a80648127045404941fd822a1fd20fdc1151d9507e608a8bac83eb0454cb341f3822a105a0f7c1151ec9079608a846083c304545a741df822a2f020eac1150f91001e08a800683a30454a1641c9822a52a20e3c1151b09071608a8ca283470454a53419f822a52820cec115180d066608a8b54831f04546b54187822a314a0c2c11518d5060e08a8d78830304546ab417f822a2d120bec115168105ee08a8c7482ef04546194169822a35ca0b3c1151b01059608a8cae82bf04546a1415b822a336a0aac1151a09053e08a8d4a828f04546a64145822a36220a0c1151b3d04fe08a8be4827704545f94137822a30f2099c1151aea32c46c08d451ada30d441180be825f219c2e88e54818f031c953412db082244a093c1151b02049608a869d1a85003e08a800e82470454a1699212c8d047e0de81a50cdd047608a87f0822f09bc40189d6820f004c61f41058d821a6c8ef40df82d6041a05bc5c3100202da048c1171d89016640e878304de1d7440186c5080a0b241ad885d13ba4cd445789612f4e60841f9847d020a194c048818111de23cc4a388a5126622e414780df124a273449b8cb9076e0e2c381815d00b24dca06fcbf701be52aa08bc26f0eba200c164840506b625544a99459124e24dc98a94ab07ce0edc1c584e5056e3c7a085c6c70f062c12073c85f01cd03e63c380f8820f553441786ce820732d4c2081ce81db03b431a91d50bc241b207fc425078903ee402950281f30b24281885d2caa65449f58a2f0f8503de21c80f582f20b42078c2c901e103ce28185c9054903c6362875700e624243d489cd1971034e06985dc81db18d42ef85e520dd03ae034988081d320b41d740e786be10d42e499a702fe17249b3405b806a054ca7a405980b2016c1f040e5820e16c4188402f854200ba070d0171f560e047fe40df81b60cfa06ec36f053d035e195980306590356165830d0e721802069c16509a6075a067d8751b3a3e7c0f3837a808708dc02140c9978610aa063d2a50bc242b2062c4370cb1030e3f0994e802b60fc3c78445301a0d2c6ec918f01fe1eec42b8d311aaa005205fc6c50ffe0d6c43085c312c20bc205ec413011502de4308acc81631cec17140a3905a0932013c613004d02760a9829a81370af41ec40998616537a045c46f003e11c2041c85f05c101ee29c86f680f346ec87683a9234d01c63f0866e80bf07341cc81d68087022c02a401f8696010c00f805f19ea045467c405fa696007e02f804308d603cc2348895003e322c12787f500ca01ec41795cf2ae6385c9bb807100f101ee02f8895105e11a464595cf01e6007c1278e1700e20afc03680192ae64ddccc3824b00aa11ac19b807b010630d46c08cb11d261d4c05487a71ab2219c1a1805d060235b43f08b268107225c21c8cae80f732ac21c8d7a80e359445e4839c80cb1184638405f814e010c235807b00ca31c4038805f13b501c6021801f00e21182032c07b0496093c021846906a601941728083290201b408e87e1037206f40d28a8710ae05d433784f507e217bc66f8c5680f701ec053846b08d220d4489964b10f6085a03dc46b14b2092c12780a701e611a40a3866512260d9443d8b0d19ea0d2c03d877480bf21ec02f409787361b02049cb8116f610245b5407b86ce4e3a02fcde900bd019e4ea935e8087019c021816d08d611a40d2807b2aca0fec085812c80f7092c02a8115049611a4021839f09a601ec23580931ab63102049c07b08d2092c02181a5073e134c235834306321fc45cd8cb680f7010c0b680f300f601440dc81a5037a092c1cf846917361e9442b83f106ce1f840ba815e80f711ac2348b0d06a6322c3ba406780ce029c03882e480cf11a402181bd073e092c26981a52b0a019c2358c413062356a036c32310ad019e23493ef08d660c41cf804309a60c3c7c0834b06864d2c18c8395192e1fc465b843515a632ba021c24b0085017e9a3842d1795010e021846b08d2017c16a83fd069636443ba81ab2659010e645846908d6017c00f839f00da0b64207806707f60fe468d83133012310403c81ab008621c4619406d82ca01ea02fc067073e03cc1a3834305ae01b405d80830fe2017cadc808f86ce215a02fc05f08d611a493e815d1882449404980fb00f247f46418122811b35d444b8d72810711ac475407190522142033c067073e11ac234807100aa0234041911a811b04bc0fd8c4106324052038c39f08d611a4038839714b61f8c6448b9a80e3019c02f808f011a0e141a1839f08d6015404b934716ba01c4adc94371c1e0ecc0fd91eb06323fe204bc343069611ac04b87751b221fc204bc34308d64d2c2498c8b2a450236047846b00aa30d421a8d911819019e02f846b00ce) (ReplayFast.packedGroup 6 0x2865638164813b05940b3843702f5021e42b8088810b0d2c02d889480df0874029c4250826108400f8465008606bc0878189031a06cc0db806f29a60d2c1a38349010a2e9c763807d010e014c31d8c450985021e5d3807d2d3e16fc3cd85092aea021c19a873d05a6164c2408118810f2e9c03e93510542131c08c405383b207f40438c450f364eec2c6859100a60a842c04087882a021a04dc897186902161a58425082610840c681b3036e01bc0ec801f073e04e41aa88951642021442b4009803e11942108413001208e4021805503661de406788cf2cd6239417c83810a4e303460884390932224461a4009803e11942108413084a534c0449403063200d41e48b9b03fa08d4190818d0366002420a81ef19ad02261a588948013119444885590a36007c11c8dd3038a0764a018c7910ae0c6431683c9333e1fdc00c81fd07ea5244402811501b2090c47e88ff11be50740d080ab2a5e00240ef8f3b088604d2043c0e107ea5244bdc88bf0485021641e84f107e213dc2c681d11bc231148f2929b1c3a3a62037c21d0442119400f967b14763d9c02dc06f10ad012ea6f851301860b92024c007302a001c037801f02e207fc323404789fa02ea003c171000e18fa01ac59703f9001e00380350352022a01ac0070116007c27b863d0f7613d401a80070496070c0df87e102ea18bc0434035800e092c31e958d01161f840e181a902e9001e2268005818e00141258007006a17bc34d87e131b1001e00380c703b6001421f84670866092c00f81710d7a01fc094887d0f7613d402a87e10c5e07040248b3b023a34e4183828700520524222816100c900d6023800704a2031c0ed843f08ce007c0b892872152493401a807f00a212cc26b84f707ee4a4c6398453252a07f408e804b0032038c16e81210681011e0b8863f000e031c0ed8005087e119c219824b003e13dc1fb87e100aa011c0248b3b1a8e0dfc0fe40498c5e19cc69f801903fa35ec65583890305011e0de8d3f03fa35ec65580f51aa5001600280c68017113444a4005813609c40d5824b034e05cc233843304a2001c00f823d107a002c00289d3008e443c88d912f220e411c7a68e2b0142329429d804901b622c459e945511aa25241d083ab02020f8c1c18a0911ee016c042820300a9016e7a680db0092028445a88c10156146c1dd8ded0f3a50ba023c00b107a026c0d58171034e05cc2338007003e016c023924721363d6c91380db055602b4003909b0bca21f427a927e808f05c400f800708ce069c0d5809b107a002c02d82710a76011c91094b1211a0ab41f0894511aa0274bcd9250808f001c2338271001614ec0b8801f034e06ac04d883d00b60adc02383e1075242147b980db011202b6afe898e8113001c84285e510fa13d4917404782e2007c0038467034e06ac04d883d0016016c4a288d5008e3cfc04e979b1f11011e4a4804702e257f459e405b808e274c9189255216a3e2c94283a902a6036cafe94548017001c0ed883d013606ac1258171034e05cc21f8467003e08f404480ad00b6055c0a086c3212a42247a182e91386002c48e4141855a0adc911405ba452429c7c1924b01b60ba415580472bfa016a056c87100aa02b49a581410e8a626408e414180aa10cc08e81411bfa081c05c8c9c828323ec51b8433023a37f4c3380c9011a0cec0b340c99ade0cec0a040ad9dca049a044c09b04e206ac12581a7003e022488f9105221a3d2c43882ab14a2036c17480551f72113419e8127125a4484a0e97fd0c964472044c00703b6026c13881ab0496069c0b98433003e08f4056904320823cdc734905314a2036c174887100aa080c47a833d13862544497892d0016022448d895b05220abc20640ad86fe09c40d581a7003e04a443e87bb09ea0fc42878c13012f025c056409b84e206ac1258171034e10fc2338251000e007c2268445018e076c03f812910fa12cc3dd83f101360c1c08e806500aa2cec06440c7889a031a0edc46711d506f635e85ef18e50586287812b826203f66a2889702bd031eb08801f03fd025e3b285290a463d42033c1a9034a031a016c421014e0d2c1fb847702e203f442840278ea62bd451e401d8116112c160801f00da019402a831f0686019c03594e309a60c7441e8379001a15446d6801d055a0ea452c802d0256009c3a7402d82c237bc6004027814e386c013885704f613c42d38096804f0a14016885110ae20b401386c103f65fea095c2e5191606ec1a58871068e0e5c09582e500da36b46ed8182803b06f430181db003906f687390d303ba3ed20ddccd905e6338a0dccbf51ada2ec4658419f810254ca07dc5c3103e1a7407d412d86ca20bca30812d079d02de36280b6830f1b94a88952e830b10dc34a938282db20ac428414388121932091c34b08961c72015c2772ffd008e015802302861c1a064cd3f0ebe335a056d14715364502049c19f02cd021e2f7820e80e333742828166800f06ec04581bb034a5474226824b034a06f4003820d0d8218f42898070800f092c10581a5037a06e400f85ef0d7a03240038087250e3e1494d82e90245001e35e85ef034a06f40dc8b1924ae45d493b92671efa21c4294800702521562043c83d0d7a17bcc208b19056e024c7c6917d2262084404383a9138648cc16e806704a5024e15b85ef0d7a)))) (q (q (ReplayFast.packedGroup 6 0x352012d52f30ce2b8ca8896510dd10076012801d203e07a49544025a3863fa410091c4803b07b499940038696112c023844d088a019418e8317063e10fc1a3834900aa225400180a708ca215c1bb8c8b11d6619c1b3804f0fba594c072816f004a013400e81310362042402c86c10d363cea02cc0af2ff616343338e6e808f0d1c2268895000611940368a5711d5011644b8d588007112c0014025811a35ba005c04702cd000e1a5800b08ca007c0018025039a016c03086db00b2119400f806100be46ec02d80250696113400181fd0fda0c5c8d382ad1ec6073418e8fe901a20114834815d13a620f41cf843d027a0efc031937280c3000c232801f004a073402d810f30b6215a02fc317003e000c2328025039a016c02a805f03d601841cf86da80c30d2c226801f0006119401281fd00b6073402c807310ae18b4037806080c7018c26b806880e704f4032406f8582016c00f800308ca00940e69393087a0efc031834f011d018ea1b98090e8239ba030c7772eb62ac202fc00308ca007c01281cd063a016402d8f25107a3ea480a900102ba0ab436d839f1921016e0018465003e00940e6831d03ae01641a5883d00aa11346e981930d0a1984b4281fd0d7a156c03785f105820c5c02f851b29c201b46f0805b1e1630044808903128e264c2d080611e05016e8348f631fd243b403c97b9281e1502012d37700b20154232801f004a295cc4a4025863a06ea001c05900aa119400f831d000606b49bb81ba8007215c1a5844d03fa0c74077805900aa119400f805b05820becc048283004a1e441b3843f063e11143b7954d0376000c342405b863a119400f87ed00de018c02d807307023ea40ee905e80e73fec0ee916680df1fb40c984a30702383c0f18ffa80c706d404a8465003e118cbad974d141605ac087843d0c7203acccb996e80b7195c8bc4059868610fc08e40538316065c2bf82da809f05bc259404d81fa34fa01ac0350115012e37f818e807b208c079403b8066022a01cc88100ca661c050403588ea0026201801f08ca0024014803503b200ec20980532806012c01c8b9b009e0d0cb0283130636013401e8c8b2ae500f61e08cb103fa0d6c43081671af601746ba80190ea602a46ac805908b6337428685550ede35b437f803c80b3289451194590c1e2ebc6a287411ad90136b2580a70066037c69a4039805200ec2098cb10052007c2328053280610840fe842500760cdc201835b02ce35ec02e82c92caa25544a98927295635b458588091aea00e40268d4480a700a4044404f905e018c1e480390539012e3ea80390b1100f60dc8c34807700ec232801f2806104c050403b80760d2c0ea403b807600d401480090d16119400f83370806012c05d9403007a0b2421c93c312aa4fac4938a3729560cec027808d1616063a027c0c916160512025c03b084a04ea01dc465003e00ec44b9403084a2fba01dc2c9006a10e401480090d16119400f83370806225c05d9403084207f49e1895527d6249c51b94ab067600ea01ec42103f900ee6b78b0b1acd00d61a58029112a108402a8413006a00ec655842517de0b240c1883d00520cdc20181fd0ffe012c6b38b0b101235bc01c86c71a7e516c032803d0031012e1648b312956248c99a8059304235bc021d60500c900ee02d8413112e059442e80290012119419b8403084a057c02e8421103e0b240fe835b00861ab40aa818500ca00642e18805007660340c74043912e05941ad805d05920cdc35c863b0086201400c4043912e057c0c085c900ba1d5c40f885d0076063c585808d0d8e258cc72810b03dd00ee36294ab12521f4201ac0550052002400f83370806059c6bd841310b632c42a2842517ea10841648c350ffe0d6c01a8d6d037252ac3cf8923124e1f84039803b266a289466e83f314ee64543278d58806b2fd46a28d7b02ce1d4c3458337161620246ba8823006a33743b780190e3e63f46ac89250d5a1a0c1778713014a62aa01ac16710b635ec34587bd166a3564356811480534d2c1724009a9a60d2c03e808508ca100c0048413084a1084021806f00a60c64014806328b62252014c14b062200a40899809015607f40d08065112a0c6400f8337006a2fd40b38d7b1a8a1ffc413804b068e032c190806d022a619c5da8c59009e19346ac404fb03213542f482de80971ffc1649655076225543398927309e073a01ac1fd086e00d4027889700962fba027c15f0126574c0f0404b8ffe225c1d885d70ce6586a021c085015a002603e808508ca007c02a804303e222542128421035e06dc0fe804b057e0c64b28806d2cd6033c03d8c23070200240f581e71f65012e00f8465010a01f4021841300aa07c41e480651736013c54a81eb03ce17bc0258fbc808705240a68cb50222010cb8a889480fb021c0b5834b08ca007c063889502de02142128413084201f406d85ef0a26030a06dc1fd00aa0dcc06d83c917362a5403240db86325944b3583810ef101f600f808702d61194063805503e206dc2108413084a0d2c0b7807d010a5a7c34d94df119e01ec5cd8be90011031e043816b06960214056c465003e100c2098239046a1094210831902e606341e480cb188a02ac05681770276059c0af8155013a1aba056c0ab003202b45fa8c091ab102b61e4889718e210dc54a40ab9962) (q (ReplayFast.packedGroup 6 0x74225805500da07cc34f957b146628bc4c489512caa0404aae80b10eaa13ec2b484b12a5e05a41c6805680db00a400e844b009202f404e816501920b940b3817b10421dfc0bb806d027659549f58a3711120184088406d805200742258055017a0594172817702ce1dc4165865f030203dc02bc06102bd007601480c905ca01240bb8167003a04043b88425059609fc1a1957f2d5a162c186824b049e035c6e895d709823e0200ec029017a02740b282e502f6059c410877f080a59549f58a3711121a2c03681d90d3e049c07981f3105a4c7498d81133152036c03a81b5003a02c4051805725450126c0682e48063022c024938e805f0054172402da66a0bc200ec1b70cc206ac00e400f816e254a006c0071dca015499c8031001e017c01a8009001a1b040178db109ee15e405082810c7e1a0c2a4816f1b2d00360038031001e0154017800c801f00bc01880072db601cc1d69819312202c4ae580a9005a19cc00396db00626064caa805f00123b9402a8f1d0f5a003c0774073800e00d402f80090062015413e802f1bc9003e00380350866017c21084132db63b9402e80cb00720b24130800f003100c699c82e5000e3b9402a974d032a01cc066851300be00d40048445018609f40184073800e01cc0038035088a001c02f81b71dca0b943f080eb006a065c219800908065b6cba6817300aa0174065803903ca042c07e82cd2a6e21841ad82c9104e0ef4360895327d60a3422b8a37011a0cec08c40318216143a017d54d000e111401a402d80aa025c0b58102801f001c007841300bd003e2258055000601fc31e8867000e18b4090807b002a00a40168085018e553409380ad2db6017c0589917051618fc201815102de168c0478191032a00bc0948071001e05940bd80c502d100be018802f010d023e02f84032db60154001808f1c9e36cc09285e503961d3a047c01500aa0c9404783271b2e021c339812982f6049c0b281c703f20674094814f027e03140a3412990c2170caab84c9100a04da092cd7d10b2393c2a8849709220adc0cc942e8243112c22281208247108409641219dca01540b38ee501fa1dfc31685c315da05ea00dc663032a006a08cc60f1a5d04561f8887d03a5044e28986a503ed04460928054821f1d5424b93630f4e14aa058c02919ba02f4058815b01f3225c00a85b28163321c0ad810f112e02c46088c57198203e40498bd481f310dc0ad87ff080e1d84c1083d70d5e03e49f586731992333451b99572af60152058c10f190e056c44b807b1822315c20380c719a602c45ea982104de4cd41788018816301ec058410f82b6220444b85b301bf0354210847700c6037c002c00510ad023eaeb808f2b95042e09581e48213225c1614105884e356205ec43f0179040644b813a81eb104c07a40ff95ca2d2cabd8a9681eb10cc04540f38392059a04bc62519be079c04b404b809605a2077ccb3020903ae34585ef13421a6a017d351098e00ba072c4591dc20392074d5a9060e667419740e5a60a43b2071c167186a2fd45228d6c81c30154125807281bf00b4abe40db8b9666bcb3b40abb1521e7407f40398f3a02aa016c02d007103561a5803881a3269c01c40cf824600e200ac0150071032e3ce81fc8193286c01c40c7962200e2058d83d007102be3ce81f4815b0fdc01c40a98f3a0ac2050c79d1bd9027e64c8038806300c401c40958c0e00e2049d83f0071023e2e38038811351dc01c4087a90600e2042d48f007101f6a0c803880f71e3401c403b8ed200e2019c033007501e63a580b0804720ec01140758db6190202fc05f011501ce210805f00c501be22380348093012401a403980720062032c18d01d100ee02f803a80c320b4584405f800611da029c1790152101c1ad87230e420fcc9f8985480872084981403985ca4d2c6bd80391956010c0c187fd00a630bc203806118e20f5c20f8bef1a7e017c001803919560d6c21b80430306101c3fe8821260617146a98363145e0f5c5f784250896648402a8cd72af60fbcc4b8d0080c300e46558053185e0d6c02181830ffa01642128bef076210cc21c806c80b31114045405385ca014c6ec8c7080a7029c172842100c6000c23b816d1ade207435b8a59007232ac02181830ffa0f5c5418bef1aa609e4184805b03b6001c2e5811e8073010c1f28f211af64f3c02a803900a6354c03a9561185d014e2098052808700a402181830cee354c33d8cd70a1a19cc172800300b2108423b805b03b6001c0d2809e80b71084a4e811f0d250166021844b030619ec66b805500b255745f74059830621c461786730cee354c0c58cab1af6010c219867b19ae1ff442d965527d628dc02d80591a7e62a4680957b088a019202dc673030619dc6a9818b195635ec33d8cd70f8e170c0304043830619dc6a9867b19ae143433982e50ffa216c02d8cab10e23bcc6bd805f17de010c69f85c300c630bc02c806d8d6e00d2031c4210115010e0c186771aa619ec66b850d0ce6016c65582e51de635ecc54809f147201b40318d6f1042010a036c2e500da3bcc6bd406d830619dc6a9867b19ae20743c18063831a015421c81730306017c5f789ef27d628dc104806190da34fcc548d0080bf1094045405b832e0bfa02cc81f06b61ee2027c26f017d013640f8b70808f111421283432936) (ReplayFast.packedGroup 6 0x40bf809102750046005849f000a0f94001811d05ca006441685cb088a008c06e85190cde004400483da802320b422280dd0b96008c28c866f01024c7402a8867003611cc1a48099068e03941b3813d00220e4403584a11571006e014882d088a03742e580230a3219bc040931d002a093c128801f0a02047c14c836700a2019c1c884f3087212840388c8480070b94005849f105a172c2128003088a011c01180dd061219ba001c2e50032002c001801b084a005400e999b00bd007601481f28037000434180b1092e19cc2128015147a25fc4e6954704c60c1c0e0887680071094001808a801700a4000801905ae0b942e585f1000a0f9436a8b9b003a006c4aa945913025574058800b092e4d8caa38263004219cc01280d50006007c1a6834f0e1a30c41b392c102c6508c2ce80d90a590096014867301621094433830700f202940da85cd0a5a0254084806c804300a400c801b12aa516400086d505ca0074aae80b126c6551c15a803704c6125c2e5800b27d628dc4c084251002015498e80ff06860c1cb0180252bae19bc334860d0c3a06b40d3815901da008473e880c804b10944338001060e580c89680a531d20254b26852f19fd006e019801d084a0b9402a85cb000a000436a801b0d0654ccc1c9521016a05ccb4784f301a60abc4f98069058a4eda00dc029003a00141f28b9b05ca172c00086d50162002c015801b1a0e009c0128c34804f00a403881670032000405884971002101c0138092803700a40b382e5105a0064002886726364c74288817300360fbc61a402b8032000405884970daa0b94019801d105a01540028867104200ac01e86b5014e05dc02481550a264d1498d86a5012a05a402580db1d3612c44ff4049800202c424b842510da28cca2c89812a8e0d0c0498263323a14ba01ec2e5004a00a400283e5003a00cc000802b104200640588497084a2e6c02a8093068600f40aa80af10da1a7c27d898b146602e44c080e9014a14ba01ed31b263a06440da9771060d00ce014817b18ee0074015c89701250076014800507ca2e6c16b801900aa000400e802b006a00cc54b8c03178a02449e140338052001400c83e5173600740158035112e00cc01cc0d5013d00d60148001186a2fd4137802d2ca900ce014800506be0f94015811d003a2e6c00080191002015436280330592557c9bf896b27d619cc2ed85d9146e4c7408b957b182d00ce410800506be0f9408e80010eb2006440080550b962efc01986730d060d8c13080b1145e1cac1f7994b323d00ce2e58005263a19bc5ec81732d6a21b2015c02505c90076172817b003a00962e5882d0336018c019811f03b50076014813b02ce05f40bf82d70032015400283e5000204740bb982104de0bb44aa957b28b20554aa398a90161001617280bd0009002ec8b84ad095e5a3c9d38772800b00a40b28cb1112e001401d807c800b002c058800502ca000400c803f01262f32005c029007100160148c0d0072037a000c00500020b9400a889700520004172980d1ad9001e0148105194100061728005000e002c06488970052000463b8c350ffe00746a28827004a356401580bd1962039ca2e8054805700a400e8d45004a356463b8c3506b21ffc00080c90ea6216c5718d07286a00f46ba4025805230d40008771019200ac05880bd004900aeaae8000803b0004064801d015600740008771019202f401480b1186a009665880710052101c3ff875310e6289416580570cbe26040528b791a0d00760148c35000255740148d59016231dc00c83e91aea1b1c412822700c1000605e802900e630d45fa840b004a0d643ff801d105a0324404885b196200d41d8965512a6012409780290ce64c742e599570e82219c5fa8c35105a202400c80710a3e12943b796490a1a067c6ba84cf00ea097401595b30ee627cc02885db021a000403580b32b8d012601480491ab100d601484331736092c01a4073912e0322012c02903ca032200ec02901920794064889700522fd400e802510561474baf402580520094030c0bd1961009601480c91aea1df43638bf5003a30d420583590ffe35143a9880910b60f9416480252faa129400c84d10c1e254c51189092caa0fcc53b8b9b0c9e29a46ac4025805230d43ff8d4510b60094ad98a2300e229da012c5c3003100760148d45104e30d420583590ffe03243a9885b1a0e1e0400e87350e761dbc01280b11aea606c27d86c7096a356405e8cb105922fec4fb966902e64ed200ec0290192341c3c08d45104e30d420583590ffe1d4c42d81871aea1b1c05e8cb102860b246ac801d2caa0fcc5cd817300c2288c4848a7709f219cc557866d0b822132030c93713c208141d18076803b254c30780188017001c00286a118da007400580291ada00140498beb07ae02f4653400b803a002c0498bea8017001c6168c6d003a001400585050161002e014800b017a00146b68ca700c2101c33980d5007602140448cfd1aca1abc06288d91a7501860028d4f009319dc00c401d805235b444b8004800f00a400280df000e225c6b6400b805235b407a8437194d001e210805f00c2001c42b4005831e00a400e84210092002c031805f00c20012005c0292ac2002a036d31b2c9202ba02bc4252ab5007601480c905ca01240bd817702ce217405e8165013a))) (q (ReplayFast.packedGroup 5 0x1d6400c800318d219dc2e28c770daa300c2038017083a3174511804d0ca2319440e934518dd002600c800b0012092c03740098052003400780010d4e005436a805531e6225c0588009020d003601480030019003e00e80290006014c006c0f91ab1002e01480190d4e0054000880100061b140b381810efe171400e8697001605dca81881d02d21114c5680308017000c0c0817900021a9c36a872904c629bc05880098e521114aae9606800700a4000800500060024005800f001a05ec63b8c65103e013c00c400d80520004005800f04de000c0028019001a35140af802d0e5d003601480190002002c007826f000a0b2400683e506f2047440186c5104e170c05f896b02cd003e014800d000a0f940058379023a0024001813b17ea2f144418be3112e03540078d3d17b20214058965b0031003e006800317c600240028bc5000228c405b8018801700a4172800d0016037c008800f112e2fd2008c02905ca002c06f80190012000c002800102ce057c0bd877f016e28c457480e0801f00a4172800b01be00240f28029000a0b9400580df00020064001835f001e02dc07e400f88120b244a983ed0866018a005c029003200240068003000a00046018c35184e05dc5df800f0e5d002601782e5001a000436a80030022016400480190046006c00c800b003e008444b8029001a00141f2811d00020d6ca42933500061b545fa8035026600fca9b84330f2a02c40b98f0f0501008e01480010daa000c0068011000a0074005801f01fa017444b85c301820a8c6ba402180520034000826f00b9007602c80090037015435b945e8023048c9af8728801b1664b6d8003084a0044049800d05ca2964133805a8023024c1728029084a000c002886100021b1400c801d10020044339801b02ce057c0bb800b0b86207c1ad805512c2513c46289990236010200dc0290002000c00c8801002219cc2128505003602c2008d55d000602c4008800d10ad007e014809a8023000400c801d002213ec014945d03e500762468497307202c2008c029000610940088683003702d408a88c4802302c400c80290006001443080010d8a03f406585c306b600440b3881f009a258c4bf9459021d00463a884070fce312c11d8a24801700a4001800500021b140b3815f02ee1dfc07d4003800a172c00199150162655c339818d272e13e400c8001092e0b9403280390b3200a400086d501c61dfc005889707ca0474430800101e204ea005c0290195000e014800500021b5402a82e500320b5c005839f093e005400180110ce61a0c058849701c610e4065800500365954080401b800a006c44b80348037) (q (ReplayFast.packedGroup 3 0x249c6148d5119f64c545fb98cd317500360148003001606040048d5910420154aae8be70e5e225c9f580d5010a28dc4368cfa8017006401485c500022004004835f073e0f9400181a30d8a002c0b3809d104228244a989bb001a0154079817921790036014800b0012059c410839f07ca027400181a30b8a0d7c00088010d8a28245188ef702aa033ca2e875100ba0b24041400b8052171400088010d4e002436a86770016015402989bf26fe041c5fa80df2aba63cc058400b805219dc2e28001100200241af83e50496112c031957f0026047421b8042801300a400c86a70012002c0f280de801700a4000800902f6) (ReplayFast.packedGroup 2 0xa00a400180010012002c6ac81810ff6001c0068be703a20f5a006c0930052000c00580450301001e001800b001a092c00396db17cd001e014800300120e7c1f2800b000e02ec00081810eb21fec6ac81a3059210241eb872f112e19cc4aa80d50076037c068808528b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38758 : (runProg 6 (evenMask 217) (s38758,get4 s38758 0) p38758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h92 h96 h106 h112 h116
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38758 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z2954 57),Z6961,(R u1 Z4 1)⟩,⟨Z725,Z3823,Z7525,Z725⟩,⟨Z1499,Z5192,Z1499,Z1499⟩,⟨Z2210,(R Z6126 u92 92),Z2210,Z2210⟩⟩,⟨⟨(R u68 Z174 68),Z3211,(R Z7093 u116 116),(R u68 Z174 68)⟩,⟨Z908,Z4290,(R Z7691 u92 92),Z908⟩,⟨(R u65 Z1689 65),Z5505,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2382,Z6362,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z396 1),Z3471,Z7212,(R u1 Z396 1)⟩,⟨Z1119,(R (R (R Z4563 u48 48) u106 106) u112 112),Z1119,Z1119⟩,⟨(R u53 Z1881 53),(R (R Z5734 u48 48) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2668,Z6602,Z2668,Z2668⟩⟩,⟨⟨(R Z621 u14 14),Z3675,Z7365,(R Z621 u14 14)⟩,⟨Z1302,Z4964,Z1302,Z1302⟩,⟨Z2016,(R (R Z5852 u48 48) u112 112),Z2016,Z2016⟩,⟨(R u53 Z2809 53),(R Z6829 u92 92),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z3012 57),Z7003,(R u65 Z27 65)⟩,⟨Z744,Z3875,Z7568,Z744⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5378 u106 106),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2236,Z6185,Z2236,Z2236⟩⟩,⟨⟨(R u65 Z218 65),Z3317,(R Z7121 u92 92),(R u65 Z218 65)⟩,⟨(R u87 Z956 87),Z4354,Z7733,(R u87 Z956 87)⟩,⟨Z1739,(R (R Z5559 u48 48) u112 112),Z1739,Z1739⟩,⟨(R Z2423 u48 48),Z6426,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z456,Z3506,(R Z7245 u92 92),Z456⟩,⟨(R u87 Z1165 87),Z4634,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1933,(R Z5764 u106 106),Z1933,Z1933⟩,⟨(R u53 Z2724 53),Z6677,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z641,Z3716,Z7408,Z641⟩,⟨Z1343,(R (R Z5036 u48 48) u112 112),Z1343,Z1343⟩,⟨(R Z2052 u48 48),Z5914,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2865,Z6885,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3061,Z7040,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z780 u14 14) u48 48),Z4080,Z7608,(R (R Z780 u14 14) u48 48)⟩,⟨(R u96 Z1582 96),Z5408,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6238,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩⟩,⟨⟨(R Z304 u23 23),Z3375,(R Z7143 u116 116),(R Z304 u23 23)⟩,⟨(R u68 Z1008 68),Z4416,Z7771,(R u68 Z1008 68)⟩,⟨Z1797,(R (R Z5656 u48 48) u112 112),Z1797,Z1797⟩,⟨(R Z2452 u112 112),(R Z6493 u92 92),(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z532,Z3579,Z7268,Z532⟩,⟨(R Z1208 u32 32),(R (R Z4665 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1962,(R (R Z5799 u48 48) u112 112),Z1962,Z1962⟩,⟨(R u117 Z2743 117),Z6740,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3741,(R (R Z7442 u92 92) u116 116),(R u78 Z693 78)⟩,⟨Z1381,Z5087,Z1381,Z1381⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6910,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u57 (R u53 Z3123 53) 57),(R Z7066 u116 116),(R u4 Z157 4)⟩,⟨Z859,(R (R Z4164 u48 48) u112 112),(R Z7658 u116 116),Z859⟩,⟨Z1598,(R (R (R Z5466 u48 48) u106 106) u112 112),Z1598,Z1598⟩,⟨Z2325,Z6304,Z2325,Z2325⟩⟩,⟨⟨(R u4 Z352 4),Z3424,Z7184,(R u4 Z352 4)⟩,⟨Z1081,Z4524,Z7805,Z1081⟩,⟨(R u4 Z1831 4),Z5694,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2605,Z6546,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z563 4),Z3621,Z7304,(R u4 Z563 4)⟩,⟨(R u57 Z1250 57),Z4714,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1984,Z5836,Z1984,Z1984⟩,⟨(R u53 Z2762 53),Z6781,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z709,Z3787,(R Z7477 u116 116),Z709⟩,⟨(R Z1419 u32 32),(R Z5156 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2149,Z6062,Z2149,Z2149⟩,⟨(R u121 Z2937 121),Z6932,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2974 121),Z6974,(R u1 Z12 1)⟩,⟨Z731,Z3837,Z7531,Z731⟩,⟨Z1509,Z5326,Z1509,Z1509⟩,⟨Z2217,Z6142,Z2217,Z2217⟩⟩,⟨⟨(R u1 Z181 1),Z3237,Z7103,(R u1 Z181 1)⟩,⟨Z915,Z4310,(R Z7701 u92 92),Z915⟩,⟨(R u65 Z1700 65),Z5528,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6378,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z418 65),Z3477,Z7223,(R u65 Z418 65)⟩,⟨Z1124,Z4598,Z1124,Z1124⟩,⟨(R u117 Z1900 117),Z5738,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2673,Z6618,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z627 78),Z3684,(R Z7381 u116 116),(R u78 Z627 78)⟩,⟨Z1311,(R (R Z4995 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2023,Z5858,Z2023,Z2023⟩,⟨(R u117 Z2833 117),Z6840,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3026 121),Z7011,(R u65 Z31 65)⟩,⟨Z748,Z3879,(R Z7584 u92 92),Z748⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5390 u48 48) u112 112),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2240,Z6194,Z2240,Z2240⟩⟩,⟨⟨(R Z249 u14 14),Z3327,(R Z7125 u92 92),(R Z249 u14 14)⟩,⟨(R u4 Z973 4),(R Z4381 u106 106),Z7738,(R u4 Z973 4)⟩,⟨Z1761,(R (R Z5567 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2440,(R Z6450 u92 92),Z2440,Z2440⟩⟩,⟨⟨(R u78 Z472 78),Z3534,Z7250,(R u78 Z472 78)⟩,⟨(R u87 Z1175 87),(R (R Z4652 u48 48) u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1942,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1942,Z1942⟩,⟨(R u53 Z2728 53),(R Z6702 u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3722,Z7414,(R u78 Z681 78)⟩,⟨Z1349,(R (R Z5040 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2059,Z5958,Z2059,Z2059⟩,⟨(R u64 Z2877 64),Z6891,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 Z3071 64),Z7044,(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4096 u48 48) u112 112),(R Z7637 u92 92),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1586 96),Z5413,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2295,Z6253,Z2295,Z2295⟩⟩,⟨⟨(R u87 Z323 87),Z3382,Z7160,(R u87 Z323 87)⟩,⟨(R u53 Z1032 53),Z4472,(R Z7780 u116 116),(R u53 Z1032 53)⟩,⟨Z1805,(R (R Z5673 u48 48) u112 112),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6502 u92 92),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z541,Z3585,Z7280,Z541⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z4670 u48 48) u112 112),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z1966,Z5804,Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6752,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3753,Z7455,(R u78 Z697 78)⟩,⟨(R Z1388 u92 92),Z5101,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2095 57),Z6014,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R Z6915 u116 116),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u121 (R u117 Z3149 117) 121),Z7072,(R u68 Z162 68)⟩,⟨Z873,Z4182,(R Z7665 u116 116),Z873⟩,⟨(R u96 Z1640 96),(R (R Z5481 u48 48) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2342,Z6314,Z2342,Z2342⟩⟩,⟨⟨(R u68 Z366 68),Z3430,Z7190,(R u68 Z366 68)⟩,⟨Z1090,Z4530,(R Z7815 u116 116),Z1090⟩,⟨(R u4 Z1837 4),Z5703,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2610 u116 116),Z6554,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u68 Z577 68),Z3635,(R Z7332 u92 92),(R u68 Z577 68)⟩,⟨(R u121 Z1270 121),Z4731,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1998,(R (R Z5840 u48 48) u112 112),Z1998,Z1998⟩,⟨(R u117 Z2782 117),Z6789,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z713,Z3793,(R Z7486 u116 116),Z713⟩,⟨Z1450,Z5171,Z1450,Z1450⟩,⟨Z2159,Z6078,Z2159,Z2159⟩,⟨(R u121 Z2942 121),Z6936,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2981 121),Z6979,(R u1 Z18 1)⟩,⟨Z736,Z3854,Z7542,Z736⟩,⟨(R u96 Z1528 96),(R (R Z5356 u48 48) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2222,Z6158,Z2222,Z2222⟩⟩,⟨⟨(R u1 Z193 1),(R Z3261 u128 128),Z7111,(R u1 Z193 1)⟩,⟨(R Z938 u23 23),Z4338,(R Z7712 u92 92),(R Z938 u23 23)⟩,⟨Z1723,Z5538,Z1723,Z1723⟩,⟨Z2414,(R Z6394 u116 116),Z2414,Z2414⟩⟩,⟨⟨(R u65 Z427 65),Z3491,Z7229,(R u65 Z427 65)⟩,⟨Z1128,Z4610,Z1128,Z1128⟩,⟨(R u117 Z1909 117),Z5752,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2680,Z6642,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z632 78),Z3691,Z7392,(R u78 Z632 78)⟩,⟨Z1334,Z5011,Z1334,Z1334⟩,⟨Z2027,Z5863,Z2027,Z2027⟩,⟨(R u117 Z2843 117),(R Z6861 u116 116),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z3036 121),(R Z7020 u116 116),Z35⟩,⟨Z752,Z3883,Z7593,Z752⟩,⟨(R u78 Z1546 78),(R (R Z5400 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2245,Z6202,Z2245,Z2245⟩⟩,⟨⟨(R u78 Z263 78),Z3351,Z7131,(R u78 Z263 78)⟩,⟨(R u4 Z982 4),(R (R Z4394 u48 48) u112 112),Z7745,(R u4 Z982 4)⟩,⟨Z1765,(R (R Z5571 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2444,Z6462,Z2444,Z2444⟩⟩,⟨⟨Z512,Z3548,Z7254,Z512⟩,⟨(R u87 Z1179 87),(R (R Z4657 u48 48) u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1948,(R Z5777 u106 106),Z1948,Z1948⟩,⟨(R u53 Z2735 53),Z6725,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3729,Z7427,(R u78 Z685 78)⟩,⟨Z1355,Z5046,Z1355,Z1355⟩,⟨Z2068,Z5974,Z2068,Z2068⟩,⟨Z2901,Z6902,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z3100 u92 92) u116 116) u128 128),Z7048,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4128,Z7644,(R u96 (R u78 Z798 78) 96)⟩,⟨(R u87 Z1590 87),(R (R Z5424 u48 48) u112 112),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2310,Z6270,Z2310,Z2310⟩⟩,⟨⟨(R u4 Z335 4),Z3390,Z7173,(R u4 Z335 4)⟩,⟨(R u117 Z1059 117),Z4490,Z7787,(R u117 Z1059 117)⟩,⟨Z1815,Z5686,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6526 u92 92) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z546,Z3591,Z7294,Z546⟩,⟨(R u96 Z1223 96),Z4678,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1972,(R (R Z5818 u48 48) u112 112),Z1972,Z1972⟩,⟨(R u53 Z2754 53),Z6758,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z701 78),Z3775,Z7461,(R u78 Z701 78)⟩,⟨(R Z1392 u92 92),Z5114,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2126 121),Z6034,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),(R Z6921 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u64 Z3174 64),Z7078,(R u68 Z166 68)⟩,⟨Z885,Z4270,Z7674,Z885⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R Z5490 u48 48) u112 112),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2347,Z6330,Z2347,Z2347⟩⟩,⟨⟨(R u68 Z373 68),Z3446,Z7194,(R u68 Z373 68)⟩,⟨Z1101,Z4542,Z7837,Z1101⟩,⟨(R u68 Z1853 68),Z5707,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,(R Z6562 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z590 68),Z3642,Z7337,(R u68 Z590 68)⟩,⟨(R u121 Z1277 121),Z4920,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2007,(R (R Z5844 u48 48) u112 112),Z2007,Z2007⟩,⟨(R u117 Z2786 117),(R Z6804 u116 116),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z717,Z3799,Z7509,Z717⟩,⟨Z1471,(R (R Z5175 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2189,(R Z6094 u116 116),Z2189,Z2189⟩,⟨Z2946,Z6942,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3002 57),(R (R Z6990 u92 92) u116 116),(R u65 Z23 65)⟩,⟨Z740,Z3866,Z7561,Z740⟩,⟨Z1533,Z5372,Z1533,Z1533⟩,⟨Z2228,Z6174,Z2228,Z2228⟩⟩,⟨⟨(R u65 Z208 65),(R u64 Z3269 64),(R Z7116 u116 116),(R u65 Z208 65)⟩,⟨(R u87 Z948 87),(R (R Z4344 u48 48) u112 112),(R Z7724 u92 92),(R u87 Z948 87)⟩,⟨Z1734,(R Z5547 u106 106),Z1734,Z1734⟩,⟨Z2418,Z6410,Z2418,Z2418⟩⟩,⟨⟨Z436,Z3500,(R Z7236 u116 116),Z436⟩,⟨(R u87 Z1161 87),(R (R Z4622 u48 48) u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u117 Z1917 117),(R Z5756 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2691,(R Z6665 u116 116),Z2691,Z2691⟩⟩,⟨⟨Z637,Z3707,(R Z7400 u92 92),Z637⟩,⟨(R Z1338 u92 92),(R Z5015 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2033,Z5868,Z2033,Z2033⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6878,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 Z3040 121),(R Z7034 u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨Z756,Z3891,Z7599,Z756⟩,⟨Z1569,Z5404,Z1569,Z1569⟩,⟨Z2276,Z6218,Z2276,Z2276⟩⟩,⟨⟨Z281,Z3357,Z7137,Z281⟩,⟨(R u4 Z989 4),Z4406,Z7760,(R u4 Z989 4)⟩,⟨Z1788,Z5582,Z1788,Z1788⟩,⟨(R Z2448 u112 112),Z6474,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z525,Z3568,Z7261,Z525⟩,⟨Z1195,(R (R Z4661 u48 48) u112 112),Z1195,Z1195⟩,⟨Z1952,(R (R Z5789 u48 48) u112 112),Z1952,Z1952⟩,⟨(R u117 Z2739 117),Z6733,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3735,(R Z7432 u116 116),(R u78 Z689 78)⟩,⟨Z1363,Z5076,Z1363,Z1363⟩,⟨Z2079,(R Z5986 u92 92),Z2079,Z2079⟩,⟨(R Z2909 u128 128),(R Z6906 u92 92),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z3104 u92 92) u116 116) u128 128),Z7053,(R u4 Z152 4)⟩,⟨(R u65 Z840 65),Z4154,(R Z7650 u116 116),(R u65 Z840 65)⟩,⟨(R u87 Z1594 87),Z5449,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2319,(R Z6286 u116 116),Z2319,Z2319⟩⟩,⟨⟨(R u4 Z345 4),Z3417,Z7178,(R u4 Z345 4)⟩,⟨(R u117 Z1067 117),Z4510,(R Z7792 u116 116),(R u117 Z1067 117)⟩,⟨(R u4 Z1822 4),(R (R Z5690 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z6538,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z555 4),Z3596,Z7298,(R u4 Z555 4)⟩,⟨(R u57 Z1239 57),Z4702,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1976,(R (R Z5822 u48 48) u112 112),Z1976,Z1976⟩,⟨(R u53 Z2758 53),Z6767,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z705,Z3782,(R Z7466 u116 116),Z705⟩,⟨Z1398,(R (R Z5141 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2141,Z6050,Z2141,Z2141⟩,⟨(R u121 Z2933 121),Z6926,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3206 u128 128),Z7085,(R u68 Z170 68)⟩,⟨Z895,(R (R Z4285 u48 48) u112 112),(R Z7683 u116 116),Z895⟩,⟨Z1659,Z5494,Z1659,Z1659⟩,⟨Z2356,Z6350,Z2356,Z2356⟩⟩,⟨⟨Z387,Z3465,Z7199,Z387⟩,⟨Z1113,Z4549,(R Z7846 u116 116),Z1113⟩,⟨Z1871,Z5719,Z1871,Z1871⟩,⟨(R Z2660 u116 116),Z6582,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z615,Z3649,(R Z7343 u92 92),Z615⟩,⟨Z1288,Z4951,Z1288,Z1288⟩,⟨Z2011,(R (R Z5848 u48 48) u112 112),Z2011,Z2011⟩,⟨Z2805,Z6822,Z2805,Z2805⟩⟩,⟨⟨Z721,Z3805,(R Z7516 u92 92),Z721⟩,⟨Z1495,Z5186,Z1495,Z1495⟩,⟨Z2196,Z6110,Z2196,Z2196⟩,⟨(R u57 Z2950 57),(R Z6948 u92 92),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2955 57),Z6962,(R u1 Z6 1)⟩,⟨Z726,Z3830,Z7526,Z726⟩,⟨Z1500,(R (R Z5320 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2212,Z6129,Z2212,Z2212⟩⟩,⟨⟨Z175,(R u64 Z3218 64),(R Z7096 u92 92),Z175⟩,⟨Z911,Z4294,(R Z7692 u92 92),Z911⟩,⟨(R u65 Z1692 65),Z5506,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2383 78),Z6366,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u1 Z398 1),Z3472,(R Z7213 u116 116),(R u1 Z398 1)⟩,⟨Z1120,(R (R (R Z4564 u48 48) u106 106) u112 112),Z1120,Z1120⟩,⟨(R u53 Z1885 53),(R (R Z5735 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2669,Z6606,Z2669,Z2669⟩⟩,⟨⟨(R Z622 u14 14),Z3677,Z7367,(R Z622 u14 14)⟩,⟨Z1304,(R (R Z4972 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2018,Z5854,Z2018,Z2018⟩,⟨(R u53 Z2817 53),(R Z6835 u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3013 57),Z7005,(R u65 Z28 65)⟩,⟨Z745,Z3876,Z7574,Z745⟩,⟨(R u96 Z1539 96),(R Z5380 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2237,Z6186,Z2237,Z2237⟩⟩,⟨⟨Z225,Z3319,(R Z7122 u92 92),Z225⟩,⟨(R u87 Z961 87),Z4356,Z7735,(R u87 Z961 87)⟩,⟨Z1744,Z5564,Z1744,Z1744⟩,⟨(R Z2426 u48 48),Z6434,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R Z461 u14 14),Z3527,(R (R Z7246 u92 92) u116 116),(R Z461 u14 14)⟩,⟨(R u87 Z1167 87),Z4636,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1935,(R Z5767 u106 106),Z1935,Z1935⟩,⟨(R u53 Z2725 53),(R Z6682 u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z651,Z3718,(R Z7409 u116 116),Z651⟩,⟨Z1346,(R (R Z5037 u48 48) u112 112),Z1346,Z1346⟩,⟨(R Z2054 u48 48),Z5923,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 Z2868 64),Z6886,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨Z88,Z3068,Z7041,Z88⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z4088,Z7620,(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1583 96),Z5409,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2292 u106 106),Z6242,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R Z306 u23 23),Z3376,(R Z7150 u116 116),(R Z306 u23 23)⟩,⟨(R (R Z1018 u92 92) u116 116),Z4417,(R Z7774 u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1799,Z5662,Z1799,Z1799⟩,⟨Z2507,(R Z6494 u92 92),Z2507,Z2507⟩⟩,⟨⟨Z535,Z3581,Z7272,Z535⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z4666 u48 48) u112 112),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z1963,(R (R Z5800 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z6744,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3743,Z7444,(R u78 Z694 78)⟩,⟨Z1384,(R Z5092 u106 106),Z1384,Z1384⟩,⟨(R u57 Z2086 57),Z6002,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2919 57),Z6911,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u121 (R u117 Z3136 117) 121),Z7068,(R u4 Z158 4)⟩,⟨Z864,Z4166,Z7660,Z864⟩,⟨(R u87 Z1599 87),(R Z5468 u106 106),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2328,(R Z6306 u92 92),Z2328,Z2328⟩⟩,⟨⟨(R u4 Z353 4),Z3425,Z7185,(R u4 Z353 4)⟩,⟨Z1082,(R (R Z4526 u48 48) u112 112),(R Z7806 u116 116),Z1082⟩,⟨(R u4 Z1833 4),Z5695,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2606,Z6549,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z564 4),Z3629,(R Z7305 u116 116),(R u4 Z564 4)⟩,⟨(R u57 Z1251 57),Z4716,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1985,Z5837,Z1985,Z1985⟩,⟨(R u53 Z2763 53),Z6783,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z710,Z3789,Z7479,Z710⟩,⟨(R Z1420 u32 32),(R (R Z5158 u48 48) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2151,Z6066,Z2151,Z2151⟩,⟨(R u121 Z2938 121),Z6933,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z2976 121),Z6975,(R u1 Z13 1)⟩,⟨Z732,Z3839,Z7535,Z732⟩,⟨Z1518,(R Z5330 u106 106),Z1518,Z1518⟩,⟨Z2219,Z6146,Z2219,Z2219⟩⟩,⟨⟨(R u1 Z182 1),(R Z3258 u128 128),(R Z7107 u92 92),(R u1 Z182 1)⟩,⟨Z916,Z4312,(R Z7702 u92 92),Z916⟩,⟨Z1706,Z5530,Z1706,Z1706⟩,⟨Z2401,Z6382,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z421 65),Z3481,Z7224,(R u65 Z421 65)⟩,⟨Z1125,Z4602,Z1125,Z1125⟩,⟨(R u117 Z1903 117),Z5740,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,(R Z6622 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z628 78),Z3686,Z7385,(R u78 Z628 78)⟩,⟨Z1313,Z5000,Z1313,Z1313⟩,⟨Z2024,Z5859,Z2024,Z2024⟩,⟨(R u117 Z2834 117),Z6844,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3027 121),Z7012,(R u65 Z32 65)⟩,⟨Z749,Z3880,(R (R Z7586 u92 92) u116 116),Z749⟩,⟨(R u78 Z1543 78),Z5396,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2241,Z6195,Z2241,Z2241⟩⟩,⟨⟨(R Z250 u14 14),Z3331,(R (R Z7126 u92 92) u116 116),(R Z250 u14 14)⟩,⟨(R u4 Z976 4),Z4386,(R Z7739 u116 116),(R u4 Z976 4)⟩,⟨(R Z1762 u106 106),(R (R Z5568 u48 48) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2441,Z6453,Z2441,Z2441⟩⟩,⟨⟨(R u78 Z478 78),Z3545,Z7251,(R u78 Z478 78)⟩,⟨(R u87 Z1176 87),(R (R Z4653 u48 48) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1945,(R (R (R Z5771 u48 48) u106 106) u112 112),Z1945,Z1945⟩,⟨(R u53 Z2729 53),Z6716,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3725,Z7420,(R u78 Z682 78)⟩,⟨Z1350,(R (R Z5041 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2060,Z5962,Z2060,Z2060⟩,⟨Z2878,Z6898,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3072,Z7045,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4108,(R Z7639 u92 92),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 (R u87 Z1587 87) 96),Z5414,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨Z2299,Z6254,Z2299,Z2299⟩⟩,⟨⟨(R u87 Z327 87),Z3384,(R Z7161 u116 116),(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4482,Z7782,(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1808,Z5679,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6506 u92 92),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z543,Z3586,(R Z7281 u116 116),Z543⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z4671 u48 48) u112 112),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z1968,Z5809,Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z6753 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3756,Z7457,(R u78 Z698 78)⟩,⟨(R Z1389 u92 92),(R Z5105 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2121 121),Z6018,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),Z6917,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3158,Z7073,(R u68 Z163 68)⟩,⟨Z877,Z4184,Z7667,Z877⟩,⟨(R u96 Z1646 96),Z5486,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2344,Z6318,Z2344,Z2344⟩⟩,⟨⟨(R u68 Z367 68),Z3441,(R Z7191 u92 92),(R u68 Z367 68)⟩,⟨Z1093,Z4534,(R Z7821 u116 116),Z1093⟩,⟨(R u4 Z1838 4),Z5704,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2611,Z6557,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z581 68),Z3637,Z7334,(R u68 Z581 68)⟩,⟨(R u121 Z1271 121),Z4906,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2000,(R (R Z5841 u48 48) u112 112),Z2000,Z2000⟩,⟨(R u117 Z2783 117),Z6790,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z714,Z3794,(R Z7490 u92 92),Z714⟩,⟨Z1453,(R (R Z5172 u48 48) u112 112),Z1453,Z1453⟩,⟨Z2160,Z6082,Z2160,Z2160⟩,⟨(R u121 Z2943 121),Z6937,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2999,(R Z6980 u116 116),(R u65 Z20 65)⟩,⟨Z737,Z3859,Z7546,Z737⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5359,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2223,(R Z6162 u116 116),Z2223,Z2223⟩⟩,⟨⟨(R u65 Z202 65),Z3263,Z7112,(R u65 Z202 65)⟩,⟨(R Z940 u23 23),(R (R Z4341 u48 48) u112 112),(R Z7715 u92 92),(R Z940 u23 23)⟩,⟨Z1724,Z5541,Z1724,Z1724⟩,⟨Z2415,Z6402,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z428 65),Z3493,Z7232,(R u65 Z428 65)⟩,⟨(R u87 Z1156 87),Z4614,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u117 Z1911 117),(R Z5753 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2681,(R Z6646 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z633 78),Z3692,(R Z7393 u116 116),(R u78 Z633 78)⟩,⟨(R Z1335 u92 92),(R Z5012 u106 106),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2028,Z5864,Z2028,Z2028⟩,⟨(R u117 Z2844 117),(R Z6867 u116 116),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u121 Z3037 121),(R Z7025 u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨Z753,Z3884,Z7594,Z753⟩,⟨Z1553,(R (R Z5401 u48 48) u112 112),Z1553,Z1553⟩,⟨(R Z2264 u48 48),Z6206,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u78 Z269 78),Z3352,Z7132,(R u78 Z269 78)⟩,⟨(R u4 Z984 4),(R (R Z4395 u48 48) u112 112),Z7755,(R u4 Z984 4)⟩,⟨Z1770,Z5572,Z1770,Z1770⟩,⟨Z2445,Z6466,Z2445,Z2445⟩⟩,⟨⟨Z514,Z3550,(R Z7255 u116 116),Z514⟩,⟨(R u87 Z1180 87),(R (R Z4658 u48 48) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1949,(R Z5784 u106 106),Z1949,Z1949⟩,⟨(R u53 Z2736 53),Z6728,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3730,Z7428,(R u78 Z686 78)⟩,⟨Z1358,Z5050,Z1358,Z1358⟩,⟨Z2072,Z5978,Z2072,Z2072⟩,⟨(R (R Z2906 u116 116) u128 128),Z6903,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3101 u92 92) u128 128),Z7049,(R u68 (R u65 Z118 65) 68)⟩,⟨Z811,Z4130,Z7646,Z811⟩,⟨Z1591,Z5429,Z1591,Z1591⟩,⟨Z2313,Z6278,Z2313,Z2313⟩⟩,⟨⟨(R u4 Z339 4),Z3412,Z7175,(R u4 Z339 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4498,Z7788,(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1816,(R (R Z5687 u48 48) u112 112),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6533,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z3593,Z7295,(R u4 Z548 4)⟩,⟨(R u96 Z1226 96),Z4686,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1973,(R (R Z5819 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u53 Z2755 53),Z6760,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z702 78),Z3776,Z7462,(R u78 Z702 78)⟩,⟨Z1393,(R Z5128 u106 106),Z1393,Z1393⟩,⟨(R u121 Z2128 121),Z6038,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),Z6922,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3183,Z7079,(R u68 Z167 68)⟩,⟨Z888,(R Z4276 u106 106),Z7675,Z888⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5491 u48 48) u112 112),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2348,Z6334,Z2348,Z2348⟩⟩,⟨⟨(R u68 Z377 68),Z3447,Z7196,(R u68 Z377 68)⟩,⟨Z1105,Z4544,(R Z7838 u116 116),Z1105⟩,⟨(R u68 Z1857 68),(R (R (R Z5710 u48 48) u106 106) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,Z6570,Z2634,Z2634⟩⟩,⟨⟨Z599,Z3644,Z7339,Z599⟩,⟨(R u121 Z1279 121),(R Z4942 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2008,(R (R Z5845 u48 48) u112 112),Z2008,Z2008⟩,⟨(R u117 Z2787 117),Z6808,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z718,Z3800,(R Z7510 u116 116),Z718⟩,⟨Z1472,(R (R Z5176 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2193,Z6101,Z2193,Z2193⟩,⟨(R u57 Z2947 57),Z6943,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z3003 57),Z6992,(R u65 Z24 65)⟩,⟨Z741,Z3868,(R Z7562 u116 116),Z741⟩,⟨(R u78 Z1534 78),(R Z5374 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2230,Z6176,Z2230,Z2230⟩⟩,⟨⟨(R u65 Z212 65),(R u64 Z3275 64),(R Z7118 u92 92),(R u65 Z212 65)⟩,⟨(R u87 Z950 87),Z4346,(R Z7727 u92 92),(R u87 Z950 87)⟩,⟨Z1735,(R Z5550 u106 106),Z1735,Z1735⟩,⟨Z2419,Z6414,Z2419,Z2419⟩⟩,⟨⟨Z440,Z3501,(R Z7238 u92 92),Z440⟩,⟨(R u87 Z1162 87),(R (R Z4624 u48 48) u112 112),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1924,(R Z5757 u106 106),Z1924,Z1924⟩,⟨Z2692,(R Z6666 u116 116),Z2692,Z2692⟩⟩,⟨⟨Z638,Z3710,Z7401,Z638⟩,⟨Z1339,(R (R Z5022 u48 48) u112 112),Z1339,Z1339⟩,⟨Z2034,Z5869,Z2034,Z2034⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6879 u116 116),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 Z3041 121),Z7037,(R u68 (R u65 Z62 65) 68)⟩,⟨Z757,Z3967,Z7601,Z757⟩,⟨Z1572,Z5405,Z1572,Z1572⟩,⟨Z2278,Z6222,Z2278,Z2278⟩⟩,⟨⟨Z290,Z3359,Z7139,Z290⟩,⟨(R u4 Z990 4),Z4408,Z7763,(R u4 Z990 4)⟩,⟨Z1789,Z5583,Z1789,Z1789⟩,⟨(R Z2449 u112 112),Z6478,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z526,Z3570,Z7262,Z526⟩,⟨Z1198,(R (R Z4662 u48 48) u112 112),Z1198,Z1198⟩,⟨Z1954,(R (R Z5796 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z6734,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3737,(R Z7434 u92 92),(R u78 Z690 78)⟩,⟨Z1364,(R Z5078 u106 106),Z1364,Z1364⟩,⟨(R Z2080 u112 112),Z5989,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R Z2910 u116 116) u128 128),Z6907,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u57 (R u53 Z3110 53) 57),Z7056,(R u4 Z153 4)⟩,⟨(R u65 Z843 65),Z4158,Z7653,(R u65 Z843 65)⟩,⟨Z1595,Z5453,Z1595,Z1595⟩,⟨Z2320,Z6294,Z2320,Z2320⟩⟩,⟨⟨(R u4 Z346 4),Z3418,Z7179,(R u4 Z346 4)⟩,⟨(R u117 Z1069 117),Z4511,Z7799,(R u117 Z1069 117)⟩,⟨(R u4 Z1825 4),(R (R Z5691 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,Z6541,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z557 4),Z3599,Z7299,(R u4 Z557 4)⟩,⟨(R u57 Z1242 57),Z4704,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R Z6768 u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z706,Z3783,(R Z7472 u116 116),Z706⟩,⟨Z1410,Z5147,Z1410,Z1410⟩,⟨Z2143,Z6054,Z2143,Z2143⟩,⟨(R u121 Z2934 121),Z6928,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3207 u128 128),Z7086,(R u68 Z171 68)⟩,⟨Z899,(R (R Z4286 u48 48) u112 112),(R Z7685 u116 116),Z899⟩,⟨(R u1 Z1663 1),Z5496,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2365,Z6354,Z2365,Z2365⟩⟩,⟨⟨(R u1 Z389 1),Z3467,(R Z7200 u116 116),(R u1 Z389 1)⟩,⟨Z1114,Z4551,(R Z7849 u116 116),Z1114⟩,⟨(R u53 Z1874 53),(R (R Z5725 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2661 u116 116),Z6585,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z618,Z3651,Z7353,Z618⟩,⟨Z1294,Z4952,Z1294,Z1294⟩,⟨Z2012,(R (R Z5849 u48 48) u112 112),Z2012,Z2012⟩,⟨Z2806,Z6823,Z2806,Z2806⟩⟩,⟨⟨Z722,Z3806,(R Z7518 u92 92),Z722⟩,⟨Z1496,Z5188,Z1496,Z1496⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z6949,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z2956 57),(R Z6971 u92 92),(R u1 Z8 1)⟩,⟨Z728,Z3833,Z7527,Z728⟩,⟨Z1505,Z5322,Z1505,Z1505⟩,⟨Z2215,Z6130,Z2215,Z2215⟩⟩,⟨⟨(R u1 Z176 1),(R u64 Z3220 64),Z7097,(R u1 Z176 1)⟩,⟨Z913,Z4298,(R Z7693 u92 92),Z913⟩,⟨(R u65 Z1694 65),Z5508,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u78 Z2384 78),Z6370,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u1 Z405 1),Z3473,(R Z7216 u92 92),(R u1 Z405 1)⟩,⟨Z1121,(R (R Z4594 u48 48) u112 112),Z1121,Z1121⟩,⟨(R u53 Z1888 53),(R (R Z5736 u48 48) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2671,Z6610,Z2671,Z2671⟩⟩,⟨⟨(R Z623 u14 14),Z3680,Z7374,(R Z623 u14 14)⟩,⟨Z1305,Z4976,Z1305,Z1305⟩,⟨Z2020,Z5855,Z2020,Z2020⟩,⟨(R u53 Z2818 53),(R Z6836 u92 92),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z3014 57),Z7006,(R u65 Z29 65)⟩,⟨Z746,Z3877,(R Z7576 u116 116),Z746⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5381 u106 106),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2238,(R Z6190 u92 92),Z2238,Z2238⟩⟩,⟨⟨Z228,Z3321,(R Z7123 u92 92),Z228⟩,⟨Z967,Z4362,Z7736,Z967⟩,⟨Z1750,Z5565,Z1750,Z1750⟩,⟨Z2438,Z6438,Z2438,Z2438⟩⟩,⟨⟨(R Z462 u14 14),Z3530,Z7248,(R Z462 u14 14)⟩,⟨(R u87 Z1169 87),Z4642,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1937,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1937,Z1937⟩,⟨(R u53 Z2726 53),Z6690,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3719,(R Z7412 u92 92),(R u78 Z679 78)⟩,⟨Z1347,(R (R Z5038 u48 48) u112 112),Z1347,Z1347⟩,⟨(R Z2055 u48 48),(R Z5947 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 Z2874 64),Z6889,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 Z3069 64),(R Z7042 u92 92),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z4092,(R Z7630 u116 116),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5411,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R Z2293 u112 112),Z6246,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨Z316,Z3378,Z7152,Z316⟩,⟨Z1023,Z4419,Z7776,Z1023⟩,⟨Z1802,(R (R (R Z5665 u48 48) u106 106) u112 112),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6497 u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z538,Z3582,Z7275,Z538⟩,⟨(R u87 Z1212 87),(R (R Z4667 u48 48) u112 112),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1964,(R (R Z5801 u48 48) u112 112),Z1964,Z1964⟩,⟨(R u117 Z2745 117),Z6745,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3749,Z7450,(R u78 Z695 78)⟩,⟨Z1386,(R (R Z5095 u48 48) u112 112),Z1386,Z1386⟩,⟨(R u57 Z2089 57),Z6006,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),Z6913,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u121 (R u117 Z3142 117) 121),Z7070,(R u68 Z160 68)⟩,⟨Z869,Z4174,Z7661,Z869⟩,⟨(R u96 Z1634 96),(R (R Z5474 u48 48) u112 112),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2334,Z6309,Z2334,Z2334⟩⟩,⟨⟨(R u68 Z361 68),Z3427,(R Z7186 u116 116),(R u68 Z361 68)⟩,⟨Z1087,(R (R Z4527 u48 48) u112 112),(R Z7810 u116 116),Z1087⟩,⟨(R u4 Z1834 4),Z5699,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2607 u116 116),Z6550,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u4 Z566 4),Z3632,Z7308,(R u4 Z566 4)⟩,⟨(R u121 Z1265 121),Z4719,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1986,(R (R Z5838 u48 48) u112 112),Z1986,Z1986⟩,⟨(R u117 Z2780 117),Z6785,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z711,Z3791,Z7483,Z711⟩,⟨Z1447,Z5163,Z1447,Z1447⟩,⟨Z2154,Z6070,Z2154,Z2154⟩,⟨(R u121 Z2939 121),Z6934,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z2977 121),Z6976,(R u1 Z14 1)⟩,⟨Z733,Z3840,Z7536,Z733⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5333 u48 48) u112 112),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2220,Z6150,Z2220,Z2220⟩⟩,⟨⟨(R u1 Z186 1),(R Z3259 u128 128),Z7108,(R u1 Z186 1)⟩,⟨Z917,Z4322,(R (R Z7703 u92 92) u116 116),Z917⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨Z2412,Z6386,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z422 65),Z3488,(R Z7227 u92 92),(R u65 Z422 65)⟩,⟨Z1126,Z4606,Z1126,Z1126⟩,⟨(R u117 Z1905 117),Z5746,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2678,(R Z6624 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u78 Z629 78),Z3689,(R Z7386 u116 116),(R u78 Z629 78)⟩,⟨Z1319,Z5001,Z1319,Z1319⟩,⟨Z2025,Z5861,Z2025,Z2025⟩,⟨(R u117 Z2835 117),Z6845,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3028 121),(R Z7014 u116 116),(R u65 Z33 65)⟩,⟨Z750,Z3881,Z7588,Z750⟩,⟨Z1544,(R (R Z5397 u48 48) u112 112),Z1544,Z1544⟩,⟨Z2242,Z6196,Z2242,Z2242⟩⟩,⟨⟨(R Z254 u14 14),Z3337,Z7128,(R Z254 u14 14)⟩,⟨(R u4 Z978 4),Z4390,Z7743,(R u4 Z978 4)⟩,⟨(R Z1763 u106 106),(R (R Z5569 u48 48) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2442,Z6454,Z2442,Z2442⟩⟩,⟨⟨(R Z490 u106 106),Z3546,Z7252,(R Z490 u106 106)⟩,⟨(R u87 Z1177 87),(R (R Z4654 u48 48) u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1946,(R (R (R Z5772 u48 48) u106 106) u112 112),Z1946,Z1946⟩,⟨(R u53 Z2731 53),Z6719,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3726,(R Z7423 u92 92),(R u78 Z683 78)⟩,⟨Z1352,Z5042,Z1352,Z1352⟩,⟨Z2062,Z5966,Z2062,Z2062⟩,⟨(R u64 Z2879 64),(R Z6899 u116 116),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3076,Z7046,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z790 96),Z4114,(R Z7640 u92 92),(R u96 Z790 96)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5416,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2302,Z6262,Z2302,Z2302⟩⟩,⟨⟨Z329,Z3385,Z7167,Z329⟩,⟨(R u117 Z1056 117),(R (R Z4486 u48 48) u112 112),Z7784,(R u117 Z1056 117)⟩,⟨Z1813,(R (R Z5680 u48 48) u112 112),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6510 u92 92),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z544,Z3587,(R Z7288 u116 116),Z544⟩,⟨(R u96 Z1219 96),(R (R Z4672 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1969,Z5816,Z1969,Z1969⟩,⟨(R u117 Z2752 117),Z6754,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3757,Z7458,(R u78 Z699 78)⟩,⟨(R Z1390 u92 92),(R (R Z5108 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2123 121),(R Z6022 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z6919,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u64 Z3169 64),Z7074,(R u68 Z164 68)⟩,⟨Z879,Z4254,Z7670,Z879⟩,⟨(R u96 (R Z1653 u92 92) 96),(R (R Z5488 u48 48) u112 112),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2345,Z6322,Z2345,Z2345⟩⟩,⟨⟨(R u68 Z371 68),Z3443,Z7192,(R u68 Z371 68)⟩,⟨Z1098,Z4538,Z7827,Z1098⟩,⟨(R u68 Z1848 68),Z5705,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2621,Z6558,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z583 68),Z3639,Z7335,(R u68 Z583 68)⟩,⟨(R u121 Z1274 121),(R (R Z4914 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2001,(R (R Z5842 u48 48) u112 112),Z2001,Z2001⟩,⟨(R u117 Z2784 117),(R Z6791 u116 116),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z715,Z3795,(R Z7501 u92 92),Z715⟩,⟨Z1469,(R (R Z5173 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2161,Z6086,Z2161,Z2161⟩,⟨(R u121 Z2944 121),Z6938,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3000 57),(R Z6982 u92 92),(R u65 Z21 65)⟩,⟨Z738,Z3861,Z7549,Z738⟩,⟨(R u96 Z1530 96),Z5362,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2224,Z6170,Z2224,Z2224⟩⟩,⟨⟨(R u65 Z206 65),(R u64 Z3265 64),Z7114,(R u65 Z206 65)⟩,⟨Z941,(R (R Z4342 u48 48) u112 112),(R Z7720 u92 92),Z941⟩,⟨Z1726,(R (R (R Z5544 u48 48) u106 106) u112 112),Z1726,Z1726⟩,⟨Z2416,(R Z6406 u92 92),Z2416,Z2416⟩⟩,⟨⟨(R u65 Z430 65),Z3495,Z7234,(R u65 Z430 65)⟩,⟨(R u87 Z1158 87),Z4616,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1913 117),(R (R (R Z5754 u48 48) u106 106) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2689,(R Z6648 u116 116),Z2689,Z2689⟩⟩,⟨⟨(R u78 Z634 78),Z3694,(R Z7395 u116 116),(R u78 Z634 78)⟩,⟨(R Z1336 u92 92),(R Z5013 u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6871,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 Z3038 121),Z7031,(R u4 (R u1 Z37 1) 4)⟩,⟨Z754,Z3885,(R Z7595 u116 116),Z754⟩,⟨Z1565,(R (R Z5402 u48 48) u112 112),Z1565,Z1565⟩,⟨Z2266,Z6210,Z2266,Z2266⟩⟩,⟨⟨(R u78 Z274 78),Z3353,Z7133,(R u78 Z274 78)⟩,⟨(R u4 Z986 4),(R (R Z4396 u48 48) u112 112),(R Z7757 u116 116),(R u4 Z986 4)⟩,⟨Z1782,Z5573,Z1782,Z1782⟩,⟨Z2446,Z6468,Z2446,Z2446⟩⟩,⟨⟨Z515,Z3563,Z7258,Z515⟩,⟨(R u87 Z1181 87),(R (R Z4659 u48 48) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1950,(R Z5785 u106 106),Z1950,Z1950⟩,⟨(R u117 Z2737 117),(R Z6729 u116 116),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3732,Z7430,(R u78 Z687 78)⟩,⟨Z1359,Z5055,Z1359,Z1359⟩,⟨(R Z2077 u112 112),Z5982,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R Z2907 u116 116) u128 128),Z6904,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3102 u92 92) u116 116),Z7050,(R u4 Z144 4)⟩,⟨(R u1 Z814 1),Z4142,Z7648,(R u1 Z814 1)⟩,⟨Z1592,Z5430,Z1592,Z1592⟩,⟨Z2316,Z6282,Z2316,Z2316⟩⟩,⟨⟨(R u4 Z340 4),Z3413,Z7176,(R u4 Z340 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4506,(R Z7789 u116 116),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1817,(R (R Z5688 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2560,Z6534,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z551 4),Z3594,(R Z7296 u92 92),(R u4 Z551 4)⟩,⟨(R u96 Z1228 96),Z4687,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1974,(R (R Z5820 u48 48) u112 112),Z1974,Z1974⟩,⟨(R u53 Z2756 53),Z6761,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z703 78),Z3778,Z7463,(R u78 Z703 78)⟩,⟨Z1396,(R (R Z5131 u48 48) u112 112),Z1396,Z1396⟩,⟨(R Z2131 u106 106),Z6042,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2931 121),Z6923,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3201,(R Z7080 u116 116),(R u68 Z168 68)⟩,⟨Z890,Z4278,(R Z7676 u116 116),Z890⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5492 u48 48) u112 112),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2353,Z6338,Z2353,Z2353⟩⟩,⟨⟨(R u68 Z378 68),Z3462,Z7197,(R u68 Z378 68)⟩,⟨Z1107,Z4546,(R Z7840 u116 116),Z1107⟩,⟨(R u68 Z1859 68),(R Z5713 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,Z6578,Z2635,Z2635⟩⟩,⟨⟨Z612,Z3645,Z7340,Z612⟩,⟨(R u121 Z1280 121),(R (R Z4945 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2009,(R (R Z5846 u48 48) u112 112),Z2009,Z2009⟩,⟨(R u117 Z2788 117),Z6815,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z719,Z3801,(R Z7513 u92 92),Z719⟩,⟨Z1473,(R (R Z5177 u48 48) u112 112),Z1473,Z1473⟩,⟨Z2194,Z6102,Z2194,Z2194⟩,⟨(R u57 Z2948 57),(R Z6944 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3010 57),Z6995,(R u65 Z25 65)⟩,⟨Z742,Z3873,(R Z7564 u116 116),Z742⟩,⟨(R u78 Z1536 78),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2233,Z6178,Z2233,Z2233⟩⟩,⟨⟨(R u65 Z213 65),(R u64 (R (R Z3287 u32 32) u48 48) 64),(R Z7119 u92 92),(R u65 Z213 65)⟩,⟨Z952,Z4350,(R (R Z7728 u92 92) u116 116),Z952⟩,⟨Z1736,(R (R Z5552 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2420,Z6418,Z2420,Z2420⟩⟩,⟨⟨Z444,Z3503,(R Z7242 u92 92),Z444⟩,⟨(R u87 Z1163 87),Z4626,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1929,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1929,Z1929⟩,⟨(R u53 Z2721 53),Z6673,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z639,Z3712,Z7402,Z639⟩,⟨(R Z1340 u92 92),Z5023,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2046,Z5870,Z2046,Z2046⟩,⟨Z2859,(R Z6881 u116 116),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3052,Z7038,(R u68 (R u65 Z63 65) 68)⟩,⟨Z758,Z4058,Z7602,Z758⟩,⟨(R u96 Z1580 96),Z5406,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6226 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩⟩,⟨⟨(R Z302 u23 23),Z3372,Z7140,(R Z302 u23 23)⟩,⟨(R u68 Z999 68),Z4412,(R Z7764 u116 116),(R u68 Z999 68)⟩,⟨Z1790,Z5585,Z1790,Z1790⟩,⟨(R Z2450 u112 112),Z6482,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z529,Z3574,Z7266,Z529⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z4663 u48 48) u112 112),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z1957,(R (R Z5797 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u117 Z2741 117),Z6736,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3738,(R Z7435 u92 92),(R u78 Z691 78)⟩,⟨Z1367,Z5080,Z1367,Z1367⟩,⟨(R Z2081 u112 112),Z5990,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R Z2911 u116 116) u128 128),Z6908,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u57 (R u53 Z3116 53) 57),(R Z7057 u92 92),(R u4 Z154 4)⟩,⟨(R u65 Z845 65),(R (R Z4161 u48 48) u112 112),Z7654,(R u65 Z845 65)⟩,⟨(R u87 Z1596 87),(R (R Z5457 u48 48) u112 112),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2321,Z6298,Z2321,Z2321⟩⟩,⟨⟨(R u4 Z347 4),Z3420,Z7180,(R u4 Z347 4)⟩,⟨Z1076,Z4518,(R Z7801 u116 116),Z1076⟩,⟨(R u4 Z1827 4),(R (R Z5692 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,Z6542,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z560 4),Z3613,Z7301,(R u4 Z560 4)⟩,⟨(R u57 Z1244 57),Z4706,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1981,Z5827,Z1981,Z1981⟩,⟨(R u53 Z2760 53),Z6776,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z707,Z3784,Z7475,Z707⟩,⟨(R Z1415 u32 32),(R (R (R Z5150 u48 48) u106 106) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2145,(R Z6058 u92 92),Z2145,Z2145⟩,⟨(R u121 Z2935 121),Z6929,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3208 u128 128),Z7087,(R u68 Z172 68)⟩,⟨Z901,(R (R Z4287 u48 48) u112 112),(R Z7688 u92 92),Z901⟩,⟨(R u1 Z1677 1),Z5500,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6358 u92 92),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u1 Z392 1),Z3469,(R Z7204 u92 92),(R u1 Z392 1)⟩,⟨Z1116,(R (R (R Z4561 u48 48) u106 106) u112 112),Z1116,Z1116⟩,⟨(R u53 Z1877 53),(R (R Z5732 u48 48) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2665,Z6590,Z2665,Z2665⟩⟩,⟨⟨Z619,Z3671,Z7359,Z619⟩,⟨Z1299,(R (R Z4959 u48 48) u112 112),Z1299,Z1299⟩,⟨Z2013,(R (R Z5850 u48 48) u112 112),Z2013,Z2013⟩,⟨(R u53 Z2807 53),Z6826,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z723,Z3808,Z7522,Z723⟩,⟨Z1497,Z5189,Z1497,Z1497⟩,⟨Z2206,Z6118,Z2206,Z2206⟩,⟨(R u57 Z2952 57),Z6956,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2973 121),Z6973,(R u1 Z9 1)⟩,⟨Z729,Z3835,Z7528,Z729⟩,⟨Z1507,Z5325,Z1507,Z1507⟩,⟨Z2216,Z6138,Z2216,Z2216⟩⟩,⟨⟨(R u1 Z180 1),(R u64 Z3221 64),Z7098,(R u1 Z180 1)⟩,⟨Z914,Z4306,(R Z7694 u92 92),Z914⟩,⟨(R u65 Z1698 65),(R (R Z5525 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2394 78),Z6374,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u65 Z415 65),Z3475,Z7217,(R u65 Z415 65)⟩,⟨Z1123,(R (R Z4596 u48 48) u112 112),Z1123,Z1123⟩,⟨(R u53 Z1891 53),(R (R Z5737 u48 48) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2672,Z6614,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z626 78),Z3682,(R Z7375 u116 116),(R u78 Z626 78)⟩,⟨Z1310,Z4978,Z1310,Z1310⟩,⟨Z2021,Z5856,Z2021,Z2021⟩,⟨(R u53 Z2820 53),Z6839,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3015 57),(R Z7007 u116 116),(R u65 Z30 65)⟩,⟨Z747,Z3878,(R Z7578 u92 92),Z747⟩,⟨(R u96 Z1541 96),(R (R Z5383 u48 48) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2239,Z6193,Z2239,Z2239⟩⟩,⟨⟨Z244,Z3323,(R Z7124 u92 92),Z244⟩,⟨Z970,Z4374,Z7737,Z970⟩,⟨(R Z1760 u106 106),(R (R Z5566 u48 48) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2439,(R Z6442 u116 116),Z2439,Z2439⟩⟩,⟨⟨(R Z466 u14 14),Z3531,Z7249,(R Z466 u14 14)⟩,⟨(R u87 Z1172 87),(R (R Z4650 u48 48) u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1939,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1939,Z1939⟩,⟨(R u53 Z2727 53),(R Z6694 u116 116),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3721,Z7413,(R u78 Z680 78)⟩,⟨Z1348,(R (R Z5039 u48 48) u112 112),Z1348,Z1348⟩,⟨(R Z2056 u48 48),Z5954,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u64 Z2876 64),(R Z6890 u92 92),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3070 64),Z7043,(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R Z4094 u48 48) u112 112),(R Z7633 u92 92),(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 Z1585 96),Z5412,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6250 u92 92),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩⟩,⟨⟨(R u87 Z321 87),Z3380,(R Z7156 u116 116),(R u87 Z321 87)⟩,⟨(R u53 Z1030 53),Z4470,Z7777,(R u53 Z1030 53)⟩,⟨Z1803,(R Z5671 u106 106),Z1803,Z1803⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6498 u92 92),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z540,Z3583,Z7279,Z540⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z4668 u48 48) u112 112),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z1965,Z5802,Z1965,Z1965⟩,⟨(R u117 Z2747 117),(R Z6746 u116 116),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3750,Z7453,(R u78 Z696 78)⟩,⟨Z1387,Z5098,Z1387,Z1387⟩,⟨(R u57 Z2093 57),Z6010,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2921 57),Z6914,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u121 (R u117 Z3148 117) 121),(R Z7071 u92 92),(R u68 Z161 68)⟩,⟨Z871,Z4176,Z7664,Z871⟩,⟨(R u96 Z1635 96),Z5479,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2336,Z6310,Z2336,Z2336⟩⟩,⟨⟨(R u68 Z365 68),Z3428,Z7189,(R u68 Z365 68)⟩,⟨Z1088,(R (R Z4528 u48 48) u112 112),Z7812,Z1088⟩,⟨(R u4 Z1836 4),Z5701,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2608 u116 116),Z6553,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u68 Z574 68),Z3633,Z7310,(R u68 Z574 68)⟩,⟨(R u121 Z1268 121),Z4724,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1995,(R (R Z5839 u48 48) u112 112),Z1995,Z1995⟩,⟨(R u117 Z2781 117),Z6787,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z712,Z3792,(R Z7484 u116 116),Z712⟩,⟨Z1448,(R (R Z5165 u48 48) u112 112),Z1448,Z1448⟩,⟨Z2157,Z6074,Z2157,Z2157⟩,⟨(R u121 Z2941 121),(R Z6935 u92 92),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2979 121),Z6978,(R u1 Z15 1)⟩,⟨Z735,Z3841,(R Z7537 u116 116),Z735⟩,⟨(R u96 Z1527 96),Z5339,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2221,Z6154,Z2221,Z2221⟩⟩,⟨⟨(R u1 Z192 1),(R Z3260 u128 128),Z7110,(R u1 Z192 1)⟩,⟨Z921,Z4324,(R Z7709 u92 92),Z921⟩,⟨Z1720,(R (R Z5535 u48 48) u112 112),Z1720,Z1720⟩,⟨Z2413,Z6390,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z424 65),Z3489,Z7228,(R u65 Z424 65)⟩,⟨Z1127,Z4609,Z1127,Z1127⟩,⟨(R u117 Z1907 117),Z5749,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2679,Z6638,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z631 78),Z3690,Z7389,(R u78 Z631 78)⟩,⟨Z1322,(R (R Z5005 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2026,Z5862,Z2026,Z2026⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6860,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z3029 121),Z7018,(R u65 Z34 65)⟩,⟨Z751,Z3882,Z7589,Z751⟩,⟨(R u78 Z1545 78),(R (R Z5399 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2244,Z6197,Z2244,Z2244⟩⟩,⟨⟨(R u78 Z262 78),Z3341,Z7129,(R u78 Z262 78)⟩,⟨(R u4 Z980 4),(R (R Z4393 u48 48) u112 112),Z7744,(R u4 Z980 4)⟩,⟨(R Z1764 u106 106),(R (R Z5570 u48 48) u112 112),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2443,Z6458,Z2443,Z2443⟩⟩,⟨⟨Z493,Z3547,Z7253,Z493⟩,⟨(R u87 Z1178 87),(R (R Z4656 u48 48) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1947,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1947,Z1947⟩,⟨(R u53 Z2732 53),Z6721,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3727,Z7426,(R u78 Z684 78)⟩,⟨Z1353,Z5044,Z1353,Z1353⟩,⟨Z2066,Z5970,Z2066,Z2066⟩,⟨Z2895,Z6901,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3099 u116 116) u128 128),Z7047,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 (R u78 Z796 78) 96),Z4126,(R (R Z7641 u92 92) u116 116),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1589 96),Z5417,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2304,Z6266,Z2304,Z2304⟩⟩,⟨⟨Z334,Z3386,(R Z7170 u116 116),Z334⟩,⟨(R u117 Z1058 117),(R (R Z4488 u48 48) u112 112),(R Z7785 u116 116),(R u117 Z1058 117)⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6514 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z545,Z3589,(R Z7290 u116 116),Z545⟩,⟨(R u96 Z1222 96),Z4674,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1971,(R (R Z5817 u48 48) u112 112),Z1971,Z1971⟩,⟨Z2753,Z6756,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z700 78),Z3763,(R Z7459 u116 116),(R u78 Z700 78)⟩,⟨(R Z1391 u92 92),Z5111,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2125 121),Z6030,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),Z6920,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u64 Z3170 64),Z7077,(R u68 Z165 68)⟩,⟨Z882,Z4266,(R Z7671 u116 116),Z882⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z5489 u48 48) u112 112),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨Z2346,Z6326,Z2346,Z2346⟩⟩,⟨⟨(R u68 Z372 68),Z3445,Z7193,(R u68 Z372 68)⟩,⟨Z1100,Z4540,(R Z7830 u116 116),Z1100⟩,⟨(R u68 Z1851 68),Z5706,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2622,(R Z6561 u116 116),Z2622,Z2622⟩⟩,⟨⟨(R u68 Z587 68),Z3641,Z7336,(R u68 Z587 68)⟩,⟨(R u121 Z1276 121),Z4918,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2005,(R (R Z5843 u48 48) u112 112),Z2005,Z2005⟩,⟨(R u117 Z2785 117),Z6803,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z716,Z3797,Z7508,Z716⟩,⟨Z1470,(R (R Z5174 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2162,Z6090,Z2162,Z2162⟩,⟨(R u121 Z2945 121),Z6940,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3001 57),(R Z6989 u92 92),(R u65 Z22 65)⟩,⟨Z739,Z3862,Z7554,Z739⟩,⟨(R u78 Z1532 78),(R (R Z5366 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2225,Z6173,Z2225,Z2225⟩⟩,⟨⟨(R u65 Z207 65),(R u64 Z3266 64),Z7115,(R u65 Z207 65)⟩,⟨(R Z942 u23 23),(R (R Z4343 u48 48) u112 112),(R (R Z7721 u92 92) u116 116),(R Z942 u23 23)⟩,⟨Z1729,(R Z5545 u106 106),Z1729,Z1729⟩,⟨Z2417,Z6409,Z2417,Z2417⟩⟩,⟨⟨(R u65 Z431 65),Z3498,Z7235,(R u65 Z431 65)⟩,⟨(R u87 Z1160 87),Z4618,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1914 117),(R Z5755 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2690,Z6658,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z635 78),Z3696,Z7399,(R u78 Z635 78)⟩,⟨(R Z1337 u92 92),(R (R (R Z5014 u48 48) u106 106) u112 112),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2030,Z5867,Z2030,Z2030⟩,⟨(R u117 Z2846 117),(R Z6872 u116 116),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 Z3039 121),(R Z7032 u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨Z755,Z3886,Z7598,Z755⟩,⟨Z1566,Z5403,Z1566,Z1566⟩,⟨(R Z2267 u48 48),Z6213,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨Z277,Z3355,Z7134,Z277⟩,⟨(R u4 Z987 4),Z4398,Z7759,(R u4 Z987 4)⟩,⟨Z1787,Z5576,Z1787,Z1787⟩,⟨Z2447,Z6470,Z2447,Z2447⟩⟩,⟨⟨Z517,Z3566,Z7259,Z517⟩,⟨Z1182,(R (R Z4660 u48 48) u112 112),Z1182,Z1182⟩,⟨Z1951,(R Z5788 u106 106),Z1951,Z1951⟩,⟨(R u117 Z2738 117),Z6731,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3733,Z7431,(R u78 Z688 78)⟩,⟨Z1361,Z5056,Z1361,Z1361⟩,⟨(R Z2078 u112 112),Z5984,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z2908 u116 116),Z6905,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z3103 u92 92) u116 116) u128 128),(R Z7051 u116 116),(R u4 Z150 4)⟩,⟨Z833,Z4146,Z7649,Z833⟩,⟨(R u87 Z1593 87),(R (R Z5447 u48 48) u112 112),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2318,Z6284,Z2318,Z2318⟩⟩,⟨⟨(R u4 Z341 4),Z3415,(R Z7177 u92 92),(R u4 Z341 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4509,Z7791,(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1818,(R (R Z5689 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2573,Z6537,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z554 4),Z3595,Z7297,(R u4 Z554 4)⟩,⟨Z1235,Z4696,Z1235,Z1235⟩,⟨Z1975,(R (R Z5821 u48 48) u112 112),Z1975,Z1975⟩,⟨(R u53 Z2757 53),(R Z6762 u116 116),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z704 78),Z3780,Z7464,(R u78 Z704 78)⟩,⟨Z1397,Z5137,Z1397,Z1397⟩,⟨Z2137,Z6046,Z2137,Z2137⟩,⟨(R u121 Z2932 121),Z6924,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3205 u128 128),(R Z7084 u92 92),(R u68 Z169 68)⟩,⟨Z894,Z4282,Z7682,Z894⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R Z5493 u48 48) u112 112),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2354,(R Z6342 u116 116),Z2354,Z2354⟩⟩,⟨⟨(R u68 Z379 68),Z3463,Z7198,(R u68 Z379 68)⟩,⟨Z1108,Z4548,Z7843,Z1108⟩,⟨(R u68 Z1862 68),(R (R Z5718 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,Z6581,Z2639,Z2639⟩⟩,⟨⟨Z614,Z3647,(R Z7341 u116 116),Z614⟩,⟨Z1282,Z4949,Z1282,Z1282⟩,⟨Z2010,(R (R Z5847 u48 48) u112 112),Z2010,Z2010⟩,⟨(R u117 Z2789 117),Z6821,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z720,Z3803,(R Z7514 u92 92),Z720⟩,⟨Z1476,Z5179,Z1476,Z1476⟩,⟨Z2195,Z6106,Z2195,Z2195⟩,⟨(R u57 Z2949 57),Z6947,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3011 57),Z6998,(R u65 Z26 65)⟩,⟨Z743,Z3874,(R Z7567 u92 92),Z743⟩,⟨(R u96 Z1537 96),(R Z5376 u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2235,Z6182,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z214 65),(R u64 (R (R Z3289 u32 32) u48 48) 64),(R Z7120 u92 92),(R u65 Z214 65)⟩,⟨(R u87 Z954 87),Z4352,(R (R Z7730 u92 92) u116 116),(R u87 Z954 87)⟩,⟨Z1738,Z5558,Z1738,Z1738⟩,⟨Z2421,Z6422,Z2421,Z2421⟩⟩,⟨⟨Z450,Z3505,(R Z7244 u92 92),Z450⟩,⟨(R u87 Z1164 87),Z4628,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1931,(R Z5762 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2722 53),Z6674,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z640,Z3713,Z7403,Z640⟩,⟨Z1341,(R (R Z5029 u48 48) u112 112),Z1341,Z1341⟩,⟨(R Z2051 u48 48),Z5871,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u64 Z2864 64),Z6884,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3060,Z7039,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z779 u14 14) u32 32),Z4074,(R Z7603 u116 116),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5407,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6234,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨Z303,Z3373,Z7142,Z303⟩,⟨(R u68 Z1002 68),Z4414,Z7769,(R u68 Z1002 68)⟩,⟨Z1791,Z5586,Z1791,Z1791⟩,⟨(R Z2451 u112 112),(R Z6486 u116 116),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z531,Z3575,Z7267,Z531⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z4664 u48 48) u112 112),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z1961,(R (R Z5798 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u117 Z2742 117),Z6738,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3739,(R Z7441 u92 92),(R u78 Z692 78)⟩,⟨Z1379,(R (R Z5081 u48 48) u112 112),Z1379,Z1379⟩,⟨(R Z2082 u112 112),Z5994,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2916 57),Z6909,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u57 (R u53 Z3122 53) 57),Z7058,(R u4 Z156 4)⟩,⟨(R u65 Z851 65),(R (R Z4162 u48 48) u112 112),Z7656,(R u65 Z851 65)⟩,⟨(R u87 Z1597 87),Z5463,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2322,Z6302,Z2322,Z2322⟩⟩,⟨⟨(R u4 Z351 4),Z3422,Z7182,(R u4 Z351 4)⟩,⟨Z1079,Z4520,Z7804,Z1079⟩,⟨(R u4 Z1828 4),Z5693,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2585,Z6545,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z561 4),Z3620,Z7303,(R u4 Z561 4)⟩,⟨(R u57 Z1248 57),Z4708,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1982,Z5831,Z1982,Z1982⟩,⟨(R u53 Z2761 53),(R Z6777 u116 116),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z708,Z3786,Z7476,Z708⟩,⟨Z1418,(R Z5154 u106 106),Z1418,Z1418⟩,⟨Z2147,Z6061,Z2147,Z2147⟩,⟨(R u121 Z2936 121),(R Z6930 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3209,Z7089,(R u68 Z173 68)⟩,⟨Z903,(R (R Z4288 u48 48) u112 112),(R Z7689 u92 92),Z903⟩,⟨Z1680,Z5502,Z1680,Z1680⟩,⟨(R (R Z2372 u14 14) u48 48),Z6361,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩⟩,⟨⟨(R u1 Z395 1),Z3470,Z7205,(R u1 Z395 1)⟩,⟨Z1118,(R (R (R Z4562 u48 48) u106 106) u112 112),Z1118,Z1118⟩,⟨(R u53 Z1879 53),(R (R Z5733 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,(R Z6594 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R Z620 u14 14),Z3674,Z7364,(R Z620 u14 14)⟩,⟨Z1300,Z4960,Z1300,Z1300⟩,⟨Z2014,(R (R Z5851 u48 48) u112 112),Z2014,Z2014⟩,⟨(R u53 Z2808 53),(R Z6827 u116 116),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z724,Z3809,Z7523,Z724⟩,⟨Z1498,Z5191,Z1498,Z1498⟩,⟨Z2207,Z6122,Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R Z6957 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38758 ok38758)
