import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s28864 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 105014032031887) (lf 837756396002066460) (lf 105014032031887) (lf 105014032031887)) (node (lf 13356277955) (lf 9371972912422530613306) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 855762000834707470) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1384601) (lf 3252619) (lf 1384601) (lf 1384601)) (node (lf 12416524455) (lf 116553870311452) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 1022405085873045518) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 6493947550754970746902) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 783720902088310828) (lf 14027202705) (lf 14027202705)) (node (lf 7583703057) (lf 7896134291938117009438) (lf 7583703057) (lf 7583703057)) (node (lf 51132995625029) (lf 1022435874480783408) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566517) (lf 127553684439066) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 1080966174076698682) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8855364992568851546158) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384969) (lf 7231916387398939181068) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 7969930285327948841008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 954857684640038940) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 8855392031758801862734) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454227497) (lf 9530228750) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7453250302387237781643) (lf 138547525812229) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452195) (lf 1080980466318344220) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 1022408384810631188) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 91269531746326) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 1144008872278605868) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 9372026940224896368670) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 124808529166416) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 107762877497376) (lf 8523800663) (lf 8523800663))) (node (node (lf 15944730714125) (lf 963883579015348302) (lf 15944730714125) (lf 15944730714125)) (node (lf 1024053) (lf 9371783757939645825076) (lf 1024053) (lf 1024053)) (node (lf 68725718556701) (lf 891789698342109196) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326223) (lf 118759604551736) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1613957) (lf 3162463) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 1135002771930857500) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 9372026969911710318676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 7231844334202947633172) (lf 893027) (lf 893027))) (node (node (lf 87420906365067) (lf 9060319260) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 1144046255204073500) (lf 1433647) (lf 1433647)) (node (lf 1071971074416656526) (lf 1022405086678351898) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192074449) (lf 8117459187627968741398) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517438318590189256710) (lf 98964972421172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568007182266614972436) (lf 8486340038001930223660) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775721031) (lf 7010429357724455305228) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443449529) (lf 792723700679311396) (lf 16443449529) (lf 16443449529))) (node (node (lf 1302559) (lf 1144030862511161428) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 131948912148534) (lf 4228243487) (lf 4228243487)) (node (lf 14832771233) (lf 7010438366023221690382) (lf 14832771233) (lf 14832771233)) (node (lf 3473695) (lf 127556100358206) (lf 3473695) (lf 3473695)))) (node (node (node (lf 335889) (lf 3309929) (lf 335889) (lf 335889)) (node (lf 8486285992611741450374) (lf 117653515976732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 1022398488668962828) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 7231979442191768993812) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 139647037456412) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155279) (lf 837756396002263070) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 1022431475628900388) (lf 16174948553) (lf 16174948553)) (node (lf 679987) (lf 720660609083113498) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 113254932594693) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 9298185928430976794668) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068102) (lf 84671790792716) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980541660) (lf 107763280150566) (lf 16980541660) (lf 16980541660))) (node (node (lf 34636696838159) (lf 1135033558256893957) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015844126878) (lf 1035930175722324026) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280644) (lf 8117288046444081840142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 8117540278809540624454) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 855771900802187406) (lf 963857187447488540) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14161600707) (lf 9298239979323086733370) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 882783598598979598) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 138546787221532) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1022418280012775438) (lf 51132727140365) (lf 51132727140365)) (node (lf 1135039063399366828) (lf 84672461881366) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1812111379) (lf 837764097616855084) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 9371873817837565493278) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076821) (lf 11812167728) (lf 51133264076821) (lf 51133264076821)) (node (lf 2072821) (lf 7674638256163890004000) (lf 2072821) (lf 2072821))) (node (node (lf 102815008776339) (lf 1135009369000722439) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816283967642) (lf 8855401021365870575662) (lf 102816283967642) (lf 102816283967642)) (node (lf 1777817) (lf 96766418878476) (lf 1777817) (lf 1777817)) (node (lf 3227913) (lf 118759067680816) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 1135001672419213340) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 9298122896727891165262) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257893) (lf 6789077440436839301140) (lf 15638257893) (lf 15638257893))) (node (node (lf 81000833945388945089052676) (lf 94567060045852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1035945568885194780) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 15234924564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 792716004097916950) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 837765197128482862) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691405331) (lf 7822203208151649861676) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771093) (lf 124809066037336) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 936836689732173856) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237069837) (lf 1135020364721520718) (lf 51129237069837) (lf 51129237069837)) (node (lf 3557138461) (lf 8855364995867386429492) (lf 3557138461) (lf 3557138461)) (node (lf 2072797) (lf 990868890144440332) (lf 2072797) (lf 2072797)) (node (lf 3277077) (lf 127555697705016) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3342687) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 98961147199516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 9298194958719975735382) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 6789140490831622602772) (lf 909355) (lf 909355))) (node (node (lf 113810124955787) (lf 116557158711324) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189316623) (lf 8412490003615593103390) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 1022418281220735008) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057856689) (lf 114359276273686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118208171532435) (lf 954862085975212084) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 927836086473424940) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 81373255860236) (lf 52232641372183) (lf 52232641372183)) (node (lf 135256306548920) (lf 7674701308757696561188) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 52229017165851) (lf 1080981567373705302) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638576148511) (lf 1135023662652096566) (lf 34638576148511) (lf 34638576148511)) (node (lf 14765719712) (lf 7969669057857863204878) (lf 14765719712) (lf 14765719712)) (node (lf 3211553) (lf 936856480941473860) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 138546787041308) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 1022407284762116108) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 7674728321559367811092) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 86870478913566) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 963857187447685150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 1022418281623388198) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 792718203121172506) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 131948911968261) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 9298239971626505338924) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270018969750) (lf 7305631306099873546252) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14093884496544902529086) (lf 120957419880486) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86441664369572614550798358) (lf 1135039055815114757) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516153) (lf 8486430117691059191866) (lf 516153) (lf 516153)) (node (lf 130307766132933) (lf 90169483231246) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473717) (lf 13288325190) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846493) (lf 1134993975837704220) (lf 2214846493) (lf 2214846493)) (node (lf 97926090784102505085681668) (lf 1135020364117164108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 891790797853736974) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 1026933971449659420) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 1022431474152505358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211023) (lf 7231844335302459260950) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 963864887183458348) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 8855401012569777553438) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995510293) (lf 15235219512) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 8560118000500578123808) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550660251) (lf 117656804573260) (lf 12550660251) (lf 12550660251)) (node (lf 483357) (lf 9371981913024715604014) (lf 483357) (lf 483357)) (node (lf 14765670602) (lf 7674674273965792755724) (lf 14765670602) (lf 14765670602)) (node (lf 3178765) (lf 104465953177656) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 837765192095219740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393167559) (lf 9298239990318203011150) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257833) (lf 82473304375316) (lf 15638257833) (lf 15638257833))) (node (node (lf 79174300680324) (lf 98964972404764) (lf 79174300680324) (lf 79174300680324)) (node (lf 3020201997) (lf 1035953265466703900) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644899552838074382) (lf 1022421579084578838) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718383) (lf 7231979443291280621590) (lf 17114718383) (lf 17114718383))) (node (node (lf 954846693886673028) (lf 1026916381478387758) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550824099) (lf 8412526040109193527340) (lf 12550824099) (lf 12550824099)) (node (lf 134704470204565) (lf 1859678) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 118757993938976) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129505521685) (lf 963886877416013908) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 9298122882434240004148) (lf 1564735) (lf 1564735)) (node (lf 52232641437727) (lf 5534689832924518449166) (lf 52232641437727) (lf 52232641437727)) (node (lf 3227927) (lf 107764890763326) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 1035926877187244060) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 9371981942711529554020) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 7674638249566820237332) (lf 1958125) (lf 1958125))) (node (node (lf 7600770206283894702214) (lf 126450682527749) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943850287122169894) (lf 7600842271570151194654) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396576851988690042896) (lf 1022435873407041568) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1085498367919587504) (lf 990874387702579222) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963857191877664902) (lf 1035926879268028468) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1098979476296319124) (lf 1135001672419475500) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511405016791359471638) (lf 7010438364923710062604) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1024123) (lf 936838888755429412) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121423) (lf 1144031962157006934) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638307647519) (lf 1135024762163740726) (lf 34638307647519) (lf 34638307647519)) (node (lf 827491) (lf 5903651735997144842254) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 990899676470018116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646727) (lf 3457393) (lf 1646727) (lf 1646727)) (node (lf 7046766631) (lf 954865381221548060) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 1022421578413490188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 891794096388620308) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 963857190736281630) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 1144001175226859550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 936839988602601510) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 891797394923503642) (lf 2023603) (lf 2023603))) (node (node (lf 12416393367) (lf 138546787041285) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 837765192095285294) (lf 12416622761) (lf 12416622761)) (node (lf 12691760790363645214744) (lf 720652912501719052) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114775790) (lf 7231979457584931782704) (lf 17114775790) (lf 17114775790))) (node (node (lf 88521357615255) (lf 1144046255808168048) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228259873) (lf 8855392020763685584954) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229124) (lf 7305703364793423233038) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522871) (lf 120960238452816) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 10805829785) (lf 94561624227868) (lf 10805829785) (lf 10805829785)) (node (lf 125908377215173) (lf 1080981565829988428) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243941) (lf 972855591146553358) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 1144027563506122780) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 15234875406) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927727) (lf 8117288050842128351254) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 1080958477495304236) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 9371972897029367824414) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726246480931749908) (lf 1022435875957178438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547829) (lf 104464342564896) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236565) (lf 138547525812300) (lf 18143888236565) (lf 18143888236565)) (node (lf 8389091373) (lf 1080962874132054068) (lf 8389091373) (lf 8389091373)) (node (lf 14094516378) (lf 104463000387596) (lf 14094516378) (lf 14094516378)) (node (lf 3162383) (lf 8560172056890246201400) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3227993) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 963865983540641820) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 9371972926716181774420) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175145161) (lf 6051252713483388846100) (lf 16175145161) (lf 16175145161))) (node (node (lf 43433863667727) (lf 102263507337244) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707655931444491223180) (lf 1080990361923141660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 1022438071759241238) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 7674728322658879438870) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 1135002772535476270) (lf 1237015) (lf 1237015)) (node (lf 3825639461) (lf 1026915279751790636) (lf 3825639461) (lf 3825639461)) (node (lf 9002984002601856041108) (lf 7674485122781442850828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798329) (lf 127554087092256) (lf 16577798329) (lf 16577798329))) (node (node (lf 1946329101) (lf 1080980467727859796) (lf 1946329101) (lf 1946329101)) (node (lf 8523341883) (lf 9298239976024551850036) (lf 8523341883) (lf 8523341883)) (node (lf 1576329145188204574) (lf 81373390077966) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3162395) (lf 118760007204926) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204805) (lf 3408231) (lf 204805) (lf 204805)) (node (lf 127004935774371) (lf 102258474139676) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047094345) (lf 9298240003512342544486) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 7969822183543728963604) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 138546786828293) (lf 1187857) (lf 1187857)) (node (lf 97318524510375) (lf 810734797969588254) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448521) (lf 15235022880) (lf 14027448521) (lf 14027448521)) (node (lf 1085497268139327664) (lf 127553416003606) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214797335) (lf 1135006071204577332) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930791) (lf 9371900847131911159852) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 8117243009348296425484) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566557) (lf 96768163708966) (lf 8389566557) (lf 8389566557))) (node (node (lf 34636696870935) (lf 1135032458745249797) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911243935) (lf 1080990361923141686) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 7010483402019495477262) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 8117504250012521594950) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646725) (lf 3391859) (lf 1646725) (lf 1646725)) (node (lf 7046832169) (lf 1080966172666970140) (lf 7046832169) (lf 7046832169)) (node (lf 1695947) (lf 1044959917515800588) (lf 1695947) (lf 1695947)) (node (lf 8389500973) (lf 120956211920916) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 1134993975837704197) (lf 11879456909) (lf 11879456909)) (node (lf 3288719401) (lf 954849988058906654) (lf 3288719401) (lf 3288719401)) (node (lf 1728707) (lf 15235072038) (lf 1728707) (lf 1728707)) (node (lf 1108019663920054450) (lf 990876586725834778) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563877013) (lf 927843783054671877) (lf 14563877013) (lf 14563877013)) (node (lf 4228341787) (lf 1144009971319881774) (lf 4228341787) (lf 4228341787)) (node (lf 14564384981) (lf 7969732107153134878732) (lf 14564384981) (lf 14564384981)) (node (lf 140204243271870) (lf 107763951239216) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 105014166282391) (lf 774706000279355420) (lf 105014166282391) (lf 105014166282391)) (node (lf 3825606689) (lf 9298122885732774887482) (lf 3825606689) (lf 3825606689)) (node (lf 9003074083391570215076) (lf 7674674275065304383502) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 14496284760) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 105014031999119) (lf 86866519113756) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624713411) (lf 8855473085556978401338) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 104463134605326) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646745) (lf 3449251) (lf 1646745) (lf 1646745)) (node (lf 15637749927) (lf 117653516156956) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688581) (lf 1022407284896333838) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980484325) (lf 7674539171474529533974) (lf 16980484325) (lf 16980484325))) (node (node (lf 7674638256168252850316) (lf 783720902222528556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 91882494582086001678942224) (lf 8486430102297896402974) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51132995624981) (lf 96763667791920) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852564565) (lf 6789140497428692369440) (lf 7852564565) (lf 7852564565))) (node (node (lf 32437673631771) (lf 1080966174210916410) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155454634) (lf 9298086850338686091310) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564384921) (lf 7674638245168773726220) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 8117504237917893689392) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3260753) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 963864884028997660) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276696404100) (lf 9298113889528636407886) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282128667113555558440) (lf 127552879132686) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1155085) (lf 86870478536732) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 1135023662652096540) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784527) (lf 1022418280415428628) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114734831) (lf 7231916392896497319958) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801187861) (lf 1144008872412823596) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 9372080983420424912926) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237829) (lf 1044959922079203408) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800631) (lf 7674737335355692335136) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946378261) (lf 1080977169192976462) (lf 1946378261) (lf 1946378261)) (node (lf 368669) (lf 963869282075770932) (lf 368669) (lf 368669)) (node (lf 68725718491165) (lf 936825694615896076) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178773) (lf 8560280143281303289912) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3244383) (lf 122887) (lf 122887)) (node (lf 8412490009117514285188) (lf 1144009971319816220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 9372081013107238862932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 8117288049742616723476) (lf 893003) (lf 893003))) (node (node (lf 113810124972175) (lf 113254932381701) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189349415) (lf 1144052852273938460) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071971074416623758) (lf 1022431474957811738) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192074417) (lf 891795195900248086) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517546404981246148614) (lf 837768495663366196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 8855274919476792344620) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 7674512144379207122956) (lf 52232775720983) (lf 52232775720983)) (node (lf 15638143161) (lf 96768029491236) (lf 15638143161) (lf 15638143161))) (node (node (lf 18144022454295) (lf 1144030862645379156) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341871) (lf 138546787221558) (lf 8523341871) (lf 8523341871)) (node (lf 14564335777) (lf 7231799294908138962958) (lf 14564335777) (lf 14564335777)) (node (lf 3490079) (lf 7674737355146901635140) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598033) (lf 3359083) (lf 598033) (lf 598033)) (node (lf 1035920284480454790) (lf 125351036895260) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 1022399588180606988) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 7674701299961603538964) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 783713205641134110) (lf 2214731789) (lf 2214731789)) (node (lf 131403519221903) (lf 86866519310366) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 1044959919126413348) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395718072385586) (lf 8560009910810986151962) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 116557158711350) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 9371972904725949218860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972895731106496662) (lf 6493974566855176880140) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104597410012) (lf 891803991993270310) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 52228882882575) (lf 1135033558861054054) (lf 52228882882575) (lf 52228882882575)) (node (lf 139650796044462) (lf 1080966172667117626) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 720654012013346830) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522863) (lf 972886377472131142) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 855771900802154638) (lf 1026907583170199580) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8338874188302428700867) (lf 9372026955618059157562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 107761669537806) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 12416589993) (lf 139646433067036) (lf 12416589993) (lf 12416589993)) (node (lf 59928820162573) (lf 1022421578547707918) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 6493974572352735019030) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 94566926090284) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 9298113863140357341214) (lf 132503030849705) (lf 132503030849705)) (node (lf 64327403610181) (lf 1022421581366280248) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007269) (lf 792721501656055840) (lf 2007269) (lf 2007269))) (node (node (lf 10671579283) (lf 1135009369739460666) (lf 10671579283) (lf 10671579283)) (node (lf 855786745484361882) (lf 9298185929530488422446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832787659) (lf 7010591487311040937996) (lf 14832787659) (lf 14832787659)) (node (lf 3260681) (lf 120958090969136) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1144008871808172060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 8486529207877977800782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659625) (lf 7010438369321756573716) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81000834017446539126980612) (lf 95666437472284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703013) (lf 1080981565829988380) (lf 3288703013) (lf 3288703013)) (node (lf 100949364581849158054887438) (lf 1022401787874983958) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040911055) (lf 96767089967126) (lf 16040911055) (lf 16040911055))) (node (node (lf 117110136283283) (lf 95666437718062) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 9297942734051098345516) (lf 12550840499) (lf 12550840499)) (node (lf 134705007206597) (lf 1044959922616074328) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089207) (lf 8560226086891635212320) (lf 2089207) (lf 2089207))) (node (node (lf 6241361947) (lf 1135020364855738446) (lf 6241361947) (lf 6241361947)) (node (lf 8389042221) (lf 8855392017465150701620) (lf 8389042221) (lf 8389042221)) (node (lf 16980353237) (lf 120955675049996) (lf 16980353237) (lf 16980353237)) (node (lf 3326229) (lf 7305793463174249873470) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 1368103) (lf 927840484519739420) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 9371981935014948159574) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 7231862348601457147924) (lf 811051) (lf 811051))) (node (node (lf 113811198697611) (lf 117653515763717) (lf 113811198697611) (lf 113811198697611)) (node (lf 25841409253391) (lf 8855211861385427648542) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 1022421579755667488) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057660081) (lf 8117540252421261557782) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 711652314142883974) (lf 954862082686615559) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702591025301) (lf 954857684640301100) (lf 134702591025301) (lf 134702591025301)) (node (lf 65427317907479) (lf 5903633720499123699724) (lf 65427317907479) (lf 65427317907479)) (node (lf 1108019664322756792) (lf 104464611000356) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 18144022421519) (lf 1135024762163740677) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216705591) (lf 1144030862041055286) (lf 69823216705591) (lf 69823216705591)) (node (lf 14765654176) (lf 8117243010447808053262) (lf 14765654176) (lf 14765654176)) (node (lf 3244321) (lf 8560226106682844512324) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187975) (lf 3375473) (lf 1187975) (lf 1187975)) (node (lf 2751782949) (lf 139646432886812) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 1022408384273760268) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 8117450179329202356244) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 927828389891653637) (lf 5436088337) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 1026907583170396190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 1022421580158320678) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 96767358402586) (lf 2007219) (lf 2007219))) (node (node (lf 84628054252200188107210772) (lf 131950321729590) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515577) (lf 9372026947921477763116) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 7674566187574735667212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902398014) (lf 11140841510) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86441664369572614550798350) (lf 1135039056419192944) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516129) (lf 8855364999165921312826) (lf 516129) (lf 516129)) (node (lf 130307766132901) (lf 7674593210272011567118) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408183) (lf 972891875030270032) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 2214846489) (lf 1144001175226662940) (lf 2214846489) (lf 2214846489)) (node (lf 97926681079912863791333380) (lf 963886874261880908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 108861181181966) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 3154485291) (lf 1035941170838618140) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 1022435872199081998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 7305631311597431685142) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 1026915281966759980) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 9298122870339612098590) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400632900) (lf 1022431477373730878) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549845) (lf 101165807632416) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550627475) (lf 131950455947340) (lf 12550627475) (lf 12550627475)) (node (lf 1024059) (lf 9298239972726016966702) (lf 1024059) (lf 1024059)) (node (lf 14765670554) (lf 8117396131735627300876) (lf 14765670554) (lf 14765670554)) (node (lf 3195149) (lf 7674728341350577111096) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3490135) (lf 106501) (lf 106501)) (node (lf 88255274378863047984037892) (lf 95662612267036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 9372081009808703979598) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145189) (lf 7010456383720266088468) (lf 16175145189) (lf 16175145189))) (node (node (lf 94567463469188) (lf 98965106622492) (lf 94567463469188) (lf 94567463469188)) (node (lf 97318390243469) (lf 1080989262411497500) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 1022425977131155478) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 8117423158830949711894) (lf 16040714415) (lf 16040714415))) (node (node (lf 7822230218758660702340) (lf 1080959577006932014) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 8855247897879028072492) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 15571116136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783959) (lf 990879885260718112) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214830093) (lf 963886877550231636) (lf 2214830093) (lf 2214830093)) (node (lf 4228341815) (lf 9298185932829023305780) (lf 4228341815) (lf 4228341815)) (node (lf 69825364418591) (lf 5903624714399380570126) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277079) (lf 891817186132803646) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3457381) (lf 204807) (lf 204807)) (node (lf 88858040197222780681601030) (lf 1080962874132037660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 9298240002412830916708) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 792714904586289172) (lf 1941731) (lf 1941731))) (node (node (lf 7600842263877932630150) (lf 126452897726492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122169870) (lf 8855220868584682405918) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 1022438072430329888) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8892402629997261095088) (lf 120956346138646) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963857191810515078) (lf 1080962875541815348) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002839869819446395028) (lf 7896134299634698403884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 7231799293808627335180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1040507) (lf 120957285662756) (lf 1040507) (lf 1040507))) (node (node (lf 52229017165839) (lf 1035953267547095140) (lf 52229017165839) (lf 52229017165839)) (node (lf 69823216672815) (lf 1035953265466703926) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 84671925010446) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 120959433146436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187973) (lf 3482023) (lf 1187973) (lf 1187973)) (node (lf 3288670245) (lf 963872580610506780) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1022425976460066828) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 936830092662407188) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 1035914784774340638) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 8855274911780210950174) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 1022431475763118118) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 936833391197290522) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 138547391594550) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 1035923578652377134) (lf 12416622745) (lf 12416622745)) (node (lf 1549287205854838808) (lf 87970325725196) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140204243271870) (lf 104465416306736) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521357615247) (lf 1144052852273938437) (lf 88521357615247) (lf 88521357615247)) (node (lf 466993) (lf 9298113878533520130106) (lf 466993) (lf 466993)) (node (lf 9003074085041039229092) (lf 7674638246268285353998) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 13959413840) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 10805829777) (lf 837764092583575580) (lf 10805829777) (lf 10805829777)) (node (lf 954873085387358340) (lf 1135024762163740748) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273498697) (lf 118756785979406) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 11611234467) (lf 963886874261880860) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 1022401787740766228) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 720658410059857942) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 1135001672419213317) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026295952) (lf 9298194927933650157598) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974726248130400518164) (lf 124807858077766) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443416757) (lf 7305793446681575456800) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236557) (lf 139646903238732) (lf 18143888236557) (lf 18143888236557)) (node (lf 8389091357) (lf 1135006070465806388) (lf 8389091357) (lf 8389091357)) (node (lf 1810525) (lf 8117450174931155845132) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 107764488110136) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155205) (lf 3277145) (lf 1155205) (lf 1155205)) (node (lf 125906229436579) (lf 1026916379263352860) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 9298194957620464107604) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145129) (lf 6493974571253223391252) (lf 16175145129) (lf 16175145129))) (node (node (lf 81604190059559036492267526) (lf 102263641554972) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1062946280693907596) (lf 1135033558256893980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071971074416656582) (lf 82470016630806) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510992432) (lf 8117450180428713984022) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 47830836387863) (lf 1135002772669693998) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639445) (lf 1080958476085542956) (lf 3825639445) (lf 3825639445)) (node (lf 9003002017000365523092) (lf 5682263784414951669772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577667257) (lf 91270471270436) (lf 16577667257) (lf 16577667257))) (node (node (lf 51129237020685) (lf 1080980467862077524) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309039) (lf 9372080995515052818484) (lf 4228309039) (lf 4228309039)) (node (lf 12913288357382309134366) (lf 5903633721598635327502) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195163) (lf 990896377935134782) (lf 3195163) (lf 3195163)))) (node (node (node (lf 335877) (lf 3424615) (lf 335877) (lf 335877)) (node (lf 127005338443943) (lf 5100716060) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 9372081023002843512934) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 8117396136133673811988) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 138547391594524) (lf 1140973581) (lf 1140973581)) (node (lf 97318524510351) (lf 810734799445983262) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948559) (lf 1022408385884373028) (lf 16174948559) (lf 16174948559)) (node (lf 958547) (lf 6493974574551758274586) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 1144013270325116980) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930775) (lf 8412679162496524402732) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 675616916227932172) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347548) (lf 8560118003799113007142) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52228882915351) (lf 1135032459349426276) (lf 52228882915351) (lf 52228882915351)) (node (lf 140200551866543) (lf 1135039055815114806) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 7231844330904412749838) (lf 1859747) (lf 1859747)) (node (lf 3359023) (lf 936857580453101638) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253521) (lf 3424627) (lf 1253521) (lf 1253521)) (node (lf 7046897705) (lf 1135009369000722460) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 15234859020) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 9932881940) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 1134993976576671774) (lf 14026940557) (lf 14026940557)) (node (lf 3288719377) (lf 963857187447865374) (lf 3288719377) (lf 3288719377)) (node (lf 1728659) (lf 1022418282294476848) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 120956614574106) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 954865384510095418) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 9297996778346138517550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 738667311011233804) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 7674737344151785357360) (lf 3293443) (lf 3293443))) (node (node (lf 105014166282383) (lf 783713199668314140) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441185969377509408) (lf 8486529196882861523002) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892455) (lf 828740403070435342) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 14764720220) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 720663361889681550) (lf 927828389891653660) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14161584323) (lf 9298194943326812946490) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 7305793436785970806798) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 11879653541) (lf 125351037075484) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 1022408384407977998) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676909) (lf 693636812295585814) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 810742499852582956) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 8855364983772758523934) (lf 97318524526761) (lf 97318524526761)) (node (lf 46734814781461) (lf 11811971120) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 6789149504627947126816) (lf 7852564533) (lf 7852564533))) (node (node (lf 85231410240267290920763402) (lf 1135009369000722437) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 9298113871936450363438) (lf 104466155454618) (lf 104466155454618)) (node (lf 1777877) (lf 8117360102938608271372) (lf 1777877) (lf 1777877)) (node (lf 3178761) (lf 936845485825196080) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 1026915279751708700) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 8486466157483194499150) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 5903633724897170210836) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 42334217805837) (lf 94560953008133) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550758563) (lf 1144030862041055260) (lf 12550758563) (lf 12550758563)) (node (lf 52232104534031) (lf 1022424877485293588) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175194319) (lf 7674638250666331865110) (lf 16175194319) (lf 16175194319))) (node (node (lf 83417800140907063963435012) (lf 810743599364210734) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 783720898263105580) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237781) (lf 15235416144) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 891800693458386976) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237069845) (lf 1080977169327194190) (lf 51129237069845) (lf 51129237069845)) (node (lf 1024045) (lf 1080962874132234292) (lf 1024045) (lf 1024045)) (node (lf 1567303803253391388) (lf 114358605185036) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 3195157) (lf 120958627840056) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3277151) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 98959670804508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 8486529212276024311894) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 720657310548230164) (lf 892971) (lf 892971))) (node (node (lf 113811198713999) (lf 113258757996572) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189349391) (lf 6420241643651337650206) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071970524325265550) (lf 1022408385615937568) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507191877809) (lf 8117504223624242528278) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118207768879251) (lf 98964972601396) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 9297996777246626889772) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 8117234002149041668108) (lf 48934106488855) (lf 48934106488855)) (node (lf 135256306680024) (lf 7231952429390097743908) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 18144022454287) (lf 1035945571099918422) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341855) (lf 1080977167783411766) (lf 8523341855) (lf 8523341855)) (node (lf 14765719760) (lf 7305586271203111387150) (lf 14765719760) (lf 14765719760)) (node (lf 3522847) (lf 891820484667686980) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598041) (lf 3391851) (lf 598041) (lf 598041)) (node (lf 1035923583082487942) (lf 126450682740764) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399365) (lf 1022401787203895308) (lf 14027399365) (lf 14027399365)) (node (lf 1071986468854513834) (lf 855765299369590804) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3288473613) (lf 810734803271188510) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 927828389891850270) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080978823360086160) (lf 15235055652) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023669) (lf 87971265249306) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 125353251864630) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 9298194935630231552044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068054) (lf 7010483400919983849484) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089087) (lf 108862791794726) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431767) (lf 1144040758115811430) (lf 52231030431767) (lf 52231030431767)) (node (lf 139650796044446) (lf 1135009369000869946) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598382910851810972958756) (lf 87970459942926) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3309873) (lf 990900775981645894) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 548875) (lf 548875)) (node (lf 855771350710796430) (lf 1035914782559158300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 9372080998813587701818) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 7969885230639977381902) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (node (lf 15637815465) (lf 954876376337989660) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 1022425976594284558) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 6789122477532624715798) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 927836090164428844) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849681) (lf 9371900839435329765406) (lf 132503030849681) (lf 132503030849681)) (node (lf 48933972254741) (lf 1022424879901212728) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 96767761055776) (lf 2007253) (lf 2007253))) (node (node (lf 102815008776331) (lf 1144016568860000314) (lf 102815008776331) (lf 102815008776331)) (node (lf 483381) (lf 9371972905825460846638) (lf 483381) (lf 483381)) (node (lf 14832787611) (lf 7231952416195958210572) (lf 14832787611) (lf 14832787611)) (node (lf 3293449) (lf 11811930160) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 810743593928343580) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8855473096552094679118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 8117243013746342936596) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136398098436) (lf 95666571690012) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 1135024762163740700) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 1022405086409916438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 828744801116946454) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136316053) (lf 954858787440328750) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 9371729710346070769708) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 15235481688) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023655) (lf 114359947362336) (lf 2023655) (lf 2023655))) (node (node (lf 18143888187405) (lf 1144027563506122757) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389042205) (lf 9371900851529957670964) (lf 8389042205) (lf 8389042205)) (node (lf 16980353237) (lf 9396011020) (lf 16980353237) (lf 16980353237)) (node (lf 3162391) (lf 7969876249829001691198) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 954862082686615580) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286983) (lf 9298239994716249522262) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 7969732111551181389844) (lf 614443) (lf 614443))) (node (node (lf 113811198828687) (lf 117656804573212) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770743823) (lf 9297933719155262193694) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523155985) (lf 1022425977802244128) (lf 44535523155985) (lf 44535523155985)) (node (lf 132506789224625) (lf 972859989193064470) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7895918115861830975622) (lf 1026919680013271092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 828761849185206420) (lf 963864884029259820) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215151174) (lf 6051207673089068548108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135255501242552) (lf 7674728330355460833316) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 34636831121431) (lf 1135024762768031830) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576082975) (lf 1035945568885194806) (lf 34638576082975) (lf 34638576082975)) (node (lf 14497218720) (lf 675618015739559950) (lf 14497218720) (lf 14497218720)) (node (lf 3277089) (lf 114362363281476) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253511) (lf 3408241) (lf 1253511) (lf 1253511)) (node (lf 3288670247) (lf 102259682131996) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 1022413881831981068) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 107762072190996) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 927828393717252126) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 1080950779504148510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1745107) (lf 1022424878693253158) (lf 1745107) (lf 1745107)) (node (lf 2023651) (lf 101165404979226) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 131948911968263) (lf 10268893333) (lf 10268893333)) (node (lf 3825655861) (lf 9372080991117006307372) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 7969714092754625363980) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 8560118009296671146032) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86441664369572614550765582) (lf 1135039056553410672) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228325425) (lf 9298086856935755857978) (lf 4228325425) (lf 4228325425)) (node (lf 128108474179749) (lf 747675609777618958) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 118761215164496) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1204357) (lf 1204357)) (node (lf 2214846481) (lf 783720896249823260) (lf 2214846481) (lf 2214846481)) (node (lf 97926681115941660810297348) (lf 1135023662652096588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 8117504219226196017166) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 3959791659) (lf 1080977167783411740) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 124804099981326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 7674566193072293806102) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111059) (lf 1026915282100977708) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328744) (lf 8486529181489698734110) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 102762974726248130400632852) (lf 15235268670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549813) (lf 8117423164328507850784) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627467) (lf 138546787221509) (lf 12550627467) (lf 12550627467)) (node (lf 3959857181) (lf 9372026949020989390894) (lf 3959857181) (lf 3959857181)) (node (lf 14765605018) (lf 7231979437793722482700) (lf 14765605018) (lf 14765605018)) (node (lf 3244301) (lf 7969876246530466807864) (lf 3244301) (lf 3244301)))) (node (node (node (lf 172037) (lf 3178841) (lf 172037) (lf 172037)) (node (lf 88255274414891845003001860) (lf 927837185984806940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 9298122900026426048596) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 693635712783958036) (lf 15638241481) (lf 15638241481))) (node (node (lf 94567664820356) (lf 8925921308) (lf 94567664820356) (lf 94567664820356)) (node (lf 792728653582860428) (lf 1135032458745249820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858300559) (lf 1022431474689376278) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 855766398881218582) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 1080959577141149742) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 837768498751226002) (lf 9297969755648862617644) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8117540287063797563540) (lf 5460875833932270125068) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781975) (lf 1044923081460269088) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129505521677) (lf 1026937269984591879) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341807) (lf 8855473082258443518004) (lf 4228341807) (lf 4228341807)) (node (lf 69825364353055) (lf 7674512145478718750734) (lf 69825364353055) (lf 69825364353055)) (node (lf 3326231) (lf 936853182406590526) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3506533) (lf 598023) (lf 598023)) (node (lf 88859811084653856798556166) (lf 1135006070465789980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 9372026978707803340900) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 96766955749396) (lf 1941707) (lf 1941707))) (node (node (lf 7600842271574581174406) (lf 131948911755269) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943850287122137102) (lf 9297942726354516951070) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716465226540187664) (lf 124805307940896) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1085498367919390896) (lf 1044917583902130198) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253401) (lf 1135006070465789957) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 9298086849239174463532) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038389123694614) (lf 7305586270103599759372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007675) (lf 6789194543922755797030) (lf 1007675) (lf 1007675))) (node (node (lf 52231030448159) (lf 1035953267681312868) (lf 52231030448159) (lf 52231030448159)) (node (lf 69823216672799) (lf 1080989262411497526) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876195) (lf 6125039686479826386958) (lf 1876195) (lf 1876195)) (node (lf 3260709) (lf 13154107460) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253509) (lf 3506545) (lf 1253509) (lf 1253509)) (node (lf 7046766629) (lf 1026922976333217820) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1022431474018287628) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 114359142055956) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 1080950780913909790) (lf 14026940559) (lf 14026940559)) (node (lf 3288719405) (lf 9297996769550045495326) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 1022435873809694758) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 114359544709146) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 139647037456438) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 1080959575597170734) (lf 101716906541208) (lf 101716906541208)) (node (lf 1549287205720621080) (lf 7305649320498383061004) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 17114775742) (lf 7674728336952530599984) (lf 17114775742) (lf 17114775742))) (node (node (lf 105014166282395) (lf 1144052852743716988) (lf 105014166282395) (lf 105014166282395)) (node (lf 466977) (lf 8486466146488078221370) (lf 466977) (lf 466977)) (node (lf 8707908163813707907236) (lf 792711606051405838) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3350935) (lf 990910671586295896) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 88521290481808) (lf 94563100622876) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026930679425286276) (lf 1135039055815114828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 990869989656068110) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 12550774955) (lf 1026937269984591900) (lf 12550774955) (lf 12550774955)) (node (lf 44535523139599) (lf 1022405086275698708) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 8560009908611962896406) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161240211) (lf 1135001673023848492) (lf 14161240211) (lf 14161240211)) (node (lf 1080961228892078224) (lf 9371981904228622581790) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311307530437) (lf 15235334214) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 7674728328156437577760) (lf 2023543) (lf 2023543))) (node (node (lf 2214830107) (lf 139647037456460) (lf 2214830107) (lf 2214830107)) (node (lf 434221) (lf 8855274923874838855732) (lf 434221) (lf 434221)) (node (lf 68725718556749) (lf 882782499087351820) (lf 68725718556749) (lf 68725718556749)) (node (lf 3244303) (lf 8117504242315940200504) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1220741) (lf 3342681) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 1035923578652311580) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023109831) (lf 9371981933915436531796) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 6789122476433113088020) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81605370651179753903570950) (lf 5100503045) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1062944631225090188) (lf 1144040757645852700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 936862535504150670) (lf 124804636852246) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111225344864161882050265136) (lf 107762206408726) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 47832447049751) (lf 1144009971790233646) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 1135001672419295276) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 5903624713299868942348) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443580633) (lf 7010555471708161441828) (lf 16443580633) (lf 16443580633))) (node (node (lf 6241361941) (lf 1135023662652096517) (lf 6241361941) (lf 6241361941)) (node (lf 4228309023) (lf 1135009369000722486) (lf 4228309023) (lf 4228309023)) (node (lf 14832836817) (lf 6124994650483552600078) (lf 14832836817) (lf 14832836817)) (node (lf 3244315) (lf 120959030493246) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598021) (lf 3457383) (lf 598021) (lf 598021)) (node (lf 127005338427555) (lf 113254932594716) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 9372081028500401651824) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 828743701605318676) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 138547525812252) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155303) (lf 8855247890182446678046) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448465) (lf 1022418281489170468) (lf 14027448465) (lf 14027448465)) (node (lf 974947) (lf 7010483408616565243930) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 102263507337270) (lf 5972893719) (lf 5972893719)) (node (lf 31339772698647) (lf 8855401020266358947884) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 82472767504396) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104597410012) (lf 101166210285606) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 52228882915343) (lf 1144039658604183652) (lf 52228882915343) (lf 52228882915343)) (node (lf 140200551866527) (lf 1144046255204073526) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 7674566188674247294990) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 8560226107782356140102) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384593) (lf 3473779) (lf 1384593) (lf 1384593)) (node (lf 11342766245) (lf 1144016568389681180) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 1022399588314824718) (lf 1663171) (lf 1663171)) (node (lf 16175177957) (lf 127553281785876) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 1144001175697211422) (lf 11879587985) (lf 11879587985)) (node (lf 7583703087) (lf 1134993975838081054) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 1022421580829409328) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 1044919782925385754) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563942553) (lf 1026922978548154426) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 9371783754641110941742) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777879) (lf 90169349013516) (lf 1777879) (lf 1777879)) (node (lf 3416479) (lf 891809489551409200) (lf 3416479) (lf 3416479))) (node (node (lf 87421577519247) (lf 810734797835190300) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 8855464078357723643962) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 101164599672846) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 127558113624156) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 855771900802187414) (lf 954849988058529820) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13624729795) (lf 9371981919621785370682) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 7674728318260832927758) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7379454317793767374980) (lf 3219847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 131948912148508) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1022413881966198798) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 8559982887014198624278) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 94566925910060) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 9298086841542593069086) (lf 97318524526737) (lf 97318524526737)) (node (lf 51133264076869) (lf 15235153968) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852433461) (lf 8560036935707285307424) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404098780955983101962) (lf 1135009369605242938) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466155389082) (lf 9371900848231422787630) (lf 104466155389082) (lf 104466155389082)) (node (lf 1777865) (lf 792710506539778060) (lf 1777865) (lf 1777865)) (node (lf 3211529) (lf 114361021104176) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 1080958476085461020) (lf 12013854883) (lf 12013854883)) (node (lf 47834057990211) (lf 8855401038958056620110) (lf 47834057990211) (lf 47834057990211)) (node (lf 132506789404901) (lf 6493929535256949604372) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 80999653353768227677749252) (lf 94566925828124) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758539) (lf 1026938369496236060) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1022431474555158548) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194287) (lf 8117360108436166410262) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980732527781374738436) (lf 95666437537838) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 7600842279266732589100) (lf 3691405347) (lf 3691405347)) (node (lf 119311307415701) (lf 1022438076188426328) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 108862389141536) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378253) (lf 1135020364117164037) (lf 1946378253) (lf 1946378253)) (node (lf 1024029) (lf 1135006070465986612) (lf 1024029) (lf 1024029)) (node (lf 1810645) (lf 118756651761676) (lf 1810645) (lf 1810645)) (node (lf 3227925) (lf 12348801080) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 837768490630152220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 8855473100950141190230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 87970862596116) (lf 909411) (lf 909411))) (node (node (lf 96217938911371) (lf 116553869918213) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994343) (lf 774706002426953758) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 1022413883174158368) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 936831192174034966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171548823) (lf 927840488210939956) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 9371783753541599313964) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470487) (lf 666609716973174796) (lf 52232641470487) (lf 52232641470487)) (node (lf 135256306679992) (lf 101166076067876) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 34636831121435) (lf 1080981567239487574) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576148527) (lf 1080980466318344246) (lf 34638576148527) (lf 34638576148527)) (node (lf 120960776274080) (lf 7674521152677973508110) (lf 120960776274080) (lf 120960776274080)) (node (lf 3178785) (lf 8560181070686570725444) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1035923583015338118) (lf 131948911968284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 1022405085738827788) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 104463537258516) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 86870478733342) (lf 5435957261) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 954849988058726430) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 1022413883576811558) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 91269800181786) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 126452763508790) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407757334) (lf 9371981911925203976236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 7231844329804901122060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529118) (lf 936839988267057190) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52231030431759) (lf 1144040758250029158) (lf 52231030431759) (lf 52231030431759)) (node (lf 139650795946142) (lf 1144016568389828666) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076771388835266596) (lf 7674584203072756809742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 120959567364166) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3440973) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 1080950779503951900) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1080977167783411788) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 8117459183229922230286) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 15637881001) (lf 963883575726948380) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 936826794463068174) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 7010483406417541988374) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403094675) (lf 954857687928700972) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 8412679154799943008286) (lf 132503030833321) (lf 132503030833321)) (node (lf 64327403610133) (lf 1022431476971077688) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007221) (lf 828750298675085344) (lf 2007221) (lf 2007221))) (node (node (lf 10671579275) (lf 116557158711372) (lf 10671579275) (lf 10671579275)) (node (lf 483373) (lf 8855473078959908634670) (lf 483373) (lf 483373)) (node (lf 14832722075) (lf 7305739392490930634764) (lf 14832722075) (lf 14832722075)) (node (lf 3326217) (lf 127555160834096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 95661135872028) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 9371981930616901648462) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 675621314274443284) (lf 15638257865) (lf 15638257865))) (node (node (lf 774698310208405636) (lf 98959536390149) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288702989) (lf 1144031961552699420) (lf 3288702989) (lf 3288702989)) (node (lf 100949364644900102929432590) (lf 1022408384944848918) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718415) (lf 101165136543766) (lf 17114718415) (lf 17114718415))) (node (node (lf 810731505810817156) (lf 963865986829303854) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 6862999537914772619308) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206549) (lf 15235514460) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023639) (lf 972865486751203360) (lf 2023639) (lf 2023639))) (node (node (lf 2214830101) (lf 1144027564110495822) (lf 2214830101) (lf 2214830101)) (node (lf 8388976669) (lf 8855401024664405458996) (lf 8388976669) (lf 8388976669)) (node (lf 69825364418639) (lf 127552744914956) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 882809986878046270) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 963869282075574300) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028807) (lf 9372081014206750490710) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 90169885884436) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6420178585566483398790) (lf 125351036682245) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91276186993368266130636814) (lf 783713200205316126) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843418129) (lf 1022431475360464928) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587536) (lf 118757322850326) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963853893275631750) (lf 1026919677798285319) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1098979476296319140) (lf 1080958476085723180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038939215151126) (lf 6493929530858903093260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134155989614776) (lf 7674737337554715590692) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 52229017165847) (lf 1135024762902249558) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823216705583) (lf 1080981565829988406) (lf 69823216705583) (lf 69823216705583)) (node (lf 120960776274080) (lf 82472901722126) (lf 120960776274080) (lf 120960776274080)) (node (lf 3326241) (lf 118760409858116) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384583) (lf 3441009) (lf 1384583) (lf 1384583)) (node (lf 3825541159) (lf 927843783054671900) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 1022418279878557708) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 7674737328758622568468) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 954849991481524254) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 1134993975837900830) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916739) (lf 1022425978204897318) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 104463939911706) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 131950455947318) (lf 10805780631) (lf 10805780631)) (node (lf 3825655833) (lf 9297969756748374245422) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 8117288045344570212364) (lf 48934106603545) (lf 48934106603545)) (node (lf 115457101795695841518534718) (lf 101166881374256) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 1144046255673950320) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228325409) (lf 8486457139288823463994) (lf 4228325409) (lf 4228325409)) (node (lf 134705543946405) (lf 91268994875406) (lf 134705543946405) (lf 134705543946405)) (node (lf 3473719) (lf 990906273539784784) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 10625473221738958618640) (lf 810742494416699420) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377182403) (lf 1035945568885194828) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 114358739402766) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 3959808043) (lf 1135020364117164060) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 1044959917650018318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 7969714098252183502870) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 1035922481221517356) (lf 12013723795) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 9298185920734395400222) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974708232082422267924) (lf 15235317828) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547861) (lf 855771896439357472) (lf 16443547861) (lf 16443547861))) (node (node (lf 837756402512576650) (lf 138547391594572) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389091381) (lf 1026919677798301748) (lf 8389091381) (lf 8389091381)) (node (lf 120960373571738) (lf 855760901323079692) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260685) (lf 8117450199120411656248) (lf 3260685) (lf 3260685)))) (node (node (node (lf 303109) (lf 3211609) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 954858784151683100) (lf 95119098552483) (lf 95119098552483)) (node (lf 118211393151171) (lf 9371909876321398472788) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241449) (lf 84672327663636) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 102258473926661) (lf 1171471) (lf 1171471)) (node (lf 1062946280693907620) (lf 1144039658134208540) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405666967751) (lf 1022435872735952918) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 104463671476246) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087250813060) (lf 1135002771930857477) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482805) (lf 9371756731943835041836) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 5903597691702104670220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577798361) (lf 10738188320) (lf 16577798361) (lf 16577798361))) (node (node (lf 6241394717) (lf 1035944471454072916) (lf 6241394717) (lf 6241394717)) (node (lf 4228341791) (lf 9298194940028278063156) (lf 4228341791) (lf 4228341791)) (node (lf 1576312102153994270) (lf 666610816484802574) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3522841) (lf 114361960628286) (lf 3522841) (lf 3522841)))) (node (node (node (lf 139269) (lf 3359079) (lf 139269) (lf 139269)) (node (lf 96218610196643) (lf 1144013269854748700) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973352521) (lf 9372081021903331885156) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 7231952420594004721684) (lf 1941675) (lf 1941675))) (node (node (lf 7600842271574514024582) (lf 131950321729564) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943849737030778894) (lf 9371729702649489375262) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716465226405969936) (lf 1044959918857977888) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367650955440) (lf 10067099670) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1677910037) (lf 1135006071070359604) (lf 1677910037) (lf 1677910037)) (node (lf 1098979476296204436) (lf 9298113870836938735660) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311441748119) (lf 7674521151578461880332) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 8560081975002093977638) (lf 2072701) (lf 2072701))) (node (node (lf 17044242358287) (lf 1080989263820882020) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216607263) (lf 1135032458745249846) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892579) (lf 6789122473134578204686) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 7969930297422576746566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3359091) (lf 1384581) (lf 1384581)) (node (lf 3825606697) (lf 1035930175722176540) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 124803965763596) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 990873288190951444) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 1080950781048127518) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688749) (lf 9371783745845017919518) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1044959919260631078) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 118757591285786) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 102263507484730) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 1135002771930923054) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 7674584201973245181964) (lf 14564384981) (lf 14564384981)) (node (lf 17114710206) (lf 8117450194722365145136) (lf 17114710206) (lf 17114710206))) (node (node (lf 88521357582479) (lf 1144052852877934716) (lf 88521357582479) (lf 88521357582479)) (node (lf 401441) (lf 8855401027962940342330) (lf 401441) (lf 401441)) (node (lf 9003056068993060733092) (lf 96766553096206) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522881) (lf 120960775323736) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 927836086473162780) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1144052852273938508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227529) (lf 120955809267726) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 11611234443) (lf 1035944469373550620) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784583) (lf 1022407285298987028) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 87970996813846) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 1135001673158066220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9298239963929923944478) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 1022435876628267088) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 8560172043696106668064) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129505521691) (lf 954876379626373198) (lf 51129505521691) (lf 51129505521691)) (node (lf 434205) (lf 9297996781644673400884) (lf 434205) (lf 434205)) (node (lf 51132995575837) (lf 107761535320076) (lf 51132995575837) (lf 51132995575837)) (node (lf 3260687) (lf 8117540271112959230008) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1351813) (lf 3342685) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 1080959575597105180) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 9298239993616737894484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 7010483405318030360596) (lf 909421) (lf 909421))) (node (node (lf 81605370723245044590043142) (lf 8926101532) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1062946280693858444) (lf 1135039055815114780) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781587041621250719886) (lf 15234940950) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510795824) (lf 7674737329858134196246) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84022336846697872777953286) (lf 1144009971924451374) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557072917) (lf 8412553061706957799468) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 6493920523659648335884) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 7674638258362913259556) (lf 16443580601) (lf 16443580601))) (node (node (lf 6241361933) (lf 1135023663256404052) (lf 6241361933) (lf 6241361933)) (node (lf 8523341879) (lf 1144016568389681206) (lf 8523341879) (lf 8523341879)) (node (lf 14832836769) (lf 6789077437138304417806) (lf 14832836769) (lf 14832836769)) (node (lf 3277083) (lf 12751454270) (lf 3277083) (lf 3277083)))) (node (node (node (lf 204817) (lf 3539303) (lf 204817) (lf 204817)) (node (lf 783718705347707014) (lf 116553870131228) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399367) (lf 1022395190134030348) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 8560117993903508357140) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 139646903238684) (lf 3288473615) (lf 3288473615)) (node (lf 97318524477583) (lf 9297969747952281223198) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595473) (lf 936838889090973732) (lf 132505178595473) (lf 132505178595473)) (node (lf 974931) (lf 7674566195271317061658) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 8926101558) (lf 2214797333) (lf 2214797333)) (node (lf 30239992635415) (lf 9298122878036193493036) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 693631314737446924) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980541676) (lf 104464745218086) (lf 16980541676) (lf 16980541676))) (node (node (lf 52231030431771) (lf 1144039658738401380) (lf 52231030431771) (lf 52231030431771)) (node (lf 140200551768223) (lf 1144052852273938486) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 7969714093854136991758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 114362497499206) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646737) (lf 3539315) (lf 1646737) (lf 1646737)) (node (lf 11879653543) (lf 113254932774940) (lf 11879653543) (lf 11879653543)) (node (lf 1663115) (lf 1022401787338113038) (lf 1663115) (lf 1663115)) (node (lf 16980517101) (lf 5903651740395191353366) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027071633) (lf 1144001175831429150) (lf 14027071633) (lf 14027071633)) (node (lf 7583703085) (lf 1144001175227039774) (lf 7583703085) (lf 7583703085)) (node (lf 48933972369429) (lf 1022431476434206768) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 10335535130) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139161) (lf 1035930177802911802) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 1135002771931103278) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384921) (lf 7674593209172499939340) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 108863462883376) (lf 3514795) (lf 3514795))) (node (node (lf 105014032031895) (lf 86865042718748) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 9298185936127558189114) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 8117423154432903200782) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260741) (lf 15570108510) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p28864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18042ef8f60a2b30a4c16849cda2b216bc4e6915f8e5e15f43a251598d361d4c020915b13b617448ac86a10d4e278c49c871f07861dbc44d889910e6220c42e882f22c21d142be915f22c945868b1897304a2180a8acc69b0ea61b3c263899708ea458425488171036220c425882f113a45943a2871d22b21dba8b2c56d0afa16144e689bf0e4241ea8b0c42522c61d14307857d22c1458e396872f22c3278c8afc4291399456e2ea915aa2bb216c4418816a2b71c2c31985f0a2b30efc4b951578af21582429c87310a545562c28538904b1a542ff478991021e2403347cf904a085c3fa87cea247135489180668fa7019c3e98230a2a72144441888ea2a305c4043514fa26244bc3a4514d906a1eb644287aca2971624043512f82f644ba43cc88d10f21b8a89cc21722721ec241bd14b024e20dc3d2c8870f49452e2298574a293041c0a0514782e6052a8a2c5892287138c043514186460c945cd513f86ca22643f6c8830fd92cd61cf83a316691c16382887b910621ec3714839910220e289ec7c70f3322143cc513b842e20e489cc8810f9544de1dc83bf177944d6392854d20fa17fa899c81f0f27221c3c9513182fa44be07e8086a25b11ac3a2512b81fe021a894c06704661f4e3e98786a24f15d43c5c0670f1620ea891d1230f11449641c9123910220824efc9dd13be021a890c0f5010d447e0bf8086a23b15f42b2453d89e6102421f45358a6a1ba429e511b8dde164285cc6b1217143fe39490fea233220c417511782fe0a2c88ac101010d444e3f7911190e62172887c2f505a5443617982e8a21716643778778a21310a468e5107a14a1992882c66f211d41fe2e9907ea2071c7c34a8766a20303cc06850ff827a0da287ec4290bfd43ee30c86baa16b02942078496a01711a40435007a00e0e248058331216943e63e387b9910a1ee287bc78b00cd401e33182a5054e401a86cc57721b143d63478766a1e7219c32750f18d461dc2864c68108f24322877c6e90b2143b609e8ed6a1d71ccc3b850e988523fa2873c7510e421daa857c6f706620ccc8578598a1cb0e2c871c6f706620ccc859d0b30b31438627c802e911713b42c8477d8efa222a86fc4cb0d7d43761518664a1b7033426050c7a18e20ba86cc4eb0ac9435e15183db0d620e0c3788778a067065423f903321a91db63a9876ca1ab0a9c0ca8388a1a71a6c3b650d18d461dda82fc6a520bd433e391876aa19b04540a950cb83220e22278c4ef09e200ba18cc3dd0ef10c5618c807d062915a637f86772185095e12b82f08ac715a437785628ed31a743a9872307a61da2864c6a50cc9431e4418898a18b11ec23b802ea1871d4c3ad87e3217d430621e87350c2a131425d82e501ea033a85fc7530e3e1a543b450bd8ba6180a85dc5d70d5610f439a8614a1730f6c3b950b7850609f42f945f58cbe0214141827d0be9218e2eb85db04c11e0e3c188630c9d219632782d110ca22343ee50b5866642ce23f90aea163027c0c990af88fa00ba856c687056d42ae17f86baa153186430050a7a10a2262852c5d90bb600ba851c7210b5e1d9a850c891102321cc408509f8cde132c23a80a5092942760c4818d005d426e445888d10d94266807886aa10319bc84086bb212f1f6c44a886aa12b131c26050938d1e42463a987688beb195423b85f30bea1c5c20d508f85fe1afa846c0cd05460f64176508b8baa1a1482f5079832240523f1d07911251e063c087e2a0ef1d4c1499076a1130fcc1b150878c021f7c842c88310b5420e14b82d0a1030a4c17b82d0a0ff10a4301507d90ba21cc418507787860bd43b7907705a141ee274854ca00713b480147678ea61d9a806c5ad201941e644a88888fc321cc3f050778fc221cc44d507581ae0354011807b029941ce12f86ad04c51e2e434878aa0e310042204357807e09f41108244869b0d343758356a0df1e9444387c8a0db13cc2c941118226044437c506b86560e0a834c03d0e1a1c3c09b506788be12dc27250658de21bdc2b05063807a05dc04350618c12118c82a4f2b8442090a791c70f06a13c7e2ea85d908393c768308f1f08a23caa78dcf1b0896112478e4f1b9e46114478d506188b2115478e505f853a1992000c00d000214442085055809e415282ec04f0502021a82dc10f025d41661f086b107c9415e0878177025d4156131802d0885414e0bd821ca0a3014423180869e733ce435b8f2ca09f175c39886f8a09b1c3c1aa40af807602ba3e9c8870fa5412e13e804f0442098a16ec2dd2093013c13f82649007221440150478d061c443af50458ea61c8c1ea876ea08711b404350418b4e16142e4503f821a04d281ec4ed0b4e408281dc6b30989160639785810ac140e60c5818f005d40de27990170b3211f422050358ea60c94391837b20361da2819c6f70b3140c615282a7200b40142cc502f886e00ba816c32b06a940ae2ea85f0a053195c3b147f78f021fda813c4670e89409609e81e8a04713cc810c4790b21407e23c8598a03b13b42cb501b912e1fce44687f2a0331e64442881ca02f11e480ac4f30b31404e3a9869d05261da43278897111a2192808c40108ba1c2c386841ea01f2254449500d8e261d8a3bfc77f1139402e2cb86f7071140262798590a00f165c802c4f909f600ba801c5ab0b21400603d80810639) (ReplayFast.packedGroup 6 0x144223444180a2110221fc051087d1116028844484cb013c1324243807e090a059c03b016502c601d80b08457176c115440b8bb2102a09ac03d026904c601e8130825f00f409740d38096034a06bc04b01ad18562eb861490b700f481f414d809a05320a7c04d029d054e026815282a301340a840d580960352067c04b019d034602580d0816b00ec05a4133807a04ca0a5c04d029504de01e81368be717542f945f78baa17da309c5d70c2518462eb86108c1f175c3074241807e0902124c03f0491091601f8244848f00fc123441d8082107220dc041083510860208420883f010420f44238082108a2fcc5d50bf120be025919e8c9f19f48ad46038d02216a300c04f10c5120e0208f1e858f0104808424d97b60934163865123550b1e3288bd9179e1d445ba8aed17ba46bc241860115da2dd45ee83d7058e20ba300c89b10e6217432a86510e4a1a642e98603084a10a425d8bc489072dd45768bdd07ae20bc5768bd90e4a2dd434c875117ba46bc44d887310ba174c1eb86012362195432890fd178a13044338893112a222442686670586193c241807d01de18f434285eb167617d615782ab1af9120e3a8896b010e18dc5ea86fd0bc2120c3ad424d849a2f3c2fa8aed17ba16cc5ba896987ae0f9c7df48198e562f3c3a687470ada1c345e384e90a9a20c44398819096211d45e045f5979e2f6457686af088a2f142d890e8849b2f645ba8aed17b617d48d58bdd07ae20bc0a88aed179e2dd45ee83d70ba61c9485f889b10e62174300824d0d3217fc8d890fd12d60b0c8d98bd50c6e021c06c8b7515da2f741eb896d12d20f9c75b8fb70276448a8d9d0bf113621cc4338893112a21342e987510ce21bf42f090c30c9e120e2418bc0a3630f9c7e051af87ae16cc8c651ad8cee2f022facbdb12d646b48d88f591a0e09948258267044a01f47a1802d0cca46bc2fa8bd5083a177c7bc51b1a36201f41328f5d07da46ac8d951b197b22f3c3928b750d32174c3a88aed236246ac5ee83d70b66463444d887310ba180c21291b304ce00940678479097d46ce1f38f5ea3632dd45e78bd915da11145e280d5017210a470951af96ea2f3c5ec8aed088a2f1406a80b9085237c28d6cb7515da2f6c16391ab17ba0f5c417c3e71ee50b1e30b874d0ada2f642fe8bcf0e4a2dd43a88aed058e46ac5ee85b3231a2264441882f0a9a13a42c28bc6a3571cac3b851238896448a8d4c0cf0132469e04d8664a34b019c09287a50f0d468e8d182fd05fe2caa8d1cb9305ea2da28d0c4430bb2102437c483789ea13dc017481b82c600e441b46018d2a18023bfc7530d3612b43b7877f1035467e07a84b523350ae614c80f501f60bac82582b8a33b1b9c3768744a337026c06851998096013c17551978e1646562ea85f30e8e0a1c8bd5193a32616bc2da8b12a3272c1c8c8c5b31851463e38586330e8945568aa80510ac5463634c871f0edd137e18884dea3173e9c1fc8f3698931c7c3908c48a31307ec2e645f18e16409c2f851879dd6066c6c451858e5e15943748748a3071cbc38685790e9146060a3858323014556397856322aa15928c0c72f0ac6159422f9155881211023a7c70d22a91d363a686e50e9d45fe8a585ce814311ec06480a0a297161c8a5517d82e605c43a4517b8e8a1d1c0bf8374a2ef16242e651738e1a13b437c4fb59f6a06c40da8d469f6b39dc0d68da89b6f39cc6db84a11ce13ece7008fb509423eca26fc6a509be1b528b7c5d30d321c9c8b74963916a16844b1516f84a218024bfc9770b3a25ea3b9c03d00821dca3efc5d722dd01a6034885b0fbe25fc79d4f47877e0ee44ae4f3b874a0e4c484497fa2e601a43ef82a312fd34561df89068ee7161429a40698fbe01a479d86ed22ee1dcc4c68f471a2945de37690f107c53cee03486610fbe45cc4bfc03b007e0e948bc82bd120901a63ef917322ee3cec3b28069002e01dc7a3825f07c645bc7af897f072624a24bfc39312fe09444ae4f3ba2ee01048ad8069002e01dc12f916f1e760efc1e189269e7701a403b801704be3cec8bc89249e773cec8bc89509e771a7438f90bf113621cc42e9179129a25041288f3aa2f300f401f9174a2ef45dc8b0898d872626328bbd161007a00fc4ad91758e1e40b28b9c3a10fbd45c635284db098545be316872d1f3545b68b1824b05e60b428b5ce471ae6068477251698d4a136c36a51638c5a1a84368515990e620627a3c3c3077224a241bc50d106d27361ce891c8fbf1f7c42d891d073a255c8ac8f4713994566387839d12ad273642d89cd12393eae7d68fab0a8a3ac27a3c03d007e40b24e6c38f130d216e01d803f06120a6415c47df939a18b44f189390d32185c020915b13b617447a389730e4e0944300885b11061f7c8b49163123a0bd48ac5169927201cc01d803f00ee0bcc18982d105220af28b3c32106da0d8a8b2c65d0da9421e34c872704a2421c16a4f4787863d1c39589f48fb722543ed5163807600fc15f49cd939a00fc67289cd0082456c4ed8d170bbe34ca67bc26b19ed3ea616d82e107153d1e1d883c313ea1dce3518772939b25cc4e6804122b63d1c4ed4f9b8d4218427a3c70f12ae01d401f804100ee0db41ba8fa91e8e177c7cd49cd939a27d48b0c72b21e127364e689a91ec31a9426d86ce9e77174401f80411e76)) (q (ReplayFast.packedGroup 6 0x18bc3a2480189d614ca2c0c111068a04ba218c083202e10c42bd90cf0ac509362c0824d09b2020c03f858723351606126808315da2f142c085b10b6a2f3c5ee84f30af643ac399865b100116065e2824d01062f642c08bcf08523fa4230845f088e11747fc85c500563f542d38131178e46f62868e7a8b0309342bd84f3010601fc2c0845f233708742e648018aca433c2cc40678822200403350e98d061c443ae50b788c2118c3a24f279e623c9c2a28e9e8be318d42f8485785460bc240cc097019d093685b824d21d2215c5ee919b17b6411c5ea903d178e108c40c8bc0a3372f6488188970efa43a481e8bc70dfe466c7fd85a114cd42de576824d216e2f3a126c24d0e5e15f48de84f3202e1594778c11516eb05c40a54857979e2f6457690ad228e2f142228b75085202e4708885701aa03c48d78ec31e4a070c77851bd8e5e45540b8814b09ee00ac22051bb851e18f28dcc3a714cd46de1458374a36b0bb417782a104c546ce0bb812ea3630a8c1c151af812e035a8a4c111025d0936576824d229246bc2c18bcf0b6642b45ee518ba3163e328d7cbd9049a160c5e7872522921624856874d1ff22f7430b86952206226c88885ff0a8a3b5c0b7816d1afa3cdc73d8eff0332299a860c673218146b611f834ea293093457691490b0643a28a4cbc500f616c42da8bcf17ba13cc2bf87330aca05bc27285cca19b103c7e945838e5e02042c186378e9a43343a4424d97b225bc4b58aed049a451c5ee9149179e16cc87491030d6611e481e8bc709d244d421284bb0c6e137404351a9878a430a8cfc5a314cd466e2cd91ad0eb5416e04b905aa31b025c06851818caa1d728adc115032d4526397857d230a13dc0a5811510f9451e35891aaa28b16143a651358e4a226c44c9111223220942a68617225f15b43a6512388f2400a874cbc517b22f3c22290e8a1e717842898969905a2152257c6770eb50936576824d095e43cc5e290ad17ba16cc5e784790e5e25a2879caed0b6216d45e78bdd21d61ccc32d8968a1a711e42d48590a10f03d406a496989e616442cc85bd21a512be5ba8aed095e25a231bcbc108f240f431b8bc708462f5440cc40f1fa918de38586370e8e1d3437785bd0b2112be1268b7517b22bb439590f3210e2f3c39284c70d3202e421484af102e42142ff8617103115a632d8770849b09348798568a2030a3431e50fd89e6166437c856b02364182879c7330afa1dc427b91850d5e110459dc02b029515a61268b7517b22bb45ee83d7167616d45e2847909e6164481e859b0b522f1c5ed85691781434e2b290cf822a052a27bc5630ac213dc0a550cd8e1618f2860c40f0bc10dee14b837a849b2f3c576824d216f16cc2d88bdd178a42b63959080849b093459d872b179e2dd45ec8aed0ee21abc2228bc5085202e470890a981e6035259dcb7515da25a64b48bdc90e70a4c42844bd8cb612f2126c96f049a2cec43950a38802110a59dcbcf15da1c2439587490e8e2cec2d890869677185c5ec8b75167619443b84b3b8ada2f3c34c875d167622342149087978a42063578770967713a42d58bc690e742045ba8aed17ba0f5c5e78bd912de093439285d30e1241d432a86670d0e2f0459d901308ea2f1414983d70b6621cc44d87e10d32130405b910ea10325bc126865120ef1c2483ac5a90eb940de35590c0a06b012c8d442b9860e0ae244ac06d230122362e99134910f13848a2488585ee42022f8c5d50be1220e2e9908691031c9487e487f8d3a41da43ec051206d21de1e5903490e71d4c8c64871808a4522412c5d3104921a6145912e90c305c41ba4857809a41d212bc2a104ad213e3a990ce8bc317442f04125806a04922ffc5d30bfd08ce01b8232846b00dc11a4231806e08c2209c0390825104601c8410882b00e420a40ab806602aa053c033014d02a601980a8815b00cc0564143808a050a0a0c045028104fe022813e825300d409440bb808602ea05ec043017902fe02180be84ab011c12a4253808e094a093c035024d10b6024842c88570124215442f809210ba3b5c7530ed52036446880c90532234414484b911a213a3c6c8950f19208e44a88568fff21a43ff47d590d21f523cbc8690f2d1e7e434879e900f21a4411480590d2201a3fec8810ff91ec644087b08f4f22043d347f9910220120b5c7f902d51fc63fc87f08f8b1fe43e24833909620ca416c84b1059204e42588128f87212c3e1485190e643ca424c87310e11f9e44187e69057220c4154847910621423fac7f5109120fe3fa883e90031fd4400483d8fea20f2405c7f51015210642388608fcb211c3f247d9908e1f623fdc8870ff51eee44387ba8faf221442047b7910a1f5a371c87f0dc51e3e43e86e28f1b21dc371416b8f6e05aa033c78f00cd1e1e3c680668f0b1e1c033477b8f0a019a008c77b0021423634685d3215141ce3a990d286f71d541bd475b8ea21d6a3b7c7530edd178e2e885e28bcb17442f245e78ba2179a838c04b2335137e34084dea0c301348a3505b809644027cdc5d71f3514f6028853ca0af013c839503f8baa42da808c05120e13cae14e90ac9e3f1acc8464d7d809a43324b6c69b2145224e13e8f2a90cf00f482b48638506418242ec03d20b5097e027825e84c3013c1304263809e098a133c04f04cd110e0288442888f) (ReplayFast.packedGroup 6 0x4bbc3ad52fd8ec229042ce8a32a5df0e849778a2ca37b3f548de8ff8a5f7064480f52f98e1e0cac1a752f788f212ea97ac3bf21214bce30c868d21554bc61428312a5df0cac45688ab0b36401c0c88765074a285414e83e707054bb652087618e121d82975c101062542ae33790aaa5d308642bf85cca5cf1a8c87552e590a21e3a3b0c5a90ec14b8e8e3841b08021582970c5e1091e204c42a5027884611a481352df8512092289ac4690845106637d841914761bf43818a41146e16b43b044ef8dde13bc3a2875988d2107220cc41914821a0c37d90748833175437d86ff146e16142d384ed207a14cc51a84190eb244d296ec6290e954b6e214896d0b5e226c8ac84a8a26b1bfc51b85850db61bec3a691830e9218a451c872b147a10a452185af226a25b23acca350df61bfc51b85850a6614dc3808a2d068a1be4397872d14722f6451e84290eb23f9a96cc67d0c6617cc1a3874c90eb204c43a52d789da164a96ac61705e61aea969c3bf145d4b4623e841ca59f0a2431e52cd87aa4092965c13d1d3d4b2627692c78322164a962c32b205a0d3c0bb8130a58708fc34282b6a583212c43652bfa01e424295ec3a114594aee30c85e0a5731c8c51752b783220f9a95ad0990ecd4ace4fd83d5145d4ac62fe8ffca55f0cac956c4f30df1478e34291e2a5571bfc3ad52758c7601a404352438e7a49d20a2c0290046051492152a982224a6a953c1710e821cec952c14f2547046408b86f8a543023c07780b09017003c00584a1017a10ac3d0c80b0f414a7e07881f304394a760b9855902991f3e07587cf09a14a6e0ba81308f6f1a142f942538f5a1edc09f825303820b04067477b8066039c3bd47e58d8e1b0433247878e3217e2261c80b0f6912f625e84c286071e1c3f28302a5330f0c1da83bb177d18760238037043e187412a87b70fa21dec30f8232a52f11b4235808501060dd43878744a43b020490e529586360a2c146874ca527118c22252918dca1bbc29b528f8d620f7c3bb512983ea16627ffc6b71ffd187601b861d0c3244a2946c4f30ac14a2e08a9060a5131494943d23502621c3c0885285889e1e22941c08506354a0632a8663056d1c5634387150ec517a62f4841ca4ff046c37c527d824e1ebc438527b84fa097a293c527026149e6092800b014d49de38585f2a4eb1cdc37c5273821e04c2938c57d029d49be90f8126a4db1e7c422526b812202c2934c089017a02a4933c7930f35499609287af0281498e2928130a4c3042c0c381410f621ef292fc08b014e1e460c387b90f21497604780ef01a1496e07d80b0a4b30a141225257850e090a92ac1cb02b24934085879d0f620502805c0412015494e2f68422a4a30f8c06683e4a49f1c6c27885388c7f18fc848524d811a02f2925c6a5098134ae68c8cf50bfa34aa924c509024d18963c388410c49491e2798564a48b1fd43da5243906e1592920c71f217e429c412523f823e00ba851c45d214508c610f823085670acc121523d871a0e741cf8a1aa4770b8407983129f433ee47d083ed1f1148e639191f2978b0e245e28384a46f0f54126523582f204da919c4a10aa948c607b80b4a45f05bc0a8522d81e20352915c1250f5f1e943d752298d561992913c0ef0169489634e876ea4471c54195875f0cae0e2290ac3bd2429488633991f6a43f1e5c3d4521d80f60c6a90dc1230a31485609e8729242948663848744a26744cc0555217822a053290ac36d06420d92909c6870ebd484638d86f8a41f1aac39a843d0c1d48361ea884ea4170f5c3b5520987ae481e34e876ca40b1c543af52038e121d22900c299057547fe14c82eca3fb0a643324b4f8cee2d3a8fdc72b23f316143a251f7881e179a8fac23f06a91b8e3f886e2a35b1c648d651f38eb61f8c3b551f18e6a1be28e5c6ab239540fe385903ea3df1cac3ba48838172220a5c7c69d171d47b634d9044a3d704f48f4c4290aa9479e0b6814aa3cb0cac1c451e3847e17ca8f0c25105a12d3e33c8b4ea2271c9c128916f22260d8a8efc5d30e4e21ea8eec3c9181521ce34f8872a3b70a9c1c351d9864a43fa8ebc663057547560b9815096672ccc1d683a916d12cce5dc83af1665441e0ca819306fe441a8e9c70d0a6d47462758536a39f0cac1a850738b6a41ca8e6c6f9066242c2766cecd039638628dcc16f0295467e11f90038d0a17e25eec6b30cc92f5614e8382978f0cac37c4bc585460f9a5e0c8970efa1d6a576c6710dfa1d6a317c29d20d50936576824d238a2f7431786e50dd22f042da85b3178a2f3c3558479204610f42b085bd09752f0631786e91782400c5ed87130e2216a45e38bd50b22103c23e91b8a0072f048018bc70b4e467c7fd500394ce13f45e0870b0e1e2f545cc840f02463f5473d8423010641a2317c24d238a2f7457690030c5d46e62108fd48c5f18bc8dc8bdaa1fb05ec04350038b6a16cc5e290fd179d18be5e0824d0e5a18bc2d4875d0caa1a0c8018bd508462f1c2078fd10b3e299a81fc72d207d472e21e84baa1fb1cd487e5073878a41ca87ec4790bae13cc21e90fd0ac1472680186552019471e202841aa38b1cc435487708a9f431c2a7519b8c2e1094307503f8c52183c30986510d5a40fc8cd825ea38713b429951c18d5a183a8dfc2230481466e11085f297b3100421f462f8b0e))) (q (q (ReplayFast.packedGroup 6 0x20431e494b8cbe1bcc2c8478b8a4a48d238dc08f0161182e38c91e2800f01140038dce8c131e2c2b841178ca2195c1764007993201240238e131bde045c304860d000e1d143a38559254d1056342902a822f011c6f780491c26326408b82630052089c003855d262e053a003c70d000d045e0248e13010a020408b8e1b0ab2110c015814e822f011c6f78281050644ba02ac10d025d014e38d855d068a460a003c1170092384c00382c71c15001e4a78db90092384c30585591c3614fc08b80471bde1434003894b082a17741ab8de90bbe0cf4711873f1bf9001e286853f000e014c02a8337025226d63d5883d0ae1253e08b870f10b5218e200841e882b002402980550ae210543ffc7ff1075182e08b80471bde012470988631c46253c70d89b5010602140a78029021a182c13149b5929e386c0248e13008e37bc4318e23136a4c340a749b5822e0124709802b00520434221860b9b72012470980471bde182c372870f058e1c2c8708e0b1bd214342ef89b4929f012470980471bde218c711811702e6053c086870f058e1d043858db91c1637f41ab8de9067a177c4a74117808e37bc0248e131932045c0b9855908c2053c01592a30c1a110a2afc4790981045e2af8de5008e37bc0248e1325de011c6f780491c263264985802b0052045c131855d010a110a985c16f008e37bc0248e131932053c0a5855d03f2089c701826304fe0a046fb83ed1bf9157e0248e1319324c6c2ae930b0092384c02392ef1bdd15762ae855f0df14c6e0238def26360124709822725de098a98dc27f050237dc1fc8dfca6331f243d28124a617011c6f780492616384a98bc08301024152985c86326164c360b8874ca617053c43180290e9a4c161408262a5fb04340b6814ea5df18243068744a57b088412052b981f202ba870c24506ae0a2430850af86620a941c14a3d8bf20a248154a39829641e40a74a3381e22062516c6cb0d8a1992106c04d009608323b5c19121c628f2345c663054a43842c84419a5da1a2c521841913f60f145168a390e4216cc977876a88331a2c5218761148228bc1df8a33115622b433b84190b3606448034419945a28e43908419115622b43ad91f31112403c98281910dee40c651b8388947b06441c58a378cc640c2345c68b22c228fa51ac40f25c128b63458a3f145a28d426d931914864c5c520930b08f228cc8e58677147a1a549864a2da632290c98b8a4109e628b497e92b9146d28b698b8a412632290c5168a3d083228cc33b875b218622241d8900f220616d498d90ae945b13cc39a85d7262e290495e8a2d0df14af698b8a410e1e4af2963c72321214ae696392b925df225c3be92ef08321d6c33b8a32a6371bac98189faa5731a6c95c53198d164b9c51f53178d1628fc975c67f20ed458e3ef9163262609fc97553158e12484a989c6a10c5a1b3a8cac70b0c664652908c5d70e6a1b6251dc79f0f7d285633f92048db313ac90846d78db2194436b48818ba62202345ca15148628ec1ee89fb0d1613cc51c8a2f027a13ec0a986ef0ee21abc51a85b11dad4c460b7814c86331abc18c5037909242aa30ec2750c391a2e3458a15148628ec1ee9036a56705c40a85037945e28e44fd813d0e5642b43b88a350cb616c42cc8d7d1dad28ee50a91ef14851a2e51d8a1514861ccc456868b0d1a1a443bc8319147a28d42eb8479202e065481b4a3b94764acc2cc93098cc60e22959ca3b142a290c39988ab115a064c0ca90a50df228cc98892b3260f15a42c852b38ec229049598a3508ea19ac20c859b0b4e1d6c51b88911022123c2079306a56719ac20c90232612166c9595311942a290c51987330996420451a52b38d72426c3ad4a3b8ec22904516c32b257928563478761148219ac9598a3b207a11e451b930b142a1bdc516530b8e3a1c7c3908a3d147210f42be928c945b4c2c9868a38942b40f451b84790ec2290445588ad21aa4c3451c930b09f213ec01783a1074a28b450a930f84724b12986d03d146e11e43b08a41083241e497e89fb0eb622248078a2f07aa4242985c7611482106497e85990eb6064444489fb201e16cc3b352ff887a1cd42b04a3b8ec229043358a3514761d84520841909e628e497f896ca5734ae43b353018d0a0aea51dc761148219ac9598a35215e1a3c20c9301147a440c44d889722b221243be875b0b364bf451b85850a6e4c2c98686170c3228ec3a585d50df2044419591b2a61b1cbc51c8a330852132c23a84a8a6174c2c35c53018e5a4c02985c4cb14654c0620c8761148219ac51a868f256642bc9808a3912da225c3be875b25fa28dc2cd889b1092175c37c832b06620ccc2c285370a6604bc041808102ea2f6412f85c70c26131c30b86b8a603175c3b08a4108321cd437c8a2f06560ccc3918767112e1df43ad859b25fa28dc2bb85650a6e05b409750af8ec2290420c88ab115a16bc2da8a3913f613cc83c8191258e28cc331865f08fe42bc51b859d07161be41d88735218628f2959d2b926021ba49598a37258e40f451a52c78b6a27ec2d392c6a5671d84520868f083219ac374930125fa1d6c444900f21220ec4375930514724c0c95953098c2e483c51e8619260f1c2c51d530592da16cc51a92fb13f54c0e83c81910cc60e2a980c761148219ac347841925721d9c97fc8970efa) (ReplayFast.packedGroup 6 0x49b23e2c5b30f89202e070880aa5b31c3c96c414580ea05128f3c10d23cd4b6e34d92da8b07020c2c148858d262212963c68f258d14c60b88530a7eb116c9fa512b809a44aa9b2c0e126c94d9e0709366a6d711749b5535d82ba4d72055c0e101554d0e1359342a6171a04985526981b649a2a02c173280917a623685e8a7c7118c9f14015825600529b7c28726dd4dfe0b6937e8a4f05e4293423184d608c2440c69711010ace14282b2969f19ac5a751ed8b6a47b2438c15710e1209638f882494631064518540d82ea49ca003c043000d218e22e8862a66303bc998519f8e32467a5ecc45d17b1404622e9010912700fc4494dfb8396073c6fd4bc197824b1a9f0c32f27c126d60b189b4a8170c249005409812a02c288fc28b223d501e20e8027015d50162ad814e869705dc09b834b0221500e07d80b48a631cbc0a745218a4214c437c54018d6620629ffc029029d4ff6042807f06261a9c18e53558d4a0c6a8d3c0f301a64d548d353fb8caa13029fcc57d0ac5494e2349252a49304240b181a524914fde34086d2a7eb05a42ba400980721ff43c4800908214fce07c8feaa7e303cc40c53ef81b6022425193672033406426853ed8cba198c26253eb81f649aa9f4c6510cba0ada9f3c0f501a5410e1469042a7cb027c04e8664a7c7181425b8440a7c30cb4017527b844249ea9efd00527bb064c017512b82de44aa3ffc7ff08214f6e196832f21890b6e16d903581e640d2247c475091d4f6617e86baa7af1ba43778748a7ab117c22052cd82ea0872177c67f2019002e3cc87ad017a002c09f42e785de19741734e4d8dd21d8a70cc5b10172373470c85451c211f163e292cc9c9739342838e4a8f8b1f1444f9044a79b16cc9e653d382de053427d8590a7a3224442985e6883f17642ea841ea57719a495d53cf81e246329e6d20d259a4f2e3e1889c822704c493981130b2d3fae04880ae9fc738647f584a11fc54f260fa8594a78f4e6c25e53c588364e6c20184baa4ff10fc9b48442823b047493f53c3891206ec9e0c08901b602a29cac3ff27294efe24f9394a77b020403e821ca77700e422890f6a77311840435365811a4d929dbc45f097210fa9dad0f7107615ca9d9c72d0c1d4ec60e0821ca75f43dc9d6c7cd042d4eae0eb8186a49f11a420d42bf88de4e9215ac2b50cae0afa00ac023003a0054014924ea7531ce437c53a7898610b29d2c17d22651ffe3ff8570a6334c6410b53a383424e5a9d0c469083d4e7e2318442a73b03dc058539b8802117420d526d81c2128c05e926d0b714e66073848701514e5e04580a8a72b112c215513982b2070c89c8140a7270a3c043539185020dd29c7c0db090e128c934538d83e2485a9c5c08901b602f29c4c6330cfa1b429c3d2a302994e16230843ea70704540a7538183fa4d7a9bfc10d040605329bec28920a123fe2688821103a1ff43cc8411001a02f247ec8ff11fa021a3bbc6af0eed4dee0879262a50b01249425379802a0074043433584460cd29b9c0130036021a1a4d37302610446088813086870d241a186f8a4f31e4c93c5377891a02a29bac87910b242f2097c12f26e741a408853718e5e1cb4221536f86860912099c133068a0d2c37c536d89ba452a9b5c401214610fc9b4c6ab0c21024e04980950cc94d9e25181d301794af613e92bca6cb128405e536383ae49329b0c2011031149e08785268157022424380aaa62f1a0498b535f82e6485a899c03b01ee021a269c45101c2121c044913309a51016202842085c719f47b042db85b60b8c332535d8a8a05029adc109034a058c28489b5936a049a931c17924c508d6135821f04694d6614782870be54d5e27585790e1a14e293ec157020e076c0d2927c8f5f1ebc0934003900a43dc001842aa6ab026416d80d2a0df085c8378126a0870404821535388da13929a8c03908a643da69dc1af033a34ea6c5c3f507d6362a9a7c2b7057a03e4058534d8bc6212c42c534b812e429292ac0dd24a9327e64f8cdd067e328a9a4c0dd19214d1e34393458dce41d267bc525267502b624380e70159338e0ab8107027d09d613a8cf719c54d0e19f823098df06cc6375341807e00ec15e533f8116029a67dc3f507ee33ea92cc5d50bb6496299ec46708394cee0b6810d02610f7e1ef8778993f0cec19c8c9e99b733241f98cc68e3703d438d427584ea09c466d47d3843e1f4a64dc1af033a326a63ac0e301d631d299cc7890f0a1e5493cc7a524f1329601a803919494cde07982e106354cbe0d7932ea66b006c03580b0a6670d1c6945331811e034a997c1b318c14cb63d98140a6571b348dd532982ea04da993c15d0a864c960a0914d0ae14c8e087813480ab05b402a4d298baa176c6944d0d9a1e34342438c6ea643008c058531f8972110298ec15902814c6e37686f30ac943ce339840f21e534b668b850d1a594c5e18886d4916302c40488598915b22c44598086915722ac4568086a61b119420e530b861e0a3c36852a786ba32b26dcc03d1b7131060bb8136987317542eb8c391882186461e51e38baa175c038806f0c7944b61ab82e8a1c31bb4373846d225942de37686e7216d346e0c78d1a9a530a1c1224d1b8316429265ecd1b1a52151465e4e1b86121b426fec65f0de616626f7c28f06e936e608780912149253e2ea85d70106)) (q (ReplayFast.packedGroup 6 0x51c8a155158aca1cd480855138b2616543749180aa231a6c2d7876eaa1f136c2e5550d88f2136c80b93f12495541634e9504aa17391c0ce81b31c6e49ac6a445018a061404736550985320baaa83c6550cb61b42a82c69b1705540e1449142aa0316842ce8a86a9ff1bdc1155301853a4c021c3c19120f2198c1c354fd8b5e29ba21dc4f30e6a47c421d8560a99702e42da8e00a1d7532c87547198e3217caa7dc6ef0ee1516635386cea3e3175c8f852bf881a123a877d0ef0eb9191e23c94592101190634086d08c7f18fc3208647257e1d6aa7cc59d29c953de2d991f2a9eb19ac3ad52c58516418a1aac32b06aa043c96254f3886e102a859c2ad1b5510ee19690b3087640e28f8c4f323e14c2e14393e9261553c644c876ea9df00a40cb519b88ea1ae48cd84a8a9db048c6a05435a546054a418d435106153ae25787e312d953a62d094e485cf0b9c14191b4a9cf05c40a754e58d1e2f02a71c2970f053c3e3aa829508ea3c3aa70c18120d94c0e0c890e3260518fe3a8887910f6225c447863ea9bf02449ce52e58ea6174c34a92e48f071a7c23a8782a9bb197415d463f8c7e1d6aa0ed41b283a1642a6dc6810575536634a90bca9af19a442854d581e20342a69c6e70baa224c1a754d1853251caa67c59d095d5336a2184050b31532e32d9014a99302cca1780950b2d531e0c8906ca48b49142db54c5a506416487545f3a89217caa61c4650975478614982f523c1527e279856503fe527c80a5403a806157aa60c03f007a0d52a11c16d284552fe1e194b890cb174c34c825110c952f689a842308ca1b3a7fbce791fee14347e954bb832250c2a5cc69d21214afe95f8888a96f082c103809701a5437635390dca8271a9ca0954b588c6158a27ac5650ac613d422054b384fe0c4aa58c3f71e714a0e3998774a21701fc94146d387ba064488546278c4e1b4a78acdff1d66072c78a54af88ca108a09fc10702ae04faa56c7f707f546c61ed91b0a9571aa430751fd8d0e4d1c8fe544d85fa5132a54c4670845529e26384bc8d270bf434986bea893010401f85f88be751242f943df8d620f7aa52c47f01654c660cc9318a9471a9c1f354a187420e9c52b549fa166527632f86f8a9370e9c56050b3865a42caa4cd3e10df1525e37f875109d251aa923c57d0e5e491a938c58924e128f63858a3ca46704f4394923303dd5256207848ea9271acc26054918dd61bc43a5548f8b3a1684545548d88ea2142a45c04f00a21852a44c6bf093a2142569cacb05ea2b4a85cc6ef2171521e38c8bc6a90b0e9c50c5483807200cc24c522b8212049209fd22b027d4c66084815f263152061d38a76a8ff1a4435d546b8ba651aa3ecc07b264100463ec8010a8fb11e42ca547b8996123aa3cc47921b551de381866d25824302a3ac40f18ad51b6348946ca8e71acc23c8664a8e307d410e546f8d6612ea6c6cd91090a3632a36c4cb0d7151ae392887aa82f0cb4a0b4e5b8d521cc43084e5988ce106a6fdce591bf6396aa0bc29b282d493e150825d04551e1e01f803b056917ce3c3924f0be551a61c8838f1451519e013802b032d47d68cf924f0c153e7638c91f49b273e742438d92a20f4d3c11c90b1220d3e5623a84969d173c2c76d81db1d153c3e33d88509d5b0a2c1894ddb9bb6078c7484ddf9d2e078c6ef4e599cb614242888f9495ab2c7c17e8ad49baf378474c81e31e6536fe6df8dd69bf7395c2838e589baf3c3c74681e31bad36fe6fd8ead03a636faa32d4610372518e7128e4503c636caa30cd711a6e078c6a5545f82ee49caa2ec39f15bd479614e91e4a1bf1a4486f545b87462b32a2bca3728ad4c262c985950dee4c22885c38b0cba198c88554598dde1662a2bd0e307115156561839f1775514e90e8f9ea8a316a438a4093812602c29a7d34f01220af272fc5111cbd4b0696086baa89f03e405a544388061082814d02907112cdea2183a3073e2cdaa26c6930d75512e3968610a89308ec01754478806106aa22c3d92849510e52b839d145551063858629207e50fe9cd85f6972b01fc5b5c08304392cb65ca8b2d16d550f6028843b005d4436125910c8ef31bc437b87790cb61662a1dc82310d541968008f9f81fa08725cac2ff05ea2e5272dcf9f1cb614347cb4b2d85fa2cb2830d06520c215aaa1cc32b03220e125bbcb7707760ef456a4b7795de0f045bb543781e60c72872ca3721c928f62fc8a3d048150d688890bca1cf0f142d990e6a1b71acc86d5433877e4b1aa18c2a307b20e2aa17c091016550b6855878310d5495e195942d021e40b492b8350a85b0cac962824301020a1c0988350a8571a0436a5429852e0c94128836305a2509e3f087eea84b0a8c8355031832240c204cd1af01ae02641c45423821a0532a10c6710dfa178a859c6f7065e42ca9ecc69327b1507e2c9859509f6507623f802ea83713e423e8590a8330a8c195825d282f08e411554158d4e0a64184868105d20d5c15b516da2da1f7aa09c2990d02199287dc2fd21f5417e340847920bd4d363348619269a503aa08c74d0b861b5a8a1c4e122854476395911ca81f18648b753758ba64dd293ac63924e92f063358bc08fff114c3ff506f82be41ba099c17702651a2e153868a8007012400144ef8a3a13ba8d0c05123414f6633593d8a273042c89c526d811a) (ReplayFast.packedGroup 6 0x14d438b85f28c7f15fc0a5863f13e206444f794568c7f15fc31f8191041a1dac341c3a711ad18fe2bf819107620f64984859b0b4e1a0c37f88650e4213a431f831f07120a745a7875b1112403ca5c8933126a55f2432c865112e1df49b783a7150d21960c8896f212252e434d886492df1c743918bcf12d625bc533907909e611f4a4c83ad173121965c4901717011a0e4dd89b928ad12ce2bb805510ba54f42b1807b096517ce2bb906d09e64b44041845d10ba559c29b457f90ca260c0a58c0b0b52506c2bf8bf70b6616bc5798beb224651f45f8818f173a1c542f98bfd08422d0c53c8be3285e167c2078d9a8be716a486984fb0dd2506c34185f2973b29e45f88b9d2646048c8748bf117fa10845f1859f081e39aa2bfc5a90296302c811906d20122f8c5f585b515e629e48c0870f0afe1c443898b9d24e62ff45f89443081e167cac951818b524604804414ba3de052c1ee9268a61f1c2c314943e8297052c934d0ef10cb30241d38a78829742b40a5456998322c7a0a5d26910ca4c3c2d893b90e66052c2b49014a77343bc626530fa1de2c7a88ec39f0e1e2b72432c8651831311e852870f0df213e4276930f005d30661d38a0e90cb47bc93485b1183249a42d8824d07b60ec439591c50ee20e8432d88649833052c5d7c3a71555052e0c991c5029521963a890151712311c5d791e518322d3c5ae847510c9052e279911d16ea160c0a55269952a43bc1d38c30a1130e7c5d4477983221b4e3bc86d2a0cf15042a28ed690bf128c93444b388be419c27284b30cc91fc602893b88f031a7c19283b30e520944a6b885f0f021fc4841d0892105509e343876285af43fca1382d685ab40442b142cf85aa19241675593824639aa8ecc3c923b1564635784c4aadb1864ab6889aab1f117c221476f8e4216cc3b7558d8c2e2202a6bc72520fd5266387865f08fe5262a4ed49d0b3150b638f876e88f711ec06484c48c871744a6b44998cde50b2248c4990c861242ab8d5711111454e9b791532441562e1e592c690cb0a4c17a8864a0ff1a5c83f5589812200baac3c69d07861dbaac2c22d2441560ea968a7d074e3032ac0c70f007e00f41a951078e1e0caca609106958b0bfc562543f8e621aa4a55943f0c2155fe358877084d7011c135557d86fe28da883d10723c955ee2318440aad71744ab5540b8d02502aa71c75529c555d6aba90c0a20f441c31755799ef2177c7a1457f8dd21b942bf81470ac952ce07982df29654f3e0f993ceaaef117c2e65575a2a64dbaab9c3d329c955c6807876885f70bec87b556f9112403cab0556d90a64302ab5c67510e555a61e283bf13fd2dce1ea8b72aacf1ba43728560a49711e49255037a06e226aab2c3a71501558e35086ad172555861df884ea40f0f0c903555f8fc61db2aaec0f924d5366e0528d9aa413226c904483190621552850c6690b3a103c850936eaab718644404b41968212baaacc10109c94286850947aa7b3186443793d8aa4b1864a92555783224792883c37f220d55563648664aaa7012402394ce8a3700d401c851aaaa34264848554f8b0a4e4e38687488103020c040863d0e99456e385915aa71318cc36b515b8d461cac5f45117841e1722806c09722b5301e34785b30e421d9a602c4bb180711842214bf585fa437a5f7c097032d2fa633e86332712463c2f886cf222e1d1a5f0c0fd06392d0684d869294ef11b49c942ef9c42072c76b42d985b229dc5f782ef22462fa2177c2d905de43bc60342ef980a2fd416c8a7717de0bbc601896d113621245f0954d16821a1c8064a7794ee2f825fdc4792a6129de16c85a9283613f48748a7717f610842cf90ccaa9b0bfc86f554b8e4243d2aa4c4ed0b4e164283ac0cd21b640ec26c8442980b0b6438490750cfe3012aa3c3210e0e21e2a40c61721814bd639192f4980b0b642d4872f0e1215f487485c50e8a1d2423691ba85b35204602422584fe089416c825eaa8b456425847d3878a29f2135c26b0fa502ee04480baa6ab163437c503581e640d49aa80d4aa8705440a5872f25455506384875caa7f3e2472a850d1ef154f62d392d70b8e54ee0ba885c87e30fc47c84bdd85462f72a9cd42122a62bb2a9bc5a725ad54461c8838f14554c2e187930aa9a71bd4a6951f78e0647daa34c39328d1492e26d924aa4db0774936480b8896202a0a2c06d0289189e33e8626a9b31c84a8854878baa521a910c7032441533e38f94d8a6df1bfca6750c18e0643028fdc70d23f5446e111936e9f6b3ed47998e45037635c2877c5a922361d7487786e50ad1446e328865522361dc2a55c731295554d6a9a859f0b3a2952a9aca490b422e9a82cd0590b4216745415059955a167c60d47758ee241643ba552f810654baa1fd27b287d51263419448aa6713cc23c902325fe16f48e55531819a40eaa97c07b09c9549634686b8aa070234a9252818d02504c14c86030612466436886d52a064a02932c10724c9437e33690deaa5b0e441c98ac2a7ef0c249fb552b87220e34526552987220e3452a55278802107270dc6810d4e386aa92c1d724c1548e34786b8aa4319b45a846278d42189a542c6770ce22a12992c15d26494b5630592d52585523633b948caa3f107429d551d8ada1722a8dc68108f21a9426d91691ec212ec1879050aa33119c29d5517809a)))) (q (q (q (ReplayFast.packedGroup 6 0x4292063c3a711c1005633086f50baa194c2eb86e7051e1d0c06391e3129e46ec607900b00f20dd43af82fb068e005427e945f1981005637386530ebe175c2ed82630cc21bd43298015063a336c15e40158cc2194c15b801518860e945ac40158cb2198437a8015214a560c1c18389031a025c17583e685f71b9c329875f051e031c4a791e3181e402c3a186f30e9e31fc62183a71549031e3a180c71afe0bec37686590cbe1bcc2eb804d009601444f384bf0ace26bc88489d085f7175c2ed828f04c633e417d8a150baa176c0638bcb0612175c14782631b2a18e43a185d90aea4e8463f89c116b22b2c1ce837317592f2e50a86390e8617542ec8575274234b250ac0c71afe18e43a1828f0dda1b9c01e914f0b990bee0638d7f0e860bec07e85cc8aeb1bcc2ea85d914290bee2eb8639051e1bcc2ea85d920c60bec2ba8a15883a1d3a2bacc3d04a22f2a17dc7430baa176427e93a118fd031e31c87430bae176c14782630cb21bcc2ea86530bb21b548b484e3083a2ff40638a1520c61d3c17d85751942094467d4ca18baa176431c8659083a1bcc14786530daa138c2eb85db04c61d0c8b48bfd018e2854831874f18fe30f22bac5d50bb218e432c841d0de60a3c32986d509c6175c2ed82630e8645a45fe80c7142a418c3a78d2c85f7329467a8ce719da33bc65084530092058c2868b870aea0be417d883a942b175c026897513ce24fc98d825113a233d4657854519dd031e32c828f0ca61b5427186612332031c1ba8a1524e9031e2ec86390cb21bcc14786530daa138c330919920c6175c2ed826305d20bac8b486ed0dea1b9c03a917d1b360f9410080c7247d366e33086f507b246341c44d958cb21984329830d05d603d436a4d9187ee33626bfc5d50bae11b49954ad796f20ef456b4d678cc21bd42ed85d9127a2de449f83b316fa42741c54cab851e1bb42ea85d70dce46ec8a78caa9a5b31fc5c34cfb98fe2f2a5f1c5d50bb62f8a66dcdb919830e24ac14cab8cb2194c36a4c7f9a5a32a262eccab18fe072c660431380ee01cc1894c2d900610aa613c5d70bb215642214c2182de087260cc5d50bae2af430c8ab6981f17542eb8c0b80fe01f431e4bfd8bae1764abd4bf784fe0c7220fc467083d2fc635b8d068e9715f43a54beb99f6336a5f1c28504852f3e37686e70e8d2ed608a934a975711bc31e4ba99a1633f41fc8cca974b15f490c4b9d97762b0c0918c429733195c32e86d0971303f47564b8188d644825aed103214e533a269cff11ffa3e2c7a98fd31b56387c7fd84a30d6e0ab42694b4f8ca24fea5a1c3ab075e22b2599c03b007e3d4c8598f8a96231a143149276960b15e43a24acb8c7218ec0434a399fde38742508fe493e3385c2538fde93db3fcc7f484a11c4126ee028804d27f1269623c9590930711d496d46138e5a18a430947318d521cc4a45493588c211ac25d4865a83640e4a0f47198c5a4eca31fc03f26f917ce6b490111acd15fe6bf8d910502097a259c293221d0b5639183bf22cd052e0a5857f0be60b5421884b3189a27ac4f685b313062c7a259c63f032225bc25990d30b521ba43b186870e3216cc1d18aca8e330e8c5ae463f8b524c22259ca0f0b662aaa218c76118b90b5616a8c5d0e121cbc4f789f109e616a483690090cbe473216ac4f3086254dc2d3903d0aee0644259870f05a912ceaa4865f0cc619542bb85a72a6e13cc259443189e621944d281c10b6a18fc4dd8c3108f2405c218871906fe28e458284230d0a4d3c2f78934960b405c0ca8479157e27b427994f327be2c141cf8bb8960b1c3c11c8354947321944d285b5137630c423c81c114721c3c49a4a3996662afa38cc9a5038210c4811901708f230fc55f84f30e3210dc2058423147218bc845932317721acc09182111c7e170451984bc9473307455f84f316d250bc0528a388e33065460e8abf09e6106c5828b69285e1c640528689147328e43979486947330fc51c8abe960b30fc60e8abf0c5e4c8c5dc81230422398471f85c1273a398c2438d408e3306540c98c3f183a2afc4f68b69285e02946ca840f18a61c6451cd32329da2ee24ddc4f321a616a48048655152a1d8c3879088934b26942d494c72012283c32a911d0ec5269658f89eb13da260e0c8945690cb0ec443289a513d6260a4d2c5a9298e41b480488f711ea42bc8584983963e27b49814865838248da31fc9eb21a6268a2f9c57f029618fca4d89bb130616d412683d50be6219449ac4f30b3206540c9872f248e15f40268a39251a01d40b88425214a1d2c37c8617066224d4920943d185921962f9824d07aa16d423c89a5134621946108a95181e1bfca808677075a2ea419591f1218630b22f9c24d0dca1c3c58285a72a9215dc86c87170be6479c29a4b058e1e1bec1ea85b50eae2c141d68bab174a54d45d486772a66430c5da4b058b6a2a545508a872a66540433b90c31571260e4dd857f0c7e283c582870f13052c1639788f511ee13cc58290e329392c1647b819311ea06548528a0f09e62f1c4c14add877e42fa49ac331205e24d24ddc63f02962ebca4d85b31831260e1d68adc92df25bc2d985af160925be58885b5184d24d6378906090cb13cc2d3857710ca0b5629b8533065648448f382d490cb13b4a9b85a72a9215dc0c9868b0caa197c259c4b30a6e) (ReplayFast.packedGroup 6 0xb84643939f20a205e42b2406181d6188c2ed822f0baa0acc6708c8b05be33cc10f804b0076023c852810500be036437686610dea1f443ea87a904a632d40308d1305c24d84069908107124942129c03b04a508ce07585db045e1754159862319c2322c16f8cf3043e012c01d808f214a041402f871b1a2608cc3e887d50f52018465a82538c022f2c64d8ca7067e0492030c05f00c203641b082528467087c030823305524ae238dc22f0e360a2c07585db0baa0acc3118ce119160b7c679821f009600ec04790a5020a017c03080d90de61bd41708cb724764d840678c87196a047c15481c120c608cc69084610fa2347c3d6854302811c6e31180eb1961188e311822f18a24672311c0dd0e36309c6468483045e314464b85db0baa0acc64185df007603642eb846b0c4631f458e8c850bfa275488f8c8906ba2f4a311c46b198a120c06e871b184e32341ff822f18a2325c2ed85d50566320c2ef803b00c6036437685d7009a05cc043827f190a17f4615862309ca43c44048c95002a16bc216462380c601844208622998b1c6c61386590cbe13123d9c05f00c61eca613c6ed0de62e8465e9023184e16f42b24c27845e314422f8c272339330625c8cbd8bae17649ea4cb784060b840674c5188da31423d9c7b3028131b61ff842a8f671ecc402842a845f03a4075822f18da1c6c67f4cb3889643da658c3f51a1d2d9e0798b66995f066c9cb4ca193ba3282654ca9b153e10a45464bcb809a2f2a652c45709a244942b84c6d81d2038c6364ca38a8a1822650c049008e33ba645c0eb2691321e32c865f09764cc25acc10b2649120e68b8b59090531fe25c90108907345c2418469233931be0ab926498b703fc10e4c558a924982628c5d50bae1b348804c3d8a5a503261cc6b50c7930a607b92cc97e334cc5f88d2498332ff465e4c01874e30a25fecbfd0a82150c6594bfd9a32152465b4beb82de4e32300c04d022a18025f3d267014d2f8e51d8186979f1bb43798567809a01442b34bcb821a42925d4c37906c229620dac1b502b2085a15bc04b056d2e862eb85d92b1d18062ed85d90076562216fc27f05be18025c6c08b01ca029a5b8c67325c12d9e1709360968f05ec8db4af782f651c24f2c0f120a5253e0bd8f9e8aeb03ac10b43518dea1b9c1a89258883f041c8d243e9877e2dc2117c0dd01d2321a063c5750386071463e4015818e2d9c1f48015045e0ecc5d083a118190fa606383b10cc21bd41c1401596ce031c1dd8015018e0ec46b38ad6802b005437a9581018e0ec432c86610baa175c2ed841f20960ba41788be306120c1418382b3009618bc4f2894f2086402c5b380c7002a0ecc5f383e91a19107e00a86f50dce0d3a123c3bd07662bda117d347083e2d9c06383b1002a198437a85d50bb60e0c6008b4707762df45c68247045e2e825c6c6590cc21bd437394d3069e2f8c17440c7818e2d9e32986e70ebe2f7c59bc3a714d52c762eb85db04fe098a4f2c015179d238607892cc8aeb32b40eb8c80856f00f42ed85d9012e043c01740c7818e0ada1cac575075a0e54606457595860ae61cb8a7c856f0adc9a38b36856f5284a2a40c78dce005437a834f0baa176c15b806f04864d1c06342b78dea15d415c8661056e0e24470893f8eae560a470c6f50cc20ae42ba82b70712175c3738015069e412c32c841f16fa30349a38be317d60bac17481fb07c90ade47082b7083f54449a3952c856f005437a95810cc2107c5be8383056e0f9a20fc0150dea56043738351021e429404b85d7069e412c32c866105d60bc45f18307268e303456183d91646479c9668211083e4a9c66248e1802a1bd4ac086e706a2043c85280971b72175c1a7904b045a196433085d5074e0e945218ab714560bac338940b05e62b04470868d258250822bac5d70aea175c9a38b670bae0e8c55e42b98bae176c1608267127e0f8c675825105720e4c1c78c5b268e2d9a117c36d045e337249fcdfd0bae176c1608267002a24fc6748ceb07ce07d41fa8cc4927f2e3416080150bae24fc12889e5056e0f9c58e8abd1a1608441ae8ccb196205bc7cf4b8d858200542eb8b8d127e09444f28dfd056e0f9c5d48cfd14660b246454b8d8bae176c160826719ce00541f98ce8883f33240d78c6f1b72328a15cc2d904a22df200ac0150572107c2c2919c810b020c0428374883f107c8ce4a15942a33325acc5d50bb24cf250accc50bfa335a4bac9751a65279e33886fd27a22bb24eec5d70bb64c1225fc54527690ae600a86ed0dce1d1415c80150cb2194c25f846b0d9d12fe0bf84bf0572005432c86530bae176c2ec86e70d9e1b443af828b0202098c9bc937300d200bc3f889e712eb33e42fe8d1c818f031c4fb493f92ea279c128893e91c33064560457598b60e9c55e42b9857234a41a386f30e9e12fc15c8d29068e1bb432c865f0dea175c3738c391a2e31fc65485111a5e161c2be85bd0b7e46846928cd91a6212ec68e81af093e2a6225fc0151a650bee6998d170bbe339215cc2b90bae176c1458263002a1bb437a85d50dce46742c3857d234234cc68b8ce519f234742fe85df18a10ae600a86ed0cb219842ea86530bae17646998d1719ca341c2ef89dd18aa314435b82ff05fa46746928b63171a05fc94b82b920ba33e417585fd263e347215bc189031a)) (q (ReplayFast.packedGroup 6 0x13a4488902312162434272840f099651ec2818e688a03253428089170a0a16a448e4505922e1c4c03a807706ea304c5e9889b112e21245998bcb10821c8c1d485d10ea600fc020836d2a8e305c282833f1e89305e334803d007e01047248e570bbe184417987869827180c21689ea97a72104a198b33885a25ca48bc5010b362534389884115da22248078917166650cc1d0894096670e844a949178c06235e1d089048a0325341d4871300ea00f402080770a02235c3018917120a103c8a9859d1cd60cf41ba8f9691af140459985010e260ea401e8041081e16747358bd312a6048c46b4bd3875214049b78889201e00f40208713081e16747359153108201d403b943306ea250419e8f9696670e844a249178c06242a308c68f0d7514064a68501120a2f4c4ab4501922e25344d087130a0227ac4b9872d0d5a0ea44208723077e424c44d889910a61fb416a824b0c2252044cb450197a625344d08919129a0ea438987030ba221043a98075007a010403b8375120e1c8c1df832106da424c44c887b0a023e9248bc94d13421c4c2ee807700f218f4599891713c62f4e3439540966725345998905179710b44ab4b33929a268438983a900ea00f4020807706ea2f4c2168b331796241a5e9c03d008227ac4b98bcb8c320db47d18e5f1f312686301891d12a319fcaa0494d873a0aa4389807300ee253418e895305fe25141d48041081e3de24a6c3a512ae1c2433f95410e260ea4420807500ee0dd44a083bf129a254485f889b10a6268430b90c11289268635386cf0b7a1d324a6c72d0c5a45ea389c713129a130c4d08957176b0e944824713873a1c4c48983a1085a276a389c3a90e0e210401f804109861c2c2fb862913421c4c4858917123a167468a8528934300fc02089a0975319ec85a43a98ee60ea2389c03f00821c4c32785f90d0a24624dfc5a31191243e396862d0e890ea61d4890f137e2ea44bd49bf885a45e44df83a112912ea61c7890f072610b44df4ba18e1a47e21d4c3a9071e25248bc897a87530ea446447138e26244a599c42d12312c762868fd08a7300f402084eb0aee14e258ac96d112e1df444d884913a61bec25785a30f0e0bcc86f88d68b2f13b42d3859693a7169c01e804113a521063b988408e0b174438247738b4e1dca587c2af1e811c4e30189d68b5700f4020871309da16ac29d4afb83ba075c74d4a359bc6076c6dd4a15867e3c0a4e9c4ed0a7525f61c995289083451c420897d13a64c5449049d391be0ea44ad497d92fa237a4d0c70b200525f642089f5075a256a458c40f014a3602420c9c1116225f442089f492fb01cc03b94512a82248433f899b11be0c742cf8b32916321042d489f490832024195898c90131c3ca6047d1885241ea38dc97d0986261a388c08901b62f9c05d46618e0643ca311c03d008215dc29a45298cd6430a261c711289110b614c868726810ffe027804b0cc6196c17843eb87d623c42d788ec87d716cc2da89a085bf03d416f437988ba549a1a8c189066650c216fc45f0972139215bd081238a1112129c51f0a521be2119c6e90dca169c983422f8e1e291c384821f874229ea101d43314b1071e3398a3482db43c453c411f823e3f242508fc4823f129c2518fc280c3018406c865f0de622c2030cc7b01ca036c07380610906175c08f816d038e170c5d085bd195a32046638ccd19a6335462882df0a92123450a8c16838f039c692416d9a4a1bb437985c3190233042b5411f8dda1bcc2b28c7b01ca036c0308483081a1bcc373816d023e080c0e38cad0b82306410f8cb88407120c2eb8cd1192634042e08c5105be30646938d2b091a305a0e3c0e501b6018402f8063090617542eb81c71902331c6668c5105be0ffc2a28a15085a305c6228803081e20d42b841c78906103437986e70b82306429982031a5d047e0b68c7b01b6039c03086590cbe333c65a8c911a3e071c69084bb023d087e2998203891a141c609411f80c6036408f918d198505b62eb85d902d9071e32f86f303e616620b6d39f2339047e2a184830baa042c0ed9325161e103c57d406180c6120c07180dd045e018463a8c5f18a20b7c63c8c6b198231cc1ff85fd023e318c0b68c650216070c0e3842d09864c720e3ccc118e6152463b416d8906330463983ff056e318463b81cf0a924e9c438411f81c601841178c7518a231e406e8c5f05be31ac6608c730bfa05b40258bb5023d05b624185d50bae00fc0e389d2823f0184071822f01ba317c16f8c6b18ea314463c8cc118e617f402584830dda1bcc33086f50baa175c632811f007a05b41c482d906f231c4101937f0ac231dc5c081c9050a2c540e3c5df18d1047e0718061045e037462f8c7501b23194630819905be31ac6288c790cc21bd43738389023e008c0e38c7104062dd463b8351069e327c0e489fc838f175c1bc81c705b228042fe80c9197a31ca08fc2df18d6314463c804b0bae32dc6388379038e22e416c8a01214a17f40a48ba118e5018611780eb01b2188c645804b011e0b7c6798061043e047c65b83eb1a25087e2ed85d5056633846dc8ca726860aa49f9411f81d6188c65a822f0906176c2ea82b319c208cc2ef8d2319160b7c679804b0076023c85280d90de6198437a8cc30712047c0ce821f1752344a10fc28d00761bb437985d70bb2) (ReplayFast.packedGroup 6 0x4c06784c30742265a009c6a10026130c18c89a8802700c429c82ad1266132c03980790d4213940678075007a00fc020807700263d34734833d06ea3e4a009c603002600c429c82ad1266132c34884c3127219dc03980790d421394067801700ee006444888490d72185c28140198cee1c043ad848d0e25004e0188539055a24cc26580cf00e601e435084e5007a006401f84410586004c2538e73067e3d42009c0310a720ab449984cb019e01cc03c86a109ca004c069803d007e379c19f8db4858700f401f8e6f067e3d3a156c2ad05850b362538f7a855b033c29c84c3055a132c1d589ea855b01cc29c803100ee133c18b80790d42139400980d3019e00ec38c82f7059a0ab42bf8d388e3301cc29c803100ee133c18b80790d421394067803d007e394419f8f3e8587133c29c84c312320b0c48e457f806200f401d8017007e350c6bb8d83067a0b242bf44cf80e600c429c84ce859b14e426189eb0cee033c38087510d3e01cc03c86a109ca180c009803101a600ec01f804119be3d346f38d770172123447a84af11222224a4694e3059a26041ee8f488587132c336807300f214e435084e5019e00f401f80410ea21c04161875b0e2612347a6833f1cd11c4e01e803b007e350c19f8d768587132c336869f08ea01cc03c85390d42139430180130062034c00b8077112222248ac88490d7e1ae430b87130956323c212878329560b0c1308dea8e27132c3368031002e01dc16282c90f06097c67847058e0253d2350d0ad0c070e6c261831913e916ae1ee877886330e84067c0cf0736256c2d584c312ae1cac18c8393128516ae4a3801300e600c4069853912a6249417e807706360e6c4ad801900f237dc8e28f8d094e11047bf40cf8a72254c018892505fa01cc03b831b002601e406788e50c06251c05c85aa8c070e6c4ad908107361cac4ad45ab928a13942658df28a73130c29c895700d21a045da453989860e840348681139914166c482b11e85140e12f8e5a89874bac261411f823e381c704849f1c09130e28285ab09860e6c039801900ee01e428189c1131e26e43959081238a267c27289b7088218f42658619174a3f7421489b08a0716a41cd803121de24f44f7850513361c2403980770eba1a1c490831705ee140c46f450589860e6c03b807500e601e487789de8a0700ec02088b0885b1a9426d92f6873700c403980770a0a0c6c3c3839b06ee140c35082fd078600c403980770a0a0c6c30184c30eca00fc02083e31e7a3dc4216886b0a720e3c48945398cd2177ca26442d8736403c1c7842c8737140c35082fd078600c403980770a0a0c6c34e839b0eca00fc020870522f214e438d890907c6257479e8f710ed2177c81b4705806201cc03b850506361e1c3828905073e229a382c07300ee01d403c83a3073a22b2350c03100e601dc282831b0c0600fc350898122f23cac4a9839d12311a862828539071e2462341c66907861a7487d9099217d188e0d08eea8c3f12247ba46038736236c1cd8505006201cc03b831b007600fc15a83a3123914161cd850307861414149869d05ea180ca5f889b0fc20b44975824b0fbe278c12889728c070e6c39189730e3e1c8c28282a9006219fc8b189668a0b0e6c975891d0f0e1a0417993410a0a0a744c34505a5d6140c34e839b006200f400b803f00ee0f3c1c68957069a097c4b9836b0fbe1c8ca1489e28a0714142814539806201cc267c077099d1416387839b006224e401e803f205a24a41c794511201140e018839b1272140c018807300f201dc03a88ab124a0e6c49c84c3126200f402081231cda103c49545038b5624b2267c31b0f0d10b6018861f12010e6e26783c3073645e42828773085a16744df442d8a0a140c380842d29ca0eb445a45058ee610b44c7895f0dfe53a445f44cf885a00c44958773125a4dbc444900f2866249a1cdc773085a00c41cd892b125a24a49b78889201e133a1cdc773085a0e6c4bd897f12ba1bfcab9439b879e0e6c45f8773119210b434786ff0b3a2f0445a45038ee610b44a089490dfe53e2267d58b124d10b628180311266133c4dc842d138e14e431187170b36275c5768889201e1da44b5442d8062140c49984cf137210b43a989d3207a1c5c4d189d7162a11d44b689192ad6226a281c5030a0a180c46b461f8ed2241a301c50500ea01cc03b80791685141628191791e75140e340875700d114063508718899f140426786ff09fa00c449383c300ee005c12f80410c9e1f7c4b289670ce2258c861450192d6133e34184cf00620e4c1d2892912020a743409340899f1da444b877d26de10b61d089450e1e00f401f8393205a25da1d4c3210e090d8e3f194f484d71a3c1ea8bc080630ea4420803d006200fc0208501066e140c1548603233e45e42168f470a0a25cc4f589db130e1c8ca19868f0cd20c9444d8899113e214c42487ed0fee1e1c1a6899705e60dac8fb90c10d7e0fec1b183650c3e133c0ac826a8a0b140428191790c0614141c989808a0b1404420917907521414444900f28660e4c4ae4505a6de0e4c4bb442d885a140e28185010a0a0cac1d1838f1171141640485008a07140c48e83a7114d140e4208501120e1c8c1d4875300e600f402080790eae130c8bc89131212174438183250b52268448c86692866226c44c881110f6))) (q (q (ReplayFast.packedGroup 6 0xefca6c48f989d210a4392889b113244443f3911920fe094449b834112aa182c48d838f130a0cac4d08555027a52ec47c49a18b5e16c44f9928f11f10d0601b803506da0c843838340911b20ec397888d13d2463c5d0874d22be27644de836b0df61c3c4aa8971006e00d419083410fd224364298901a4422652446c83b11a218644ec870b22bd17fe4ca85e5806600e423a866d0996124a2a7c83b134e234401b8039111a27a42a789d90cd217fc2f2454f91a2269c41d854f111b228444689d90e16259c8af89f3139625c444083bf120122362ff888c907720ec4ec8617134e234448685ff909a208c4b8888113961a5c39385ff084a015a486c617111b00dc01c85e50ce62652441c2190436021a41dc6170c66153e4f4854f12e11b7e44090a712d9153e38589a711a2153c47c86df13e61cac2d5928f0e92261449b836b064a0f1c88946df91a2269c1df86de8a9f0ef42a78937228e27cc36fd241084a10a402b89ca8a9f0ef417e88828a371a5421485af111914662d9813d0a9e268226ad04b24ed0b8e32d954880bb18cc171405ba23213a4a4b835f0aa901661e9890c80af1cbc946400380ae016402e805b007200d428d85190ae61b7c41d88070006135430c85fe934316cc822499f807200d42b6857d0a2e13a44e5499b8e064d32468c8d10ec227824cbc685053a479411f934e931f00cc01c8f94931b1bf42f349878dfe12ba468c3a711a101ce0b881f900e5004e0098b809303004c655497f80262b2a4bdc013188d25de00994988fe3004c3f8497380264392432c01310c925ae009957c92cf004c8ad49658026545a21dc0130875258e009945692bf004ca8d495d802640e24adc0132839255e009930292a7004ca4f476b80261daa4a6c013206125260099142928f004c895494580264f6a4a1c01327c1250600993de927b004c88f493980264db2345c0130d1524ce0098a369263004c821492d8026346a495c01321c524a6009917e924f004c8a54925802644c2434c01310d1221e00988869243004c803491d8026431248cc013216113c600984f0922f004c802491380264172017c013005d021e00980869127057465146278e1e07d431392cd281a05d47cf807f00fa03c407f858525b21b5c484862d0daa195c449826305d646ac1f3461f9226187c7c184871eed187e246861e922736146c184851b0124462438d58912700b420e85a72385189e0fa891101e203f4313872b0e5a24241f283e706fe45d482582ea8c4f244407b80fd01fe03c40fa890912260f9c1f2940b06fe45d417588930c4e412a489c1f512121dc2488d16103ea0f9457b88b8921b0944482490b85760a7c14e819692131a8ca5149078afa1cbc923928d03fe07e4abb887c920b535c480d0a729b123d62be85c491cb1bcc37786e92869237e10c91768c931914324955f0eb5098635886a904c1236e009846b2229235e33b8b408f0f01243c3461d8c3a49ea42bc179250d06d607181b48d4319cca4a44ef8cd2215a04ec09d0d410b0e26582c2848f0efc123440589de1012004c1570011130e07a84c29193112463648bf8b4e4b2205dc0db017522e638791ce916b1c3c5e348b183e628ca456c17702f21d32455c5b12465229e387925690b71c7c97248578d1a43ea420c75129190d563878354906f0f5ca6544ef8dd213ba404c66d28f52016009846f051a44c23f1d367227a133a00cc1f123cd00260838124800b121c00487950152001400680188f0f03ac6594319890e0c623c1c1e302ae041c2a4842b265914e61d385388db31cbc36c44afaae212ba3bcced303ae387a3b9c13d08523b0a3aec051009a158a38dcd5309123ae238ccec309423b1a389c1d1039a3732350c013054a4f7230ec0130d4e412c396862d1c364af4449870f17d118260bc928886a71c3c1a94605a27615ca297c70f0a5e216a301c2af034e2e322bfc01314ed15ae136804502ba116c30e830284ab152489c425382f2094c9434011808e004412a45398742147e1d28a1688571e7c40280bd001a10aa281c10726b9133e0e98216898712e406843fd87fa106a23dc15d0c110fe6275872f22ad0fc62ff915d09510fb600986ef0e8a4f5c14790fc873713b4a9b953b0a6d0d3e00990430d9a400219fc0cd0d660f6442b414980261acc39a843d0c2a54c423d825d218a20dc0a4856a8633038c657431788a211647e3431382f2147c94342f78d2221248ac84cb23350b0e23a869109510ab62e280ff2599033e397870d160901e6387834e80ef01dc78c83ed1e2501de1fc83f080eb05c4039c8610e1e550a034c1ff1de1019e0ae81408083004c043911f051a1d1a01fc0130202410c88f8746807b19f43199276807710fc93f84430c0a1302018c013009a454200cc039090e114403340178ca2197415e40138032004c1c98016802700c40398077063600ec0098787121100668b0801880770e9400b40198026005c1cd898c802745e4009401780261c3c01e803f205a130c4c38017007600fc1c782b51239005e0098069098601048cf801713d61a0400c406980620c4a00cc4c300d1005e261803112720bf435a803100e601dc18d84c3073627d44ed86b500ee01e400b863d0d52130c1cd91ab13e9005e261897300ee00c400b825f12720e6c4fa8e5b13c618641288f568027) (ReplayFast.packedGroup 6 0xef452c498fa1a616a4726498d85fe2ca24bcc707243525de2e485c5103f05ec07f857e8fdf0a642ea86850cc9193635691fc85af02e434f90ff05ae1fbc32695448027012c0094001890a114407384d11042207c3fe879300024dda4b8c035267125a608086cd26a5259e951931092c3071457d495589d22552330c6170cc125562cf8660927f16a4a89493789d21ca48f54227844e098a490c3c714d5067e0cf81991ced246e391871f0e422f3248ac0f3010d0a0e0278283010d2436396874892030de4a61842291ab23548c248f9837206cc72248eb89ba136404348d98caa1944025805109892356397856311421d1421e91ba8557235415582b11b0d23565878d7a907720ec6b281b91c7d20ee0d7883a8bbf0ac42ef80d691a31cbc86c48c79dd63bd435b8f00914b079474448a18e5e52d43a2485d816e1dfa291c52329511d8e2078e4081af289445080d7167e231c0c0885d16c62294598870f0b521d8c32a8191201228945648b5b04224f3459c48cb8e1e0cac81448c781ae2cfc48a896291871c848f948bd8d4a157a45bc47d08fe00ba457c32d048522961cf8a2491430e9c5b040d78722289206ac0d701aa009403e825e911b0644490486f88fa25da42ec85d21de2d8242ec3a71449215626586ff11ad213637c8533081a120a423c07b06e90cce0d78d7283130ccc0c48384907738fc0d98d4090673b242438d5c905b0a241478352904719ec8474813aa3214da407c6950d1e2e3a049c0fb0125019e0ae8573229a019a3f4c10b27551f9e5928b4901722b1a35dc5d50e161be205fc4a3017d1a361e792248ceb0a1403c454d8e5a140431684250e8a15b42a645ff8d2a50b22f9c28d04fe3e6a2f3c72f0afa463a2f2c037007219c44c645978e1a1614164c72b0e9104ae1b8906280070b240958002825b03ec272412b8256169c2c284ed23a600e424183a507260e841d388a5116e22bc46a88bf0c5e04b48b0890925020f9a1cdc5a7068104ae2c285a70e1a470c81e901100ae04ac1d388ca825716142d3870d238640f480884ed11a200e4241839b0bca04ac39588b50ee904ae2d3858509da474c38691c3207a404402b942311a21a342ff812b0bce165c8f294a48bcf30a40ca867482570cac095812d207a404446880330072179c1a38bc503021aec3f384290be60fd46c747e7918626b4475896104221f1235dc4ed0b4e087403f806b2a92256c11d92d08bff169ca0d858509da474c02b9423025604b438691c30bfe30a410e85e700fe01ac20e823b12b517fe2d3858509da474c02b9423025617fc048859708fe19d692d85ce812302440cb45ff8066179c1a383e51b1635a46a585451ad9179e01980371aea35e42a28d4c8bcb40f4aa49537117e196c8d585e5043641022f2c03324d624fc2f284290b5e36822f2c39312f1153e23284e487371ad42d3858509da474c81e870d2a6e0e6c42e851baa5e171a28bc28706e90d06386858507364102164c00306820e9c1644341806e00e41d383a507260e8445288b7115e47941aa823f13ce233a164c8c70b3a22f2001c76111a22284001856d0b0a15f44de89cb0e4a0d044f482c91236145c28d89d900ba19f44b389a713e610a42d7907b1066227431986cf2b0e1a9c49b451b8b0a26f401b80390e0619d42f38969133d145e2be89cb0e4a16144de856d006600e426384db132a269c8b084750cf610a44f984930b5e203c88c907a859323442be89cb0e4a161c2c488a10d02145c4d384450852146c70d89370a9e249c18786d10dae1a8c263899513e611d42d783c30efe3df416489048a9f138c18886d68a3722842c48517134e16144de857d139613a42b686170c7625fc28d8887262e1a8c4f945178d02137c4bf8f60868316144de857d139613a42b688d10072120c01b803511b2246c1a0889b1132214c415888d0a2e276438389550c1608fc39b88571c9d0d062be89cb0b0a26f42b688d10682203c2ff87e9134d0d062748039006a211c4159085111a145c4ec87070fd225544d3958d0c15000e468854f000640f44de4003a15a27cc450883b13960d044ec80030bca27a426d84df0d0217347b0916912fe0c2410c950c8bcb1a5438f8039111a18643348683109a211c49b900f104621bc3598299217e423435d83b12219000e4ec8703006e00e448d86750bce211c437800325e627a2001c9d90e0600e401b891b0cea179c42a882d1026213441189cb215a27cc34a849b09b623d42cd89950006520a1a0c83b13961cbc27e803909061c2c4b885e511321f9c1a0895511f2246c1c792af130923e6397860b233e18d4971483ba15a27cc34a80390fd2226c44b88532222212441d89e9111a276447c86172156246c3428039090625c48b794d1126d23e627490ad13e61c7c3a985d312e2551c4aa860b123623661d188d8911b1c0c95d483b806e017448089d88fd325c42f2d0ad15ba27ca2a7c8d1134e20ec2a7888d139625c42f289d90c3227a447c89bd121a1fa444d8341134225544f9870f1345243601b890c91f317944ec8033007247ec4f98059134224dc44d8e1b1022246c4ca867508ea263c249859b098e17122f2c4290d2e23e44de91fb132a27cc23a85af00b2268449b889b102245642f284a913d2131c33e945891f31c2c47c89a113e6268e39587449343)) (q (ReplayFast.packedGroup 6 0x2f345f393cf02fa47bc0fa8585235619743289147043a16fc03e82bb164e1e84124845497cf46ac32d8be70dd21662630c4a71c2931763a1919729512f9e8d5865b0cba194485691ef0d6a162462a85bf0ebe268c2cc84fb0dee053c1c48c6118ba2f9c0e28afa98bb16248a3872b18ba03cc0204c61a356194432e82bb12c1317e74481cf1dfd31768d586590e564a9410240418b12161c0204c55964a46aa517ca2f1d15311e4cb92cf25f131164a1904c985706bc5e349c1979a06b45e345df970227043c286b70bbd30a61fa8dbe93d31d1c1a1917a8fcf0cc401742d787a20b5a2efc9e91e59115620b829f0fce177a224c1bb178d0c5e18b93af08aa1122613d46914360e9453d43ef9e1a0fbc7b740c7818e317260bced91d561adc7644c138d6e3f02597d23d07462cba5f8c36106ba3e421acceb71d420d647574be99b8e37e41ae8dea80830104037831a8ef31de477d4be785c242a24ecc9d91e1a0fd47b74bd3850e46fa5e6cd891b5e1adc6d24bcb82e64ffa5e3ce551cfa1adc73a49459fe23e2c35b8ffc8a233e2c72a85111ef107164a281c51ba6072c7444bc1aaf23e3a5d5d0f9030d256e35a85d70baa2eac5f841c5838a256a5dac0f300812e3e7968e7503323bd25c6ce5503323baa5c0cf391e192d8e74c81e11bc12d6e5ad8b61835e06cc69f4b5b9ac606e471d4b498046245a5a1c1ff26bd2d068388598961f0e441d383a316890b361668df2915f22bc79149a98a7228a41ce8a54831342bc0c489a8915f22bc1a640ef961e03ba59fc53923452ce674e8f3503b63b8a599c6b106362b2a598d49d165305e49394161808a058222ac31708aa4eba593c467238e511c2c84b258cb616523e5ca330f9628ba58ac467238d09861108260945f28bc0e781c31dd1268e4d1916a95eb0e441d38af4961f06bc0d98d42851b0a3448a4b059ab206b47164afb94222bc61d089fc95c313b4a0d951e95bb19548eb4acb8ca25372564d41b087d279e56489e71a7a06fc7214ac9836606bc0db8d4493cf06f40dc8d6e84170f74105415b93ce056a563c17325492b16230844494ef4e0c1054a37848e2b841dc8af08f6f1c5c3db4a35a346187c5e1445588aa113c7e14a15942a38e419c8e3c93e705cc9c149cd8cd619bca9040e981d228d2224cfdd08923f2a0b0c0491399056e0b08e2502b638f2074c0e913e528d64f980ed01ca35aa519ca330386072476a4a339d0e073c77e49eb83b63a523e5c6b70f951abe25e84610d5d03be4f58ddc81a703ac022815927764eb2047c0ef011e034c92e47cb9466070c0e48ec680870114021478785fa2b12357c6af08ef130425e847708850c5e07582170f961f343c48787062d28ce77981cf1d0528be74081c91d51279e0af89e6836b073c0da4043808e010c6de4a25809e09fc0434a15867628524dccea3090e3a923c2cf0d1bee072c75542719e3a09c44db878482c305840af81571d1926de4dc89b6922b012c48a43199dd6362418c8f788bbf382c71185df1bd127d60ed8c5493e727cc07180eb1b0527ce6b180e71e11247648e903a93df27bc4f980e701c234da4f9cd6b01b637724f7c0e301d6037469c49eb9d2a078c79449e99c2e072c76449e782ca056471449e3850a0a2c1a949e18d1e548c48d9550888311a420083790c5211024efc2ff05fa2c9a4edc6bb0c7927661fb83f31e251176028845d010d275e08581db264d274e1578d56844f089c825904c939b010c6e249cb97ce4e2a0a1c1070285034e1ef80d29127011444949c782e24e0a4e0ced90396388a4dfc1d3039638ba481c2ff05fa240a4dec1dd011a061a464c6850f431c2c81545ef89fa4e6a295c4a126ca1e84464427b8bde14ac2114271808e010c6ea426f84de09c413c826d1eb509c61378f5504e23db2137c26f04f609dc7ab49b984e209ec78249b79e0e09bc78849b183f24c424d6c27f04bd26a68ed802e8a331c8428c49a3836634ea248c0a30921258691e8a47071e285a4adc1c3039237323c1c4a70f0525164a28961146925166e88e7f03c63b82393c1fb2459188e225849f0f0517d67538ea31a9e389c282c511091a06ec5404417882e14146d584851b3d141624384891fa5105e7e68da5091a3fc2196c9ed0946127c709400588a2001214fc5f50a09099e3118d8882db0cac0b68a7b14b22654133945114fa286c391829f25d629e214fca6d0dee424c44d88492a9a434c5374267865605b48778a7a82db0cac52c816d14fa1c8c45d899504ce222480790932972213c84890bf14f228c434d82d914de251426d91cb21b629cc2d98a0084cf0cac52c816d14fa1c8c45d899514da19dc9b78a7104ce0e945768a1b14ea467c11f8417007a250c53c829f21261a3c84c92d484cf0cac45d832d065e1bdc2cd895a82db0cac378816d210229ba0b6c6f102da55fc518416d86561bc40b6832b14b20cb48e282d904a21c9c16082670d3e126c4ca86b50cd60bf47b58f59062a268c7b2849f094e1a4c84b82ce93470b642129011217a467c84293d914e90b5e12885b108520b5a4cac32b134629644ca86f107760efc51883df14f9268e4ca86f113460f7c4d3c3b3076a28ba4d1c3b3077229aa4cfc72114c10f361e48a6a878f0f1c1e683c9145d0f1e4fd83c713fd26564ca83b7076627fa4cac32b1402) (ReplayFast.packedGroup 6 0xbbe07a8204824b4634048c12501220bba183c307065a1adc4f540e781ba133a002c0e700091b4e07587e28c3b167c5d4451d8a3a2c5205fc0e1017d013e027861c813303dc04c414382ae050a02bc57d00ad0c4e37783128d5f1cbc5d2447b808a11ea2b5c0370ad500fe235803e87e31a5c1f844df89be257a30fc70f12a510ee387843a8c13304c7db43ef876e1f4a03bc07707de3dca2fac08d0fd117b6a3e90710b29177ea9b903d279d14ee7f98fff1f19148e2fa8afd0b3e2c2a282c945178e06ec5e644f19cf606ec6d6444980a200bc27884010a750cbe1978fef1b52121c7e8441da126426430843e186f218ac851434d8bb2175c32f865918090cd66c68489091a3e4a197c32f1b3a12146d1432f891212347e442e98ca2195c174432d9e6a3c2c35b8f28860f3b6c77186b71dbd08f611e87b6860b501410241b1860e0c14043419f865a067c77081a51c89067e0cf81b11c690cb677c8e7703323cca15ec7210ece431c2a9426f916e4072130d2b50d7d0926457824882b7056c7728e9f03b63cda0e1c0f51031056e62f81c303923b5a04cd3212535023e1118a7e808731847ec4041808246ac32c872b0c1246ac020865b02f22c944459272808301040b9804d23de46ac0a78b430cb600a45a440418086023c35a809901f249ac020409183a6073c6e7404181f20102047d0ad01321cac04791ab0cb247bc130804302b616f413780910bbe0264021872b02b642b42de91c5158a023c15e82231409024639e811d01220df42c69242857b010c85690ef057a0e9c58342bd813242b40ad85bd238a2b14395808f044509be85680990e56023c13081c5238a2b148a3804304de28345048a0513f610a417e8df11efa128c7bd426fa15a0264395808f04c247145629147008607141378ad105fa09ee5c68f0c84df0cb45c7415b813209840ad85cb0d6a161c85684e484cb1d0c4ec4261813203dc0be80430439088e19689f113d9010639591472356010432e86eb07121dd2100c0e101da37da021c09925420804111928f01324714105820527d61abc39591ab158a000c32e820524d601f49f580f912b6099406c807f285e070435a818b0b1a010c605924327d24b0c19a40438086256c5e38b8102be4fa44f4874104f609bc61583168403026495080990446056c10042238b7e46ac32d93c923dd0806935820482b703ec2e541259d3e3cdc0f18de4820728cc59c40e581ca039c7c340e993822e02060c02b083902ae1ee86d281331cac055870f2356196406080e90eea19741958389228e42b404c9175045a22d43a18651158e16148e28ac50d6a0af43d08103062a1634092815b08320bf43c28a0d140e27fc4cd8a0a824b170c5e68bc7128a1414224811f082e29fa081d1ab0ca21cac32c80ab01d21dd432e832b0712451c85688b50d6a0aec4b0858d0c3d03a68f783dd015646ac328870f0ebe088c09280e90b7a279c61340e98e5646ac32886590b0a02ac06082bd024a1d0c3d086b5228e088c18a81c123de42b41b8833701d22e045e68bc71382057c98c88c70402040c4938217003e1f24121829f24f1049639591ab0ca219642c280ab01820af435a914704460c540e087430e1e47bc5638337238a42b456285c30e4e07d45e68bc7118e04240d0808b0d6a0c540c387bd0f7e1e9c3cb8009024a017c92f93a3137209844e942bd8e86119c8e394a9068649da111c72b23561964055870f158e42b48a380c106e205fc328865d0d6a0aec15e8b332216556448a834301fa172c2c68204818342b48d5865101561c3c3af834d1e46088c19786b50e561d1c8e2846f051218f42f6865b158a1bdc20591ef1172451c1f0823f0cb22b1c89485890a46021c01780c112ba0812291c6b5062a240c5ad8c2688ab35740d68e3085bb19ac3368a8884c30cb44ef4201840246ba0adcb5b0f0e056ca3240aba3de2f9c22a90ad12160b745a18585238a2b148e280030e5602ac3ba415b836606bc4df8d34815746ac32e86b5228e0c5432882bd050a098439591ef0cb2148c154921d16ce16f44b0837d262a46dc2c69243015630a46df815b13de058478d946128c626dc0dc833b12e102ae0ad80ab04e22bea291c523269d0b7648591ef17ce11545a1858505b9148e929852285bb471400191ef0d6a451c90e91b7062a0b741ee85bd16ce46ac32c865d0ca21cac87781f502b60aa415e858d03160cd435d924326aa52a4055827112fa08ba138c1b3035e3522055c9ef1ae609c43c98f2d1e4202ac6f2490ba3de2f9c22a9147215a1ad4485861f12c305f47cf490b83ea187e88595590b9517e67da85f91bae073c58245f98bf2074c0e781b11b6117e6a3081bb28c517d62d185a115f111568d586510bf21cf43af85f50bf211548f78be72356196432e8651228e1ad415d858d24860df44b08b3f16b517d68d586512a82115432e82bb0be9148e291870b18ba1d1a2fcd1ab0ca241dc22a91ab0cba194415d85f90b7a2e044e089a88bf346ac32e8651057611542fac9e7135111562c284550b7e1cac5f391ab0cb21cf408e90ad21de47bc5a18651238a2b148a3873d0e864f3c2e1817d03ea1ad410e890b2836302c72c8a3d0bf2088430f8adb0a7228d48d18be90bea078c7c24adb882e0cb429c8c108c3f1e1c30f8afd07422b6a22ad0ad0b86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6ca1983bf11361f848888849059e2c945b742cf85fa094416782d1217a02dc3228425294e1afa14dc70705350da64fb82c2853709441e986950ba60c84390829b10f24dd43f5854906d1187626d860d8fa60b0a2a6c4db26261f7c3168681169e52cc36b44978d561cb4a4582c28193030c2d580c885371a741e9832123be53c2064c0c3074e064414d91e501920cce1d18b6c819306448f2870f041a0f641d895372a0a0ccc064843387462d7a064c43329b2226488c889b102203242a68b7f170a2cac23a859f014a19ec30e84970f6e2e2a2a6c5af0e42016430684e90a9a0e8c5b2460d87462d5a219c3a316790cce0c891e506650a6e1cf895912c50326424881123460c5414d843316562e4c0648b7e886721243a9860d183610cc2d78d028c1b0e8c86f8b68886721243f08b51183a12cc149866f29110cce1d18b5485870644495894c85372e1461f8bf51829096e2438fd483634c8c935833281871d8406140c98b3e427a061c2c3215a0e9c1c882c3181a030c06681b117ca19b4064903d131611e483a8027005a245ca3c847920ea506c2e084dd004e02c4263913713c20ccc30b88ad24e5032606680c90363492c60440c9977a2f9435980cd13161a3c3369433113621245fd9479073e10e421984c7173e1afc411870f05e62d1415081b12a12257412d860d040a45f447540c3874e0e441618b7b181a2fe481e8bf309d21c845f280c305b2032460484db11be0e8c26f8b448193167c1e182fd0cda1a0ca5f841d17fe226430b882b07462d1430588c912f22e7a061c4791316175c061924b085a032421c856f07462d1414d90c881872fe46068b7b17ca1c84604866d297e226c4248693098e030a150c2a112890cce199950a87d31c3c1f446259b5606e473c44bb9b323ef40dd8e6684b34e7c25e40c388f21aac396948b0abe12ec0648439086615bc12c88830d56157c061847909761cb4a4580c9087215bc12c89270b990966396863104b24da22b7c95d122d133612d8631289506c610c88830362096ca8444c9a88624021f4c7850e910d7e0b892a486830f0c1f442c38586458416183a7072230345f68be508ea2fe42d7869b0e421d4c4c489850d6a0d045f984e9177a44dc4d0889b113245648889119073e2e7c387854d05b210a44828881095241ec2aa824f099213342b7835f0c4a1c0ca35480da38e2e321a0c5a70b0a1714a0d8961122a0d0496c930c85870b0c1d3839117f23024020880d251e2dea406cc0917da46ac8e291ef1692196c16c8b63177a2fcc128859b29ae2f9442c84cb074620345a288090d420e7c2068bff233e2e7a3d0c6170f412e3e385874496c74f242e442c385862d8a201d1f5233e009c0168403122d0b0e16195828aa313a421487251122223c8889119292e2204a6b835f0c2e44bc2a84b498b4e161482089150b8a086c2a742c3874e0b0c1c88c0885870e9c5a4839117da0b6421485af2206226c8ac82c317c92e36a23859896932d245b1c3a707222fe25a4d583074e1c84396839117da302434d85af0ece226c5f288490cda132c17b86930d5a2dea588c23b288108fe11f8b109687150c2a08ec0967f1aaca254b398de21d22120c633007a09043a64979881a25e2599cb2121212c9e070901924992c961ec820c96430ec4106c191041a1daa0e3c703038d2c5639686ad05ef19b417b4b0f88520fc2582c6170dbd2be635693b295e7467c2968f9c909b1bb44264adb8e5a1c2c96e433383720cca43dc729064a21ea568c6a7061250aa567d1871e191a36346901b136d21864308204958f3c9473881ad1b4124b637986ed125929de1f194b691f323e46b881af1a8d082653b8208854b0a94198822a925b1bd4496949c94ff00b49c24a3d8caa196c3674a3b8de21d1a51ac6e90dde1d1a304c6091ee528ce2a185411d2527ee8b091472529213637386f50de6213211ec379047a1172120c28704811fbe3f78299225927c623291c693df1194a2349ed922649fa4f5c4bb280212f2234c469050527a62618027276d279e39f93a893bf17d451d9362839b3efc0e68ed6939702244e541cb9c023ad40e58f1693ab041c99249d3a27a49320e8c1d116c63c524e0c6ff29c926fe3a687490e1644d219dc13d182d0ce619d83391c9526e69e581e88a671bbc29949b7879e0dea1e3c4ed29910f061e383c11461255e390872314c10f2e1e5895693371acc3f74971872e29e24b0c4ed23a5255e12691dd16410f2e12683cb12ad257e37f8bac92af0f545794395872a295a4a9cc23170a30d45e480591875251612e82ea87570e641d58a4687830f0c1e08a12922b1c348e1478586e61e12485cb0f184d240e37486ef0e89231e4bf8744825704ac8d948b79bc6078474d485b87b2255a3f4c6550cb61b523f1d2272805067e7da8feb033d1b463688e451ae2068477046d18da238d40cd8d468da306b40cc8d5e85cf1a9c17386d083a307440e681cb1bfd074675981d11b951f4e025805109790e2e1f3838a86233f9c9588f68810f0c2c1868086861f0c3c18880868f7f0f7494147bd87862b3a3dbc40d0c9d1e161b880868ebf0094a774295852a216a369c97513a9115622a8e9e8d6f012c5da462183ca079c6e7426784ce3952267c08d0da508a6114802e812b025480a44138c42104a196c1cf0a75) (ReplayFast.packedGroup 6 0x24ac7d483068fe30ee43e5d4fd14e50c1e51787cb060d176604a85d88fb3159436846f38de61f644b683bf15d11f66a198ae48de71a3c96386f321211d3e2da91908deb281c5088a1313fe1bfcab494e48de71c84574419b9d0a356c0cd8e9a8697005439c834a8ddb426ca3642e783aa079c173465f83964a8432f425988f2407c2608b4f09f2197412c46e78aca268a1f7c3ef0772280236acb4f04b11b4e84890bf0e462992344c5b50b662a3a32fc6891b2d194ea7a87050dfe29321e6c3cd14f918163758b388bb72964a728a7a8bb30e9ca2e45d7aa5629c22eac39314dd159695085648aff103c08f4259837e09622b2c1c502a21f640a944cd9412283450286df14250ba61749182847b08f49cd44838776478223dc0db13950a8635682a088c71ab426643f1865625ea1f6c94511a9016e394805a82cf059c30243178a8611ea17dc72510610ace37483ec84eb1134449400183760002063c5b1126d0186080846b127900fe57a803994220e4c50040159296018401c8bcf00a2013400a857e807300e401f80c70dda1b9c231403f8b8600fa063c0390b8200fe4a5803f00c316fc01c403f8ca61bb4373874500721b9c4968564807300e466c83f51a2100e632f83f10dda1b9c0bf874305160acc99980390202277401f87f1090610342ea85d705f61b4a01cc3f10e86120c20682b326661b9c0bf865f002a00e437685d70bb617642be85850b0e300c35b8ca1260a4bf413a8cd900c249cc06386f3062d0ace32f85db0bae4c1414583f10e8605fc00a86ed0dce0acc080803f0fe2175c4ba88d285670fc432f85d50bb61bd43a7904d05661b9c0bf86ed0b0e1b523a7c65f07e205fc8db46f382b232fa36ac6b7090633646928d31193231ec228848727dd197e6c88d068cb32ad41c98a7487e30fc4329c6e70dda1d221f8c5cd0ca605dc1f846538de6120c206874f0b9a005424186ed0baa194c2eb86e70e8a43841f88c51237605c48b4931b197a30645418aa7081e2a6a1f8c4c7002a1bb42ea86530bae1b9c3a290e10c2e314414791bb22d2138c4a48cbd0062234c5e788cd118a23043928bfd085211d41f8460194e60e4c556457f983223321a6c0fb266a15fa00ac6ed0de61bd43738015069a1614598434d802a1bb4373834d109a1e1c231c74512ee1d221a6c34d002a1bb42ea85d70dce1d143a490e1051e05dc8dd89490b4e1e1a1a6c5cd08c60d34329934488c71b9c37687490e8a1bcc5e786590ac10d3630085cc802b197c3798591002a0d342df8462869b1bb432986e7069a17043a287490daa159490280948dab170437386ed0e921d143008bcf00ae196685b89808c0319648d586e70dda1d243a280a10acb05ec32c86530daa414a1a6c463002b197c37985910aca15f46fe86ed0cb21dc400a85bd069a49acaae942f00fa4c5c9a3895b014225bc69845658de61bb46fe86010aca1964373898501ee46ac3a488a1129926166fe93eb0b992536050905291434d1c05a46d59f3e1b546074787803a01b409842e79b6606e469b4117822e0b9a361c78715a50d6e361955486b30d641ad8984901f115c4074625929a3cc2122cacb056a2b74845824488c74cbc63381b919390a6e7af8bf11d6d06fe2eb84792451025614d8625012a05ec0df8def0d5d06fe14d8625012a05ec2be821b08c607e40f88def037e457a231c72f0ac625142b2805111420fb2174c8d1019e0fe42318030831306240c6802e812b0a6c2be8094828b0ba486e40958536051404a827088834d5c22083f88d1339940d68f16812b189404a861d24d5025614d80950b9918964c48625053641dc32a90790d112c46397857d2405262698a8624930b0d847ae46258c4a01344c44625930a0a6a0dfc6eb070a15ba0dec625037e06f46a449cd89b617124c5c63b12c92626161856e8c1b4fac13845bb8b761834422427184e235cc0dc8e46930b15f48c2452b9efe37dc7bc852b1dd525e632b916492d73a240cd8d5c929b3bdc0cd8da68f1725343c549599cee06e46d441458e5e01544688144929b13ac0a24095812a496a4a2c6e50dd21592480c4a32499237e73b8b1d1fe9010e021849f0946383a456c4a3093e37c2423c4a31c19203e22684531f851f8e1b683210fa30efc391913f25e91ede29c8b348ccb4d1c332434187720d022b7c39f0add1e2e02a878b0ac9051609b8135246a05122b9c4570ae51a261c88b2e85370b3c14d4665853a1a1c5658add0cc91a0e27685368c8b02ac061463182ea452230ec07d108d18363cf938a86670e7c1d38bba85370ccc14d456f87220e9c5cf43338666030a2a6c3d90ed5125e39287d087a70644499436981860b442d4819128f90cce2d481912a250b4605082cf8b56030a050c0c301920b44061820d0186032414d83a72aae0b3c19980a12346203c48d836907462da21b4c3b1139a424444d88490d7e131c30640a1841a555c2eb872d116a1aaca45903d032211e427c896b0fc60284332856f16221a22199c0c305360e9caab833285a3153426d820d25f6492c21684f918064622167c3d9019a3c7c19f900104fe2f84104429b874e03240618369059e0b44592829a85a3273c161429b85362564161429b892e40f497d84e70c3a2e4c3a98bdb18b20a6c61f42cf818603241d383690d1e125c624839f176e)) (q (ReplayFast.packedGroup 6 0x54bc2d8815111a5033eac1803108f22c8c5ef83bd189e04f41088c1f0b4e310c2e6896327d635f449b8e8f1a963a5c1f380a514662e945b6939b0d0a51d4748407b8e4a2c3a018c5cd00f600c40d8818f09c2138c2f3872f019e2cd4a57878b00ae491c4b2898b028e457c3a68281236e1f7ca83887d120e41e40fe822f022e269c2eb41b18062173403d84e109c6063c2d3820707ca06c41f7818b08361cbc59a878b0bad081e2e6807b0062491c4b18ef1099906c659a83a114ad063e01885cd00f61384271872f019e2cd43c584f30289062ea338974828b06c42cc94091345046609e8937028900c612b83a70c92169c03d85cd09b6138427184cd031e0b0c1ca818b0452081c01881710516053ca8381190b3108a61f182411c3602d20c5cc4127d6062c11494af0482175c1a09415072d09061f1940b072d08a68c7864f0a62106c0168241281629da0c7c4c70b36185c31d86c70d8218cc3168381057200c4a5e8445123623542ea8475031e218410380b707621f2c3bf418f8b1e16340c5818f0fca102c11489e684af0e9c32485a70b9a01ec26d84c704ae1d34959858b12ae55a420c83e511aa175423a80390d122174371441992c6162cab4859b0b1e066c20c8a85012228245038a050b5e19e220cd569231e19f43968b8b07ce10644e586e38d12072a2c5c751155e2a945358a9914ae284c2d886ff09d21ca409e9215064232ec3714257874e169c03d85cd09b61b1c31986c1297a18b430b825687031cfc39c83810fca163c2c5892b29390e0649983810cd716344f3464980f6173427084e30f0a13363a686cd13b10ae65528a99156e2a2c37f840f08ea2dc212bc59b04ae192434484cc84af2abc5528a6b1532284c5728abc80f701ec2d3866b0b9a166c07d80572736117c39784f3133e131c12b84e505721874302874d0e921aec30b86fb0eb622444249523150e2a84aba8ab2896f2a1c5508a67130e28fa15cc99f15162b045528a990e0a42843488891156e212438586b90c2e457a12bc0fb248e4cec02b84f325fe407c21b84b9096e160c0ff895d028e4bec47582570bae0d0415c8a5681f7015c22f872f09e61c3c59a88b50e92040407d8343056a242a335c07b0b4e173402b924708be4cec335812d04e119ae92385cd00ae117c27984dd25fe407c59a80950b0704548678b750b0511060cd90cf012104d686789a280a7033c26e805280f717342cd83a700f604d42d3866b141e2134220466b898e267c4ab86f5088222444448849201e548c849861707621dac183834111424e6c5fd444193ba0b0c50d43078d1e255c3b387f1212504d603d83a70b9a131c2cd8a8b1582284c2d38aa50dfe235c521854d024b0e4c53e407b874e267c2e6859b0b4e04940e089572ad201ec09a8aab15421bfca7b4135898e19ac44b83070efa110423684650269049655289dd111e1fb455781c114d648541c9813d14ae29f409281c100f613644b187851afa3a7c1fa8eae8cd7230c6038a60888319ac1f487850e5a1d3430b83c513c10ba62cc882f0389066e07a918c824b01ec272808302a204940ad41458aca1f64a11819a819f033c8c1828f05d1014e46880cf0882014c02a4015802a05123f2c0150fc90d6e00a835a8c630054318435f802a0d7a4f3c01513cd2ea600a938692cf00544b34093802a024a039c01500e501d600a8074974b00545ee4313802a0c4a129c01504a51b6600a86d890af005442b42db802a0b6a5cfc01525592e3600a90349717005486e4b7f802a4f925bdc01528e52dbe00a941296cb005482f4521802a14825b1c015234d22d600a88b4825f0054097411d802a0472088c01502210d0e00a8342826700540994349802a0d22516c0151459157600a855c96b700549514b55802a4aa25a8c01524852d2600a91728df3005437c4b4587b20cfc78f862f17ed01ee03d80f502a2024259cc66b2a452cd639783e880a700541fc918311a2033c1b8837311d6014c2204b31a3ce1102597c0c715752c76526899715392bd6a7a8ac095cb031c83e888092bf1a3c34a8c588e0b53d4382895e95a7255c3b347cb87261f2a517c3c325a5286e1c98a7093bb267c95549cb941228344ff80591409267e3358677150d195e32b865d0d9d26264f19436930b468c5ad49818d4e4fda4bdd1f50841100e20194cc92eb009c016847d122d0b9e173883a92df11e4a3748c387aa4b1a420c6e105f50536a17814c8c93193c54286490dfe55a4420923914c12106ab486798dfe230a324ca07153a2a0454d8a8d21ce174437e869b078a226c3248840875719e433b8a1c872f0eac50d8397142d0626857818892b71a043178909220d053695080b3016a0714011807b029925361d3945a92970e4c16c4937827a35f474d492d872629e246ac39314d9234e6278bdf027a084474d4581802a05dc2c089e6918b084496548c1877a4092450c1351112403ca19839314b104d6a7a8aed0dfe2a741d288c91441034699d8137026a4c8c03d802309f6407c06881c49127224c6ef81d3039e3722449cecd1e5d175e7338fb11f7214342eb42e785ce23e2427c47929252136444900f14ce0efc4278393029520c61dc8a588fc729543f18a688bb71bf41c985da8ca7424c963899e860f226444b87ed0efa194c5568a55242a29a2081c103038a) (ReplayFast.packedGroup 6 0xbbe54182ef073e2e8a177c2ef183651441808b4c860f00c42e3430187462a0a177c3a715050ba6397870d09d61be208bc11725d9063e8ff9299031d0ae604a88cb01850a5644c920c831f0d040c7427181c21284215426582ba041c43885090f5d08fe03e8818845325e4175420b88de28f449a41ad8abe12f43558c02831b28f42cc4123865a2e02081c14505860634018857d041601040a285890b0a16f48ea8123020609945868aa5118a30da081c12323aa010459b8103074e2aba081c7570b3609c427486ff0ada166c09e810315162bd4048888f254220ac41985128207040c1f3897326f606b41e88ad68207040c11f80908207215c93987370205048e8ea80410ada166c0918265052a08a41d38a9a852b1d5c138c3a70de9099652f826515cd048e347859b0dfe53d4444900f25ea166c37f94f51112403c34782710e42301c09187bd212109c68ea8a6115d20996048815b2542097e9bd827082470a8c2cd86ff29ea2224807888f10561a3c020856d0eae13a43908c070a26145484886f50de62b8c207812102460ec423c8b7b0d662bac56c8973169e422c195858d254226245a880e8847f4a8422a42298d1e09ac36d8518835b197c7478e2b03a606b46e092a11aa1082e0a2818d006216142be87570b36082c2d582d10a9a12dc560420b8afa47543ab8569175e09341bb814b21d905160c680310b1216142be87570b3605148e2822905a224b4105872d0eae560c48585db0cb218a4342823f232d09067df8f19039e3ada0a2c18d006216242c2857d0eae166c11482d104821cac85683df00822a540a2894b14ce29e43c08aaa848324b4120820b87620824105825794fa0ecc535420b94360d0437f80cd041653d2120c92d0eae560c50d891b21261bfc1b1422982320634018857d23aa16143ab859b074e08a41e583ef079a1bd2114c3e51f7e3c6475b81cf007d082e444900f060d06360c687df0a0218b439680310b7a15f42c3858926261b5c34085f3010e52cc12f8b4f14fd081e35284768387471c35d418d840e00c42c485870afa070c043818d085a492c161844327e225d20c6c229006215f456285890b0e070c18782070b7a25cc2c7858d04160904378818c848322d429c420b8b0a18cc1054229806216242c381c3010e081c8b082c307cd082e4b991350b1a065420590af1281081e01885890b0e1d5c0e1830f1215070e01881b18b7a099436b418f96f20ecc5be418d8cae0e0a0a3c4cb101221d435e40fb89ee117c9ea8b3b09e902ae191829480ef136c2e6405385fa2632018c5a9006100e682388a7244500c601891610062471401c91ef120e1734018803900ee46ac32d80fb0e56014c85680ab0b322764374929706be0bbc27240ab8e56051c8f791c5251e03ec85681ff028a18040558abb14d22a5c3c08a7a828f117c15b41459482045e1c98a308157252c05582fd1f12419c7bf40ab952a29e43c08a6680ef1734018803900a6030c04a87330c3e4a0a029d28f07ba1efc055877721a206349f3820b041205c490e8076807300c48b08145022e014c2e680310072191ca628146807342b48a39087038a00e20a2c03122c2014c01885cd022e05140ad864721d6051ea978150828b284457d83a523ca27e208bc117023200c208bc0530b9a00c486b81c3022e4b9c35190d11afa0dfc2c787e5145a19040488144822f1734018805327d646ac07d8acb022e05165088135874a27e208bc5cd006242b4a97844080a700c402989630231014e2d380530b9a00c49f5811682331cac3ba4117a2c21caca97834904e103ee08089fa81a330c417e8b82819f0aec4c24053a15a00c62e6859b0062014c2d380cf152e2a245518ac30d36131c0688aad248e04e456180fb0fc5034653484750d3626842d7889b1022456435084a9156a1094214903f1575033e02980310b4e2b0c06785cc80a7014c04a80a10b9a03442d3843b012a1c3c397915f112a04443a4834d04e1034602980950142173426c84dd1669014e01885cd0b36014c56185a701a228445448a971546131c23a85b50d3629a48f6889b113220448ac91190d4212a455a842500ae40fc5978aac81a32b0c067c4d909b6137423c8abf05ba1a3c5448aa3098e29a4a19889b1132214c42487ed0d26208ca9186bf148228a430b830113361d34a578ab50f0a103c9108a550fc63f3c2b582d480a7033c2e6805309e6015c923845f2676045c2718b350289014e02985cc819f173401880cf0b4e131c2cd813501a22bf45858aef160e2c4c34d8475134216bc44d881122b21a842548b17084a10a481f8b1a81a31d3c0c7814701a204620a3c373028d063e0a8818f0aca1b4417486ef0691063e9f5927311f1051e3a7874d12d2462a09ac5cd0062033c26384d909b6137409a8afd15de2c7ca19866d11362124a91839f0c2e2b7c3c2874c826b173426e84db09b200c406785a7026a034437380d10c1904d61f487850de21cb43a68135121601e48d692ce826b311c1a7918b0b6610ca08cc74f0fb24fac47c40cf8062307c2d38c431646173410880cf09c6138426d8c330232179c9238b35295e315c99d8b9d0ec504665918c4f0b62313c591811917bd033e2d385cd019e015c923845f2676045e08b952f025a04d208bd0172a66160a067c031189e2c8c2e680cf1866))) (q (q (ReplayFast.packedGroup 6 0x49b44ef876505720872094cf87094604a202fc1db021616dc42188450f621e7c0a0805f26c604a2019c0011dd6003c7c38f8d03b600cc7bf849f0a9206a2019c033024217bc28840339f16003c2e2815700023bac08581a5024e1eac41f87a30f72003c7c3817d1f1a076c93e85a5015217d429f8549090a36246fb8f7f244e3de407b845d07c208f2000c00f1f0e00cc0f98df704ca3e2c00081ab1ca9000613280011ef2003c29385c48357055c08381b5035509960f98df7006600047bc800f1f0e16fc61e8f8d1f1239540f1854308ae27520f9c00f11624f3c4b785df00024e6c7bc403380023de400784fd281a39540198f8b0a123e2423381f311624f3c35993c483e713f4a068e551f1a003c7c38df70402188c7bf80011ef213f4a068e5500663e2c2848f89001e10040f9853f278e4e120f9c4fd281a39547c68df703c6003c7c384a3035349144384033a81a39540008f79001e3e1c2df8f8d1f12115c0198df704021e0c9cd8f7e806703c40f988b1279e1acc5b593c4800310340d480012a7e16fc2884001835239540ab800f1f0e00cc13282df2542362407280011f1616fc7c684551f110b7e0078f8704ca00cc2288df704021344410881d0ffa1e64208800d017a078c7c6426589364f3c6fb84a31f1906d60dd926f278506a67c6940d09fa003c7c3803308a20b7c6fb820103c6128c47f4033890e06aa007c0ff0b8617047c68f891f1605742a180331ef2141c22981a913ae395477581b5264a003c3ff848d0357537c6c440339f1a170c7c485430b823e2c1e5840100663954284927d03523bac22d94df1f1e36242f493e303762dfc13281c103c6130c6fb4033879610042e18f891f1a170407f813902ea117401982df18fe4edc775846f0e6a275c86c845b10c618ac7c740339f1a170c7c4854302ba17047c58df700663bac0d5950280670f2c07f817508ba09a4200805108ca17042e18f891f1a5034087953b09fa537c6c4803301b60c5c22d8f8f0bd218fc23493e316fe00bc4a185210456181c331900908850f2e7c685c31f12150c0ae85c11f1603fc7bf844d035239540da83cb281a0b7c27e8df7264a15c4253800f185a20d21e5c0ff1f1a170c7c485c11f163dfc22681a91caa06d42a18eeb16b213f44f7859485bf177ca0641b583824b320d4c5430a12041c22489b503c606ec23b412d9e1a07242e485cb00d23bac0858f0d036e3e2c7c6812d1b1206d40458baa825b3c340db8eeb08d63e3409684db035209541e58f7e83533c3406e8128825b04b424d81a904aa277c7bf84b91bed06a6085815901ba37dc16f8f7f0a9227d400687b2815303940d4808b09121e44054446f89fa3e2c7c485071ef24cec9cd8562889314244ea42c79dd601a6237911700d239542c2945e80d3083c88b85cb1f1a01a41638eab022a49c2163c449058d01a60af911708d611bc25b81b7039201a44e38eab18de00242a487a51efe1f24028821701b21e12034c70f0a7e31bc75580690aae156c7b989950df1059e7c481b7039207f46fb80dd02cd12de19b846f096e0b1c7558115222e15f4a7342c79ee611bc4338e55036e072408384cd10e2338c29f83610c3a02147ac891302fe3e24281881b1efe3de416392ef2145133672a815f036e3e2c0e487ad0f8e15d47c38f8d01ce06d46fb8d89012e496a25bc3371f1a112623780691d56219c72a81b70392187404284b710e214fc2a185491f123dfc0bf87430e821cec9c88517023a4dac4f685110bee2f04013802d08922a7225bc46f00d23aac72a815f036e3e2c3d687c701ce06d423bcdf7254236220dbc1b71f1507260e48eab039e3e320e4c1c11f1a0724775811516ea11be10789d8870b479c9508b60831f05640af8eab23ce3952094d2a11bed02d607b905301ee02d47c581ab24d63baa05ac0b529be17047c385bf1f12115c7c68095068e0d1477589d71d5607dc0fc933b070a3dcc2d6890b01864fa4941818e816b05ec07b8e5529be3bac08481a51f163e342e085bf043a3e1c7c481c1012a058c22b8337016a04a44eb87a31d561e640fb8df70402240205ac4fd2a7e02c4013897b016911562a18ca488831c646e6442b89c64c5a1efc67d232901de2be872f00ee457c37483df0e9a05ec38789450ac202149c881f10fbe21f207dc57d00ee1d341ef817b0e5e138426d84e312261f7c07d44198b3a43321efc57d0e5e01dc8af86e90ace0d8a0b8c57d0e5e01dc8af86e90ace0f7c0b89507006240220b8c3df0afa1cbc03b915f0dd2159c3a6828b248e05c44a485cc87bf01dc1ef95070dae170480443df80ee457c387857d07bd01de2be862d0c7226ec03b8057248e21f42158115083110ee584857f163110ce62185ff187510ae2be89cd0c7218ec31688f50b92251c8aa4419a37200c203bc9bb0c7218ec316857d110601dc2e688951291105645787b680b329a45618aad152e016455d411f823e36dc2868fe287bf2d1c3a643d1a95a227a1e7c3cf12410f362848570879714f42c943b3a096088482b93b2872f191415c40058342143400243958cb646aa1c0c57d00810d8e01885c8869f1d841d38b22869b2d6c5988b7529210d2635d870b0bee1054a48834317a5054e5ad8152868312b48ac9208865b1cbc5cf43238cda51b2180c4f310de405215cc2b90141) (ReplayFast.packedGroup 6 0x3c786816502be3dbc72a810d003200240078f0d00023aac0af8e55021a05540a7400f801a3bac0048065000e3e2c0008eab009a170c7c38f8d001e070410d81f71bee128c593848509123de46c480b1004e0094011826f1cb1003e003800d20da00240aa800102a23aaa006c00902aa0004755800f001a3c32007c00f0a7e0004755811500120194003816502be063c0b38f6f1caa00662bb855b0aae04ca007c0011d56001c5f580691e190026003800f1e1a0b1c0238019001e3c340e48007036e3e3400480631bee060402f406381ba274c0734009800e00247c480191f1a06040078f0d036e07240008eab008e017c6fb808d01ce129c3e38f7f0f724a74082818680bf03d42f64047800e060483680011d56001c0048f8902e600ce026814f0052219200cc0070b96003e00380011d56003c00c81f120d900660048f8900023aac00c928b1dd50066007800729c1003e0048f891f1a170c7c380011d56001c7c58beb1dd6003c72a81a5021200cc0e081f71bee080404684a317c602f2007c00125fa3aaa004c0011d56002472a92fd001e001c0008eab0012395400c906c801315b400385c90012001c7c5856d00023aac02689771f1e116c023853f26b63bac08a81f116e9011e0038f8b00023aac5f58eeb034a492408487a30f724acc0e081f7030e02346fb4009800e3e2c00492491dd6003c000800b1d55003e003951c801315b400385c91ede003c6c480071f1614243d5883d27ea3e3c3d487d500023aac0b780f700be00242368947050609a41448f591e86011c19e823526a208c42ee8f790552501a02fcf6f001e36240008eab000e3e2c3d5883d0f461ee403183cd0a7e2fac77581a502123e3495089bd1bed003e0038f8b0a121eac41e93f50f4a1f243d4879700023aac004800f00c6038c06d83cd1e1a37dc29f81f713d23e342a08f7e801f3e3c23680071f1606ec0008eab001e3c344a3800b05123bac7a182b1267d003e0e48216801315b42e2800780023aac0038f890b7e16f467b8f0d1f1a3e1c72a81c900be003c13d80671bee128c00485591efe112c13888450b6d019e0fe8384801f017c0038f890b7e3c340008eab19ee39540af85bd1f0e03ac0e48f8d042e1f1c401800f0aee15ec2ac8f7f093e4e549df83fd1ef1017e29f800f800e3e242df85bd1f0e00047558cf71caa00246fb938104f63c3407581c91dd6042483784fd02be085c3e487930b7a3e1c2df8f0d00023aac02689752542396418c40099e1a3e340008eab02e600249c18eea8013057c0cc84ce800f0004755804d0ada00c42e08f8d001214fc2a08f7f25fa00047558beb1dd63e1c22b8f8d02de15b472a803502c6042402f8d8901ee4a840038df70402128c0ee924d0f3a1e9c3c48269001e1174a9f812680bf00d40008eab17d63bac7c68f8702de03940d080330382086c0fb80071bee128c926938f0f3a3de43c4826908b900ce000922f1d5500260008eab009a15b4018816f001200360f890ce801300340008eab009a15b401885c10066362402f91e7001207dc6fb405f9dd636247c384571f1a0004755816f0ada39540b18109136a13f4287953f09fe017c6fb80f103ee087202fc1090116128c0ee885f08f64e2c2dd848109161e743cd939b0ff21e9c3dd8f7f24560614055842e80673bac0008eab009a15b401885c11f0e3e349508df70402128c04681dd017a1e7441c80331caa058c2b9403380023aac026856d006217047c392a11bee3bac7c681dd273a008c006816f0a5e479c02a933b03f214b47b9852b132a15740a7400d80023aac026856d006217047c384571f1a00349508df70402128ca6f8eeb011a077405e879d273a20e4011800f253613f405a857102d23dba007c1a31ca900360008eab009a15b4018816f001a07dc8f390cf04cd00360008eab009a15b40188d891bee0024133800b822a07c48dc400980023aac026856d00623e342e08f870946115c8f3933b003207042968eeb1ef2121c593400180023c3409680091f0e16f400580310036496c0d98d888017000409680091f0e16f47c48f8d0a8600c43ae88cc801300347c48457001637dc00480011e1a0724096803100a21e1c7bf84fd0a8a202c992400d801637dc00480011e1a04b49bd85251f1a3bac25192550a923dfc931885708c200ac9b8400ba542012c0048001025a3624006800b159d0036025800900023c3407584c702b2072409682170f921e4c00693991ef214b49cd8f7f1f1a173412a937b1dd50036000812d01163bac005d37b006100260008f0d01d604b42cd8159039234246828e55020e002c6c48b61042e41bc3e387c90f9a1e643d687930f4a1fec403931d19c6002427487290642551c383878d0f1e21b4413800f1bee012c018856d0a26114424380d3273202b43e784d7001a19bc209947e801f4f0405d938b011212042458873014d002e72a92a100023e34007854b0a8e041c78680eb02b207246848d051bee128c019821720de1f1c3e487990fae002c3d280bf0012551c44b87690b7100ce00081af1e19003e0008f8d1e1a072443887b50fea4a846fb84a30b6d000601985bf1f120004775810b1f1a150c0078f8708ae076c0334033806639540ba8f8b00023bac085800f1f0e3e340ed80a91b1203dc094805f0a7e4a847758df70402)) (q (ReplayFast.packedGroup 6 0x216a0dac01b258904ae00d812a8367006c46341ab80361e12043c01b010d06a600d830e834b006c6224197803625da0c4c01b11d5061e00d82b2813b006c04e41658036236a0a4c01b0291056600d93a482a3006c402414f803625fa096c01b07e1049e00d886e8217006c4b9410780362192077c01b220d039e00d8962819f006c4a440c98036250a058c01b128102be00d893c80ef006c8994071803624e2037c01b057d01b600d868a80d7006c4984051803624a2026c01b124d012e00d89248087006c43440398036221a017c01b1231008600d8916803f006c831401d805e006e0258051003612f4010801f003a23b200fc01b00a2012c111401d815e025400e94511376007c06191c9007100760258051003612f44dd8021015e01b4035806f00e2007403b80a111e223b447d88fd009a25b402188970efa169ca7a86ff11dd01de05789bb004202c403b82d111e102c605789bb0042012c028801b097a0b444764077803a26ec02087310042006c028807711e610a40588fdb099623a2058c01b00a2012c0938543029d01de05789bb059d00760258051003612f403b80af004223dc4dd80c8803700740a8801a803b16a400dc0ef0036008403b806b00a2012c038801d11c60ffc81d84e4803b03bc010801d11f60134036806f00d601c447e807709ca23a481e88ef0dfe12bc473404d8042062200ec01b00ee01ac038877709c9006e02680af003a006c077819706fe008403b88f701ce0ec40358051009601bc03880b109ca23a481e88d9134a06fc5bd834f0cda1e1c477898f11e60c6c06785a1025903be0268077015e01ac038819101861d7427985bd20421392073c04d00da01aca38404d815e01b40358051009a039c2e185c10ac60e5c10e40e7804202bc028801b00960134073925b0b7a08142b188f10c4a0594793854312d5039e03b806b00e251f4272402181de041c3e980e702b2042c2e0903d00a201342b18991015e00840388787083626cc2cf88de82b3039c077816481cf041c028804b134a006c057806b00a2041c05888d90fa6012c9f6804d01de158c03b802100e205644e489d1132206fc5bd903d138a24bc3c3841b13660f5c2cf8187112617e4073850b0b5214a44e741878b823fda0acc051020e1f4c07780af009a16cc4ce903d1386167c0ac85c116863f842a48eca82b303bc028804b009a224c51985410a86074c6e2410781de01dc036806b003a006c03880b109ca061c08385c702b2169c098418780e201dc03584e500a201340778563038201bc0c387310e5617348298636830f07040c3410780da01ac9d840ef838201b4035821d00ee03bc4c9801b00d602c4036801d13760bbc020899d0b6605642c2813081df006c057806b01620704025804d020e03bc3e990410b7a1e1c2fc40ef8382041c00d806b016201dc03884e5015e0704026804b038a26ec00e801b032e0ddc03b85850f0e03bc0ac83eb02960e0426589ae830f0fac4d785b113a101de0358077015e01b48b081870eae05c4050821c8343094c791407780ee01440259170833311e4262407780a2015c03b9335021645840c38757015e028447688f1015e014428088f3208210a43c38ac680ef01dc8b081870eae02bc4dd80a107d5056647c80ae80ef45840c38757015e056403b80a082b3458402580af00da01bc035807111fa006c0c3899d0b4602c4026815903a2169c3c382e6831f073c6ec4159a2c202bc0c38159075e248a0acd16102b20f9a0c4c0af0b4623a20c3c189030e4bac00e801b009601340c78197038a23ea0c7c187015e01dc0614189830e4bac057806d00d60144025821d018645c497381891355061e975806d00d601440258187043a45c44d5818907ba43420c4c06b015e01b410e80510096013405085630b86088a0c3d2eb0096061c47d924b1356062497585b50b6227dc97389ce83134bac057821100d6006c0258de3017202c44cc893b1ae20564052891e830f0644975804b009a061c10288fa830f012c02681c4830b28d42c841678d1e09820b2c051009a057e7fc90671fd1056614c83090d4e46620a8c06b00e22544aa088d909c9053e4238fd68283226ca6c41338d4e08a2096c6ff218504a637f826a824f0144025804d1d7e128c6e2411b9bda12847b3410981ca3df2057c10911ba4c5408488dd00d6006c00f806f115202bc823824325d60c7414f4115a24e0af2084c109114601ac036821d0217012c02680908213042c1d088b3072622ec8f2810882170e4c0c888ba82130e94454410780da01ac10e41058af21c345a4834d11a103d694891d10a6a158438b837881d7046c3f381968087010c51c40e79bb6074c0e78dc281cb37d42508f8481c70c54596800081bb0bd451340db85fa045a069c3a3022d02fe38789430df102f630c81c6817710f481f40b5a81e50ec27740ad972a110a055c97d015215bc53d40a98ade0e841c98a46811b16d434d80b90681022e56292930e8901a619287230d19019e23c924b0d4a0b6c8b440658ac6251427595151001018e1e28bbe808f0c540004027819a0f641a890af031210dc48e40258af2010200cc39523f9003e3728532801b115c3bd4009812a045a003c2b515962b743f7400180023aac0048155001e3e240b18e55021a053c003800d20d9003e00480011d56) (ReplayFast.packedGroup 6 0x3d492394c70afa07e40184145a86621b41308145022e1a4c3368a5a828b50cc0a28377029206de101871f14ca06dc06590732a662972101c68f21220ec4106956882931a3c4ab82df21210516a198293028a032c8398a5c828b1a3c0a4829304060ee4130886d102a50cc3698a5d00ae296c21284350cda437c5fa8475095651b41798117016e185c15084630d5e041c0df814514d10a4e0a49433058d0526a19868f0eca0064390909107620ee40a483ee84c31a3c3b284c705520a4c00c872112da4244a5f83b907de098408b4293a8660a4c163c8312a661a3c3694293a8660a4ca198a5c855350cc34782a901960f14839876f14c2297434780cb078a54cc36942a9a8661a3c0c88b3312ae405c52e82938996296a07ac38701e9009e1d2802700ea09ee3b08aac80eb0aa413d829300ea0b1a149c07501961a3c149889b1092441426382d3071e29b4265826085a70aa413d42938e4201d4065868f286642441d883b902910986a3c8a6e80eb009c3b08075074a2ab203ac3a5078a1a3c3b78293071e04f41ce889d0f86226488c87ed0cde0bfc39085b302ce1d840e080750c2e1d9452a8a7b02da2f140c088c107ea0d9c3e8824b0dc215544558261167e2a5a149c76105cd09861b383a50bfa2aea066c3e50b663efa013c2ff00ea185c01380cb078a033430c90bf113e1fdc347889b1092441426383a50d5e2ad438582ef06d60fec1078264819b0a4c03a861705a601d430b86ae804f0a4c03a8617004e483c1c78a6f073a09845254027804e0e3c16c839d04c22942013c02711362124888838f00ea18643479105098e1f8414982db073a120c08b80cd036e29ba066c0cd097a2d3c21294cf04960cfc53a8a47026a05b436c42db804e226c424838f0e3e01d430c85d30bf60b6c3479105098e0a4c30b866f14ba0bd408b901308e60e3c83c8a5885eb033452c8a63169e135419f42db8d1e009c44d8849220a131c14983bf0786045ca3c8a5c804f0a4ca1982db022e0bd41dc8a5d004e296217ac29300ea185c85f86af05a70e9416942db8d1e01d430b8293078650cc369920f14b90b4e54b920f15750a4e16d811707860aa435a831500ea185c34787530d5e0a4c44d943305cd0a4e149866f05fe1f8442482d3220a12742518d0310e50b6e16d80cb20e6226c42482ff21be01d430b86af074a2a22177c72f0e950b9e1d28a6885b706dc03a861705521abc48540758cde0bfc308838f10d6403ca1982db00ea41cc06582e7036e2962173c96d14c101d633782ff0c2221ac8079433071e01d416fc3b1078a032c0a4c20d14b101d616d866f05fe1844435900f28661ad420e90bf0e420e94530857d14d2299452e80bb1622118c0a4807507d90b6e33782ff0c220b7c435900f022e0f0ca5f888504961f6c347829305a6481c3a986dd09321294a1982db0da50b7e435900f022e52fc39080f485b742ec52e42c7964a032a161c04d0062014200cc601058e2abc53982c305b61ac41c7801914450b6e35a8117008f0bf498a8046859f13ec00e42c7855a0b0e55592eb0c010afe511860b149d0ab653982bf055a0ac4556839914450afe539838d149d0ace01881010b9d0ac6158862f07620acc44d8652857b435409642b39092214c1588997154e19a431783b114c20acca288aad0dfa539415e8b390bc2121417742bd932e2a9c8f2870f0c2e186455486ad0e5a506430788b5023a102415cc19500390ace15891e50c5e1d9495b42b18c020ab65399451071e288a07ad43314c101963478ad280ab13ac032805501e90a7e2e080308533054c8ea91e72521014e35a805283e739ec0dc8dac836714dc2028534810707cc04181b284f71ad417f804684e30654058426f9dba068c71f426b85fa2e1a051c849102219b424a86bf01460bcc900405380a6011a134c26716960e8c5404267aaca4c5460a42658afa08c2130c32b047b1c3c1964135884a4e6c3d088248197032c5078761142204d4444900f047a098450940fb8b7e040a065c23d1426032c08b8761142204d4444900f04cd032e3b08a11026a2224807823d1426099411e8a13019628142d781711411032e07d8269141a09ac4fc8761142204d4448885308f222f44b780cb087240f4503839914022e2c0588a030cfa0cc49279585141503ee4ff8761142208f450980fb2ade04d207dc23d1426136c50285af01f62822134c761142204d4444900f047a09a4509426b8ec2284409a8889201e08f450989ff0ed24bd4a1981170d36283c5b78479140909a6ab490be84cf1da44ff4265aac227fa130d43313fd04d657881350eae00fc3878a0326de281c195903d09da281437c82610e5a2832130c62f0762265c50591e504c2186410b8a0e84c30cac11e8a13217e1b7c44d8a0910a60ba4a10822d06a90956a0d92d7111613b437c809f0035090e17e80008467169c11985c9055a1a0a11ed161141e1ad48778a1113fe4714506811921ae045c1d082fd016a27f40008a0b01d7265c18a401b803603aa05fc01b017d08d600d8362804f006c013423180360c1a114c01b0601062e00d818a828b006c0a242178036256a018c01b0061040e00d81028403006c4ba4061803601820f9c01b07d1074600d8402839f006c40f41c980360f4a0e3c01b058506fe00d88828377006c44641b78036)))) (q (q (q (ReplayFast.packedGroup 6 0x295413880b514ae294c81e8a4d01ea2922138c27114aa292400892eb14a509c613a8a4f02e209c213aca4b04ea0e6c5264275816a295c3ab86ff149254d4a7540b5a2c2294c85680b484e329240088a5284df117c31c86d684c3491c0f8826484b32a240088abe84ab1cac5c7420381fe170c0c341ff82320f9206ec3150002036e08b80db01b907f601c86d683ef13e420541af8dd628ea040c17b0101020e387808282c71d5443d400582c600120cec76507dd05ae80b825882d34e4c4df402f805e09c2054c7570151054613e83b2828f07f4806413582c6068c915408182fa0202090c3590535041630286eb0de205443a340b580222922035c15100d61712053c5b302bd00363d6800c814703c42f6408d81e207dc610407383f201ca045c61d04390226189859280e701cc03e905280d30a14025405784fe012a023c157006a011422684be804b09bc0ce81af1c6500460128011011602ec04480650ec2011c05a86b51136225c40891110fe61df49b780690e5e13cc046859b2012531c83686630cb6049c53d818100ae491c8a089b703fa07c40ff811704ca0bb422f9558811b13cc397866d0d42123c55a840d0afa4a341a484250c2e18a44128aba80d3225c3be889b1092456404480650ec2011c23a8691016a19b435c936f0c2e2ab42d7898309522aec212872d05ee01248e0865b022e16540c0819114d201a453d408980ca00443b08047016a2a8c05d889b1092023454d85af0112051a046c66d0d22226c42486bf05e62ce430b88970efa45643a984750e5e13cc2be8057084a4e6c2558349016e2a7457686432a4a166c1628a9f020e0a8408b40658022011c05a80cb00ca028c2da808d014e230c52f40a788ea1a4444d91590952109402b408d808e032c051806500221d8404680a7020a2aec01380bb1452226c3429111026a015a082c0a301eb03d49b740a78cda029c2ce86ff214246a455840a7956a2aecab680ba811b028c032872f01961d8402380b50b6a11d4348808d022e1ab417b889111364dbc8228a6881171d8404540a38ec20094008808b816a022c023406580ca032a044c011008e11d434880b501450196023802500aa00443b08475016a022c046811700ca02245564065816a011c3b080250022022c23a869100ca028e44d889722b221243be84a916724dbc212861715f232a2045c66d15862a94850936f014616741d28ab71122185c5158811257e232202ac5b50b622aba008c5a70ec200940088055117e560a02ac02500221614023805501161cbc082408b81961c345578bd90b62258412a91e70e5a29ac3b98abc80ab161448a404981d63fca008c0110b0a169c02a40118ec2011c05a804900222ab44b6898311362aec424872d05ee1ab40a3408988ea25b44c1808d1136022c55d4049808e16bc2da9537055a06440654011808e161427e84750d2202d433682030e3a1cb487a81670006226c44c881122b221243f684a9095a2ce402480df089e09e42d38915014e10348938275092605a40448261008e1a4405a8983084e299417e83bf0fa20d9c19483270021029e33680b5008e080c38e816708ea1a4487a889b22b212b44248b390952204444f872d000616142d38961122a04842068493011209e406f8047016a09844c18a65004e0bf405387110f2a04f4942836f042605aa130c617155218641d08027057e2a9a101c203055a13b445a83a1149d080e2c2870d12da226c4248b390293185c3a2408b962a045a02ac4ed0e5e4024093805480a70d145a4402580a600940458046828f2fd408b408b8e1a1cac2cb91fb032e00c41479147238a47bc39385c100e6088c468808a817b0b5c09e85b108522102051c66d0dda4dba029c7610292451c08b91ab0ca2028c2e083810e5602d4023859b00a6471423a820315760bf40a380bd1569051e348866d0e1617c43a2874916aa185c0218e51028e14347c042038ec205248a38117016a011c2cd885500a72a8c8a3811711ae0e4c02987010dfa2c7453841b7aa5e316a0a4c381235647bc62a865b0b8a17242c880ff15ee4f5a0a2c027144103ae2de829e81470e04018404781d62a5c35a80a30582011a051c0a31532451c08b40a381d62a5c05a866d0d1e009c05d8a1f1136226434388490fda1a4c35c81170c2e051454986ad0c9a512c52e847304960b5452587150b36028a0a2c0b50cda1a3c0758a970176226c42486b90c2e1afc1798693022e20440138a1f0d0e1c24a928a912056103434395412402166c24840eb81d6051454c40eb81d64a0c8e286b5248e43ac483858281d71cac05a86b5151e01048e291ab23de194407585c50b9203fc2a784e508da17c48fd8a9108322a32075c1030b823fcc7f685430a823b247ef89b10056111a05ac4cb02922a640db83a1149617548e28a930d6a435c52e8117016a0bf454880eb000105260a481b789962a5c8778a9909962a5c38480272426287a0a4c4cb028b03d49b78a8d0176226c42983a11496009c50f84ed0b4e161448a840d0baa265c45a8a910e5a1bf495d8a9281eb22243be900f028902eea198027143202ec52c8393071a29a4a288a44817750cc1bb8149017606dc08b40bba8660ddc0a4868f07860bf436980f514ba02ec907843d14c6185c1fc8a5b28ee297a07ad43306ee052429f90730196) (ReplayFast.packedGroup 6 0x3ecc41b8b7280a708d400b85c101fa1b5c316807d02f6003c1138dee8057088c5814017802e138c2e2401f80862e249fe82f0802f08d40bd814f1206065c2c8400f82ee005c11884e309c2033c1438031007a06ac0078c40802f05dc0b8801f013231041a5906902620dc496c8347121e00ac067801708421b5c51e804317123e7c2389075088d005e0a6930b002e033c0d8401f80a61c3400f8ba109da160200fc7390dae138c27080eb003d014e0bb828b01fa033c0a78a3d2a91014657b83888073166c01c85850b8a014c02880390b0a166c27184e10d9a06d448191d280a7014401c85850e1a166c03480570c661ce40d980530c61015e02880390b0a166c02b86d680d3014401c85850b36173c02bc4e309c2007e007870d0cfa463c9ac801f2521003e0d5870d036605dc097812b0182003a028c039228a553c31985850b36003ca0d8758807300e42cd826900ae1f7c280862d273601443a685890b0e044451284e301f101462cd80570fbe05c404380f326261a04a59924b00a203f418680690b9d014607987df05021cb4026805101062d1a079c5010fbe05c427084db087e08942038a2c810f015c2cd862d0a0205c436b826f09b62b2202bc0390b36254402b808722c2310a043c59b01e6166c4a8803900ae30ec0b88c3518462c142cd895102e200e402b8c350b5e09a423a875302b2041461d87250ba61b5c3a685890b0e021c0d48b8516ae561c33d887311350566082859b12a205c401c8057186a30ec3928269098e136c611847508521a5c8b08c430b5e01ec2548617102e45643a69119210a226c2b694d70866154c1b08bc8820b015c01c859b12a2458462180f3184630ec34a8171186a10a4082826908ea16bc2e98bc912a60efc4d08ad1120a226c5ab824b22b23c3c2588bf3016e2c94099830d0516414c0284105807209a423a859b12a205c461a85af098e12a48ac8bc91136268207cc0f9082d015e2cd803904d203cc8b0811302e22a7c5528a9b19522a3402b84750c2e041426392da820b00e4134847522c2044c5528171153616bc34a87250ba619dc3a8859b147a1b5c32b8b5d0ece092c44d915910a212c405b82cb022e1a9c185830d05e20134028874d2792253a079c17109b61a9421689cd2836082c22140578072044c0b88a9b22c22a9454f86df151900e62cd820701e6015c082863b0072172a082c0f3040e161c2c4859b020a1b5ca838b9909c600e408881070b22244c14394fe820b166c079820700ae543c8b085870b1205c404381050d961b145b1859b041206ec1f14105840e166c07980570b9501a682489ad14fe140202bc5870b12166c2e1821b029e1b5c32b810700d2015c021810504550446a83818481e7081c07985870b1206a47cf859b12a213f413a819f02e205640d0873d0e6e18ec1468ba9022222bc124818c8343166c4a884fd04ea16247cf81590b0e021c0b881af146a408485481a100720a142c9807926be49cc0c641a19f3e166c2e5418daa6a30a450a41598b3601842e540f3840e056407989d926161d0c0fe40f382b2166c4a8817120b213f48b08275040e03cc13c85b3078a462c8b085870b121d0c36b95071732138c01c85910b2a244c143941b1f7e1bdc115802f07c903ce8b0859b12a216842cf89d9183e1d0c2d980f282b313f42cd895122c209d40b89059033e081ca5485870b12170c9de818d0dae1fa44bc81590e861cdc2c886f70342536c96f84150b3609e42d9832f05562872103c19f09fa166c4a88171040e1a9c2e285c9139a138c27094af030e506c2c88593087e198c9e7940d0a02065c3a68dfb0c7625a48da82eb0c4e412c19c9534832f171427085c9032e010ca834279a91e2b0a13ac5230195081e2cd85c9033e13f413c94af09b613842cd895102e2458413e874d0c5a18ec4b49293128e06fc1f3905904ea081a13ec27909c613840c3859b032e010ca83859084f3166c2e24275878216845bb42079f56141c7d041b18dae1b3c3408b88833f13f4327859b2836396420d84650b89044e2d185a104d103ce05785890b0a1b5ca83811301e505363538e1b0856053a079c4e30b86067a057c5a90b7e040c2de859b0b0e16242c2856d02e202bc0798aa3155a2a2410384e9035209d2079c0f3015e16fc08185bd0b36161c2c485850ada05c45518aad151213a42d78275152e021c0d4805d117a045c5148ab5016e1a741e18703081e12cc28988290fb903ce05785bf0206458456140af8b7e040c8b085bd0b0e16240b882d1036206a40a680af23262c8c62785b1186502be04388bd08f20a3407993f1015e28d42cc41b18b7e06c20a6c5850b1216f42df81030b36161c2b68171029a081e8b08ac315462ab45148a890e4213a413a8087022e21fc34e95870786092c44d88990fbe1f8488c8abb0966125c05b8207152d09d69c486d70cc22ad20a6c5850b1216f40c685bf020615b40b882d111f2513c0a693890dae2c4c58b8afd1616185c4aa418d90ae49cc1898737031909c608185ca80eb0e945618abf00ea2ab205ac619083902a605a8a5704ea02a452a870912a2294c0139427142d02a6138827504f251f40c880a884f309d413c8a53016a295c1389023149e032c60388970efa40f4526936f149109d62d48a5504ea09e61388393148e2d9428f42758b52)) (q (ReplayFast.packedGroup 6 0x2a82040c17b121a0202067ca8b004e2872064c633015e021a047c7210b5e059a03fd39b083627c403f89ea805302bc0184023811e0422010c02900460474010408f915a0b3200bc08f00f1002e9238017001603ac83681f10afa08d200bc00b01d641b406792468017002c974808f0e5e491c130817104ca08a40fc893f009202a40858971002d002e04784f30e5e491c0b8826501a2002c0b791b90b52080401180bf009202a41d08abe818303c49e78b40813f027c0e68f36813f07940ea8e9e811f491c35a84f3013e03442cd85a90b4e033c80f90eb018203240b784f30b3211fc397808f0091032604f86b501a203ac13240c18d6a032c008825914b62a2c0948268813f13cc06090092046531c32a809f002229b43979541024e25f204fc0c120da402404f941b012a1c3c064832c818303ac13085a70b52166c35a84f3203e43ac0608011002e296c5458269077e2702060c0c101290346811906d00164a2c28d90ce819f002c945823481831cbc11440a784ba007203cc041046901860308b9714c61d841d68bd680c301845eb83a714c50186a2880d70746298a01ac1570069013e01890088027013c1b988b9002605d411a404f819e004c31d808680270cac38780c100f23c8c826817f00c20a1c009873b0e861be45cc804f20d6242417594fb07cd01e6195817900f203940b2407981a20cac39d8079009e1cdc39580a701822e641c4890907ce0bac26d819a81a30cac12940a7865618bc835942504a61cec39b8079014e2e62060d439065611ac27180c109b6170ca22825301b20342072c28b0ce90366153837f27ce0c14086820481a30cac86540c183563c8a053c10125e1022e058808b076250945178a6b077a032c10d808b0162029c1b8804d00062d1456080111515022e04580b184ae0efc41840a7822e28bc1dd8a6a811705ec590808a806b011401a841e81332534065408f916a062c05f408780061d32042c219010a05d406581a31a9102160b78d5d03b636b2041d23b266e0b843408b8c80fb07740ed8dce80d3075c710406583ce07946e5404980ca025410e8b95277a01dc0248f9f0e9a01a4384904725d61d243968c0a80d31edc003856e80cb02545ca93bd00ee161409b85bf0379014e0e1842280930254045403b9f76078c6ff402d978e06e45e6401f81ce537c003c01f038e039c945801f038e039c01685bf0b1a199414e94db0076032c0008091000e0df45a880eb020652c455f403b803e039c01685bf04bd00b615a930115962b74332801f01ce064c81981c70b22506c37486ef080a0c4c01684f302a604b42c48587044208dc029804d037a01242e180f1082e130401d808e8093172c0098090808f464c13a81130d11007e023806500920a7498082b522360e0c1c48af701e207d400f861d0b8a2b2c15a911b0e1e08e41f39509260a4bbc335815080cb011c1184049808e0194024823080cb0ad4857862f17aa0914144949080a30e7c06540498762083c023801f053a0aec33382b5045a536c3328add15964c041bb874d0c0a4f5c30b8289071206040fa8b950c7a1cb4aa788b50df205a499486fb206601242609533016e0234029806503d61f0442985e300d20e84028406981520e9c5d9406580ca02a41d3805680cb014c1d08065073e2ab2032c5b317be2e741b6813d1c51015e5d88bbb0b662b7a028c051073e29a2028c36d1f4d012615a83570b8a4ca41168acb29aa5424024859b00020344a9c83a7152101262e28049237a052c02885b500a71764065405186660194545404984ce0004028804904b636b2028c14b00ca09ac2da85d8808f011c3a682b526020a7411a80ff223601441c1404795ba08d40e780eb27ae1642016d03301621634a0d401f8e562b2c3b84017a02e0962007d3710e91001e31790af000e08fc1224003846a000c00780f12495003e35284db02f6053c10e8a3d21b606c2001c235002e000c0bd814f1206014c2e086d7008601a402b821d008e05c41b5800f041e28f42cc8191003216bc39093cf17d607d414582f30382195c04283370e1e243c0418447005a098c00f814d00fa045a041c4411f6636dc1df813e80fb0f0c1e8958680af05ec10e80470b82053c51e805680d3053c36b867f0d9e4ff4a28808480af2a5c2cc81910ba9014e11a801722c205ec001821d008e17040a78a3d120616a42cc8ac303220492023c17100574bac1684003846a005c07e821b01e2000c0658171046a17048b086d70fd24e24316929300561cfc39c8153044605c40af8b00805716a4aa4913500560e9c8c9402b961a10ec57f4003805608d407e80f1002e170402981330dae1cfc10d81710e72054c316800325264e2406c9161001e015c02380550b6216d42d483a7189d011e0b086171fc611046db815d00d201f404180e5008e09b408d40839efa3f6c7b1826d08ae4ed203ec69708522204708908503c222643b740698b4e3f8c89a811f101e30dc5c3912708520be47be4057802e458402b8a990b520e9c6194057802e05c402b86890b6616a46004057846a03f400b85c10dae1cfc10d81710e72054c316929312f203dc0af8a8f0746536c5a9402b846a03f407880170b82014c09986d70e7e086c0b8873902a618b494991610056015c61780a71849015e02b8b911c32312a02bc3e70b6a) (ReplayFast.packedGroup 6 0x2bb4049859b002629949e6813d07ea0fdc810803906ca2a4c55c86e11156023a009d1e5032608fc37781812aae032c2d980b101664f340f580b7002629745b284790d66299c30c80f880271b7caad8617049a004c4c040b3aaa61a542cd80cb0b660fdc8108039016a2a5412694d70dbe10a4063813d049e186c08a406180220e8402c83a7015247940c9823f0e5a1bbc1c9816d00ba555c065805b21ce226488c85b30e3a06044cb806115624f3409e8695041e0fd43e8810320421b848f48a908163084c09d81e88127555c06585b323ca064c11f871d0762060410a93cd03d6038406f8167042e093203dc5e5119d01765ea823d23ca064c11f872b155e265c55b955701961cb45358d7d07ce2af409e82571582186402e8e9f1db20fd439c8eae80bb2af455b8ac10c324ef45ca863d1db1016e02c801107420e9c0549557072605b45ea823d05622aac340890901dd00461d283a700b20e84054839302da016c515800b14461c84008859b0b4e071c1d58a2101961bfc1e294f680230e9c1d283a100b202a40058a23072605b402d8a2b0376032c1e290e7112e1df40058a23145606ec06585b32612060486a941b005e0044009805d1442287481e811b0166287c197869b0a4e041409e810880230044068805da6de287202dc72b236243c406e4059874e006201ec5d101ed00465138a1d207a004200cc0b10032068485680930471006605881b500b61d94005801900ba08e40dc803d0e5a01640e181170ba601ea02ec00b003202c402d903d00ba08dc0d981010176226c44c884903e208940e684e9019a06040e8919f0252174407940cd8d1e13a443b82910c964b540b187030251017605881b5001640f40e6801900b60ee43b2803d00ba1a9492586ef02521324928901f2042103c0a380af1f5e3ac42a18fac812704048b08093022e016c1e7868107260a5c0d081f10d3a1c8c3b4889b11321f843f6916d01ca070a049c6a702021a045688093281500f602d80cd016206d411b870f007a01be001874306e2161c2e1804b0dad00f6aa7803d204e1d243a385bf0b8618ec0378416819b033426d82310b12137c08040cd80b603341c981b4819b00f40b8801900b602c40dc84750252174433980cd022e01ec8b081a080f711d434d85af0772536444d8f0f03ea2b4470d84c70c2e18b403d81c2819b1d5414b869f076a45844288141034100f6385803c81630e4c02d403d8c9e00f4319918f08ce2e843a383df238e0d0a02dc05b14fa458405880fa80b703d40058019026e1cb416c80b114de10a452c85af03ae03340ce8a792a961b7c5ae88990c2e016c8a28a70819b002c00c872d05b229640588a6f03ae22442a8911114e21614066419d826e00e439682d90162075c1288aed14e904de0058019016229bc11781d712da225c3be80f5026e29e401c8aed0e8e18cc53a4137816204da07ac0b114de002c00c896d112e1df407a80fb826e29e207ac1d7000629b42c2936f14e103360588a6f045e1d243a6872f0c2e220400c40b1a15a29f400580190162032c0ce80cc816342b453e81d70202096c07d80f5043202542e284df02da166c53c8a590162539437e86ff14ea2bcc538425b81f603d411840fb801603d40eb858901f6506ca3e81ad253e172a07ad0ad14fa136c53c81d714da40f407a8a70826f004409b410d821a48b401840bd830a09340c6817702f202f40af42578d4e1a0412b83a10341095e07780a884a300e4327803d019218cc808904b062102f61288699017904de12b813684b303f494a4257874e29b2129cec512223aea124c6d701962a1c19d8a5a81131614a0685bf011101a677f80691dad091e74481e31ba5063e0f1818e839f1d240e78744848b0584192817e847f0cac15e410b916a163408540bf859e02fa023c761008d015e3b0805680eb1d8403a40998ec2026211cc76104b108de3b0897c80b31d8402c422d8ec21d3a115c76112bd08a63b085d8844f1d8416842258ec20b7201fc761007d088e3b087b681431d8405042218ec2558a10fc76115a9082e3b08bbc84131d845e842078ec22c4a0fec761160d07e63b08aee83eb1d8451441f18ec229a20ebc76114f507363b08aa283871d8455d41b98ec22a5a0dac761151106ce3b08abe83631d845dc41a98ec2310a0d2c7611615068e3b08b2283431d84561419f8ec22f7a0cbc761163506363b08b1e83171d8462741858ec231320bfc76117b505ee3b08c5282f31d8461841778ec22e4a0b7c761186505a63b08c1e82cb1d845b641618ec230220afc76118b105763b08b9a82b31d8456f41518ec22ec20a7c761183905363b08afc828b1d845e1413f8ec22e9a09bc76117c904ce3b08b2a82631d845af412f8ec22b32096c76116d104ae3b08b1682531d8455a41278ec230fa092c517272208aa08fc761135102ae3b080aa80ab1a2402a8a988237506c276870f034a204c11d8ae08223514c00b410da10e48b42e741098ec2521459e41058b8e083c4dc876c82031d8448540958ec20254054897d043d03e634790950d71036655580d9155d0096012955d107503de27480f38e06058a031c247146e0edc03140e5864a094434c9082816b1c7c05a40278746009a06cc027144501ae2e585c50fd228f40be806a81af0cd46c98f96819f004406740d1828a))) (q (q (ReplayFast.packedGroup 6 0x1c8c1df90931136214c04c812b034a03bc0cb80270c2e016a077c61900b5009e013803f065601640778bc4804f00fc02c809307ce18bc013812e81df1cb4387811d06561be43568af92896102412e82b88133026401f899700a301440ac408f828a0db409f40178d6a005a01ec08f007900a6014803c81db543c01e40e58d6a514a040c6b5010101ae035803c8193032401e4039807200f2015c02b0079038e4e6803c8007000c01e4087810e00f2057c0af0079038635a823881bf1ad4832406780ce00f206ec1710079025604a803c802b005401e40db86b600f206cd4db00790356216803c81a7189c01e40d1a49600f2066d4110079031e8b0803c818718b401e40bd8d9200f205dc681007901ce31d803c808318e401e402d8e5643c400b400980220024aab80bc802f435c00b85ab022200f200bc0e701761cac01e91ef07ba0f6c1be8117215a064c005801700e601048e2801f277a2e5494d9231036e1714016858d13b502f6069813281770b0401e838105fa000412c82b3252902060be80808173170c0e740b783ca063a050c645014102d6111811e816711f40fb40b18b0a169c4b0839b283624542e2930d0b9203fc81e846525b21392052c1c1126d0256aab821680e70b8c3b8403d8022002c0bf8095007a063403985ab086101ce3b2803d031a004c0d9403d838200f40588430807b07040c287290b660f5401e81772416225c3f9807302c20914059837a80e706142d98729007a05dc905889922320f543b2813d0382029409384e90aaa02d403983e71d69029605c832b007a07045a4903d0e5a02f201ec1850b66070405280b702c200f414a40b7836608440c285b3241a0614052812709d20f542d9813d0e52226444e91190f8615540f68425016e02d43598198816b1d940c28179016a10a40af40a581721c3c0c2813d038213b404a88b503661cb4108815f04561f140c091e5025a053c2c285a7207a029448a8299078e05e45ec84291aa902e60c281b1242a16cc3f68294816b05e421891ed113244643a98185027a16c4394872d016a049c05c8555084a40fc0bd83a903620cac5a440b982f210c48f688990fda061427388b5242a06c205ac72d030a04f40bc85b103821ca427e84e901721554212903f0c2a05ec2e88703016902e60c6818502f216c409384e9049a04f4394824b0176057c05c817b018610c41ea91ed0d36226428c87ed0ada0d9c1b58ada818702e40bd8185031a093409e812709d205e42d8824b0176057c86b930e8173063412683bd030a049c0bc87030ba20634126813d09d216c412580bb02be02d439480b921fe1fac43c8753235610c205dc4290d2e0bea05cc24d064206c4387831f017610c482790b90e1e1cac0a9818d030a05e42d8824d027a05dc06a80b91b9902ee126832103621c3c125818d030a05e409384e9027a1ca48f6869b113214643f6856d06ce1cb41b58748816b06342d884e9049a04f4394865d0d5a1aa4110843124160f5c05c8753112e227443c87c3063e07bc0c0838a807b06341268127030a02d40bc85b1007902d60c6824d07920ddc0c2813d215a10c42d9807307ca3ad201ec7ed23b2092c88c813d0e5213a4063803d0aaa057c0bd84250c2502ce0c68183036502c6856872b0ee2471435880bc812b05841c881b2811709ec09e81f0809f15f402740898b62062a03dc013003101de301921f026901d65b3800680e735f4472901e80df02c412940479f7e38840f08ed68087044c02381690b3e06a201ac2890549008e2df817d006a010c01193bd00ee02240de8018804700d402180230b7e05f410d80951226505c08340438af62e5401bc227003100d60118037003d008e2df85c302fa00d4143873b0e8615f42c28587009a022402181bf00ee03c436b806f215a0e048a382b700e62a5406d802280e7451c8e28775017a0ddc089814b12b101be2e187430b0e010c01a828702fa01dc2be80890b7e1b5c0de8075013d014e116816e806b002c2e187430b0e010c36b873b006a02242df817d00e6014c037807b01b2047c06e8371116a0f6403b851d082e092203dd175009101be029808902fa16ac9de917506e9014e00c80c303fd00d601a803781fa0a2c02640358b8600d403d86d6806b01bc16080890b86014c0458f4b1cce000413980371f6e03b43a0873b0e860d7c3048fc11d6e11640228157006a0e741814053a3de02242df85c302fa02840248b95277a2794080807706ee0cac39d87430b0a1414029814b09e2134a037d1ef011216fc2e1817d171202cc0508049172a4ef403b874300de141412680010976038c1ea86c281672e242df808b00023ef401c80da811747bc04540b18e3612342428d56813f00440fa409380b2068a047c0391ff501ee3a1800280c30184008814d0346081c3868585099625b44c1889b032e212439681490645018600881fc807700ec759405d813e090202cd1610016451c8e290ad040e087c0fe8197031a0e0408682350466069402c812b0c32556c42c884b00b743040a64059a38a1cac85682550e1618d494982c9039e010c011401380160282008c05907420e9c1c980a902da00448f28bd5132e555c0c081930762032c11f86ef0e3a1cac02e805b21ce226c44c8897113a214c88888490fda44643be87c300f61cb41f380610ce2) (ReplayFast.packedGroup 6 0x42004c00f018e001c00580090b26165437486ef017201aa005c00f000e00040138005277a2e549e7800b01fe170c9f589470072021c0c3803b12d2164406986630023036405a400b801600040038027001e031c03585c52012012402a803c801700040038005279e009c007800b17d600e4069803a801f003c0028007002600440058beb00024f3c01383e50019004e008800f02310046003800f001600140008027005a004ca6f80b1281a07cc00880528027003c01680070002033c07083a1003e02a2007c00b038e00da006c0470c42380c0f18eb6800f002c0038079018d001e0068007002600ac0048019164a003c07580930b29003e003800e8027001c0068001000a066c007c231015e172a003c00d0002003c002925d20b6066c1188013000e033c006800f000a00040cd823124ba009c2e5937b04e2014c47c40138002025c0cd905b24ba1d7c00c946717de02ac05f810f0e6e03a2007c0130012039c00c400d801e01e4006400f818e0036006800f004d003600680090409003e048800d801a00040078231002a27cc050810301c200a200ac00f046205cc019800c801f0034075810717961722006cd7d00090026009804c800311e48568001009e00542c48587001e0034002947d203e080400980eb0dd21bbc0d6801928f21adc1218008801f005400080af01d9003600b800f002a161c00680eb09ba40840d58a34801b11e4000804f002a16249c1801b004e003c0068123182d006e0c88036801b000423c804f002a16249c18017207a2ca4856801b03220cac00689e3109e0314161401b803200dc03183e50049005e00a801b015e000408180170b1211e402780ab0322485c013800f215a007460b8057011500760558191236e06bc00682a3109e0b841c1400d804e0f9c9f8800c803700042e58017815606440c98195001e00542c480eb283640840368a350036049400e400f802a161c2c4801701560084075800f00c1008623c8001009e005439e87370b12005c05581911752009c2e5858d16a20df402e401788f2005439e8737004240f45948001009e42b400b85cb0b1a22d403d8bef28ce06b200bc01501d601c481086f7105900560008234801f13740c482830069000685680010032004c002802f001e03ac26c84dd030e4082007d0ad000202ac00c8013000a519c3af8479001e03c404b89eb017e2e549b8400f800242b4005801900260014a33855f097a1aac05640018002064410692fb28fa07ec37486ef01d616fc01f40018016001401793bd172a000406a8045010e030c82a8015016900060078005277a2e545f580eb032a064c011800101ca037c4a7804312de016400b80650241008e17980050022537c0c08027041e42b417f800702ca04249e68130801f00140178011207a537ca0684792836408481193d301c61ba4377807f001e02e4028802300de023c018402f8afa16fca0d804a801f0014017903d0016012ca068b95277a0cac8568479001e016c1b9804318b60f9c01184bd26e2042a02dc32b0e1e22c494f89e5174a02041a985eb0e99005623c806701a2034c04380bd002a22c2007c70f06a61d243a6800f04761cb461c80d480a304e492380570156022c0138051041a072497d947d040207ec07585bf0daa240a011c0230b89015e02d8139248e42b40098027000a08441cf805702a202940ae405ba15a004c09c924700b60e7c02b405b80ea0012028c369009b064400c404b8b8605f494f81ac808b02ec0334043909e03ac1019020802f005c0138011033e010c2d9800b0411010e01381f104223cdc0f8839107460e7c1058109003e057200bc011018e005c105839103e100c66fd853501ae09a2006c05100b500160138031001a012c0ed81df008a023475b800d004e012c0ed8031277a010c07580452542023447080f1043a02144f285bf172a020c0008ecf1c623b247578277000a017c75e4045804e003402581db03ba026c6e7404380624ef45ca8027001a012c022804300fa251c47a4043808a012c01880272a6e31542c9947d012a1ba4377804312ce1de2025c0310132012c013800d1dae07647df404b8096003401893bd009a4a8407888e113ca020c10e8085034e01a400082af00ee027c19b8007015501a672e83f31ca501360348026809700c49de8b95004e3fe42e18023009a15f402580f101121cdc39e896700d1022629d80cc801b3bfc00680270136091a029c053045a022204dc0310133002c917400d80624ef495080f1011a23844f2821d02aa05f402280eb0132003202fd53710190036013805f0136020c006409b804e3a2402f8eed06ba0f9c1728ee6813300b408c4045814600c2006cef700023a246b08eed1dea38dc2a18045028609dc0064095a8fa015202fc8a51ddd00c604a805f004e00c40e2859320da239204ac05f004e071400591d480bf002c02f815b004d017e02f91d50461017e075805e80a3014405b8dc103a63a3a02dc05b0395024e04d84b527cd01d6a9d94df03e501969508074803f007c4a78f9f02ea22e2030d41b005d016e38988b680b3415421c80a6807700ec0328e1d03c23b42028c0b703aa079c6dd404982fa012201fc16b0e89009e00880270452032a013c0cb004e00fc04a83a3025d009e0288059007e0cac01382e9207a0182013c09303f2)) (q (ReplayFast.packedGroup 1 0x6fc013800501822fac00580d30019002e0078007001216fc043804101ba0004061844500e606fc002858f0162032489a80b30156027406d800529be) (ReplayFast.packedGroup 0 0x38001001e00242df80dd0006021c9eb804100e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28864 : (runProg 6 (evenMask 217) (s28864,get4 s28864 0) p28864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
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
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s28864 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z745,(R Z4737 u78 78),Z745,Z745⟩,⟨(R u65 Z1689 65),Z5576,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z7006 u111 111),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z171 68),Z3854,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R (R Z4839 u78 78) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,Z6042,Z1928,Z1928⟩,⟨(R u117 Z2783 117),Z7176,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4122,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1202 32),Z5003,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2141,Z6474,Z2141,Z2141⟩,⟨(R u57 Z2953 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z599,Z4406,Z599,Z599⟩,⟨Z1490,Z5264,Z1490,Z1490⟩,⟨(R u124 Z2276 124),Z6821,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3339,Z7673,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4758 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u102 102),Z5713,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2679,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z225,Z3966,Z225,Z225⟩,⟨(R u117 Z1062 117),(R Z4864 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,Z6118,Z1984,Z1984⟩,⟨(R u117 Z2833 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,Z4186,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5053,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,(R Z6662 u111 111),Z2171,Z2171⟩,⟨(R u57 Z3011 57),(R (R Z7467 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z657,Z4520,Z657,Z657⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5339,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2367,(R Z6866 u111 111),Z2367,Z2367⟩,⟨Z3390,(R (R Z7726 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3750,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,(R Z4782 u78 78),Z911,Z911⟩,⟨Z1814,Z5785,Z1814,Z1814⟩,⟨(R u53 Z2722 53),Z7074,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z309,(R (R Z4004 u78 78) u102 102),Z309,Z309⟩,⟨Z1129,(R Z4900 u78 78),Z1129,Z1129⟩,⟨(R Z2027 u111 111),Z6234,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2891,Z7274,Z2891,Z2891⟩⟩,⟨⟨Z515,(R Z4254 u91 91),Z515,Z515⟩,⟨Z1312,Z5110,Z1312,Z1312⟩,⟨Z2194,Z6739,Z2194,Z2194⟩,⟨(R u124 Z3094 124),(R Z7509 u111 111),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z705,Z4586,Z705,Z705⟩,⟨(R u32 Z1561 32),(R (R Z5450 u91 91) u102 102),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 Z2495 112),Z6908,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3464,(R (R Z7796 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z966,(R (R Z4804 u78 78) u91 91),Z966,Z966⟩,⟨(R u68 Z1853 68),Z5958,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z7137,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4048 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1163,(R Z4952 u91 91),Z1163,Z1163⟩,⟨(R u112 Z2073 112),Z6378,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2928 57),(R Z7304 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4325 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1358,Z5181,Z1358,Z1358⟩,⟨(R Z2236 u111 111),(R (R Z6778 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z7611 u64 64) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩,⟨⟨Z722,Z4701,Z722,Z722⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5527 u102 102),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2581,Z6942,Z2581,Z2581⟩,⟨Z3540,Z7823,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z755 u111 111),(R Z4742 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1700 65),Z5582,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z7013 u111 111),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z176 1),Z3873,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),(R (R Z4847 u78 78) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,Z6058,Z1939,Z1939⟩,⟨(R Z2805 u102 102),(R (R Z7187 u64 64) u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z392 1),Z4134,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,Z5011,Z1212,Z1212⟩,⟨Z2149,(R (R Z6491 u64 64) u128 128),Z2149,Z2149⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7428,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z637,Z4415,Z637,Z637⟩,⟨(R (R Z1498 u94 94) u125 125),Z5281,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R (R Z6828 u64 64) u128 128),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3353,(R (R Z7681 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z4766 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z5723,Z1782,Z1782⟩,⟨(R u124 Z2694 124),Z7042,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z250,(R Z3980 u78 78),Z250,Z250⟩,⟨Z1076,(R Z4871 u78 78),Z1076,Z1076⟩,⟨Z1998,(R (R Z6166 u64 64) u128 128),Z1998,Z1998⟩,⟨(R u117 Z2843 117),(R Z7235 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z464,Z4198,Z464,Z464⟩,⟨(R u57 Z1251 57),Z5063,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2178,(R Z6678 u111 111),Z2178,Z2178⟩,⟨(R u57 Z3015 57),(R Z7476 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z661,Z4546,Z661,Z661⟩,⟨(R u30 Z1517 30),Z5369,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u112 (R u109 Z2377 109) 112),(R Z6878 u111 111),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3417,(R (R Z7732 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3757,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z916,(R (R Z4787 u78 78) u102 102),Z916,Z916⟩,⟨(R u4 Z1822 4),Z5809,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z7084,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z322,(R Z4010 u78 78),Z322,Z322⟩,⟨Z1135,Z4915,Z1135,Z1135⟩,⟨Z2031,Z6306,Z2031,Z2031⟩,⟨Z2898,(R (R Z7282 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z532,Z4274,Z532,Z532⟩,⟨Z1329,(R Z5127 u102 102),Z1329,Z1329⟩,⟨Z2207,(R (R Z6747 u64 64) u128 128),Z2207,Z2207⟩,⟨(R (R u124 Z3101 124) u128 128),Z7533,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z709,Z4608,Z709,Z709⟩,⟨Z1565,(R Z5471 u91 91),Z1565,Z1565⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6912,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3470,(R Z7805 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3823,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z970,(R (R Z4811 u78 78) u91 91),Z970,Z970⟩,⟨(R u68 Z1860 68),Z5974,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z7146,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4076 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1177,(R Z4957 u91 91),Z1177,Z1177⟩,⟨(R u57 Z2086 57),Z6406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z7340 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4353 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,Z5188,Z1367,Z1367⟩,⟨(R Z2240 u111 111),Z6786,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3233 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z728,Z4713,Z728,Z728⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5537,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2598,(R (R Z6958 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3568,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z761 32),(R Z4749 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1734,(R Z5661 u102 102),Z1734,Z1734⟩,⟨Z2661,(R Z7019 u111 111),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z206 65),Z3877,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1023,(R Z4853 u78 78),Z1023,Z1023⟩,⟨Z1946,Z6078,Z1946,Z1946⟩,⟨(R u53 Z2809 53),Z7194,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4154,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,Z5025,Z1224,Z1224⟩,⟨Z2154,(R (R Z6530 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u121 Z2977 121),Z7442,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4480 u102 102),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5306,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6833,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3372,(R (R Z7704 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨Z885,(R Z4770 u78 78),Z885,Z885⟩,⟨Z1796,Z5748,Z1796,Z1796⟩,⟨(R u124 Z2701 124),(R (R Z7052 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z3986 u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u30 Z1093 30),(R Z4889 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2003,Z6198,Z2003,Z2003⟩,⟨(R u117 Z2847 117),Z7257,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z488 u78 78),Z4230,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1279 121),Z5082,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2182,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2182,Z2182⟩,⟨(R u121 Z3036 121),(R (R Z7482 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z665,Z4554,Z665,Z665⟩,⟨Z1553,Z5388,Z1553,Z1553⟩,⟨Z2419,Z6884,Z2419,Z2419⟩,⟨Z3425,(R (R Z7775 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z935,(R Z4794 u78 78),Z935,Z935⟩,⟨(R u4 Z1831 4),Z5856,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z7112,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z329,(R Z4029 u78 78),Z329,Z329⟩,⟨Z1151,Z4926,Z1151,Z1151⟩,⟨(R Z2052 u48 48),Z6330,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2907 u128 128),(R Z7287 u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z544 u91 91),Z4294,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1337 u94 94),(R Z5136 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2213,Z6755,Z2213,Z2213⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7554 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z713,Z4620,Z713,Z713⟩,⟨Z1570,(R Z5479 u91 91),Z1570,Z1570⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6917,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,(R Z7812 u111 111),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z980 4),(R Z4816 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1865,Z5994,Z1865,Z1865⟩,⟨(R u53 Z2758 53),(R Z7155 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4088,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1181,(R Z4965 u91 91),Z1181,Z1181⟩,⟨(R u121 Z2119 121),Z6425,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2938 121),(R Z7380 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4361 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1435 124),(R Z5208 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2264 u48 48),(R Z6790 u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7652,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z732,Z4720,Z732,Z732⟩,⟨(R u32 Z1614 32),Z5547,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2607,Z6975,Z2607,Z2607⟩,⟨Z3579,(R (R Z7839 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 Z791 112),(R (R Z4753 u78 78) u91 91),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1752,(R Z5676 u102 102),Z1752,Z1752⟩,⟨Z2667,(R Z7028 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1053 117),(R Z4858 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1950,(R (R Z6098 u64 64) u128 128),Z1950,Z1950⟩,⟨(R u53 Z2819 53),Z7198,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4174,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u96 96),Z5046,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2161,Z6634,Z2161,Z2161⟩,⟨(R u121 Z2981 121),(R (R Z7460 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z653,(R Z4508 u102 102),Z653,Z653⟩,⟨(R u30 Z1509 30),(R Z5323 u91 91),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z6855 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3382,Z7710,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3727,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z895,(R Z4775 u78 78),Z895,Z895⟩,⟨Z1803,Z5778,Z1803,Z1803⟩,⟨(R u124 Z2709 124),Z7068,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z301,(R Z3994 u78 78),Z301,Z301⟩,⟨Z1125,(R Z4894 u78 78),Z1125,Z1125⟩,⟨Z2010,Z6218,Z2010,Z2010⟩,⟨(R Z2880 u64 64),Z7266,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z493,Z4246,Z493,Z493⟩,⟨(R u30 Z1299 30),(R Z5096 u91 91),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2186,Z6725,Z2186,Z2186⟩,⟨(R u124 Z3087 124),(R (R Z7488 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u30 Z669 30),Z4574,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u32 Z1557 32),Z5413,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z6900 u64 64) u128 128),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3441,(R (R Z7790 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3786,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z947,(R (R Z4799 u78 78) u91 91),Z947,Z947⟩,⟨(R u4 Z1837 4),Z5864,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),Z7123,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,(R Z4041 u78 78),Z334,Z334⟩,⟨Z1156,(R Z4937 u91 91),Z1156,Z1156⟩,⟨(R u112 Z2061 112),(R (R Z6346 u64 64) u128 128),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2911 u128 128),(R (R Z7292 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4308,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1346,Z5156,Z1346,Z1346⟩,⟨Z2224,Z6760,Z2224,Z2224⟩,⟨(R u30 Z3177 30),(R (R Z7577 u64 64) u128 128),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨Z717,Z4685,Z717,Z717⟩,⟨Z1593,(R Z5499 u91 91),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6937,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,Z7819,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z989 4),(R Z4822 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6022,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2762 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4113,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1187 32),(R Z4992 u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7392 u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z587 68),Z4377,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1450 30),(R Z5221 u91 91),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u124 Z2271 124),Z6801,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7666 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z737,(R Z4733 u78 78),Z737,Z737⟩,⟨(R u32 Z1623 32),Z5557,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2611,Z6986,Z2611,Z2611⟩,⟨Z3620,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z748,(R (R Z4739 u78 78) u102 102),Z748,Z748⟩,⟨(R u65 Z1692 65),Z5577,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R (R Z7008 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z172 68),Z3861,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),(R (R Z4840 u78 78) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1929,Z6046,Z1929,Z1929⟩,⟨(R u117 Z2784 117),Z7182,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z384,Z4124,Z384,Z384⟩,⟨Z1205,Z5007,Z1205,Z1205⟩,⟨Z2143,(R Z6481 u111 111),Z2143,Z2143⟩,⟨(R u57 Z2954 57),Z7400,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z602,Z4408,Z602,Z602⟩,⟨(R (R Z1495 u94 94) u125 125),Z5266,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u124 Z2278 124),Z6823,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3341,Z7674,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4759 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u102 102),Z5715,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2690 u60 60),(R (R Z7036 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z228,(R Z3976 u78 78),Z228,Z228⟩,⟨(R u117 Z1064 117),(R Z4866 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1986,Z6126,Z1986,Z1986⟩,⟨(R u117 Z2834 117),Z7230,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨(R u57 Z1242 57),Z5056,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2173,Z6666,Z2173,Z2173⟩,⟨(R u57 Z3012 57),Z7468,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u30 Z658 30),Z4538,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5354 u102 102),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2368,(R Z6871 u111 111),Z2368,Z2368⟩,⟨Z3412,Z7728,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3753,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z913,(R Z4783 u78 78),Z913,Z913⟩,⟨Z1815,Z5788,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7078,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z316,(R Z4005 u78 78),Z316,Z316⟩,⟨Z1130,(R Z4903 u78 78),Z1130,Z1130⟩,⟨(R Z2028 u111 111),Z6270,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2892,(R Z7275 u111 111),Z2892,Z2892⟩⟩,⟨⟨Z517,Z4258,Z517,Z517⟩,⟨Z1316,Z5111,Z1316,Z1316⟩,⟨Z2196,Z6742,Z2196,Z2196⟩,⟨(R u124 Z3098 124),(R (R Z7511 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z706,Z4588,Z706,Z706⟩,⟨(R u32 Z1562 32),(R (R Z5452 u91 91) u102 102),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2498 112),Z6909,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3465,Z7797,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3801,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z967 u91 91),(R (R Z4807 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1854 68),Z5962,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z7139,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4056,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1165,(R (R Z4954 u91 91) u102 102),Z1165,Z1165⟩,⟨(R u112 Z2076 112),Z6394,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2929 57),Z7305,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4330 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1363,Z5182,Z1363,Z1363⟩,⟨(R Z2237 u111 111),Z6781,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3209 u94 94) u125 125),(R Z7615 u111 111),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨Z723,Z4702,Z723,Z723⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5528 u102 102),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2582,(R Z6943 u111 111),Z2582,Z2582⟩,⟨Z3543,(R Z7824 u111 111),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z756 u111 111),(R Z4745 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1706,Z5583,Z1706,Z1706⟩,⟨Z2658,(R (R Z7015 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1013 68),(R (R Z4848 u78 78) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1940,Z6066,Z1940,Z1940⟩,⟨Z2806,Z7190,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),(R Z4142 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1215,Z5019,Z1215,Z1215⟩,⟨Z2150,Z6498,Z2150,Z2150⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7431 u111 111),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u109 Z638 109),Z4416,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1499 u125 125),Z5301,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2326 109),Z6830,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3355,(R (R Z7684 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R Z4767 u78 78),Z859,Z859⟩,⟨Z1787,Z5738,Z1787,Z1787⟩,⟨Z2696,Z7044,Z2696,Z2696⟩⟩,⟨⟨Z251,(R Z3982 u78 78),Z251,Z251⟩,⟨(R u30 Z1087 30),(R Z4872 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2000,Z6170,Z2000,Z2000⟩,⟨(R u117 Z2844 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z476,(R Z4206 u102 102),Z476,Z476⟩,⟨(R u121 Z1268 121),Z5071,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2179,Z6682,Z2179,Z2179⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7477,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u30 Z662 30),Z4548,(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u30 Z1518 30),Z5378,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u109 Z2380 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3420,Z7769,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z917,(R Z4788 u78 78),Z917,Z917⟩,⟨(R u4 Z1825 4),Z5810,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z7087,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z323,(R Z4013 u78 78),Z323,Z323⟩,⟨Z1141,Z4917,Z1141,Z1141⟩,⟨Z2033,Z6314,Z2033,Z2033⟩,⟨Z2901,Z7283,Z2901,Z2901⟩⟩,⟨⟨(R Z540 u91 91),Z4275,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1330,(R Z5128 u102 102),Z1330,Z1330⟩,⟨Z2208,Z6749,Z2208,Z2208⟩,⟨(R u124 Z3102 124),(R (R Z7538 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z710,Z4613,Z710,Z710⟩,⟨Z1566,(R Z5472 u91 91),Z1566,Z1566⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z6913,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3471,Z7806,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z973 4),(R (R Z4812 u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z5978,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),Z7148,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4077,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1178,(R Z4960 u91 91),Z1178,Z1178⟩,⟨(R u121 Z2112 121),Z6414,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2934 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z569,(R Z4354 u91 91),Z569,Z569⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨(R Z2241 u111 111),Z6787,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3234 u64 64),(R (R (R Z7631 u64 64) u111 111) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z729,Z4714,Z729,Z729⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5538,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2599,Z6965,Z2599,Z2599⟩,⟨Z3574,(R Z7834 u111 111),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z764 32),(R Z4750 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1735,(R Z5663 u102 102),Z1735,Z1735⟩,⟨Z2663,(R (R Z7021 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1027 53),(R Z4854 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1947,Z6082,Z1947,Z1947⟩,⟨(R u53 Z2810 53),Z7195,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4166,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),Z5027,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2157,Z6578,Z2157,Z2157⟩,⟨(R u121 Z2978 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4500 u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5308,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6835,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3373,Z7706,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3722,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z887,(R (R Z4772 u78 78) u102 102),Z887,Z887⟩,⟨Z1797,Z5752,Z1797,Z1797⟩,⟨(R u124 Z2703 124),Z7059,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z3988 u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1114,(R Z4890 u78 78),Z1114,Z1114⟩,⟨Z2004,Z6206,Z2004,Z2004⟩,⟨(R u117 Z2848 117),Z7261,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z490,Z4238,Z490,Z490⟩,⟨(R u121 Z1280 121),Z5084,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,(R (R Z6710 u64 64) u128 128),Z2183,Z2183⟩,⟨(R u121 Z3037 121),(R Z7483 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4556,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u32 Z1554 32),Z5406,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2420,Z6886,Z2420,Z2420⟩,⟨Z3427,(R Z7779 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3780,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z938,(R Z4795 u78 78),Z938,Z938⟩,⟨(R u4 Z1833 4),Z5858,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R Z7115 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z330,(R Z4032 u78 78),Z330,Z330⟩,⟨Z1153,Z4933,Z1153,Z1153⟩,⟨Z2053,Z6334,Z2053,Z2053⟩,⟨Z2908,(R (R Z7289 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z545 u91 91),Z4298,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1338,Z5139,Z1338,Z1338⟩,⟨Z2214,Z6756,Z2214,Z2214⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7563 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z714,Z4674,Z714,Z714⟩,⟨Z1571,(R Z5494 u91 91),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6931 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R (R Z7814 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z982 4),(R Z4817 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z7160 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4104,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,Z4975,Z1182,Z1182⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6426,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2942 121),(R Z7385 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4362 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1436 124),(R Z5217 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z6792 u64 64) u128 128),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7659 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z733,Z4729,Z733,Z733⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5549,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2608,Z6976,Z2608,Z2608⟩,⟨Z3591,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 Z793 112),(R Z4754 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1760 u102 102),(R Z5678 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2669,(R (R Z7030 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1056 117),(R Z4859 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z6106,Z1977,Z1977⟩,⟨(R u53 Z2820 53),(R Z7199 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4181,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1233 u96 96),Z5049,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2162,(R Z6642 u111 111),Z2162,Z2162⟩,⟨(R u121 Z2982 121),Z7461,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z654,(R Z4510 u102 102),Z654,Z654⟩,⟨(R u30 Z1510 30),(R Z5325 u91 91),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2348,Z6859,Z2348,Z2348⟩,⟨Z3384,(R (R Z7711 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3729,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z899,(R Z4778 u78 78),Z899,Z899⟩,⟨Z1805,Z5781,Z1805,Z1805⟩,⟨(R u124 Z2710 124),Z7070,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z302,(R Z3996 u78 78),Z302,Z302⟩,⟨(R Z1126 u94 94),(R Z4896 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2024 u111 111),(R Z6221 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2881 u64 64),Z7268,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z500,Z4248,Z500,Z500⟩,⟨(R u30 Z1300 30),(R Z5098 u91 91),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2187,Z6732,Z2187,Z2187⟩,⟨(R u124 Z3088 124),(R (R Z7500 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z670,Z4576,Z670,Z670⟩,⟨(R u32 Z1558 32),Z5417,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2426 u48 48),Z6902,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3443,(R Z7791 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3787,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z950,(R (R (R Z4801 u78 78) u91 91) u102 102),Z950,Z950⟩,⟨(R u4 Z1838 4),Z5868,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),Z7124,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4042 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1158,(R Z4940 u102 102),Z1158,Z1158⟩,⟨(R u112 Z2064 112),Z6350,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2917 57),Z7295,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4310,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1347,Z5159,Z1347,Z1347⟩,⟨Z2225,(R Z6761 u111 111),Z2225,Z2225⟩,⟨(R Z3179 u64 64),Z7586,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z718,Z4686,Z718,Z718⟩,⟨Z1594,(R Z5504 u91 91),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6938,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3536,(R Z7820 u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z990 4),(R Z4824 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4116,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1190 32),(R Z4993 u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6450,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2946,(R (R Z7394 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),Z4382,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,Z5233,Z1473,Z1473⟩,⟨(R u112 Z2273 112),(R Z6803 u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3325,Z7667,Z3325,Z3325⟩⟩,⟨⟨Z739,(R Z4734 u78 78),Z739,Z739⟩,⟨(R (R u32 Z1631 32) u64 64),Z5572,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2613,(R Z6989 u111 111),Z2613,Z2613⟩,⟨Z3633,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z753 u111 111),(R Z4740 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1694 65),Z5579,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z7009,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R (R Z4843 u78 78) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,Z6050,Z1935,Z1935⟩,⟨(R u117 Z2786 117),(R Z7185 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z387,Z4126,Z387,Z387⟩,⟨Z1209,Z5008,Z1209,Z1209⟩,⟨Z2145,(R (R Z6489 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u57 Z2955 57),Z7412,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z620,Z4413,Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z5275,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6825,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3351,(R Z7675 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z4762 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5720,Z1765,Z1765⟩,⟨(R Z2692 u60 60),Z7038,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z248,(R Z3977 u78 78),Z248,Z248⟩,⟨(R u117 Z1067 117),(R Z4867 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1992,Z6138,Z1992,Z1992⟩,⟨(R u117 Z2835 117),Z7232,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z461,Z4190,Z461,Z461⟩,⟨(R u57 Z1248 57),(R Z5061 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2175,(R (R Z6670 u64 64) u128 128),Z2175,Z2175⟩,⟨(R u57 Z3013 57),(R Z7471 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z659,Z4540,Z659,Z659⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5359 u102 102),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R (R Z2370 u45 45) u48 48),(R (R Z6873 u64 64) u128 128),(R (R Z2370 u45 45) u48 48),(R (R Z2370 u45 45) u48 48)⟩,⟨Z3413,(R (R Z7729 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3754,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z914,(R (R Z4784 u78 78) u91 91),Z914,Z914⟩,⟨Z1816,Z5802,Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R Z7079 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z317,(R Z4008 u78 78),Z317,Z317⟩,⟨Z1132,Z4904,Z1132,Z1132⟩,⟨(R Z2029 u111 111),Z6298,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2895,Z7279,Z2895,Z2895⟩⟩,⟨⟨Z523,(R Z4266 u102 102),Z523,Z523⟩,⟨Z1317,Z5113,Z1317,Z1317⟩,⟨Z2198,Z6744,Z2198,Z2198⟩,⟨(R (R u124 Z3099 124) u128 128),Z7514,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z707,Z4604,Z707,Z707⟩,⟨(R u32 Z1563 32),(R Z5460 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z6910,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,⟨Z3467,(R Z7800 u111 111),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z968 u91 91),(R (R Z4808 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1857 68),Z5966,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7142 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z346 4),Z4058,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,(R Z4955 u91 91),Z1172,Z1172⟩,⟨(R Z2079 u102 102),(R (R Z6398 u64 64) u128 128),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2930 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4346 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1364,Z5185,Z1364,Z1364⟩,⟨(R Z2238 u111 111),Z6784,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3211,(R (R Z7617 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z724,Z4706,Z724,Z724⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5530 u102 102),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2583,(R (R Z6945 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3550,(R Z7827 u111 111),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z757 u111 111),(R Z4746 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨Z2659,Z7017,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z186 1),Z3875,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1015 68),(R Z4849 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,Z6074,Z1942,Z1942⟩,⟨(R u53 Z2807 53),Z7191,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4146,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1218,Z5020,Z1218,Z1218⟩,⟨Z2151,Z6502,Z2151,Z2151⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7433 u64 64) u128 128),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z639,Z4418,Z639,Z639⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5302,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u109 Z2328 109),Z6831,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z4768 u78 78),Z864,Z864⟩,⟨Z1789,Z5743,Z1789,Z1789⟩,⟨(R u124 Z2697 124),Z7049,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z254,(R Z3984 u78 78),Z254,Z254⟩,⟨Z1088,(R Z4874 u78 78),Z1088,Z1088⟩,⟨Z2001,Z6174,Z2001,Z2001⟩,⟨(R u117 Z2845 117),(R Z7245 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z482,Z4214,Z482,Z482⟩,⟨(R u121 Z1270 121),Z5072,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,(R (R Z6686 u64 64) u128 128),Z2180,Z2180⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7478 u64 64) u128 128),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z663,Z4549,Z663,Z663⟩,⟨(R u30 Z1519 30),Z5381,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u112 Z2386 112),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3422,Z7771,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z924,(R Z4789 u78 78),Z924,Z924⟩,⟨(R u4 Z1827 4),Z5812,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z7090,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z327,(R Z4016 u78 78),Z327,Z327⟩,⟨Z1143,Z4919,Z1143,Z1143⟩,⟨Z2034,Z6322,Z2034,Z2034⟩,⟨Z2904,(R Z7284 u111 111),Z2904,Z2904⟩⟩,⟨⟨Z541,Z4290,Z541,Z541⟩,⟨(R Z1335 u94 94),(R Z5129 u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2210,Z6750,Z2210,Z2210⟩,⟨(R (R u124 Z3103 124) u128 128),Z7540,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z711,Z4614,Z711,Z711⟩,⟨Z1567,(R Z5476 u91 91),Z1567,Z1567⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),(R Z6914 u111 111),(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3472,(R (R Z7807 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z976 4),(R (R Z4814 u78 78) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z5982,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4080,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1179,(R Z4962 u91 91),Z1179,Z1179⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6418,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2936 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4355 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1395 32),Z5192,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2242,Z6788,Z2242,Z2242⟩,⟨(R Z3235 u64 64),Z7641,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z730,Z4716,Z730,Z730⟩,⟨(R u32 Z1611 32),Z5540,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2602,(R Z6968 u111 111),Z2602,Z2602⟩,⟨Z3575,(R (R Z7836 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z766 32),(R Z4751 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1736,(R Z5670 u102 102),Z1736,Z1736⟩,⟨Z2665,Z7023,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1032 53),(R Z4855 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1948,(R Z6090 u111 111),Z1948,Z1948⟩,⟨(R u53 Z2817 53),Z7196,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4168,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1230 u96 96),Z5042,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2159,(R (R Z6598 u64 64) u128 128),Z2159,Z2159⟩,⟨(R u121 Z2979 121),Z7457,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4505 u102 102),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u30 Z1506 30),Z5309,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6848,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3375,Z7707,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3725,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z888,(R Z4773 u78 78),Z888,Z888⟩,⟨Z1799,Z5759,Z1799,Z1799⟩,⟨(R u124 Z2706 124),(R Z7065 u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z3990 u78 78) u91 91),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R Z1123 u94 94),(R Z4892 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2007,Z6210,Z2007,Z2007⟩,⟨Z2859,(R Z7262 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R Z491 u78 78),Z4240,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1282 u91 91),Z5086,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2184,Z6713,Z2184,Z2184⟩,⟨(R u121 Z3039 121),(R Z7486 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z667,Z4567,Z667,Z667⟩,⟨(R u32 Z1555 32),Z5408,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2421,Z6895,Z2421,Z2421⟩,⟨Z3430,(R Z7784 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3782,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z940,(R Z4797 u78 78),Z940,Z940⟩,⟨(R u4 Z1834 4),Z5859,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z332,(R Z4033 u78 78),Z332,Z332⟩,⟨Z1154,Z4935,Z1154,Z1154⟩,⟨(R Z2055 u48 48),(R Z6338 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2909 u128 128),(R Z7290 u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z546,Z4305,Z546,Z546⟩,⟨(R Z1339 u94 94),Z5146,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2215,Z6757,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7567,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨Z1572,(R Z5495 u91 91),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6933,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3493,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3831,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R Z4820 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),Z6006,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4106,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1184 32),Z4977,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2123 121),Z6430,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4368 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5218 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6799,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7661,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z734,Z4730,Z734,Z734⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5554,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2609,(R Z6979 u111 111),Z2609,Z2609⟩,⟨Z3613,(R Z7843 u111 111),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4756 u78 78) u102 102),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1761 u102 102),(R Z5703 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2672,(R Z7031 u111 111),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z218 65),Z3885,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1058 117),(R Z4862 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1981,Z6110,Z1981,Z1981⟩,⟨(R u53 Z2821 53),Z7200,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4182,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1234 u96 96),Z5050,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2164,(R (R Z6650 u64 64) u128 128),Z2164,Z2164⟩,⟨Z2999,Z7462,Z2999,Z2999⟩⟩,⟨⟨(R u30 Z655 30),(R Z4512 u102 102),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5336,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2365,(R Z6860 u111 111),Z2365,Z2365⟩,⟨Z3385,Z7719,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3732,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z903,(R Z4779 u78 78),Z903,Z903⟩,⟨Z1808,Z5782,Z1808,Z1808⟩,⟨Z2715,Z7071,Z2715,Z2715⟩⟩,⟨⟨Z303,(R (R Z4001 u78 78) u102 102),Z303,Z303⟩,⟨(R Z1127 u94 94),(R Z4897 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2025 u111 111),(R Z6222 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2882,(R (R Z7271 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨Z1302,(R Z5100 u91 91),Z1302,Z1302⟩,⟨Z2188,Z6733,Z2188,Z2188⟩,⟨(R u124 Z3092 124),Z7503,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u30 Z671 30),Z4581,(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u32 Z1559 32),(R Z5429 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u112 Z2491 112),Z6904,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3445,(R (R Z7793 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3789,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z956,(R (R Z4802 u78 78) u91 91),Z956,Z956⟩,⟨(R u68 Z1848 68),Z5871,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R Z7125 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4044 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1160,Z4948,Z1160,Z1160⟩,⟨(R u112 Z2065 112),Z6358,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2920 57),Z7298,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4314 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1349,Z5161,Z1349,Z1349⟩,⟨Z2230,(R (R Z6763 u64 64) u128 128),Z2230,Z2230⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z720,Z4690,Z720,Z720⟩,⟨Z1595,(R Z5505 u91 91),Z1595,Z1595⟩,⟨Z2560,Z6940,Z2560,Z2560⟩,⟨Z3538,Z7821,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3839,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z999 68),(R Z4825 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6034,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2780 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4118,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1191 32),(R Z5000 u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2136,Z6458,Z2136,Z2136⟩,⟨(R u57 Z2951 57),(R Z7395 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4398,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z5234,Z1485,Z1485⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R Z6805 u64 64) u128 128),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3331,(R Z7670 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z742,(R Z4735 u78 78),Z742,Z742⟩,⟨Z1659,Z5573,Z1659,Z1659⟩,⟨Z2623,(R (R Z6991 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3635,(R (R Z7851 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z754 u111 111),(R Z4741 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1698 65),Z5580,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z7010,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z174 68),Z3868,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R (R Z4845 u78 78) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6054,Z1937,Z1937⟩,⟨(R u117 Z2788 117),Z7186,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4130 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,Z5010,Z1211,Z1211⟩,⟨Z2147,(R (R Z6490 u64 64) u128 128),Z2147,Z2147⟩,⟨(R u57 Z2956 57),Z7421,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z621 u45 45),Z4414,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5276,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6826 u111 111),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3352,(R (R Z7677 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4764 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1776,Z5721,Z1776,Z1776⟩,⟨Z2693,Z7041,Z2693,Z2693⟩⟩,⟨⟨Z249,(R Z3978 u78 78),Z249,Z249⟩,⟨(R u117 Z1069 117),(R Z4870 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z6146,Z1995,Z1995⟩,⟨(R u117 Z2836 117),Z7234,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z462,(R Z4194 u91 91),Z462,Z462⟩,⟨(R u57 Z1250 57),Z5062,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2177,Z6674,Z2177,Z2177⟩,⟨(R u57 Z3014 57),(R (R Z7473 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u30 Z660 30),Z4545,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5361 u102 102),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u112 (R u109 Z2375 109) 112),(R (R Z6877 u64 64) u128 128),(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,⟨Z3415,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z915,(R Z4785 u78 78),Z915,Z915⟩,⟨Z1817,Z5807,Z1817,Z1817⟩,⟨(R u53 Z2726 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z321,(R Z4009 u78 78),Z321,Z321⟩,⟨Z1134,(R Z4909 u102 102),Z1134,Z1134⟩,⟨Z2030,Z6302,Z2030,Z2030⟩,⟨Z2897,(R Z7280 u111 111),Z2897,Z2897⟩⟩,⟨⟨Z526,Z4270,Z526,Z526⟩,⟨Z1328,Z5114,Z1328,Z1328⟩,⟨Z2202,(R Z6745 u111 111),Z2202,Z2202⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7521 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z708,Z4606,Z708,Z708⟩,⟨Z1564,(R Z5469 u91 91),Z1564,Z1564⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6911,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3469,Z7801,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z969 u91 91),(R (R Z4809 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1859 68),Z5970,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R (R Z7144 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),(R Z4064 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1176,(R Z4956 u91 91),Z1176,Z1176⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4350 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1366,Z5186,Z1366,Z1366⟩,⟨Z2239,Z6785,Z2239,Z2239⟩,⟨(R Z3232 u64 64),(R Z7620 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z725,Z4708,Z725,Z725⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5531 u102 102),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2585,Z6953,Z2585,Z2585⟩,⟨Z3566,(R (R Z7829 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R Z4747 u78 78),Z758,Z758⟩,⟨Z1729,(R Z5659 u102 102),Z1729,Z1729⟩,⟨Z2660,Z7018,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z202 65),Z3876,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1016 68),(R Z4850 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,Z6077,Z1945,Z1945⟩,⟨(R u53 Z2808 53),Z7193,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4150,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,Z5023,Z1221,Z1221⟩,⟨Z2152,Z6510,Z2152,Z2152⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7441 u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4474 u102 102),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5303,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u109 Z2330 109),Z6832,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3359,(R (R Z7687 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,(R (R Z4769 u78 78) u91 91),Z882,Z882⟩,⟨Z1790,Z5746,Z1790,Z1790⟩,⟨(R u124 Z2700 124),(R Z7050 u111 111),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3985 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u30 Z1090 30),(R Z4875 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2002,Z6182,Z2002,Z2002⟩,⟨(R u117 Z2846 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4220,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1271 121),Z5074,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2181,(R (R Z6698 u64 64) u128 128),Z2181,Z2181⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7480 u111 111),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u30 Z664 30),Z4552,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1520 30),Z5386,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2418,(R (R Z6883 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3424,(R Z7773 u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z926,(R Z4790 u78 78),Z926,Z926⟩,⟨(R u4 Z1828 4),Z5816,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z328,(R Z4025 u78 78),Z328,Z328⟩,⟨Z1150,(R Z4922 u91 91),Z1150,Z1150⟩,⟨Z2046,Z6326,Z2046,Z2046⟩,⟨(R Z2906 u128 128),(R (R Z7286 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4291,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1336 u94 94),(R Z5134 u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2212,Z6752,Z2212,Z2212⟩,⟨(R (R u124 Z3104 124) u128 128),Z7546,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z712,Z4616,Z712,Z712⟩,⟨Z1568,(R Z5477 u91 91),Z1568,Z1568⟩,⟨(R (R u112 Z2506 112) u128 128),(R (R Z6916 u64 64) u128 128),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3475,(R (R Z7811 u64 64) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z978 4),(R Z4815 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z5986,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),Z7152,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4084,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1180,(R Z4964 u91 91),Z1180,Z1180⟩,⟨(R u121 Z2117 121),Z6422,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2937 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4356 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1400 32),Z5206,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2246,Z6789,Z2246,Z2246⟩,⟨Z3237,(R (R Z7642 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z731,Z4718,Z731,Z731⟩,⟨(R u32 Z1612 32),Z5546,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2606,(R (R Z6970 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3577,(R Z7837 u111 111),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z780 u48 48),(R Z4752 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1746,(R Z5675 u102 102),Z1746,Z1746⟩,⟨Z2666,(R (R Z7026 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1038 53),(R Z4857 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1949,Z6094,Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z7197,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4170,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1231,Z5045,Z1231,Z1231⟩,⟨Z2160,(R (R Z6626 u64 64) u128 128),Z2160,Z2160⟩,⟨(R u121 Z2980 121),(R Z7458 u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4506 u102 102),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u30 Z1507 30),(R Z5321 u91 91),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6853 u111 111),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3376,Z7708,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3726,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z891,(R Z4774 u78 78),Z891,Z891⟩,⟨Z1802,Z5760,Z1802,Z1802⟩,⟨(R u124 Z2707 124),(R (R Z7067 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z281,(R Z3993 u78 78),Z281,Z281⟩,⟨(R Z1124 u94 94),(R Z4893 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2009,Z6214,Z2009,Z2009⟩,⟨Z2878,(R (R Z7264 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z492 u78 78),Z4245,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1288,Z5087,Z1288,Z1288⟩,⟨Z2185,Z6716,Z2185,Z2185⟩,⟨(R u124 Z3086 124),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u30 Z668 30),Z4570,(R u30 Z668 30),(R u30 Z668 30)⟩,⟨(R u32 Z1556 32),Z5410,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6898 u111 111),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3439,(R (R Z7786 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3784,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z944,(R Z4798 u78 78),Z944,Z944⟩,⟨(R u4 Z1836 4),Z5862,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z7120,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z333,(R Z4034 u78 78),Z333,Z333⟩,⟨Z1155,Z4936,Z1155,Z1155⟩,⟨(R Z2056 u48 48),Z6342,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2910 u128 128),(R (R (R Z7291 u64 64) u111 111) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4306,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1340 u94 94),Z5155,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2219,Z6758,Z2219,Z2219⟩,⟨Z3158,Z7576,Z3158,Z3158⟩⟩,⟨⟨Z716,Z4678,Z716,Z716⟩,⟨Z1573,(R Z5497 u91 91),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6935,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,Z7818,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z987 4),(R Z4821 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R Z6018 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),(R Z7167 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4108,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1186,Z4978,Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z6442,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4374 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R Z5220 u91 91),Z1447,Z1447⟩,⟨(R u112 Z2269 112),Z6800,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7663,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z736,Z4732,Z736,Z736⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5555,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2610,(R (R Z6981 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3619,(R (R Z7845 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4757 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R Z5707 u102 102),Z1762,Z1762⟩,⟨Z2678,(R (R Z7033 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3886,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1059 117),(R Z4863 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1982,Z6114,Z1982,Z1982⟩,⟨(R u53 Z2822 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,Z4184,Z436,Z436⟩,⟨Z1235,Z5052,Z1235,Z1235⟩,⟨Z2166,Z6654,Z2166,Z2166⟩,⟨(R u57 Z3010 57),Z7466,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z656,Z4514,Z656,Z656⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5338,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2366,(R (R Z6862 u64 64) u128 128),Z2366,Z2366⟩,⟨Z3386,Z7723,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3749,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z908,(R Z4780 u78 78),Z908,Z908⟩,⟨Z1813,Z5784,Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z7073,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z306,(R (R Z4002 u78 78) u102 102),Z306,Z306⟩,⟨(R Z1128 u94 94),(R Z4899 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2026,(R (R Z6230 u64 64) u128 128),Z2026,Z2026⟩,⟨(R Z2883 u64 64),Z7272,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z514,Z4252,Z514,Z514⟩,⟨(R u30 Z1305 30),Z5109,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2189,Z6736,Z2189,Z2189⟩,⟨(R u124 Z3093 124),Z7506,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u30 Z672 30),Z4582,(R u30 Z672 30),(R u30 Z672 30)⟩,⟨(R u32 Z1560 32),(R Z5430 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2493 112),Z6906,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3446,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3792,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z964 u91 91),(R (R Z4803 u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1851 68),Z5954,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z7126,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4046 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1161,Z4950,Z1161,Z1161⟩,⟨Z2066,Z6377,Z2066,Z2066⟩,⟨(R u57 Z2921 57),Z7301,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4322 u91 91) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1355,Z5163,Z1355,Z1355⟩,⟨Z2235,(R Z6776 u111 111),Z2235,Z2235⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R Z7604 u64 64) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩,⟨⟨Z721,Z4692,Z721,Z721⟩,⟨Z1599,(R Z5508 u91 91),Z1599,Z1599⟩,⟨Z2576,Z6941,Z2576,Z2576⟩,⟨Z3539,(R (R Z7822 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3841,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),(R (R Z4838 u78 78) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6038,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2781 117),Z7173,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4120,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1197 32),(R Z5001 u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2140,Z6470,Z2140,Z2140⟩,⟨(R u57 Z2952 57),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4402,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,(R Z5256 u102 102),Z1487,Z1487⟩,⟨(R u112 Z2275 112),Z6812,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3337,(R (R Z7672 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z743,(R (R Z4736 u78 78) u91 91),Z743,Z743⟩,⟨(R u1 Z1663 1),Z5575,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z7005,Z2634,Z2634⟩,⟨Z3637,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28864 ok28864)
