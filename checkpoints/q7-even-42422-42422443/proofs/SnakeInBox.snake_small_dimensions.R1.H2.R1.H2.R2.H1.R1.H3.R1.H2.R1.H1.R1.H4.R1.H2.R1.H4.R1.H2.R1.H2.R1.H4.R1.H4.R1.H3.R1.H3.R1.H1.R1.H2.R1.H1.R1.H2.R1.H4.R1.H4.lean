import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s31074 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 7305793446681575456800) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1135039055815114757) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967751) (lf 1135033558256894006) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693645) (lf 1044959918857977888) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187973) (lf 113258757996572) (lf 127556503011396) (lf 1187973)) (node (lf 1369121227842846736) (lf 1080976068271767580) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564237461) (lf 112158642487372) (lf 14564237461) (lf 14564237461)) (node (lf 1859795) (lf 2056412) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252850316) (lf 113254932594695) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 94905178115550791936065562) (lf 125351036928046) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103322218701) (lf 1080989262411497562) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711436586065690684) (lf 7674566188674247294990) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 18143888236557) (lf 113258154016773) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047028807) (lf 8855446060660679245876) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1022413881966198798) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 14765162516) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1138823) (lf 3285391) (lf 96768029491236) (lf 1138823)) (node (lf 7046766629) (lf 113254932529180) (lf 7046766629) (lf 7046766629)) (node (lf 62127843418185) (lf 113255738097722) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 1022420480646676518) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722763) (lf 138546786828295) (lf 9597722763) (lf 9597722763)) (node (lf 98968060313746) (lf 1035945568885194780) (lf 98968060313746) (lf 98968060313746)) (node (lf 48934106488855) (lf 8412679181188222074958) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072821) (lf 7674512144379207122956) (lf 2072821) (lf 2072821))) (node (node (lf 29139004497941) (lf 8456159237) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450145) (lf 1135024762163740718) (lf 1450145) (lf 1450145)) (node (lf 6510223393) (lf 1026943868799320160) (lf 6510223393) (lf 6510223393)) (node (lf 3178761) (lf 101164599672846) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 1117010364258517078) (lf 1319063) (lf 1319063)) (node (lf 15638143177) (lf 112155286782006) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 1022418280415428628) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227961) (lf 103364159832086) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1220741) (lf 3449251) (lf 14765309990) (lf 1220741)) (node (lf 3959808043) (lf 1116991671687872540) (lf 3959808043) (lf 3959808043)) (node (lf 132505178595473) (lf 131948912263226) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 1022431476971077688) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731940491) (lf 8926216238) (lf 9731940491) (lf 9731940491)) (node (lf 101716973625493) (lf 1135030259721961500) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882073) (lf 1026933973194670158) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 87970325725196) (lf 16712130791) (lf 16712130791))) (node (node (lf 963853893275631750) (lf 8456192007) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11953940559313576148996) (lf 126452293746734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811043) (lf 1080989263351119972) (lf 811043) (lf 811043)) (node (lf 3178773) (lf 7674539170375017906196) (lf 3178773) (lf 3178773))) (node (node (lf 15100813465) (lf 136347495645191) (lf 15100813465) (lf 15100813465)) (node (lf 12249124497688531386380) (lf 1008919572671742006) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9150666052578913616040) (lf 1022420479572934678) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342661) (lf 91269800181786) (lf 3342661) (lf 3342661)))) (node (node (node (lf 139269) (lf 8925708295) (lf 107764488110136) (lf 139269)) (node (lf 15906349221) (lf 113254932627484) (lf 15906349221) (lf 15906349221)) (node (lf 5839151171) (lf 126452293746746) (lf 5839151171) (lf 5839151171)) (node (lf 811091) (lf 1044959921408114758) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 927840488210939956) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136297) (lf 138546921832476) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762043081) (lf 1008923972731666518) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 107761535320076) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805780629) (lf 112158642372613) (lf 10805780629) (lf 10805780629)) (node (lf 113812943986883) (lf 1035926877187293236) (lf 113812943986883) (lf 113812943986883)) (node (lf 9003056068993060733092) (lf 1022405085738827788) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490077) (lf 6789194534027151147028) (lf 3490077) (lf 3490077))) (node (node (lf 10773132748219717271556) (lf 1117018059967332357) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130306960629901) (lf 131948912263222) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941675) (lf 138003474497562) (lf 1941675) (lf 1941675)) (node (lf 3342673) (lf 990882088712699936) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155655) (lf 3506533) (lf 107762877497376) (lf 155655)) (node (lf 92370185240710) (lf 1135043453861691397) (lf 92370185240710) (lf 92370185240710)) (node (lf 131405532684431) (lf 136347898544182) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177933) (lf 1022408385884373028) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253521) (lf 123151744991239) (lf 127556637229126) (lf 1253521)) (node (lf 1450129) (lf 963883575726948380) (lf 1450129) (lf 1450129)) (node (lf 1098999269854691524) (lf 1008918475173527628) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007157) (lf 6493893502061884063756) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 8926216246) (lf 1812127763) (lf 1812127763)) (node (lf 68723570860085) (lf 138546787074094) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510305359) (lf 1135033558256894042) (lf 6510305359) (lf 6510305359)) (node (lf 1139548161054703804) (lf 6493992582353198022670) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537051025421) (lf 117653784674309) (lf 33537051025421) (lf 33537051025421)) (node (lf 5973352521) (lf 8486529193584326639668) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 1022431474152505358) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244337) (lf 84672461881366) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3457393) (lf 108862657576996) (lf 1335435)) (node (lf 11342766245) (lf 131948911902748) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192721) (lf 1135020364117164090) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735087) (lf 1044959919260631078) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 8455946247) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 117656200593436) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 9298122896727891165262) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 82472767504396) (lf 2007221) (lf 2007221))) (node (node (lf 10182836931263069331460) (lf 112159112134714) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416589985) (lf 138546787336238) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 1035951068054077536) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 114358739402766) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 117656200593413) (lf 1269903) (lf 1269903)) (node (lf 6107553867) (lf 123151745237046) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803301) (lf 1022431474555158548) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 118757322850326) (lf 3391803) (lf 3391803)))) (node (node (node (lf 122887) (lf 3391869) (lf 103365904662576) (lf 122887)) (node (lf 1400971) (lf 112155286749212) (lf 1400971) (lf 1400971)) (node (lf 123709085556881) (lf 1026943867054456890) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919587504) (lf 16845832248) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1171471) (lf 131950321729582) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1117018059967332380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438467608) (lf 1117005965742243918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2039929) (lf 91268860657676) (lf 2039929) (lf 2039929))) (node (node (lf 3825410071) (lf 963882479369502796) (lf 3825410071) (lf 3825410071)) (node (lf 13758963909) (lf 1135043453861691438) (lf 13758963909) (lf 13758963909)) (node (lf 1859747) (lf 1080990362862747750) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 6789122476433113088020) (lf 3293461) (lf 3293461))) (node (node (lf 15100813465) (lf 8456454149) (lf 15100813465) (lf 15100813465)) (node (lf 114912724082829) (lf 1135020364117164086) (lf 114912724082829) (lf 114912724082829)) (node (lf 892971) (lf 124809334931478) (lf 892971) (lf 892971)) (node (lf 3260743) (lf 990893083426488346) (lf 3260743) (lf 3260743)))) (node (node (node (lf 204817) (lf 125353386082309) (lf 14765457464) (lf 204817)) (node (lf 1062952877965000868) (lf 125351036928028) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1728707) (lf 1135043453861691450) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 124809335406672) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 1026919677798285319) (lf 5436088337) (lf 5436088337)) (node (lf 11511308765289616048152) (lf 1026919677798285358) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272217) (lf 1035945570495938646) (lf 15101272217) (lf 15101272217)) (node (lf 9187586568371679461560) (lf 14765096972) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563942553) (lf 963883579015348302) (lf 14563942553) (lf 14563942553)) (node (lf 118211393151171) (lf 927840485325258804) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 1022420478901846028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 7969822183543728963604) (lf 3244321) (lf 3244321))) (node (node (lf 11342749859) (lf 1135032459349426276) (lf 11342749859) (lf 11342749859)) (node (lf 8707854109071898132620) (lf 1026943867054456886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958059) (lf 16845586458) (lf 1958059) (lf 1958059)) (node (lf 3277145) (lf 990883188224344096) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3424615) (lf 990906277968871456) (lf 548875)) (node (lf 126455045701766) (lf 136347898544135) (lf 126455045701766) (lf 126455045701766)) (node (lf 1071971074416656526) (lf 1008918473160097850) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1941733) (lf 1022424878559035428) (lf 1941733) (lf 1941733))) (node (node (lf 1646745) (lf 126450682527749) (lf 14765719640) (lf 1646745)) (node (lf 16174686353) (lf 1035941170838618140) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269451923604) (lf 1035940072937799756) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566565) (lf 5534689831825006821388) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161191059) (lf 126450682740741) (lf 14161191059) (lf 14161191059)) (node (lf 1548469) (lf 113255738097710) (lf 1548469) (lf 1548469)) (node (lf 8523620431) (lf 131949851967578) (lf 8523620431) (lf 8523620431)) (node (lf 3162371) (lf 91268994875406) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 1008923973335646294) (lf 33537050976269) (lf 33537050976269)) (node (lf 14027399367) (lf 9150620987438333214772) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227529) (lf 15234875406) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375413) (lf 87970996813846) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3391859) (lf 8560081975002093977638) (lf 1597603)) (node (lf 11879653541) (lf 98959670804508) (lf 11879653541) (lf 11879653541)) (node (lf 101553901350691461164236816) (lf 1035945568885194810) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911055) (lf 1022425978875985968) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 9060139054) (lf 13624369291) (lf 13624369291)) (node (lf 93091568007182266614972436) (lf 131948912263196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108004270019068102) (lf 1080977167783510094) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147479) (lf 6936669403027247153164) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 125353251864634) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 1117015860944044078) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 9298276029010826690656) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244301) (lf 5903633724897170210836) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 123154362794074) (lf 53328528777241) (lf 53328528777241)) (node (lf 13893198019) (lf 138546787074102) (lf 13893198019) (lf 13893198019)) (node (lf 136904835899561) (lf 1044959918052671508) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522875) (lf 6936696432321592819738) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 3506557) (lf 108863462883376) (lf 1171591)) (node (lf 11476967565) (lf 123151745204252) (lf 11476967565) (lf 11476967565)) (node (lf 8855446076609906966728) (lf 1135030259721961530) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085497268139327664) (lf 1044959920737026108) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 13892722831) (lf 138547391594542) (lf 13892722831) (lf 13892722831)) (node (lf 31339772698647) (lf 1117019159478976540) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900407449987383320) (lf 1080981565830021206) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872496543863466164280) (lf 7231952416195958210572) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893717) (lf 1026932874152804428) (lf 5972893717) (lf 5972893717)) (node (lf 1630279) (lf 1080962874132054068) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 9298276037806919712880) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 990879888884105236) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 1026943869269082208) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323589) (lf 1026938369496236086) (lf 130306155323589) (lf 130306155323589)) (node (lf 811083) (lf 1022405086678351898) (lf 811083) (lf 811083)) (node (lf 3440973) (lf 990895282449776666) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598041) (lf 9060073500) (lf 7969930291925018607676) (lf 598041)) (node (lf 1062952877964951692) (lf 138546787074076) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14832836819) (lf 927853679464792140) (lf 14832836819) (lf 14832836819)) (node (lf 2007219) (lf 16846028880) (lf 2007219) (lf 2007219))) (node (node (lf 11879456911) (lf 1116991672560844852) (lf 11879456911) (lf 11879456911)) (node (lf 136901614280873) (lf 117653515976750) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930329) (lf 1117010363788755030) (lf 136904298930329) (lf 136904298930329)) (node (lf 1040507) (lf 81373390077966) (lf 1040507) (lf 1040507))) (node (node (lf 50029725442067) (lf 1008919575289135182) (lf 50029725442067) (lf 50029725442067)) (node (lf 7896134315035445444742) (lf 963869282344288308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 1044959917515800588) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195173) (lf 7969840197942238478356) (lf 3195173) (lf 3195173))) (node (node (lf 15369314469) (lf 1080990361923141637) (lf 15369314469) (lf 15369314469)) (node (lf 5436465223) (lf 1135030259721961526) (lf 5436465223) (lf 5436465223)) (node (lf 2056363) (lf 1022418281220735008) (lf 2056363) (lf 2056363)) (node (lf 3391835) (lf 990888685782564896) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 127554087092256) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 98959536537628) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412365) (lf 1117004865827602490) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 15235055652) (lf 7584211047) (lf 7584211047))) (node (node (lf 1006739467) (lf 136348368306204) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 113258154016796) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 1117004866230616140) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114405) (lf 6493920523659648335884) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 136348368306230) (lf 12013756563) (lf 12013756563)) (node (lf 1548465) (lf 117653784674350) (lf 1548465) (lf 1548465)) (node (lf 8523538511) (lf 8486529217773582450784) (lf 8523538511) (lf 8523538511)) (node (lf 3416479) (lf 7969786151448175050766) (lf 3416479) (lf 3416479))) (node (node (lf 10805797015) (lf 1080981565829988357) (lf 10805797015) (lf 10805797015)) (node (lf 14564270277) (lf 1080962875072053300) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 738671709393289236) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 8560036930209727168534) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 3252619) (lf 8560136018197622521894) (lf 172037)) (node (lf 15637815465) (lf 98962086723612) (lf 15637815465) (lf 15637815465)) (node (lf 114912858316945) (lf 117656200593466) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992464) (lf 15235153968) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887580933094851559428) (lf 113258623778862) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915996995733) (lf 1026943867054456860) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270018969750) (lf 8486511193479468286030) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800631) (lf 6493974566855176880140) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 138547391594554) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8338874188302428700867) (lf 1117018059967332398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013430876934635680) (lf 9298194966416557129828) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244303) (lf 5903651739295679725588) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471455658000) (lf 131948912263173) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 42336231399437) (lf 1135019264605519926) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 1022405086409916438) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178821) (lf 90170288537626) (lf 3178821) (lf 3178821)))) (node (node (node (lf 139271) (lf 3408255) (lf 14765391920) (lf 139271)) (node (lf 15906250917) (lf 136347495350300) (lf 15906250917) (lf 15906250917)) (node (lf 8855446076609906933904) (lf 125352782102586) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958515) (lf 16845930564) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 8926511150) (lf 1140973581) (lf 1140973581)) (node (lf 11437512780695877238806) (lf 1135039055815114780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384921) (lf 8412724221582542372950) (lf 14564384921) (lf 14564384921)) (node (lf 136905775325369) (lf 103363488743436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10268893333) (lf 1117004865827602437) (lf 10268893333) (lf 10268893333)) (node (lf 98530627489893313900199942) (lf 918833285130829876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 1022395190134030348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244315) (lf 90169885884436) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 123154363039840) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 1135024762163740726) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 1022425977399590938) (lf 1958125) (lf 1958125)) (node (lf 3178833) (lf 114359544709146) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1187975) (lf 9060139036) (lf 127555966140476) (lf 1187975)) (node (lf 11142328842320922066958) (lf 112156226453532) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14832836805) (lf 8265105227498765598796) (lf 14832836805) (lf 14832836805)) (node (lf 2023603) (lf 16846094424) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 98964502642693) (lf 14026940557) (lf 14026940557)) (node (lf 1116994424494424216) (lf 113254932627502) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 50033349713947) (lf 1080987063388209242) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 82472901722126) (lf 2072701) (lf 2072701))) (node (node (lf 50031738707979) (lf 1080977169192976462) (lf 50031738707979) (lf 50031738707979)) (node (lf 1646665) (lf 963869284760207412) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1022399588314824718) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 7674737328758622568468) (lf 3162407) (lf 3162407))) (node (node (lf 56628003282983) (lf 1135033558256893957) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302181903) (lf 1117018059967332406) (lf 5302181903) (lf 5302181903)) (node (lf 7584194661) (lf 1022431475360464928) (lf 7584194661) (lf 7584194661)) (node (lf 3539291) (lf 101165807632416) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 7674728328156437577760) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1135039056419192944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858267791) (lf 126452293746742) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 10738229280) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253509) (lf 117656804573212) (lf 114362497499206) (lf 1253509)) (node (lf 1369155862660448272) (lf 1117004865827602460) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16443449493) (lf 8855446073854818779212) (lf 16443449493) (lf 16443449493)) (node (lf 1859763) (lf 15571116136) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 113258757996598) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 126450682773550) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353229) (lf 1135032458745249882) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 7969714093854136991758) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537319477275) (lf 113258624172110) (lf 33537319477275) (lf 33537319477275)) (node (lf 5436416069) (lf 9150593965840568942644) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 1022418280012775438) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440943) (lf 127553281785876) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1204359) (lf 3375473) (lf 8560118002699601379364) (lf 1204359)) (node (lf 3825606697) (lf 117653515911196) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192781) (lf 1008919572671742010) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 1022425978204897318) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 138547525812252) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 1080981565829988380) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 8486466157483194499150) (lf 5839052823) (lf 5839052823)) (node (lf 16980549813) (lf 990873291277369356) (lf 16980549813) (lf 16980549813))) (node (node (lf 83417800140907063963435012) (lf 8926511158) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685090993) (lf 117656200593454) (lf 12685090993) (lf 12685090993)) (node (lf 53332287299617) (lf 8855473106447699329120) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 103363622961166) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 1117010364392734806) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 113254932627510) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1022420479438716948) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 107762206408726) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1351813) (lf 3187075) (lf 127554489745446) (lf 1351813)) (node (lf 3959775267) (lf 1135006070465789980) (lf 3959775267) (lf 3959775267)) (node (lf 123709085556937) (lf 136347495645242) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 1022435875017654328) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13758472331) (lf 123154228576302) (lf 13758472331) (lf 13758472331)) (node (lf 103915996881045) (lf 123153758814236) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769417) (lf 1035941172449427534) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 7231862344203410636812) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 9060728890) (lf 1253401) (lf 1253401)) (node (lf 11953940561512800755716) (lf 1117024657037197358) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876195) (lf 9298276031209849946212) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 990876590349172756) (lf 3195157) (lf 3195157))) (node (node (lf 1319057) (lf 138546787336197) (lf 1319057) (lf 1319057)) (node (lf 12249124496039062568972) (lf 1026933971449659446) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909421) (lf 1022425977131155478) (lf 909421) (lf 909421)) (node (lf 3162439) (lf 7674638252865355120666) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204805) (lf 113258757996549) (lf 108863999754296) (lf 204805)) (node (lf 15906152589) (lf 117653516009500) (lf 15906152589) (lf 15906152589)) (node (lf 6107586627) (lf 1117024657037197370) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 15235334214) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 963869285229969460) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136281) (lf 98959939239982) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043033) (lf 8486529212276024311894) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933528) (lf 108861046964236) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416393365) (lf 112158642372615) (lf 12416393365) (lf 12416393365)) (node (lf 118210990497987) (lf 1080962874132086836) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003074083391570215076) (lf 1022407284762116108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522845) (lf 7674638249566820237332) (lf 3522845) (lf 3522845))) (node (node (lf 10773348921001831055364) (lf 1117018060839911524) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854109071898132676) (lf 136347495645238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958115) (lf 1044959918455324698) (lf 1958115) (lf 1958115)) (node (lf 3178841) (lf 90170691190816) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286727) (lf 3539301) (lf 7674737335355692335136) (lf 286727)) (node (lf 1035920284480454790) (lf 1135043454465704056) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071971074416656582) (lf 138546921832502) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1974509) (lf 1022413883442593828) (lf 1974509) (lf 1974509))) (node (node (lf 1384593) (lf 123154362794012) (lf 118761215164496) (lf 1384593)) (node (lf 1974449) (lf 113255738097692) (lf 1974449) (lf 1974449)) (node (lf 990910679371776148) (lf 8486529206778466173004) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389599349) (lf 6936615359831718608908) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 123154228576310) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 8456192046) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620443) (lf 126452293746778) (lf 8523620443) (lf 8523620443)) (node (lf 1139548161054572732) (lf 90169483231246) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18143888187405) (lf 117656670388310) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047094345) (lf 8855464075059188760628) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243881) (lf 1022435872199081998) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260721) (lf 6789122477532624715798) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 3482023) (lf 114360215797796) (lf 1597579)) (node (lf 11879653543) (lf 136347495284764) (lf 11879653543) (lf 11879653543)) (node (lf 101553310987325458780586000) (lf 113258154016826) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449731119) (lf 15235072038) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 9060728860) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 123151745499164) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 963883578411368526) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 5903651734897633214476) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 117656804573242) (lf 12147925139) (lf 12147925139)) (node (lf 103366442483872) (lf 8456454190) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890896033) (lf 9150666047623862812768) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326217) (lf 118756785979406) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 117656670683222) (lf 1237135) (lf 1237135)) (node (lf 13893214411) (lf 126450682773558) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 1022435872601735188) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440955) (lf 14765178902) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3416479) (lf 7969876242132420296752) (lf 188423)) (node (lf 11879669925) (lf 113254932594716) (lf 11879669925) (lf 11879669925)) (node (lf 132505178579089) (lf 1035951066443415610) (lf 132505178579089) (lf 132505178579089)) (node (lf 8892402629997261095088) (lf 1022425979681292348) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9961448974183116652550) (lf 136347495284741) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 1135032458745249820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900407449987498008) (lf 1135020364251758670) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 66528306077785) (lf 7674638245168773726220) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5972893719) (lf 112156226453509) (lf 5972893719) (lf 5972893719)) (node (lf 15369576645) (lf 136347898544174) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 9298276032309361573990) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 6936696429023057936404) (lf 3326229) (lf 3326229))) (node (node (lf 15100813457) (lf 8926511194) (lf 15100813457) (lf 15100813457)) (node (lf 112713566560397) (lf 113258154016822) (lf 112713566560397) (lf 112713566560397)) (node (lf 909411) (lf 1044959918186889238) (lf 909411) (lf 909411)) (node (lf 3342663) (lf 101165404979226) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335889) (lf 136348368306183) (lf 7674728343549600366652) (lf 335889)) (node (lf 1062946280492531852) (lf 126450682773532) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1728659) (lf 136347898544186) (lf 1728659) (lf 1728659)) (node (lf 2056437) (lf 1044959922079203408) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 1035926877187244037) (lf 5436219409) (lf 5436219409)) (node (lf 12416622761) (lf 1080962874132037678) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 9298239994716249522262) (lf 16711885001) (lf 16711885001)) (node (lf 1121531562716496056) (lf 127552744914956) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139161) (lf 113255738097669) (lf 14564139161) (lf 14564139161)) (node (lf 127007486173379) (lf 8265069185507607035956) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 1022425976460066828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 990893083023835156) (lf 3277089) (lf 3277089))) (node (node (lf 12148056227) (lf 125352782102533) (lf 12148056227) (lf 12148056227)) (node (lf 8707854107422429315212) (lf 1035951066443415606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 1022407286104293408) (lf 1859787) (lf 1859787)) (node (lf 3293529) (lf 91270202834976) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 114359947362336) (lf 286739)) (node (lf 1384489) (lf 138546921832453) (lf 1384489) (lf 1384489)) (node (lf 1071971074416623758) (lf 1026932871938015290) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980484301) (lf 1022431475628900388) (lf 16980484301) (lf 16980484301))) (node (node (lf 1646761) (lf 131950321729564) (lf 127557845188696) (lf 1646761)) (node (lf 1466419) (lf 1080977167783411740) (lf 1466419) (lf 1466419)) (node (lf 1098999269854576788) (lf 9150666036628746534988) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566517) (lf 5682263784414951669772) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 126452763508790) (lf 10403111059) (lf 10403111059)) (node (lf 16980091061) (lf 1008919572671741998) (lf 16980091061) (lf 16980091061)) (node (lf 6107619407) (lf 1135043453861691482) (lf 6107619407) (lf 6107619407)) (node (lf 3195139) (lf 6789194530728616263694) (lf 3195139) (lf 3195139))) (node (node (lf 10478020867438799962132) (lf 1026938369496236037) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14564270279) (lf 9298194940028278063156) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 16845488142) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424565) (lf 90170020102166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 96768163708966) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 98959939239964) (lf 12416524453) (lf 12416524453)) (node (lf 114912858317001) (lf 1080981565829988410) (lf 114912858317001) (lf 114912858317001)) (node (lf 131957436235982) (lf 1022431476434206768) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7453250302387237781643) (lf 3892690949) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447603) (lf 136347495645212) (lf 103916265447603) (lf 103916265447603)) (node (lf 972895731106496662) (lf 1117005965339344974) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147447) (lf 7674539165976971395084) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 126452763508794) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624713411) (lf 1135030259721961518) (lf 13624713411) (lf 13624713411)) (node (lf 123709823844512) (lf 1117015861346893920) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260685) (lf 6789077440436839301140) (lf 3260685) (lf 3260685))) (node (node (lf 1297054836503805968) (lf 125351037190149) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13893197963) (lf 8456192054) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 15234924564) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309885) (lf 7674566195271317061658) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1237127) (lf 3539325) (lf 990906279042613296) (lf 1237127)) (node (lf 12684976269) (lf 125351036895260) (lf 12684976269) (lf 12684976269)) (node (lf 8265082710607389065360) (lf 123153758814266) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974965) (lf 15235252284) (lf 974965) (lf 974965))) (node (node (lf 13892706443) (lf 138546786975751) (lf 13892706443) (lf 13892706443)) (node (lf 65424633159703) (lf 1135033558256893980) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 1117010363385856086) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466033208) (lf 990893082486964236) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825475609) (lf 1035940071326973957) (lf 3825475609) (lf 3825475609)) (node (lf 56630151028807) (lf 1116991671687888948) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 1117024657439916144) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 87970862596116) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 1026943869403299936) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 1035945568885194806) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 1022408385213284378) (lf 811051) (lf 811051)) (node (lf 3457357) (lf 103364428267546) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598057) (lf 98965106622492) (lf 114361826410556) (lf 598057)) (node (lf 26941189316623) (lf 8456192028) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352197) (lf 8855365009061525962828) (lf 14564352197) (lf 14564352197)) (node (lf 2056439) (lf 124809335472216) (lf 2056439) (lf 2056439))) (node (node (lf 14026940559) (lf 1116991671687872519) (lf 14026940559) (lf 14026940559)) (node (lf 136901614280857) (lf 123151745204270) (lf 136901614280857) (lf 136901614280857)) (node (lf 9150593986187843141784) (lf 1135024762298269782) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007707) (lf 5903633721598635327502) (lf 1007707) (lf 1007707))) (node (node (lf 50029725442059) (lf 1026933971449659397) (lf 50029725442059) (lf 50029725442059)) (node (lf 8486430125394151096454) (lf 8265105214304626065460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 15234859020) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260709) (lf 103364025614356) (lf 3260709) (lf 3260709))) (node (node (lf 15369412773) (lf 1117019159478976517) (lf 15369412773) (lf 15369412773)) (node (lf 44535523106831) (lf 123153758814262) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 1022420480244023328) (lf 1663147) (lf 1663147)) (node (lf 3440987) (lf 96767761055776) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 91270471270436) (lf 1138821)) (node (lf 7046766631) (lf 3624255516) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434573) (lf 1135019264605519930) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 16845668388) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812045835) (lf 136347495137287) (lf 1812045835) (lf 1812045835)) (node (lf 3691405347) (lf 117653784674332) (lf 3691405347) (lf 3691405347)) (node (lf 5973401671) (lf 1135019264740130892) (lf 5973401671) (lf 5973401671)) (node (lf 2040053) (lf 6789068428839538032652) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 138546787041285) (lf 14161240211) (lf 14161240211)) (node (lf 1548449) (lf 1008923970718318638) (lf 1548449) (lf 1548449)) (node (lf 1843297) (lf 8855464099248444571744) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 8560081961807954444302) (lf 3482023) (lf 3482023))) (node (node (lf 10805797007) (lf 1080981567239487574) (lf 10805797007) (lf 10805797007)) (node (lf 15638012101) (lf 9298276004821570879540) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404901) (lf 1022407285298987028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522871) (lf 91269531746326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 303109) (lf 3375481) (lf 103365233573926) (lf 303109)) (node (lf 15637881001) (lf 1008905279020367900) (lf 15637881001) (lf 15637881001)) (node (lf 123709085573321) (lf 123151745499194) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992432) (lf 16845766704) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000833945388945089052676) (lf 117653515911173) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 1035951066443415580) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 9150593980134220103758) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798679) (lf 6936696424625011425292) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238889312262) (lf 138547525812282) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1613893) (lf 125352782102574) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 1035953267077333092) (lf 827491) (lf 827491)) (node (lf 3260687) (lf 6493947549655459119124) (lf 3260687) (lf 3260687))) (node (node (lf 1297089471455625232) (lf 131950321729626) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 44535388872717) (lf 112158642372662) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 1022408384944848918) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195205) (lf 6494001596149522546714) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204807) (lf 3441023) (lf 127555160834096) (lf 204807)) (node (lf 12685025421) (lf 138546787041308) (lf 12685025421) (lf 12685025421)) (node (lf 8855446076609772716176) (lf 1080990361923141690) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 1022431477910601798) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 98964972421172) (lf 2214731791) (lf 2214731791)) (node (lf 1515577) (lf 131949851967516) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 8855446079352376918102) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238745) (lf 7969876222341210996748) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805780631) (lf 1117004866700378188) (lf 10805780631) (lf 10805780631)) (node (lf 98531217785703672605851654) (lf 927840484519788596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 1022398488668962828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277083) (lf 7674593213570546450452) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 1035953265466703877) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306960629957) (lf 117656200593462) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941731) (lf 1022431474957811738) (lf 1941731) (lf 1941731)) (node (lf 3211601) (lf 118757591285786) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1253511) (lf 3892543493) (lf 108864805060676) (lf 1253511)) (node (lf 1450033) (lf 1008918473160097820) (lf 1450033) (lf 1450033)) (node (lf 16443482329) (lf 9150548943038434689100) (lf 16443482329) (lf 16443482329)) (node (lf 2056419) (lf 127558584336488) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 98964973010996) (lf 11879587985) (lf 11879587985)) (node (lf 11585104750433446281258) (lf 117653516009518) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12765696388194831515674) (lf 1117015860944044122) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 6125012664882062114830) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10404368996933625331722) (lf 1117005966212005966) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4899528773) (lf 1008905279020679220) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1022401787338113038) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227943) (lf 108861583835156) (lf 3227943) (lf 3227943))) (node (node (lf 56628540153895) (lf 1135033558861054054) (lf 56628540153895) (lf 56628540153895)) (node (lf 100949364581849158054887438) (lf 1135032458745249846) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389533805) (lf 1022435873407041568) (lf 8389533805) (lf 8389533805)) (node (lf 3318163) (lf 7674692299359418548256) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 7969876233336327274528) (lf 548869)) (node (lf 88859811120682653817520134) (lf 131949851967493) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967695) (lf 1135039055815114806) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 15235022880) (lf 16175177957) (lf 16175177957))) (node (node (lf 1384581) (lf 9060433948) (lf 118760544075846) (lf 1384581)) (node (lf 1450153) (lf 1135019264605519900) (lf 1450153) (lf 1450153)) (node (lf 14832672917) (lf 9150593979034708475980) (lf 14832672917) (lf 14832672917)) (node (lf 1728691) (lf 16846225512) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 117653515976709) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 131948912001070) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 125352782102618) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104127525053) (lf 990879888481452046) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15944730714125) (lf 113258154016775) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286981) (lf 9298167918430513791028) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 1022420479036063758) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457327) (lf 6125012669280108625942) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335431) (lf 3408241) (lf 101166076067876) (lf 1335431)) (node (lf 7046832169) (lf 6040174620) (lf 7046832169) (lf 7046832169)) (node (lf 62127843418129) (lf 1080977167783411770) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 1022431475763118118) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 8455946245) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 1117010363385823260) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 8855401038958056620110) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 81373255860236) (lf 2007269) (lf 2007269))) (node (node (lf 10182728842672787832836) (lf 8456159239) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685090977) (lf 123151745499182) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401054597152) (lf 9150621011627589025888) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227913) (lf 107761669537806) (lf 3227913) (lf 3227913))) (node (node (lf 10403111055) (lf 1135024762163740677) (lf 10403111055) (lf 10403111055)) (node (lf 5302231115) (lf 117653516009526) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 1130511268542185492) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309881) (lf 108861718052886) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1613957) (lf 3219847) (lf 8560118009296671146032) (lf 1613957)) (node (lf 3959775243) (lf 98964502642716) (lf 3959775243) (lf 3959775243)) (node (lf 132505178579145) (lf 138546787336250) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 1044959920468590648) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13758505101) (lf 125353251864622) (lf 13758505101) (lf 13758505101)) (node (lf 6936804533563976614036) (lf 1035953265466703900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769369) (lf 1080977168723214414) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 90169349013516) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 927853678659469317) (lf 1677910037) (lf 1677910037)) (node (lf 13758931139) (lf 1135039055815114798) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 1117018060370149476) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 84672327663636) (lf 3227925) (lf 3227925))) (node (node (lf 15100813457) (lf 138547391594586) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531337228) (lf 1080977167783411766) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893027) (lf 1022431474689376278) (lf 893027) (lf 893027)) (node (lf 3211591) (lf 990888685379911706) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335877) (lf 9060433925) (lf 114361557975096) (lf 335877)) (node (lf 15906349197) (lf 6040272924) (lf 15906349197) (lf 15906349197)) (node (lf 6107586579) (lf 1135039055815114810) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 16845946950) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 98964972716084) (lf 5435957261) (lf 5435957261)) (node (lf 11511025036863824265240) (lf 927840484519739438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 1026938371241181270) (lf 15101272265) (lf 15101272265)) (node (lf 1121531563521933496) (lf 114358605185036) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563877013) (lf 963883575726948357) (lf 14563877013) (lf 14563877013)) (node (lf 127007486189767) (lf 1116991671687921716) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 1022408384273760268) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 990888684977258516) (lf 3178785) (lf 3178785))) (node (node (lf 88255274414891845003001860) (lf 1117018059967332359) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8117504253868195217548) (lf 138546787336246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056431) (lf 10335576090) (lf 2056431) (lf 2056431)) (node (lf 3211609) (lf 7674593220167616217120) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155659) (lf 3359079) (lf 990900780410650656) (lf 155659)) (node (lf 1035920284480454790) (lf 1135043454599921784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 936862535504150670) (lf 927853678659469370) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980484325) (lf 1022418281489170468) (lf 16980484325) (lf 16980484325))) (node (node (lf 1646737) (lf 125353251864604) (lf 14765654096) (lf 1646737)) (node (lf 16174686353) (lf 1008919572671741980) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854691476) (lf 8855473095452583051340) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121131109) (lf 990869992742436876) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403094675) (lf 123154362794038) (lf 10403094675) (lf 10403094675)) (node (lf 68723570810909) (lf 112158642372654) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510272591) (lf 1117024657037197402) (lf 6510272591) (lf 6510272591)) (node (lf 1139548160517701820) (lf 6936723447322287325198) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537319477269) (lf 117656804606038) (lf 33537319477269) (lf 33537319477269)) (node (lf 7047159881) (lf 9150611980239078457396) (lf 7047159881) (lf 7047159881)) (node (lf 66527500754985) (lf 124809334865934) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309873) (lf 7969714098252183502870) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3506545) (lf 14765293604) (lf 1335443)) (node (lf 12416524455) (lf 138546786975772) (lf 12416524455) (lf 12416524455)) (node (lf 101553901283135817486237712) (lf 117653784674362) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194343) (lf 16845684774) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 98964972404782) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 125351037190172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 1008919572671840334) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 6493947545257412608012) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147957909) (lf 9060433978) (lf 12147957909) (lf 12147957909)) (node (lf 1597507) (lf 1026943867054456878) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 9298240000213807661152) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 14765113358) (lf 3178765) (lf 3178765))) (node (node (lf 87971266216078) (lf 117656200593415) (lf 87971266216078) (lf 87971266216078)) (node (lf 13758980291) (lf 131948912001078) (lf 13758980291) (lf 13758980291)) (node (lf 132506789388457) (lf 124809334915092) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473723) (lf 127553416003606) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3441021) (lf 107763951239216) (lf 319495)) (node (lf 11879669901) (lf 117653515976732) (lf 11879669901) (lf 11879669901)) (node (lf 132506252353737) (lf 1080987063388209210) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 936852083230507068) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9961593089371192508422) (lf 136348368306222) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857884217955877012) (lf 125352782102556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900403601495359512) (lf 1008923970718351446) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66527500640313) (lf 990888684440387596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797333) (lf 112159112249420) (lf 2214797333) (lf 2214797333)) (node (lf 15369609413) (lf 138546921832494) (lf 15369609413) (lf 15369609413)) (node (lf 57731139018789) (lf 1117019159881777254) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 7674566191972782178324) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 8456454151) (lf 1335331) (lf 1335331)) (node (lf 121509793849485) (lf 117653784674358) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 15234940950) (lf 909387) (lf 909387)) (node (lf 3375437) (lf 7674692296060883664922) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598033) (lf 138547525812229) (lf 107764756545596) (lf 598033)) (node (lf 1062952877965000844) (lf 131948912001052) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14430134467) (lf 138546921832506) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 13959454800) (lf 2007267) (lf 2007267))) (node (node (lf 9731956877) (lf 1035926879268028468) (lf 9731956877) (lf 9731956877)) (node (lf 12416622745) (lf 98964502642734) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 1080981566769725526) (lf 16711884953) (lf 16711884953)) (node (lf 1121530463204868280) (lf 7674512145478718750734) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7969822190145161576596) (lf 113258623877198) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127008023044291) (lf 9298086853637220974644) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 1022431474018287628) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326241) (lf 101165002326036) (lf 3326241) (lf 3326241))) (node (node (lf 15369281699) (lf 125353252077668) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898083468) (lf 1080987063388209206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859755) (lf 1022408385615937568) (lf 1859755) (lf 1859755)) (node (lf 3342681) (lf 7674638256163890004000) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548883) (lf 3539303) (lf 118757993938976) (lf 548883)) (node (lf 2751782949) (lf 138547391611004) (lf 2751782949) (lf 2751782949)) (node (lf 1071970524325265550) (lf 1035940071326974010) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2072813) (lf 1022435873675477028) (lf 2072813) (lf 2072813))) (node (node (lf 7379454317793767374980) (lf 131950455947292) (lf 15571058792) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 1117005965339246620) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1080976069211586636) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 5903624713299868942348) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013723795) (lf 131950321729590) (lf 12013723795) (lf 12013723795)) (node (lf 2072765) (lf 1135020364117164078) (lf 2072765) (lf 2072765)) (node (lf 8523571287) (lf 136347898544218) (lf 8523571287) (lf 8523571287)) (node (lf 3260675) (lf 7231916388498450808846) (lf 3260675) (lf 3260675))) (node (node (lf 10478020865789331144716) (lf 1026938371845161046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15638012103) (lf 9150666023434607001652) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 1022401787740766228) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506485) (lf 6789149499130388987926) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3473779) (lf 8560118003799113007142) (lf 1089541)) (node (lf 15637749925) (lf 927840484519739420) (lf 15637749925) (lf 15637749925)) (node (lf 123709085573325) (lf 1117010363385823290) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 124809335144496) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 8925954094) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 138546787336220) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068054) (lf 1135020364117262414) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800679) (lf 990876589812301836) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632912558071889926) (lf 131950321729594) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624729795) (lf 123153758814254) (lf 13624729795) (lf 13624729795)) (node (lf 123709823778976) (lf 1135030259856408672) (lf 123709823778976) (lf 123709823778976)) (node (lf 3162383) (lf 990874391325884436) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164750401552) (lf 125353251864666) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1679437) (lf 927853678659469366) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 16845537300) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 7969714100451206758426) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3359103) (lf 114361021104176) (lf 1368199)) (node (lf 12685025445) (lf 126450682740764) (lf 12685025445) (lf 12685025445)) (node (lf 8855378520966094717072) (lf 1035953265466703930) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958563) (lf 16845865020) (lf 958563) (lf 958563))) (node (node (lf 927820697673220230) (lf 138547525812270) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437512781245968695334) (lf 126452293746716) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14564384969) (lf 1135024762163773526) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456473) (lf 101164465455116) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972959257) (lf 1035940073407561804) (lf 5972959257) (lf 5972959257)) (node (lf 56630687899719) (lf 1135006070465806388) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132933) (lf 1135039055949430896) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293463) (lf 7231862348601457147924) (lf 3293463) (lf 3293463))) (node (node (lf 12013838499) (lf 1080987064797626464) (lf 12013838499) (lf 12013838499)) (node (lf 130306960662733) (lf 1080981565829988406) (lf 130306960662733) (lf 130306960662733)) (node (lf 614443) (lf 1022418280818081818) (lf 614443) (lf 614443)) (node (lf 3490125) (lf 107762474844186) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605869320014184452) (lf 3624108037) (lf 118759872987196) (lf 79791760605869320014184452)) (node (lf 11142328842871013457958) (lf 927853678659469340) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14564352149) (lf 927853681880711244) (lf 14564352149) (lf 14564352149)) (node (lf 2023651) (lf 1044959922616074328) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 1135006070465789957) (lf 10805715085) (lf 10805715085)) (node (lf 16711622825) (lf 138546787041326) (lf 16711622825) (lf 16711622825)) (node (lf 6107586635) (lf 1026943867054456922) (lf 6107586635) (lf 6107586635)) (node (lf 1007675) (lf 6124994650483552600078) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 1026933973664432206) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466154191170060422) (lf 8855401024664405458996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 16845471756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 7674728321559367811092) (lf 3309861) (lf 3309861))) (node (node (lf 8412526037914533249156) (lf 1117019160351539302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465167) (lf 1035953265466703926) (lf 5436465167) (lf 5436465167)) (node (lf 9224444023323630321834) (lf 1022424878290599968) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473755) (lf 7969822190140798730272) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 6789194542823244169252) (lf 1204357)) (node (lf 3288670245) (lf 3892690972) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192783) (lf 112158642372666) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 1022413883576811558) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812062219) (lf 136348502523932) (lf 1812062219) (lf 1812062219)) (node (lf 12148170915) (lf 1008923970718318620) (lf 12148170915) (lf 12148170915)) (node (lf 5973401623) (lf 963883575995449422) (lf 5973401623) (lf 5973401623)) (node (lf 16712114357) (lf 6936642381429482881036) (lf 16712114357) (lf 16712114357))) (node (node (lf 7748434236364146507923) (lf 138547391594550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515697) (lf 1080981565829988398) (lf 1515697) (lf 1515697)) (node (lf 6510288977) (lf 9150612004428334268512) (lf 6510288977) (lf 6510288977)) (node (lf 3514795) (lf 96766553096206) (lf 3514795) (lf 3514795))) (node (node (lf 1319067) (lf 1080981567373705302) (lf 1319067) (lf 1319067)) (node (lf 14564335817) (lf 1116991672091082804) (lf 14564335817) (lf 14564335817)) (node (lf 136904835916005) (lf 1022408384810631188) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178809) (lf 96767089967126) (lf 3178809) (lf 3178809)))) (node (node (node (lf 565253) (lf 3408249) (lf 108862791794726) (lf 565253)) (node (lf 8560118009301034123428) (lf 1035926877187244060) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132506252353743) (lf 125351037190202) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 1022420481854636088) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797105876965343236) (lf 117656670355502) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447589) (lf 1080987063388209180) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 9298167932724164952142) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 7674566187574735667212) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429659287) (lf 8456192005) (lf 14429659287) (lf 14429659287)) (node (lf 11953832472922519257092) (lf 1117019159478976558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843875) (lf 9150666049822886068324) (lf 843875) (lf 843875)) (node (lf 3293455) (lf 6789095454835348815892) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164750401552) (lf 136347495645189) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12249124497688531386436) (lf 963883575726948406) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150634525732254580904) (lf 1022413882503069718) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227973) (lf 6789149501329412243482) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335879) (lf 3473791) (lf 7969840217733447778360) (lf 335879)) (node (lf 15906250893) (lf 8456159260) (lf 15906250893) (lf 15906250893)) (node (lf 1728595) (lf 1117019159478976570) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 1022435875957178438) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 98964972453940) (lf 3288473615) (lf 3288473615)) (node (lf 31339772813337) (lf 1135043453861691420) (lf 31339772813337) (lf 31339772813337)) (node (lf 136904298930391) (lf 9150593984532266614870) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238713) (lf 990899679556829196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416393367) (lf 1135019264605519877) (lf 12416393367) (lf 12416393367)) (node (lf 98531217821732469624815622) (lf 98962086772788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 1022399588180606988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375389) (lf 990883187419037716) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 1035953267547095140) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 123151745499190) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 1022435873004388378) (lf 2056429) (lf 2056429)) (node (lf 3244369) (lf 14765211674) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384583) (lf 9060171804) (lf 114362363281476) (lf 1384583)) (node (lf 62125695688745) (lf 1026932871938015260) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832836757) (lf 963882478899740748) (lf 14832836757) (lf 14832836757)) (node (lf 2056403) (lf 1802339) (lf 2056403) (lf 2056403))) (node (node (lf 14027071633) (lf 8925954102) (lf 14027071633) (lf 14027071633)) (node (lf 11585104750433446281242) (lf 6040272942) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101305037) (lf 1135030259721961562) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 84671925010446) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10403070090) (lf 1117005965339246599) (lf 10403070090) (lf 10403070090)) (node (lf 5436416071) (lf 1135006070466101300) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 1022405085873045518) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260711) (lf 114359142055956) (lf 3260711) (lf 3260711))) (node (node (lf 30239724199971) (lf 1135033558995271782) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912858300615) (lf 125352782102582) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194637) (lf 124809335013408) (lf 7584194637) (lf 7584194637)) (node (lf 3408225) (lf 7969840204539308245024) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3457381) (lf 8560172043696106668064) (lf 90119)) (node (lf 127004935774371) (lf 131950321844336) (lf 127004935774371) (lf 127004935774371)) (node (lf 113813078204559) (lf 131949851967542) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517101) (lf 16845635616) (lf 16980517101) (lf 16980517101))) (node (node (lf 1646725) (lf 123151744991237) (lf 14765572166) (lf 1646725)) (node (lf 16174686377) (lf 112158642372636) (lf 16174686377) (lf 16174686377)) (node (lf 16443285653) (lf 9298167931624653324364) (lf 16443285653) (lf 16443285653)) (node (lf 9224480056518695862450) (lf 5903597691702104670220) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 117656670355510) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504349) (lf 136347495383086) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510305367) (lf 1080990361923141722) (lf 6510305367) (lf 6510305367)) (node (lf 1139548161054703836) (lf 87970459942926) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537051025429) (lf 113258758389838) (lf 33537051025429) (lf 33537051025429)) (node (lf 7047028805) (lf 1008905281033994292) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 1022425976594284558) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211569) (lf 990876590483390486) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3441009) (lf 103365099356196) (lf 1204363)) (node (lf 7046897705) (lf 123151745138716) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192777) (lf 1117005965339246650) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735119) (lf 1022435873809694758) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 8926511132) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 1135024762163740700) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 9150548944137946316878) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 990874390789013516) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836929063844724740) (lf 9060728886) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685025441) (lf 131948912263214) (lf 12685025441) (lf 12685025441)) (node (lf 123709890961617) (lf 9298194964217533874272) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260681) (lf 108861181181966) (lf 3260681) (lf 3260681))) (node (node (lf 1269911) (lf 1135024762768031830) (lf 1269911) (lf 1269911)) (node (lf 6107537483) (lf 6040272950) (lf 6107537483) (lf 6107537483)) (node (lf 136904835915945) (lf 1022425976996937748) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 114359276273686) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3375485) (lf 101166881374256) (lf 1105927)) (node (lf 1400995) (lf 3892756508) (lf 1400995) (lf 1400995)) (node (lf 132506252353741) (lf 8456454202) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 15235219512) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 918813498284261508) (lf 126450682675205) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759972) (lf 1080989262411497500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987498056) (lf 9298276019115222040654) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136356019618006) (lf 990883186882166796) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 2214797335) (lf 927853682350473292) (lf 2214797335) (lf 2214797335)) (node (lf 15369543875) (lf 131949851967534) (lf 15369543875) (lf 15369543875)) (node (lf 1859779) (lf 9298240003512342544486) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 6493974571253223391252) (lf 3277077) (lf 3277077))) (node (node (lf 1843361) (lf 138547525812314) (lf 1843361) (lf 1843361)) (node (lf 121510062301387) (lf 1117005965339246646) (lf 121510062301387) (lf 121510062301387)) (node (lf 893003) (lf 1022435872735952918) (lf 893003) (lf 893003)) (node (lf 3227975) (lf 96767358402586) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598021) (lf 8926216199) (lf 118759604551736) (lf 598021)) (node (lf 846773498378748044) (lf 123151745237020) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1761491) (lf 131949851967546) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 1022435876628267088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 1026919680013271092) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289750265880) (lf 1008905279020367918) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711950553) (lf 8855473100950141190230) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521802424) (lf 118756651761676) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416458905) (lf 963883578881130574) (lf 12416458905) (lf 12416458905)) (node (lf 127008023060679) (lf 98964502691892) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 1022418279878557708) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211553) (lf 96766955749396) (lf 3211553) (lf 3211553))) (node (node (lf 10773348927599102173188) (lf 1135032458745249797) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8707800064226900869260) (lf 8456454198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 15234973722) (lf 1958091) (lf 1958091)) (node (lf 3227993) (lf 7969741125347505913888) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286731) (lf 3408231) (lf 108862389141536) (lf 286731)) (node (lf 126455112851590) (lf 136347898544133) (lf 126455112851590) (lf 126455112851590)) (node (lf 8781587041621250719886) (lf 112156226453562) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906676941) (lf 1022420480512458788) (lf 15906676941) (lf 15906676941))) (node (node (lf 1384601) (lf 125353386082332) (lf 127557308317776) (lf 1384601)) (node (lf 16174686377) (lf 1026933971449659420) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070428668052) (lf 9150621000632472748108) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121131061) (lf 78074720927756) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013707411) (lf 125353251864630) (lf 12013707411) (lf 12013707411)) (node (lf 1423205656064065564) (lf 963883575726948398) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 8523620439) (lf 1135039055815114842) (lf 8523620439) (lf 8523620439)) (node (lf 1720444884832141422) (lf 7305658328797149446158) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537319477261) (lf 1008923973201428566) (lf 33537319477261) (lf 33537319477261)) (node (lf 13490512069) (lf 8855473082258443518004) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 1044959917650018318) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326257) (lf 990879889018322966) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597587) (lf 3359091) (lf 6789194543922755797030) (lf 1597587)) (node (lf 15637749927) (lf 8456093724) (lf 15637749927) (lf 15637749927)) (node (lf 101553901350691461298454544) (lf 1008923970718318650) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194319) (lf 1022418282294476848) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 8925921326) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 126450683035676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 1026933971449757774) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 6789095450437302304780) (lf 8121147495) (lf 8121147495))) (node (node (lf 810731505810817156) (lf 123154362794042) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4765294659) (lf 1080987063388209198) (lf 4765294659) (lf 4765294659)) (node (lf 123709823844560) (lf 1080987064327864416) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195149) (lf 127552879132686) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 123154228576346) (lf 1318945) (lf 1318945)) (node (lf 13758980235) (lf 136347495383094) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 138003474448404) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 6493974574551758274586) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3473789) (lf 8560181059691454447664) (lf 581639)) (node (lf 12684976293) (lf 6040240156) (lf 12684976293) (lf 12684976293)) (node (lf 132506252353681) (lf 1117015860944044090) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 1022431477239513148) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9961593105863934074886) (lf 138546786975749) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9002857885867424645268) (lf 1080990361923141660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 1026938369496268886) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 96766418878476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410069) (lf 1026932871938015237) (lf 3825410069) (lf 3825410069)) (node (lf 8412634141899923931268) (lf 1008905279020384308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 1135033558391292006) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 7969714097152671875092) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 1026943867054456837) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301381) (lf 1008923970718318646) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 16845553686) (lf 909355) (lf 909355)) (node (lf 3391821) (lf 7969840201240773361690) (lf 3391821) (lf 3391821)))) (node (node (node (lf 335897) (lf 9060728837) (lf 108864268189756) (lf 335897)) (node (lf 1062952877562298508) (lf 136347495383068) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14430134419) (lf 7896134317226884448332) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 15235416144) (lf 2007251) (lf 2007251))) (node (node (lf 10805715087) (lf 1080962875541815348) (lf 10805715087) (lf 10805715087)) (node (lf 16711622837) (lf 113254932594734) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930377) (lf 9298276023513268551766) (lf 136904298930377) (lf 136904298930377)) (node (lf 1024123) (lf 990873291411587086) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 113258758094926) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 927840487741177908) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 1022435872064864268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178789) (lf 7674692292762348781588) (lf 3178789) (lf 3178789))) (node (node (lf 12148088997) (lf 125353386295396) (lf 12148088997) (lf 12148088997)) (node (lf 1695823) (lf 1117015860944044086) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 1022413883174158368) (lf 2056395) (lf 2056395)) (node (lf 3359067) (lf 7969786161343779700768) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3260777) (lf 14765260832) (lf 548899)) (node (lf 3288670247) (lf 138547525828732) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 1080976068271767610) (lf 1712209) (lf 1712209)) (node (lf 1941709) (lf 1044959919126413348) (lf 1941709) (lf 1941709))) (node (node (lf 1138699) (lf 136347495137285) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 1135020364117164060) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 9298276018015710412876) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582645) (lf 6051198665889813790732) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 136347495350277) (lf 14161207443) (lf 14161207443)) (node (lf 1548473) (lf 113258154016814) (lf 1548473) (lf 1548473)) (node (lf 8523571279) (lf 138546921832538) (lf 8523571279) (lf 8523571279)) (node (lf 3293443) (lf 7674638246268285353998) (lf 3293443) (lf 3293443))) (node (node (lf 10478020867438799912972) (lf 1035945571099918422) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14027399365) (lf 9298239976024551850036) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 1022405086275698708) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522869) (lf 7969741119849947774998) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106501) (lf 3539315) (lf 101166210285606) (lf 106501)) (node (lf 12416589993) (lf 963869282075574300) (lf 12416589993) (lf 12416589993)) (node (lf 132505178595533) (lf 1135024762163740730) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 1044959919931719728) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42333143965709) (lf 112159112134702) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915996995749) (lf 8456454172) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 113258154115150) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 84671790792716) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 136348368306234) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14161600707) (lf 1035953265466703918) (lf 14161600707) (lf 14161600707)) (node (lf 123709555343520) (lf 9150621013826612281444) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211535) (lf 82473304375316) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455658008) (lf 126450683035653) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 44535388921925) (lf 1008918473160097846) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063176) (lf 1022401787874983958) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 87971265249306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3383707) (lf 118759067680816) (lf 1630343)) (node (lf 11879620749) (lf 131948911968284) (lf 11879620749) (lf 11879620749)) (node (lf 8855446076609906966672) (lf 1117018059967332410) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958547) (lf 15235317828) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 8456093701) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 1117024657037197340) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16711885015) (lf 117656200626262) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456441) (lf 7674692288364302270476) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5973155865) (lf 1080976069681348684) (lf 5973155865) (lf 5973155865)) (node (lf 56630687948871) (lf 98964502659124) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 1135043453995942008) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 990882087907393556) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 1135030260460388448) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 1117010363385823286) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133264657432618) (lf 1022420479841370138) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457359) (lf 108861986488346) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1106053) (lf 3624108039) (lf 14765490236) (lf 1106053)) (node (lf 11142328842871013457934) (lf 963882476215304220) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14832787605) (lf 963882476483821644) (lf 14832787605) (lf 14832787605)) (node (lf 2023635) (lf 15235481688) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1135006071070359604) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 112155286781998) (lf 16711622809) (lf 16711622809)) (node (lf 6107586587) (lf 1035951066443415642) (lf 6107586587) (lf 6107586587)) (node (lf 2072827) (lf 6493929531958414721038) (lf 2072827) (lf 2072827))) (node (node (lf 50031738707987) (lf 1035941170838618117) (lf 50031738707987) (lf 50031738707987)) (node (lf 8486466157489772093574) (lf 9150548929844295155764) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 1022398488803180558) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326245) (lf 107762072190996) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 1117019159478976519) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 1080989262411497526) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 1022425977802244128) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 990893083829141536) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 8560081973902582349860) (lf 1335429)) (node (lf 3825541157) (lf 112155286683676) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434513) (lf 963883575726948410) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 1022418281623388198) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033385995) (lf 138546786828293) (lf 5033385995) (lf 5033385995)) (node (lf 12148170899) (lf 1026938369496236060) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 8265105228598277226574) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549861) (lf 7231790286609372577804) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 138547525812278) (lf 1220629) (lf 1220629)) (node (lf 1515681) (lf 1117010363385823278) (lf 1515681) (lf 1515681)) (node (lf 6510288929) (lf 9298185957018279116896) (lf 6510288929) (lf 6510288929)) (node (lf 3383707) (lf 7674674275065304383502) (lf 3383707) (lf 3383707))) (node (node (lf 10805764239) (lf 1117010363385823237) (lf 10805764239) (lf 10805764239)) (node (lf 15638077641) (lf 1135006070600597556) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803303) (lf 1022413882368851988) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211577) (lf 101165136543766) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1155205) (lf 3424633) (lf 114360350015526) (lf 1155205)) (node (lf 1400875) (lf 1080962874132037660) (lf 1400875) (lf 1400875)) (node (lf 123709085573265) (lf 126450683035706) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074449) (lf 1022425979412856888) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887797112474236461060) (lf 117656804573230) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 103916265447573) (lf 1117015860944044060) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 1008919574685155406) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 990879888347234316) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 8926511162) (lf 14429642899) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 1135033558256893998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 9298240002412830916708) (lf 811075) (lf 811075)) (node (lf 3326223) (lf 6936669407425293664276) (lf 3326223) (lf 3326223))) (node (node (lf 1319065) (lf 136348368306266) (lf 1319065) (lf 1319065)) (node (lf 12248998395249496195084) (lf 113255738097718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150666052579047833768) (lf 1022418280549646358) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293509) (lf 7305658335394219212826) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598023) (lf 3539327) (lf 103366441533496) (lf 598023)) (node (lf 12684927117) (lf 112155286781980) (lf 12684927117) (lf 12684927117)) (node (lf 6107619411) (lf 1135033558256894010) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 124809335324742) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 918833288956182580) (lf 5435957263) (lf 5435957263)) (node (lf 66524279136309) (lf 136347898544156) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509721) (lf 9298167937122211463254) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641107641) (lf 8560172032700990390284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563877015) (lf 1135019265209892940) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821735768226848774) (lf 1008905279020417076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8707908163813707907236) (lf 1022401787203895308) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473693) (lf 91269397528596) (lf 3473693) (lf 3473693))) (node (node (lf 55528894308389) (lf 1080989263820882020) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886822541) (lf 125351037190198) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941707) (lf 124809334964250) (lf 1941707) (lf 1941707)) (node (lf 3260753) (lf 127553684439066) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646727) (lf 112159246352412) (lf 14765555780) (lf 1646727)) (node (lf 62125695688721) (lf 1035940071326973980) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443449541) (lf 1135019264605634636) (lf 16443449541) (lf 16443449541)) (node (lf 2056371) (lf 1859804) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 113258623778870) (lf 14027202705) (lf 14027202705)) (node (lf 11585104750433446215706) (lf 123151745237038) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16980386013) (lf 123153758814298) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756220) (lf 6493974567954688507918) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 18143888236565) (lf 1135020364117164037) (lf 18143888236565) (lf 18143888236565)) (node (lf 5973286983) (lf 98964502954036) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 1022408384407977998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 118757188632596) (lf 3309863) (lf 3309863))) (node (node (lf 56628540203047) (lf 126452293746693) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300559) (lf 1117019159478976566) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 138003474546720) (lf 8389501029) (lf 8389501029)) (node (lf 3514795) (lf 103364830920736) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p31074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fc37ec6ef0df946562a29194a33b160413d8648a33700fc022844707d93ebe0c28dd09e8f3ebc7a381851d714666317843d08251bfe37786fea147090485151979ea6061476051958b3e1b048bf51939ea63b040c28fb6a32318bc21e864ca263167c879c62d0c913ec637e90f322611f5e41587d69d773ac475d81851f613ac60bf818b1d61463e2ff86930dde24fc46c8241052e1e9e17d871f8e3e1e9a8c6c2a10d0d462e37a824105f5462642f910c93f72344020804313f623dc8c0c2ef06220b124fdd1810b3e27ec3128581008a45244f4853b007e010c145826b04e208fc18289390dea0a5c48e86bd03fe15ac8a782fa9067210422e8832a30f0854714516ba2d601d28c2c62f087a191a8c1c03f008619242f4826aa303451c01f80430bd20a2c135517f8c5a15ea8bac6c309ba1b8a8a4c5430d3216a42ad48b1916200fc02191490be245d4322826aa2fb135c25848079056201a8bac5e522e945ee273848e819b012406651798ed606ea8bbc6210ad11c9641c872500e91db63f081b50f6a1db2458c5e5116245d6145864ca27f01d489f81e0a2db2014420884ca2a7057404a51458376455426748bfa29603ec373474d8fc6059e421874c81f7059c07d4831909620c433348b1a29245148b686730cd622c43738645117e42f2716d1530ea122fe73c8e3b0cfa19cc029805100aa015c6e78d931c5a399425b8273094222fa8b9c7e50e8721143a1516d889e112c8b651718f0e0a0a8b7c38509a145b62828e80a2d7453439151698ed206f2458c8b1089e110426b8ccc8e7b1e343fd873c91631b8432285b51161263628b898c916313b404a805100aa014c7248e3b1b9e364c71682d104e622c28b3c105026d33366669165a2ca141c284850b195545968b28cbf0a2633828b2c5150a2e327a666d16519fe32b66568519199945968b18cd70a1a32da8b1c50f0a223272873cd3519bf337c67e472fa1ce1cba8b0c4f122bf113c04a479990821e628aec69522b72104419c8330ccd456639c87e790721f9a8abc7650e6b210c39a51558fce454e41c8768a2a343dc68b8ccb0a2633ca87bd15121ee33528a8c5150a3232d28a7d1330f594536422872e99bf145466f514b82d203ee07d8094a29317948a3c28b0c91451633985e50cd616cc3239143873a1b8a8a0c72f108a1d3a4e9c50b199d27464e889d3012944fe3b88722a27b1344393c0750e4e1fa289dc38902aa148c268843122731f9c41c87dc93df27b44f78094a26f03cc04a513582d6025287bc5171951124e148828f0129122e245866f09252d9637b90f690ab2d9442a8615173544b607f8094a1831bd40ba90c096a71edc3d84855973a44b4423885710aa2d4c30587a9172944ce4158812a1f71bd487d513190aa1e9c387c6f10e1e197c17d512fa172211a896c6f50bee1bec348861117191ff642587fca1fb14f487e512b86ae15a2384c6070e1144a621b840ea24f0e6c04a51258ed6448e39380748f4320e43d047eb8fd61e963fd87a4a237134c88d51218ae616f240ec81d0bad1c6638c8848a23f106c31e511d869a0f8a88dc46709694466338868509191fbe25e848c8973215c3f7446988d211ac01944b3897219dc25951178c52445637886b90e1d444e31785f4a2230ecc1d88032a21f1bc437d871b221b1bc435a86210e1d15b629e856c90331514318836f0d8a15fa3fbc22f04521572381c7030bae211c42b88188e3b1c743fb47f190961fc2885c3af075a00ca884c81110b5441e2a385490065441642787d390561f4a280c5010c261c32881c63b220321244258824a1ff16e441147a98c361e06378870e8e3743cc42a43f78a7a1ea43d687190e361e04407881d04f215b41fb85d690232104408481b9036175a87ec3570ad92d4e35c8b52a1f70a6417d50f984820a6418150f789fe1a8438350f58fde43ce42b8846a1e320ac3c250ef807e044409750ed85ce01d43d1872790421c9a2b8c33106e5082e02a857104150b3e021822903a207d2162c2c50ce20b3a875c05504560822874c74321cf21143b350e581c206ca088c111021e1a1a871c39108021152870c6790d0a12c286fc04102c6025286ec573072a433a86dc5450aea17d286cc057066a0eac1b8500b8a86151c1a75003845608a41345001a0020df41bd9002a003402c1c19000a1af18c41d585f4a19f015486750d580aa08b404a50d3821a04ba868c10d02c604ba867c20d00620dd2866c057072a0252865d0190c6e404a864c10d058204ba863c0c70c2e09a23b8c8450ee14316114805503a20832003c0550456083a000c011000e000403a83590e421f0e42187c2a187110c04a471f8e3e211c38150c18602199427d50bf8dee183434f8708a17b0bd417b8094a1770e7c04a50b7a16e1c0c423871f0f4e20bc17d85d30ccd42de2e285c90cce0bec41988410f55341e85b8d06a173215c3d344578de20a6435c8303214e1c3a228c451011a115a1b4c369006542de2858d48a16b1bdc30a86a1062a1c22859c5430ab542c63a888390e7142be17782c8a15b0e64371470b8dee1c2a855c1f32153150c1a68562a14f2164852c84b0f51428e14b82faa1431bdc384509f873616fa84ec5810da1426e39a88430fb142662eb88591037212c40d509785320c022dcc85710a916de2db80930b71) (ReplayFast.packedGroup 6 0x48745cb830718c94876186830b16c5486e116820ea43302341a7521788ce123290ac08908b5098613085f4a42707cc908c6110ac5483e42c920d8e321bea905c5ff24131a4437d520783d609a2902c36f0815480e2ce86e2a40308dc17c51ff85de1b928fec7b70fb947ee01482a0a3f312f436751f78e361bf28fac4ef0b4a1b8a8f9c467091147c6809900f07e63c1a8f7c22f041147b608882b5025d47ae18686fca3d30cf43da8074a3cf183434f8706a3cb0bbc37551e3a02a403c2508f908ab716bc2ad51bd8c1a46f28f0c69b09d61b9a8efc719107947761d28702a3b713f429751d9887e14da8ebc02f06e547560b584f2a3a7072c85e51d1847616ea8e7c68d0b0a1b423c6c78d0e4547360b1812ea397044409751c9a03240543668ff8a38f07cc16351c589fa14e28e1c7130e6d47060b38714a37f1a9485951bd8d3e42ca8ddc4fd069a119c26986a50911465621a83ab223b183c27e911ca31f180c37d51778c1e1a941a690b2a2cf090418586fd22c344bc17f513b8c26140c383512b8b020d442b447038dde09041858702a1df08e42dd50c985120a1404a50c78e461e3414150c18c06443a85bc4bf0d9d428e1208302a12f08e42df440d8bce1032758c33106e9206e40d880e91fb1c4438a48578dde42da425c54323292116226916090870e9c860484182c243ba41fc03f218d156e2a1855a907303a489d48378d7644aa41ac67711f920be0c68eb090571bd485148298096459a410c53d22ed207e305918e81f708dc07d481782c6432217fc6f505fd153e29d854e824700e409145698a7a15a20f1c03b03c5079601d81e483c300ec0f0433f807a0cfa19ec03d06790d0601e8340817b00dc05e40b9806e02e205dc037017502fe01b80be8273012c09c4137809604da09dc04b027504d60258134824f00e409340cb8092032a067c049019d080e0268202840b01341024201809a0802094c03902510d0e01e834283cf00ec0f3412580720492406c6f5212d0d6e027835a86bb013c1ae4359809e0d621afc04f06bd15ae29e856a8f9f212c3e748039096200a394c8570e511ffe42b880c8033208400c477d90421df23b9c8210ee51cce41087328fbf208440b478b90421e2a39dc8210e751f2641087de8f8f20843e447bd90721ef23bdc8390ef51d4641c87508e8b20e43a247b790721f1a3cdc7b70f351e5e3db87968ec71edc3b147d58ffe1f523b0c7ff0ec12076415881c900b20ac41447fb908220fa3c9c8410f251f0642088048f6b1ed43e047ed8f6a1fb23f0c7b50fc11f2e3da87ca8f671fec3d9478d8ff61e323bfc7fb0efd1dd63fd87748e27211438947bb908a1eea388c8430e211de642187788ccf20dc333472b906a199a394c82f0ccd175e40f85d680eb1cac03a47238e5201d2390c72300e91c56390807480331c5400c47178e2e0062389c71300310bee37a82fa86071bd418142fd8dea0bf2180c6f506011bee37786fa8e031bbc38044fb8de613ea2a8c53b0aa1154e29d8552a35b015c8d650ad8c1642b28bfc54522fd23b621b88ec90271824409519b8c12466a458c6f711611c2637b8708841708ac10547f78a861fda2b8c0570ae1140637b8500a1a3010486850dd845e4372869c04121a5082602a8208841b0154106421180aa08421bac05706e90dce02b837286e3015c1b8437780ae0dda107c055041d031e01f80c683b715240ed43398a8e0ce2097c041025d035602880d48aff15142bf414180a605022aec5430ab915862a185608afb15142be457b8a8a15ea2bcc5450af107d602181f4869f01141a7455f8a86157a2b1c5430ac51c3637b870c8e0f1bdc38351a58dde4692424c043109145263029148a017011480547118e2200628dcc0ad0be946de23c9058a36b416c82b86cd208d46ce343811d235d11b6236846f006546c67ff90730a4641d28d7c5ed0bd602cc88351ad87fa0cd41b951ab8cda19d437151a98d32469e2d486e2a34b1bcc3788d16866f0cdc8cec057096546562a485ed03ea09aa8c4c69b09da1b9a856c28d0f61156e34c90ad0ab5460e7e381811d9d460636184b50cde1b9a8bdc6c30d36135c3734eb58c52188459f43378d8612cc25a833706e527ee233848e93db14442858cb48ddb1a6c8bd46eb8dd619a437649dd8766034c05949cb82fe062c75a48ed8c5e0eac20848af89c612ca424c07d004a07d2409c62f086e19323fec69b09d61b8a3d8c62f088219323d3c2ef05891e163d887b723111c7e377871e8a4b05d44e5401f8082010c8c0801e87ef14f431286bd234901de29287fd1091007e4fd91a30dde01148a48077003e02144578209232a1e9c45688e711ba23b429d85ff04820a6417d81ff0d7a18943d683f710561e1447047a793f6468c3d388ae8f0b1e14409862f04ea46742b549338b0219223d3c077010a007c10491950dde01148a487a7118a24c44ee90a3051614f40ff86bd0c4a1eb48c1882b0b02204c2b547a7852a1a4c377803f008617fc49988b5051609ac11f87a6926701dc042801f0412465401f804313da0a2c135823f0c5217fc3498fb1126546960ff856a9267443c49951a3807e010c182918f851609c27d8c6ef1f6123f633784a50dcd22be46d86ef008a452434988fd121e22bc85185ff0e3d27b60229149231e27b28d0c691233f)) (q (ReplayFast.packedGroup 6 0xe4c1c780910d52123c233846b02814dbe04886a9009e3c9c6c98d9102164dcc79082b526dd4dce0278f270726024c048808d0d5221aa890c22f22414dc6366854d13c923a6154854d11d14d960a0802f25ea15dc1ba4861809a3c440ad804f1e4e364c6c884ad03b208340cc936506ce3bf497481c3064a0ad486a8f231de2061c430486b809a3c440278f271b263644435820d005a07649b7c4ad028121ae795804d1e22013c79380531b2636442b9857726ca3cbc97a86cd028221ac1b38094895b12b4257868680b3013c7938d911b2612bc2568687092a3cac28f804d1e22002402c805b0ae64d94797936f0d9a3c8497482a305660ad47918ef1037606343b3874302454dbe02c805b00be45129b6c7e726d71da40dd50cf8122023c8675369845a08329b3c10b02b205029b2c5730aee1b8a9b1c15902ba3bc41548f20a2771a8489d457b83ea0b3c11a857aa6c30584097535f8afe47bc2bc535d8ac608d4859535b8c2e09ba9acc16521a54c6e346931aa43f03f490f53578a2a28929aac5370392072c9a885b326a7193c19486eaa6a342f404a85b50dd54d3e21e81c7269b134c29b534b8a8a1b149285349891e0f7424653478e761d6a928c46724a11946249864f8ca2176432753458c4e288241bc53d106d43d687a84faa6871ac425f93418df6477e8ef86cea67f1ffc423533d909e201431c533b86de1b1425851698e4a45a299cc58f0d9d1c36281870ca1af151486b53378676153a99ac85b0ff61b3a999cb5310be1e02854c6a521514cc618a870aa65f1e042e782fa8383070426f85368e572074395532da4d21e02995c1c523b14ca630a8b64a64f0e6c1a7532586760ef2416c7d510594c8e2c0827b0c7545261a691489a0f186c356858f1a0d1c2e350870a9a0f341c3c05313838e14d2904c26904de0a2406350ab8c2e42aa571c5fb24122b8a580c34506712b8e98985fb263e0c14186830b15c62bfc58086a903e61bec3458b0709ce0bbc34e93218cf20b1a98fc5fb0e014c2e985885ca63b07cc3088268904b200c4125283a506216a98cc58f0aa24c64368531b8b1e153a98cc80310794c5e2dc8780a62b121416253138bf6142c512930f15f94c46138826d03d60924019530f86161c02986c5830a9d4c2e402863aa613142c51253078cee1ba2982c5fb0df54c0e34983090df94c062fd86930df54bfe2858afca5fb143c94052fb869a1242918c6112461341e87f8638902b341c691479b87ee07fc40a879b05b11b6e2da801f0129045e228845b01e6105208ac115022e1b6c36a8686a5f3036c0d952618552078286cc37506e2436493046df82ba1b7c36c92f782824bd608b81150d0d005600a800d07e603341ac92f38f961cfa978c105024d0fb62ec85e707cd0f961f685df07c94bbe1f083cd0be91db6074876d08554bb609182e50e931e943a452eb8c221572974c15d045a0be22aac16702690f462aa83d1069d4b9e2b7840906e54b9607080370096041439092e38e864b6a970c02d005205f296fc18b017d4b76321863f0be94b6e0c58124a5b3041c0bf8124a5af1eec3a1807300de0494094801503be0d0296ac5270c994b4e353856288271f2c3ab440d881a104a968c08f09e54b3e82883f91e394b3607f845aa597022427952c987ae116a963c0f908b14b1609a801304014b0e334867709194b062ec85e707d13ea62518fa8a57f05a427952bd8126022c22c52bb8b060cfa881c5fb22054ae62909054a56f0e0439252b58bbe17cc13452b387920f642fa52b1843e00ec0258149224511fe11d83a10dc21702239c47308fe1a1a957c40301a9046608c92ad814605f2955d1330e554aa608c8686a54f041409241d583aa07d2952c2bb025d4a8e1148208a543048c94fc00d01714a762548140a5371b8417c529989ba050294bc0a3018d4a563ba8748a527026406680bb2523453439b528f8246498c09b4759821205ec09b87510eb11c3e2dc90b90e1d4a3632d866325171e04853d0a705f511b605280f9018d0da6236926f096204fc1b45289846207d2881d1030df54a1e8889260a50b1d4409b5127808a449a6d2c039007a3692941c7fb0da14a062858b18a4ff1aa4234848e99eb143c28a8cf4a4fb170c3c0527ba2da153a93cc109026949de06e80db1fd949d604e80cca4e703a406f8efea0970e241c1904aa4e30e24735526f88da12d2884c6b5221a4424410526d8cf21a1425a526b823a00ca758c38f1d6149a63fd885a99b3073c0f049d399ca274c66c52678e361c02932c31f20bd498e3a1874ea4c318c42fa525f8442448a92ec68b0dfd1cce3998746a4b70e9c1e152598c522cba92bc6030e0149566128419182d494e30a90a0a4a31aa4343524f8c2a493618a90a0a49718c4362836f0af149261d085c0a48f0a548ad5245861220aa3d9c7b30e2d490e357915aa4831a8c18990a0947f0c2c1848a3ea47f44442fa51c78d4e471a91ec4dd246548ee1d592058c62481291cc58107ed320e3018c82a46f028401952358d821a72919c6c30d3947ae34991ea8d3b1a7417786e6a46307cc2ae522fa2120fda916c6c50af548ae2c0857a98e70ea41d38c72a1571a948555229861a1a4c37f52278e52211a892d125036548963928738a4471a2c8c750af8d3a42ba910c29905f9487e07a83e6a43b) (ReplayFast.packedGroup 6 0x28407680c6a857128c1ac5429846a4332a13c10b02b91f6621587dd0fb21ef439a833d00220332a12c39d0a5a13caa11c01101755086051883ea56f013c95b541f803a008c04a541d8036008404a541b86fa0fc42154e37a29a38da3a4c749025150661ce80fd08a50cce199834e8adb20c4407856ca82f003405d54158d861b041ba5413809e0cbc8f452d9829a4b62a08c11b02f9503e15f90d0814f029405385f4a81b00e40de87670ed21d0c392800902491fae3f582e8a81715641a7540987ea0332a03c3f30199501613980caa78300e49e05403865e159c1ad428d8c160a32a00c4ff0e154ffe23384baa7fb00fc07a809487ff0ffc20285f4a7f70dec1978359067a1eec3e253f98d161bf28c2c60523094fde20384090be94fd62508136a7e7041c1548122a7e3023c04885730b7d45560da91550991155e2ab82cea7df1c8c3d282e4a7db00ec0a5804b071a497a8b9c12522e613229f5c02b01a9079610a81cf03c94fa623384d70d36123a9f3d26302494f963e39123000a0d62890c0e722414f8e05580d4a7c306d48748124a17703fc85d53df841a00a406a53dd807a0e1489153db813a032a417c82f1d26060c74e53d98d461a7c0fa524d8c2a19b492653d783ea09a26e5c4a11b95200e2a88803101d4b7e07092dea7ab147c73a53d38152441a9e8cddd0a46376a9e5c5ed27954f3e6d18e0d1c7a0aac6d053cd81b636229e5c26f277209b29e4c2a7029e048a9e3c145230f041409a4e178a8615145c6cb89171a161c5c54e099c12461c70b53c5855633629e1c155029a36aa9e0d1230e8e04929dfc043007e09ba9dec0e12777026c05c53b98a861524944539581d603746c44e0f8a060d3a5c8d3951721368e7078da3054a366a707c2a70552383a9dbc0f301424ed61eb80c69c13088410d8e08a27f073c89f53b3a76606340c18d94a767368c0bf8dd6a71703840748d6ca5434e2c55f4e378e864a826b4ce371ad2062c6d14e37831a38da9d8c02100f2031a9d7c2c113814eb673585231ce94eae05080d4a753400c1064e37831e356a70ece1d1c6e085c7144e1d844a086c70e53a78a42147c73353a59b56148c6d453a38ea604da9d0cdf902fe376a9c8c0e101364e429cfc81d0f5a0c029ced3631d05341e2fc8d06a6c7150c2a293628e0f14ac383539b829612749ccc13726fb1d342645363a6c64df49cbc5870b1e2b129cac58317294e4e06c912280b7056402d539181724e3e39781b4a71b15543b249c18a8615244e0538b8a86151455d85851571348e68d8d190b1e348a68dc5850b0e346a6fac54d1be94e260a38136a70f013c0258dc2a70b039c8635383818e009c09753818cea1a0425a537f9d0639dc3668e46a6fb150c2a28acf959e1614563537b81a210429bcc5d509f54dde2a18549046a07d2146c28d0c99402e89d900aa6eb39dc73785231c094dc61e7936f872e0d3a9b5c287047619229b2c2d11b7121ae020886aa6c7150c2a292c995922b5c2c18ad08f6b01d43da8342a53b0e5c07c83d308b548c685282fc8f0b1e14415514381f24b22890c72526d5433e3c68280995b03e42294a118cea19b41cf9142938308cc0fa48f3a2ca32b2435c10d0146441a3efc091011e16ea393c39f0c8a03fc22c46df8c361ab43c045998d4e48c22bbc5150a1630ba243cc2d0a1e30ea093c3952241016602580591df1017e39384c880bb1f1c3f440599b263644027804d1e4e3c4409385730aee121c02c86e30dca12a436f40599b22364c0268f11009e3c9c0938577090e4bd402c815d1e550166435854b00b2013478892e91e4236446c9804f1e4e049c2bb848725ea15cc797856500be017436685990fbe1fa49bb9375028121ae02c804d1e224ba47908d911b26013c79381270aee121c97a85731e5e0b3c785886b1e561b34479936312fb0aa4474c12f1de10a860ec82a090d701347888d911b26013c79381270aee121c97a815c890f013c793804d1e22049c2b98f2f0aee01646c98d910ce21a6c35292e9059e3c8478584871e5611cc2418f2511d23bc2430c2cf0e9718448594127809a3c440278f271b263644093820d005a07643a584ad219e05023a5c04f1e4e01347888127041a00b40ae8f2b218a3c2c02c869b0d4a4ba479084871e5e0e542de44878d4a1a6c9b886cd1e4a23cc24382a91de105760af929c824f013478890c51e16013c7938093011e049c79584a906ea00bc0a04127809a3c441168f21045e3cbc0478059097a1b3437588f305523bc402dc10b025d01660268f11009e3c9c6c98d910d52016c25681d90422013c793805b009a3c442548f2b0e9615cc1b78f2f00b208b479086cd12fa284428b89c080b3013c793805b0d52049c25480591e0e218479081c310d5049e0268f111b22364c0278f270d52016c25681d90952023c0ad820d00b23c1a02dc04d1e22013c793805b26ca05740af90cf1e423cac2b986cd1e5d016e151800900b64d9409693751de21f943a18126a6cb4dbc354804d1e22013c7938d931b224d929bac05b00be056c0af8f071e56147c268474ba6de1aa4151804d1e22013c793800900b6364c6c886c926ea3bc4093874b0fda4ddc86e936502ba057c3755377809e3c9c02d805f092a12a42668f2aa6eb042c0ac814126e71aa425682b522f54dbe9b7804f1e4e))) (q (q (ReplayFast.packedGroup 6 0xf9aa89c0af29d13aae0c88eaa86db0db49af55118c1a158aa87c0450086158a992c58126495436413863caa17074413552438a7a490a00cc12300321d1aa84c25705894aa61c692a88e5b1c44396529989e24a62983c66f260d541e1c58724aa0b1b042bc5503874a20728eec6030c564772a80c62b10391df602a80570afd0806100877d0ea5351e30c8d46a9ff024c10654fd874e0f022b5c6190b0e1abc2b545cd884a038431e85cd078153ee8ab81b4a71f026c0708181271d53e630790b2a9ef161c35786d0a31b00bc018918ca9eb106ca4054f390220fdaa78d133106d53be27d85d505fd53b630e94e68f2b1f543ca54eb8fba506aa74c11b02f9539e20d8638904b4c6c4128638a45712e427d4fc982fe3f2213ac4fb0ba2456a0fbd0f1100a09d431d81f724551c5e3ba8716a9cb16042cc41db853a091c0ed54e3808600fc13354e187560fa2923c6b3248d447e30e911e9a8f161c31d4d3f9aa234fc2c28d4687bf163c6a543cb87960f7c2fa54df9f923fdc0c08ed2a63317e498c54dd874e13eaa6dc0a7018d4c9699290b2a9b301d43f0842aa9af16040ee855ca9ab3fc47b2817f1f890db602b836d0065534e2c38d3aa9a33454664851319e11fde9ae85bf21651fd63fb820c8baf0e9c2eb881d16a61fd442146a38d46493aa67c28b0c161932990c6692641481e1239206a99b034420654cb8b9e1e020f5c5ff0d2215420edc1eb03b5430e22490c2a993163c941d2830dbd531e1208625273f1bd49cf530b8c3617e436f858f261553162c283f6a9870e541b854c18d2a163ca5952898c2e4d6c944826ca9771bc43148241103a1eb43fa83030cca13ea904c029048e4822401c5f90b06200ca5d5269a96649a436f51f7a3ee1e028afc44d22bd52fe2fd86930d5a1b7c2c7885d10b6216440387fb0e32154436882a50df952f6981912f248952ee2c183f6a9670b7c35986d08adb14f42b6540d829a503236dc5b30db54a1e2a29286a1331bc484c54a78bf652f2a52c5fb2975526611c9498a5c7053497153e1829a4f823edc0e50fb5504e1bd9412a7cb013c9f252ed829e4bb2999c6b92665527e0ab94b2a80b0e24a52472787221c9a93fc09d280915de0a3927e890f15dc243539183024e4200ac0df00294b960a392e4a5f3054c97c479b8d7a1e6a946c5cb2519212e2ed884aa22b186c88a548d871a527a9f9c14f27e5518e06f9462a80f037ca03540981be5022a01c38728054fd60a593f4a78b08549e253df81e24f7a9b5c60b26d54b6e0a692daa5270364949548b82964bc2930c21f24c147d636091f4a39f1abc8e744c782be131aa2cc23528b151be11a94a687a30e7c1e85453872a5232a12c39f291550660b49424875f0ebca37401d8256007294dc23b2535502e1cd940aa79708bca2953bd8a5a506266cc21519b14c6e2fc931aa757176c9e552e783024ef293bc39525cd20de3118836a4e7037c93b521381d649ca414c1451051208635a8820a1f31bd487c48178082205a02cc04900b11c3607693aa8d4f1a9c90946138c261c328d6c391235922c62ee88b08ae30e3c2b85333a66643ea84cc53d21324432a5ed20f2229522614f9488a97747dc88a517382a245caa5ccb5310a61bfa89ac5c30b924a2a265c2372269131e255814080e3131c03884caa96f0e240758714a96b1a942b054598736516202ec05d099152ce36682e68afb1b142be54b18096052c39254af843615340e781e2a7c71a642ae51b981e203549f191b8a95b18bc32594ab8bbe1042a54c4dd0965529e2ac81f4a94b14741fa842aa947055c39254a18c16192aa4fc1570d9a1342a4ec5e90be61052a4dc72f21c9526632292cd21521702393c72706de522aa4bc0f907ae4a5aa4ac5d90bd209a2a49c28329231e2c3b550bb847242ea057c0b1015e17d2a47c0fd08b552362b7840106e5522e3229096a88303e4a205489853a00ca951c1d12545521e0798452a90b18bc1d586090be9520e30183a7077952061d283bca3d747ac14a9226906b12cc3618835096151fe2a385450d0219d4258947d87220dcaa3dc60716c942c693a8109216151e639a8167019a003409a52cb811a4b2a13bc61f04ed51de30b83e2a8eb213c4038552a61b17e49865473860e0bf2a38c5fb260551be0618249016551b61208456a30f04148c3542b87060cbc1f8942aa54f0514953534ba69604ba3edd41b07e21f6a954d1230fd2133a08dc11b2551133636684cca153183c854425184a217d2a1fc32f287d51ae1c39122a8d300f41c19122a71f4e3c05d54678a4606eaa32c3930129518e04e94069a37346c40a5461809e45a2a2fc3b5085551061e980c6a76b03e49da527f82fe06d28b5c09b288109c60c2809b01ca45aca20426784ce1784138401d804e008c00e802d24fd5176209835ca16342c409a545b82d24ff2a2cc5590b79515e0c59455837a38dc3b3529b82d64a6aa29c5730419514671681baa89f0614a11544d872a0dd2a25c74b03e951261ee80c6a71b4e340d9544781ea031aa22c12321d206caa21c3d308a5510607283bb0175508e04d80ba8fb71f743ed87b7229a508ca1fc37d06b150f611d8094a87704d417393e78f4a1d528c3c14527ce461aa1cc5df082950de04c80d9019950d62d494338c0a1922a18c113028150be3b381baa85b) (ReplayFast.packedGroup 6 0x7ec17194b6876f24cc50f90b5156a24cc51490b517261acc14c8a3f16521b7c42e86a9100a1f4c30d86f504824a2c0c483b71a0642ac2cc81f30d4e31fc2c0833b0bfa18e431d83c3082e106c13d83a3196a099ca4a942d08210ede36f885d100e216c30d853b0bf2341c98d8833103a13f41db8c7e947f42d4a368b28945342d4514868f0dbe216c3cc82990d660b7c16a82d70ff652cc2cb8ab503c7216c3fd86d30f260c1c94582ad0cce0abc0f184992b0928a685a8b7c943f1a2caa849c582ea51ca499c9c512665624185868b0d6628fc51482991562171454090ab158e14ec2ff8a7e938b24cc4e28a1f05321acc34585c52b120c241858a3b14f642ac55c853b0bfe289c53fc2990dea5494a36885d21f6216a50fc2990d661a2c2e2958906162e4c145860b23221acc0e3832b213a0b6c42d87990ff60b5436885810c92193c316844714fe07fc50f49c592662714ac4830b1555540e0e8946ea68b180ca8149c5ab120c24185868b17260a2ca71956d16f6271284ec7812a4a4d124e2c2db0d66221451c8a2505da54948af885b0c9e1fec84e4933926642d46878ad902ea51b45a24933a16a271449994cb958242d40ba946d166524ce4e290b517261acc14c828b0c164644ab6955f12660b6c3c0885b0f320b54a65946d03fe05d4ac749338c160a2c8c890b517261acc14c956d2abe0b6c3c0885b0f321fec16a89332997145c58a49338d6651b40ff817515a62b2c316868d126543ee8ad84f92b41271685a8cfd0d6642d44e294cb10b242943028b93156a43ec1838b7d03e642acac949c5a16a2e4cad48859214a340c55a89c5138e071c34690fb05160c1c1958b7d16f60bb4ab49566ab5342d435995251651532ea658780ab1f2b4c145872aa997557cac78eb48b8b463c2e284f7108e16e485c94caab4f0a2cad2c60b232120ce3fd8832ab47179c1f555a18dea18a4120881c906714ec34688332b354c962fe83a708464c9431c558d8d1e52ca1dec61b053217f421186390b0242cc19d83c5077a1754999818906054a3642d87fb0f321e4c359829905be1a3c183928d055e0b5416b928b2b1a0ab298ac1f3262a1a9aacfc511151556762858a38ab374c6c99c833b097a122299cc68d26714a36359829905be1a3c18386d30ff64a32accc053027a457aacbc33b09214886176915ea1f7488487d817504822ca2acac60b2b270a2c133949504d211b4a674b93860a2e4cac483152b26142cac85593860a0a643598b93251a1fec3cc879325160b7c34794b3055e0ab416b82d50da6086cac6c4bf03c656163aa882883c7073c0f14b93862a0c14ac2958917260c445c24b93860a5624ac286b305324a2c18a9591172605d45164b93862a561418295892b1a5644359829925160bf45a9851510be4434590846709a64cec1888b92ab230c445be558d860a1accac49585062a0c14ac886270f022164852922106225632ac8c31116d9563e2cd9184ab1b2df40ba8a42ab17119c26984b3096a19a43628571091d5626359868b2ab956163479584a39f161c41b420388ce080a3bfc6072321080e269933a83c71dfc3ba8203239e078a3f7c6d3023e1fbaac3c4231a0d561618286b30532199c94687fb0f321e4c16f94b3055e1b4c16b8105028a0e3424c9398ab0705d4a6e558186de12ea13ac17504e955f6abe85152aff1464545557d9536145c544556fa99e19242d1915eaabf18a4ab7555d853244d437e955d2abd55ee7b98f530306063c7a292971d4955e62ef85e70c9155de045808905f155d63628367096155ce12582590be955c60c48ec0aadf189c58a54cba9960c0aab6c1c7065552de31d8639296e1b3aab5d0eb06554aae29e92ab07ed55a62c0915f0c9d16862d086c50c5a0d9c2bc55678d662ca4a92885b0ff61b4414582db0655559638681aca8db18a4a36556398821454619429b8a820a6c39455618d8a12d2aafd13523ed557642385cf217243eaaadc2411061556685c882aaaaf1c6c905553da26a47dc2e78830a2ff18b4a9e859b0d8a43ac8bf493392661b4298bc60b0c9120c638f82fa8e5718b4a9e45cb8a761caa2e2c8310b8a172c98b86fa904b163c41254a58c365292aaac23721bd489e29d922724152dee119949526d52dce0ff87ab0f320b520dccb730a2a2dea0dbc1b700d206e2aa9c587229f43e48a783f6a41b483441e553d8c0a54f2aa8c61b294d4de60ba93790605553ea7283f6aa9b08bc107554b83fe15aa418c6ef1062456c42c884d24f955262c38568aa8f0a2c40940af815e05f2aa2c5450b6e3a0aaa1c0a3288d550614b86ad251718a4120928aaa7f1f24215553d8b361922a80c3a92a0154ee716813aaa7317a4136527da4fa1beaa9bc60b04d954d62438c52a2c3458437f553384820c0268cc58f1a3152e618494b8aa6317e440e53df84564f7aa63c53d298d54be83a90790d9a417a15bc2b70d0d54b60bf8f70aa57010c02082ccaa530dbc362863126bd42663109098aa4f166c92546f18c5e10dc32546678de2199aa92c6290f01548e2dc86deaa43186c2fd91f6a62f4c5c423551fa4162ae2946c7ab2a3d199e946866722b62d4ca8fc85b265d4a362e9928ca97352e4415551d8a2e308aa8dc09901b202f2a8cd0171f02062c77455178b36192aa70c609086e5382a8ac4370756)) (q (ReplayFast.packedGroup 6 0x43f266eccdd0a2a33eaa87c0a30065540635c8bee8b87199432b85cf0b8620c2a73c6a9008601041654ad387562b4a89fc04d227d532e1858830a16f1ac485b543f8c3a50faa64c28b0c9d49ee2ff927b241553162838ceca96f41342a69020a96719bc33484df027a12d2a53d015031e3b9aa4fc63106de20cc0d2841498033004535548386a220862c28820a8f72efc0f18c20a8e7144461054458b72445aa1fc58f29cd47e63fd91f8a87b3114a0dc1e317c930060f18c00a80b30a40f18bc8a73331940f18c049773078c5dc53398c4e18a457c53378c5a182ca71956ea64b078c52d53238d6e2a9298eccc90a12345298dc30b157d4c26515911714b14be61209500962b182c145831116294b162de864ea51b182ca4a864ca48f19bc33484baa3fb50fc8fe941aa48309fc212863ca47f160c41b51e781fe11528d3c1071a870534a22436b86d64d7a630c6b92ab9317e35785fb0b0e4d0262ec5fb0ad64cfc37d47a38f460b9262dd0ff0f0131562c385831a85312e273869b0dcd30fe2058c3187260dd260ac6c30dd12eae145953696c30e7ca1e4a6b98c230fc535851518612c0e18a870894d72c0c5358c61251a48fa535cc6117561ae49238a6b10b21e02535cb0318be1c64535920b245231545b08c4b18ba1a2c8c790ab1829312e35286c309ae469a581cc61160651ec91f4b03a48e2eac6308c5b23ce317461f86a10c2a2c0c88b885d0fa6201418a94010c26312c60a9587264a31528f3cc3f18c2479c920528f82d202541c9839d08194a3662d8c6118be491c9468b610d264a3a946cc5b18c2317c923928d251f529c5d5528d98be1a2c91e8c5ca4ff11e41f6527d88ce135c25a5247960618a463052418a16312a91fcc4b0a1630fa910c22b0fdd479e269846709fe1a8436191e722f614bc37184b10722474289fc215227d1dee3a8877b258947ae04c80ca9037206c1fb5173811204ba88fc6190ad107ae0f5916d241543ee38b800300bd1fce30487f2a16704149e0509d874e20725bdc7d329050a1e1438b7a9cdb150caa24d1f81be5012683c227293d340e06e927e802b0df400a4cb583064be22e2c6050b89321e304951498ff181c9204b93a19a0254028840c97171a4c8f54acb85d62b2a5b9c59b22ed2d162c28d40967f0a645b9889e962b0cac32682eb24412b661ce84528fe7111c32645d38fe61fe48ad8b530ba60c02569c43708152b2e11a82c4955f062c94945cd81ce173253fc5870b0a2e2a53ec5071a2d29e62838d049487141c6884a3fa266553a306c60d2a1d28b6145831114531a9c0f9931d292a207c1249441299d27b6897889e9267186431c4501862a1402469c509198922862c78acc8eb302743ac489f8532462a443c105251d20ee2fe911e90671b14ac0455d8aba34b23f7c24704111ece198834e877b1a943a5434b8c3618e20f1c34b03c642d435982990dea0ef441987b30fde217442d853b0d1a44cc3fd915b298a117441d86cf097a12fc2858d0919aa4cec4f6483b8d6642d40f1834b0f660ef43f7883310ba44cca62850b1a1216044f6850f10751fbe2858d028abb142c68743bda16a078c1a587b328da18a444f8859214a217440291330fa61844352855d110e1664855858107ee1fbc0ba8c7f1a120ef42cd8d0e8fdf2ad45428ad30b364c9456c455d8d4a216c3fd87990696078c28d90b50d660a6416f868f29660b543698581043612fc8bb855d251a14140ee87ef154d227e1a581e3216a1acc36f87812a4a2d14aaf8eb50a1e166c9258b20910f142c5be483ba49633523f7c4670f261fec3f782b0906754943d9c50b1651171631695168747180c2ff8a7c86971acc1a595890616078c28d90b50a0a0e8c85593092a4a216438c920b0a162ab21d1c309061656721a5d58906161a2c3598299069617148c788470b725494512434b8696562418581e30746142c53c43a3943e5624185868b03c61acc30b90ab0b2e0a2c3d98aad0a7617fc512952510ba201c89995a1298a0e8c557862d106610dcacf48338c960f8c2c093368f67142c0f145978a162ac21a5d58906120c2cace81e285c320f441d87190b7249f216cd491036507ee317923e83c742d435982990dea24cc31a86df10b621643c987990ff61c6416c81fb05c20b7c34794c129660b5c16a86d30b02165c2ca814b03c651c468f86110d4a45dc2ae90b3190e07741a582b1020a4f048b980d7084a126422d8e6d248d0b8685a81fb05c233f485a81fb29960b860fd89330d1652941858aab0d1624cca52830b03f60a6435986df10b61e6416c85c51476221c53d82e121562ae238bc14b27310ede01d871703c90b66026804b05b10c3e2cc9323263907ee4998a1f076e24cc36f885d216a1acc14c81fb1142227c419817902ee234c52182e1159642ac5428a2d0bfa0e9c94595a1061e14fc2a087b285c31b7c42d87fb10ba201c35982990dea14ec346930b2992341c98d933922b603ac17182e1070a117c02f48d382ee1b7c42d87fb0f261acc14c82df0d1e5304a5986d3159616042ca86a50c2215740ee82b10a2a45ca419d0b528da28b20fdd0b502ea0a6436f8859214a51b418185d5048609142e487f110b61fec42e88052266186c27d851508ba195c23284630a2e1acc46988cf162a2c8438884d326762cfc2b594f70b0e) (ReplayFast.packedGroup 6 0x39dc0738153249a302c2ff91a1109e201c2a78385218d3616182854505ba300c357854317fa1a342c284bd0d9e20f438c91a1249a302a6a0c2dd27ae35041458b409a830a2c5a2c5451806150c5fe951718112d0633a85430a8a19b4a8086e4967715142a4822b04192bb67158df0938b01042a4854701520434019471f8bf617fc6a042dda49a0b741828b450a862cec5a686910bfe0c445768b0b145e1c7c14a8b45138a2caa16ecb451682374c9eb8e3d228e1a0c3368da31b820b74a7382c90216069c0d081ab220e375c6f98d85012e054c06d80cb16162cac39a81751c431d940d942dd85ba2bb26d1d3d71c7a15142a482d11b450b762a2854905ba368e1088e2085bb4f5c71e82dd0546150c2a482d11b82392c9ed808f02b207d46d14e4b85464f5c71e85430a8a15242a3810b1b464ddc0fa8e510126159c725813f06e94f6e0d381a10356375c6f98d8501b64f6c39a8765036604bc9d9514780a601548a35365a3162e7c5b3830b1489462e8c5830d060e31b28c5cae1061229ca6e9cb45249a462a6dbcdd31b6e0b446ea518b969a2c2c1858a2e9c574d946f64b418a8a2d045a2cb450a8a152410895b31c55451e6e082d11c412d165a282990a8a150c8a3830523161eb45a9913310a60fdc69d924d2b99451e33a866d27ae532c37286e70742090414c85450a9208442a185db2142570c19581690346070cae481ff1a76353c56a8691228d57262f185eb2b6e35fc0218cfb046a388c20a809507f2261aae1c66d0cea4f5ca6586e50dce0e842a28543051643baa65c5452b92570c2a181ff1a761a3412082990bb619b4ae590a11a9e17fca658ad4ab971514ae495c303fe0a64182918b16a6214cae555cda342353aae5c3050a8a150c69d868d249a467c6a755c98a8a15241088e2aa28f17fca654b458cea19b49eb85810dca451c5a255b394d607fc58553d7ab663a0c18b95b30bc617b42ed831d27ad571e17789c104d14f5e2a185490c922d1417a82ef27ad571617785490a860bd40fa8317063a56daae1cd4d181207fc5a551478bb6178c8a355bf89ce46aa5b2c5db16c9534eadf8df6968b534c2a18545167e2d146a45271a4e20e341c58e66a4e349c473a53718a86151c9b855c19cd6159c71255bf9bda159c70055bbab763a0aa3ac5ff0d2251d490555bd8a8a15249b455bb9c56159c73155b99d06395c2a68e18ab6f17b42ed8268ab6756cc2f685db05de0c7418b95b5a6ee09a245fc23b0cea150c2a2866d23a222fcacf55b38a8a150c2db823b28ca178ca6755b1874256aa7d7cfaf2b5f062c0c08d94ab5b08eca3255ab84722e0a708ce131ac60eec70855a98bd6150c2ed85471c1e0fa41a752dfa29a4b7aad0c5ed0bb60a2c134559d8a86151411d959cab3f178c2ed864cab3b0e6c2de5593857a09b27d7cfaf1b2d563e3489166ab13087c1118e0aab0f178c2ed8648ab0b19d433686e6ab030c44195556d873a1a0c33682c902ca55b2ab7c22301ce0a0aab6c0430bda176c13681ef01f20252ab4c3d3069d559e2a2854709520dd2aafc4fd069d37d66fa8deaaabb186430e8cc2aa9f386472382a91b6555162a185452a6f023404585baa9a71514a69858f0b063532a69c5430a8a534c6a255318c6e38e2a93c3990919545e2c28e6caa031b9c1d090eea7a7044c9e954fd874216eaa55c39d08b151961cf8b82a8732b7c566858515a950a62f085e90c914c6e070814d031606ca89bc39d226d4bd680b8521211948262ec94aaa38735cc6d9818b1c0947061c391c0a25318442ce93e2a1fb135c37150a78c061a2c2c3933d231d354e2d985b501293546334866f190934f62ec94389a673ca41fc908298bf1a2c62f492d925a142c4a14d318c5e015c02883ab225134ae1c9839d081534962cf95049a3b0c34a8a4d0d8a0e143c6234cfb808650a267cc39302ba12a40178370845b08b41044c939926143c28a8cf89927336c2858cd083db18440f69208990b014c02b84ba87cb10d41f24c63a3860332627c0c70c16029a5cac39121c611541fe85f49687015ca324b3f9a1a354c285850095af15c425945018afe140456b4b318c523ec2280cd531a1a318c0ba850119260e9c5988d510616180c5a1885729752cc668683a718c60c5485f8d3d168614ec30094ba8a032cc42808d509663343463181750616318c5a1824105fe44bc38086ff0d262e543488d3d0c0642ac6494abf87220dd22bfc57f19f5188e35d86228e131af459f457f8b8634c418a85c31a621a843098709190a34ac2fe8abf074e34cc627817516610a862a286c506de18c441986870afe4bd41504cdd8a7654c265dc8470e012fbe38f830090af198432a865b0cc6215a598d0fd0e3a313c27d866129762cc21e2cb5310a61c021dfc3c50b8e0efa5c1c5450a8616f25b9c60329f9170e2e18603190a17fc68e90ab17062cc46278309052e170c2ff8d1d0c063214a9b8d2b1a664a2c35a8b731a49170e627931b0b85199ea2288468b8754dc6958d33189e429c31085c30c4e349465d8bef05321ae433386911a3a549c66e50a79a66545c42385b92a021e027d8cfb12a8a196485355458f02194c7d855379a662fbc30d85fb0d721e0442c87192a2f2afc9878c4eaa2b17ec37e532f8d724cba87ecb3119f6313c5f787af21f205d455f46238c46)))) (q (q (q (ReplayFast.packedGroup 6 0x55a40cf916295230da402283ef072e540424080fd0a5a11645488b4502d249ac6a9805300a201546bc8d771b06376c6bf526b86d215141f785710cea1a04a0c926b1b212a462f185db0c922a44651c327194549ae0cf84ba86d301142f586810d06176c2a4854706d2120423c91b307d2364402880a1033e066c9354a218bb611e424091b30bd60fa43868d9086d319d42a185450cda0da4383950f0dce4744194959e8e0f178c2ed958686d315141f7857107360da473583f11cc11406323939c8167395c28080b30e0e28821b4c6750cda0da437193628e0f151472b83ef0ae21c1ca65509b86d24d8a412c87d113a078c43c47079cae1c1c34093710cda123441283ef0a5a458a6edc2d1230d221e0a2888699471a0c33682c927552a462f185db168a0ca432448f3a79e21ca412c52d2a02066402980c9008a46bc09f82dd07de144447947079cae540406480450e0e014c0858199235d1c1e72b84810a8a0fbc2b886810cea12dc2a18547072e0d3c20b85db0cda153c5488707088e55a4adf82dd0c4e209254bd5bb132d209654f8aa715462a942ff88249523153c3408675096e2a6c2848a9c944315141f7857107f237da059c5011cae539c0598df7144215142b880c9151f178c2f584109443150c2a38df7071e549a059ce570a86151c51083972a020d3c1da80b3252635aa059c5430a8e0e5c1a785450ae210dc75883b52a020324059819925264e0426b85b726c635c2510c0c91cae178c2f58545194603242f185eb0a86103c54785eb0bc6032420785431cae2a441cd80450cea15144408a210b7a22fc8c48e57073622042c093fd2b522a5a510c239045e38c4711827314412a4606485e30bd6376c2078e610bc6150c2ed85451522426c54755878c8e46ac9ce54e78a02395ca738e6f0a86151c1cb834f076a4a4cac350b3828a42caac3d5011ae555a633a85430a8a19b4223852d0b6e474437355178a861514a8b54a386fe528aa93d501069e35841da9292aa2f19148774a979b862a5aa73c5eb06a2178c0648417081e140472b8e7f0cea1a0423c84b115162a2428a82dca3671a042a185470cda549c1a7509b8b06191c5494d1f8c6a16ea280d4e71cae140473f84851a3d39ee74195311cdd347e72b80c91cfe39ec68f91b30bd64dc42f1840f2136395c9b884792ad206146b795171ad955a672b937108f236a46d5951787e62d928d9ce7b08f219d434084b0a13735ac0c28da69cf74dc46edc5e30bd615146514d1f9cae39fc9b88ddb019237641f98d1e96cb126c28e8b649a3f37642f58e5726e2178c2078ddb08f2377433a86810a3a12c424d8b6486d3178c2ed8646816717b42f580b3008a19d434086830cf615142a4866d00ae3ac48d7813f06d212048d945018192395c2f185eb0a8a54042808ca3882215c2280d4e70a013286340866d069212340b0941f025d14062f58e572a02178c064840f2a2e19d43408501090212142588ddf1a3e0ed472f8e691cae150c2a3834f0736518c39c87e71ce6150c2a2849b0a3a328465180710b0a39ea68fd5871cb63974ab4909b1a3d561e73494630e7e1f8468f8e728a03395c2f595010bc6032420795171cfe19d43408e572a0211e41ee84b1249a141428d8e631cee379c6d9849b030e1402ab4c0df24e9545ea8095171cdd559e373950eaa2f15141f7857107e6398aa87c5e30a86176c2a285b72b561932a80c5430a8e0e5cab454e7833a539a93dce5f094637228b2c829013203643a9873b0199458e16e86750d0215142b884bb22ca458c4794dc38d2249ea64fce6f0a3a39da5b2ce5726e211e464f8b65195214041858c1e8a9f153c24d849d1b85153e72e84a31b8d14062f185430bb615146508ca3195217fc34886fd109e201c2a785810b06161432391ab0a01539e0648e570cea178c2f586810a8a539c2088df90ae20fd46fb8dfd08f237ec9ba84b1093614dc64f52198a86151c05183dd24325122a78c0530226374aa73d3711bf9532e1fa83f91cb54a4694880b8a7b70e4cab353d78cea1a0491bc05300ae12da8a3c109026d44060289236a1db0c94ac24e4b82ca38f61ce84f29c57150c2a28d229baf042c88349c580a2271255fc5450a8e2afa6e9c5490a8e00fca874dc18136038c05c4d858ece1dc43a1814f043e0aa4091801303c135061889376968b08ec3709464924f1a0c336825505924ee216cc0e705b20a02492c22f28c9248e2c28583167d109e31d91012a290b7692682dd1a822d1460584270cea19b49eb86e50b6a1b9c49189270bc6176c326884517e645ec8c48bdb0db614343d88bca884f150c16e8bfd0d2217fc6a08b451b0a0c1433a866d27ae1b9437383a10b021b242a28c03124224942f185eb0a8e301c2dd82131b82374c2138bf309ba2f6ca2686fd0816213ca788bca884f38e47238e051cde039c0a9842721d9374e2a28c030c32150c5fe85ff0b02105c99e91a09b830b746a08b450636361633a866d27ae1b9437383a1124e150c2f685db0a8a428419581691b0a368c2dd4d858bc6176c32680fd0db52d166a082dd0bc617b42ed8d85168a192432694651b4708d41344d858a8a0b74601854317fa30242c28e6d06360b746048d410bc6176c31a95870c9a51941098d85060a150c5fe868d0a8a300c2c28921124a4f5c71c8e471c0a) (ReplayFast.packedGroup 6 0x49c44f9894f13ca02cc0aa82db000a0ed42428075081e273c02f84310936369a218c94f02aa0b6c4e7913d00be10c40c5849b1ad510c6364909a881f39fc72b937124e20da44f985470a8600141da848500ea10c41a7808d129e2794059815505b6178c2f59219285a031c2078097093e00e44fb87251bb235ec39c9406893f05542a18da71b2a35dc1f994630e721cfc3f387250fc21324268803b12e610bc24f86cb263110c64a780b302aa395c9b88d671b5200e402f40759cae4dc40598c8d285a4e2a002ce571cfe4dc40598c8b1cfe395c9b8927113ca27cc0028075086212146d34431a6e212141f88da880eb39fc72b937124e20da44f289f3129e02cc0aa803900ea1c943f087691ac635cc1ee805f227a359c36484310c6a161c5b24d638166327e0c581bc971f0604a1149cf807200ec01b8d631ab5253eade8ca0800b02cc0aa8e5726e2150c5c78c9f1ace10ac3ee87e709a2398c3db92b7000a0d6c2c289cf09fa253a6b3ce5726e2126c72d49f782fe27da64fce5726e202cc645c0d7191a4e2c0509448971f055426487e30f862e3c07480e71cb638cc1af8b3b2b812e3e26487e91b364f9472d49f39cae39fc9b880b30a8615142a38571071e3ac41f7834f092a12141da83dd09fa377c9c581550992366c3f68d6d1b5200dc0c5888900e9279605981551cae39fc9b885430a8a151c73593ad01d227942b8838f1d620fbc1a78495076a366a4f2c0b31cae39fc9b88e6b01d24eb40aa92711cc2013c4f28d71006e376c8b449e59cc2013c0598e571cfe4dc473580e9275a055493884851b6200e44f243699cae39fc9b892710166150c2a38c9f1c2e375c1b48e751cd635c49d680e9090a0f746d8834f00720e3c730804f13cb017c3908b8f0e8653c496c8de286d3395c73f8e171bae02cc64f937124e2150c2a3848506d2390c7208d671b42148c07483dd00720d3c1c78e3f009e017c39084a10e8636fc96c94f11ba90da672b8e7f26e212144f28e171bae19d433686e90166327c93883691cfe395c2429371016627cc7338dab1ade03a490c8e1f0e424f443a192d893e739fc72b848526e202cc0d786cd13e6148c9d28d6d07ba4864a1693a127a232344fbc107278127ce73f8e57090a4dc40598e1f0afe03a464684fd285a35b24f2c6750cda1ba42f185430bb6151401c8c8b1b56249c366864b13e50da672b8e7f1c2e375c33a866d0dd24dc42f185430bb6151402483690d9a27944fb864712450da66b783691b15387e73f80b31cae1c8403a87430fda52346d58d6f25b248646ee4e178bda176c2a285491c2e08941138221043638bc7068e1f04aa4ea270bc2130a8a15247228219041a38a26ebcddf0166038472b8e7f26e249c46eb8ddb090a50346d84ddb8166395c0c584851b61375e73f80b31cae375c6ed818b090a36826edce571cfe4dc46eb8ddf0166038401b86750cda1ba464f92711c2e518471f4dd79bbe02cc33a866d0dd2327c72b8e7f26e249c46eb8ddb090a36aa6edc0b301c200dc72b85430a8e1b342bf8ddb090a44f40278da69baf377c05980e1006e19d433686e9193e395c73f937124e2062c70b8dd70d9a226c8b44dd79bae397270bc5430a8e0e3c1a784fd2541377e0598e571cfe4dc49d34dd7844e02cc0c580e1006e013c95b87210e621d0c94f92da93e727cc49189e09b971cbc05f4d639ac64ebc6b34dad9bbe05fc6d64db780a6375a6cdc389085644e426448398a8615145c185bb0d9218d441c4d7fa9220a026bcc155028e371a650c04f009a388a64fc155191f054c7214c8d81d24f32645c0390076366a5c8c5e30bd6102c3864b8f9cea372c7304b658a8615146468c8f0b1e322a5a2ca4d03c6298a548caa519a62f5c61a81751b6d28d62a28e171722248c2c78b8e9443042438b436987ba50b2059c0b306d238124eec23b21bd0fa6161937686d3395c33a85e30a86176c2a2866d07d22a441b489dd0736543c37391d1065219324eec3e9193d0da672b8369152239fc1f485e31cae19d42f586810a86151c27e834f071e12c42058e631cde39dc1f88b649207150c2a3839b2abd22fea988e8287d301142f6848108f20fa4a80852d1b1a01440cf819b117e458c4ee91068e0f15242a3890286d3395c022870707320da41f480fd144219d433686e5217a01446c84a2187d250646c886750d0215140cf84bb080615c21f4c479090246cc02285eb0bb60fa42a485471b22240e02880a1006622fe3408683033e066c08e43698732178c2f5854506d2543c51084d71d62102a1b4c399201611e424091b302d20da42f685430bb6151407e95012a2e2d1448188bf0b7608d413549038d06150c2a2866d0b6e516421b82cb2a9e28d245fc5db086e1b6c029805100aa35e46c18d7f05a2240a383ce5706d21c1c33688bf26e20e6ca8b950101fa19d42f685db0a8a3284373945904d532862a1854707360d3c11d959d05de328245fc5430a8e0e6c1a780450cea1514336950f0dce474445f8d3111011c1e5488706972315145c88e16993f176c2f1864723563a0c64f926b9c5615fa6edc38f2abd2a4672b93711cfd0da602285e30d02150c2ed85470cda0fbc1b4839726e203f41a78a91091a05846ed8d9100a249ac22c84930c9149ae8d584472739376e1b48d91072e0fbc2a18547069e)) (q (ReplayFast.packedGroup 6 0x53fc1b94b658722100c22a4aed81e60e4420193eb06e52ba69fb93df0aea46e2534c03700924e4a519d261252a4fca4f9c2730501279606f9468939f051c9c649039c5a06ca23ac47509061a1a41cd32515b915562aa806914cd1f769258a6a8f7f1af4955455594e6155434d8a6e8aab1554383c49f14c515562698555038e14dc21e84288aab1aa451986a114e21a9453494bf14d9127e28a8a6480d301a4539442994c2048e28b8a6480d3142c532401b9b9a048c21485550e0e10a4091801b007e001419d86810d0619b43ee8903073a05a4248806904ae096c86482c7067b008c09740698fba048c481842900d2506419e873f093d0cf633a8681097501a6002833b0fba19b434084910246240c0b487070852006c034806d00d61a0c36484d7157e20e44f2832f139e040c09782a306220b1cab693b1076a0cf43df87a505d238bc06e8d82939f273c4f2ce3101ba361a4e7c123085201a403680050bc617ac1978415277a0ed419e87b902ce27162518136907310a448184d7157e048c06b8169073a006c01f8051285a20e41da845907de398c002894f89464fea481c7dd000a0cec340866d09111f7692684290ee6006a383c4290246006c92687070a561dce1eb85048e0f048c00d803f0bda176c192832904d24ebc383849f9c6a03746c644298246006c214849f0fba00fc383449f8852048c00d803f0bc61a0c33687070ee6095c19382cb279e533c3b985430a8a2d042db8a351b1e037c73544298246006c24f85db0bd6001419d80d71206009c06383e30a86151423e84fd129e0a2c5a085b726fe15fc59f84291cdd253e0d1877292070584341866d085604bc3b98257064e0b1a24fc1230036127c21587dd86521dce9ca8d8101be38ca24fd3af0246006c06b85ed004e0c94194883e885700fc2a485472201006e6b9801b01c603646c0811d034637ba02ec00506761a04336848e8037127c00d9381157e35cc06c811d000a0cec2a185450d96017459d83291b7235f46fd8e0129a637dc2508ce31bea06a49d78faf1541017624f801b023a017433a86cb0cda1ba49c08abf26fe153c5eb405d96760c84576401b9ae60394737805d1ae6038c06c80d7073a048c0b487731b02014439f87dd08b210ac41c801b01a910ae33a8681085520e62f185db1aa619223eec0050ee635cc07180d91b021cfc718832f1b7a01b41f784a306b24fec3e280b70e8638d4953847d1b3d1dce091805d1ae603643b9873f1b211dce19486cb073a19d4340866d0dca10ae25d92be82470474702405d9ae6047402e842b0a5a149c6fe405d8cea1a0425a8d73023a048c24f877300ba36e42958dc88ee737ec2958e7280bb146c071811d00d201b400285551bde37dc3658b3b065e1284a69805d06b915562958e7e893f35cc215c0d901ca04746fc81a31b11048e6b980e5023a2afc0e38df8823b01b400280e101b610ac08e938b1ab21b2c59d8d711aca1cfc6b5832f0ace048c6ae849f1abe04242aa835d08264e222aac73f094635aa24fc0050e7e35ac19789c51ab6128ca2e88288247038408e80db0356356208ec42b01d2127c646825b00a22cec7278e25024615540d5811c8aab095c709886b278a36a208ec0e9093e10ac00282571c261f742a68e6b191a014401f80a1220e035c3408683023a08e401f86750d0215142a38b91289a43340b284b4824703a424f842b04ae384c6468b3b1c4a014401f80a1220e040c12d80690ede1dcc3a381231b8a1554168831d1c81048e727803f29e236dc9d98da90556048a3eec42b063a127c074842b1676389412d8e4f0a86095c709806900d61a0c2a2866d1c820b1c1528b8903ca1dc43cf82e503fe2ba2218c06900da10c224fc0db093e364239fc4030e6715142a3947c893f028424f81ab276a3722365c39f2a2d127e0508051007e441c08193b5093d10c6218813689a30cbc1ac449f81ae127c06a4201840204d224fc13100d201b400283ef080649ec72f8137065e10c63a987c706b110ae0738e38881f4b643a18767036d0da61128227044210c471740059cae001423c8e7e8167038403ad2d90e662e3a037c381224500160598e570a86151c73f9371000a0e6c1a78485076a0f74037823906d201d441c8dab031635ba1b4ce571cfe4dc4002839b0a8602cc0d793750a8e383c481858106d101be72b8005073639fc9b885430a8a01bcacf91d086d32ae46e18ac080df395c73f9371000a0e6c03740759ada062c6d4406f8cea19b4ab3400586d200140378e75043656f4713406f800a0da4215800500ea086c20783691cae39fc9b880b3093e3894291806e893f56f41b444318bda176c7059593138101be037806b2b7a36746b28e0913820a8ca2b4075881e0014037806b06d2395c73f937101664eb46d8807513820a8c15e8e51031a10c4a2a8d7088630da4002842b80ea095cade8e1c881f00141b493af00eb56f470440059cae39fc24280051b5602cc9e1836900ea253c72b8e7f26e2399c074927113ee377420792191add103e00280b31cae39fc9b893c31b56399c0748075007239d472e92b70ed2377c64f40759bbe02cc72b8e7f26e2001473380e906d20b6c93885430a8a151c2b8838f07de0d3c24284fd076a0f749e18dab085635bc4e7818b0fba222439240059bbe0da472b8e7f26e2) (ReplayFast.packedGroup 6 0x22b446d80431b16237444f8b531b12214c8cf4043a16a22e2020c18b02fe3ab201fc1ff0c4500d637985d6803f00fc3138035008223c449b801f060e226200fc697007e189c01a83150c2a4efc49b860d13c6007c59f85f90bd208fca71827b008223c4314881f10561aac35a87ad03ee27d201ac03f0082010c01a827b0ca5010e356801f0d2e24d4477881f060e224a01ac03f0c1a1ab40208697006a4c2c49888e7103e0c1c44640418d4600fe34b80350082010c31d891d127209040f1803f0f4e282a31dc03511ee18ec02080430e1e1be47ac470f806a1a5c48e86b9103e24e237cc6f9054e0c7441046f98df218ec02190208df300d434b8041008a09eca7183050df224e231dc0350d2e0104022863b04f6538c1828311127223dc37cc6f9103e282c35b93e9134d1a260c28fc68c771a2434b8629006a0104021863b11ee0bbc48e8939058a090418293328c7700d434b863b048224e231dc035003e280c3448d8113d217e402080450c76219c4118d830a9a3ddc15582a920da0c8c830463b806a007c50186891b0227a42fc86970c52010402180451ece52dc155863b12721c3c4114689806a1a24505403f807e1a5a344c035003e280c344930b13d11a2600f80351406010c02286110d4e158c2af88f70d121604934891c90cf00d434b9445123920860208043204a0aac7b6481f852e4a2a01fc629006a24749998938803f00fc021881f006a0c543058821003e282a410c03512721be635683050d2e00d49458297062223da34bc035216a2342329c31529c5189e34b924e8b870c2459840358b86211c2dc80350c4e194c46146278c4e142c46046278b86211c2dc91170a1624222e1c0450082170c313920b260a1a2c37c93e9006a259a37cc04312b642a44f145c3808a1be42e1884f2446463c4b68d8b0d4e278a2e1c081010e00d43138635076a116c2e184230df2011483e80432056186c41085fb100a18e42c0854d296a1b7c4f146f98b86189c30d88210a1e010402293e90df1208621185fb10ba216440287190c7a1c0413d830529c5170e01a8041008a20842e193e912bd208601a88c30c4e1a2c98288470b72194e88b890a87cb108c8464035806a194c4a683e50ca6253401a84fd11c9194e01a869b0d4a194c27e847b12b6251c4a84653806a32341f2c03f008a23941f28948806b189c01a86530d124c12329c0350c4e17ec3298515260a1a2c34889bf1b0226d2329c94d008201148c787010d161a4c18289a111c622d4a9540358c4e211c2dc80350ca61ea201ac035108e16e4410894d10ce445c464890690cf22f428a88c09043211c2dc86270d521a6c36f88f0806b146c47088b70d4a208442687fb109e201431385fb0c3618d401a88c1137e219c46f8d770d5a125431d86390d9e1b4413e827f084223160ab805e9043238445b86a51042211c2dc884d0ff6189c88b88c529822332410c5150a2e22dc352866f0cd223844279133120e134c47f820309620d4448c890f1042244a45bc8470b72253445b48df908e16e446f48e1908e16e4020804527d222de45b88df9182262c464d11712a922de42385b90a2a1be645e9117120d189e37c88b711de1a4c313918f108e16e44649117122922de37c86a911be253445b48df8df2237c59f86a90c4e010c02289d51afe1604a5a851113be143c6bd897891bf1be4020804527d222de4cd8515137522d634286ec8df3365401f80430df20c1440f46f9916a1be431486270c0647dc35686b70d72241c48c8041008a4fa245ac6910d26362237cc627115a1a4c3058603007e010c14591a3116a09ac14b823f1061189e6c389570c4e237c6b889510bfe22dca5e89288c4f189c2ff803f008a321c0418081010a021c6b88d8d12ea14444e84627807e011464388e10d261be490786268df31be4356897a9a4b18b469249579b0e010c4ab88ef2152277c2ff88c9297a24d24bdc60b003e25ea6c3cd871b2b0c446c74b3184822cc26c7c03f0086207a6c3c04100860c4448a82c505de361a4bdc03f008a256c643897a9b1b13f48cd4d8b8d161a4c4784d899ae2239a45cc60b003d189e01f80452a4a1e0445b8627190e22e23d3c3050f4d361e01f80431b0e078c188881f1269361e01f8043167e0c4440f4d838c3618ea6c0c69b008a010c9084d7d809642ca4c7c6c10b3e1b8a4afc95f131d26be0c0817f1d4925b6348918e92cf259c6be898e92cf143c4afc515135d255628a8908929b0104022846709a6123a4a4c96712d9251e3468041008a122c27f894d12be14542ff86fb1292145c4278467128e44cc24782030cd22554a4184b0855b0b7c14a82ac9aff1ab402080450d16488c42687fb0d9e42dc25e848f08ce35f6285898a9af716042c785851336492c40a4d779376163c4da497b92f6145c4df4d71808601146b7c6a51adb18142b14d5d9aba0faa6b5c53b22b9359e334867709213596342848e9ac71a649084d5d875611626acce9d1e96060479f4ce382a63da2498c9310c1a24e264fc68b268526ae04c80d9252247aa4c1c4dd0a6523964a4851512992386470851711c925b64c5851912d9259e4b385150a26260a4b3c9ab0a2e259a646c041008a134c245469f8bf6443a306c69f0c192d960798b64991735fc0dd47b3871e1eca5c8c0d5005600a405580ad21b6))) (q (q (ReplayFast.packedGroup 6 0x10ec46640638c02154c3af87cd0ab61ffc3ea86990a360184031806700ca14544cc81c70c42133c9f287cf1d621d2a3e7c905078a00ec81490c5207a07fc45d44cf8a36000c030806300ce00e43b587e90ea606ec26781371ea640547c8810b25311886030806300ce019401d803d0b0218843e793e50ed606ec80485591fc51f3e01d803d20f6156481446218bf60f1431086b500c2018c033803d06a23ac42b49009101e20440dd87cf104e1dac3cb953f06951ffe34c84dd0d861b8c37385af0b620bdc40080570ffe255a400c4dd29524cac022455b878a188435a855b128a180c4b585150f2e25943e888ad10462044895455b92d6183c43186990a2a259426e86c3038e1b9c2ad8537089223323ffc98b23b11f562d491848f9b25cc3e684dd132614544d947cd90d226cc28a8993038e4cac29b843b119a45ea3afc5530ebe145c4d9475f8c0214643af851713111d7e3af851710c91d7e26e86c3247a1a6437386e30b5e0bdc17a8095131600f40028037007214dc07c8ea51aea04448e646018aa60f144f08601141e267c85a8a092376256430187ff0f9a16e48864601937a14545074553a16a1d7c30085531412244440487d50fff1e5c4de45538ebe0f1444885528f2f00dc01e925a8aa742d448d85530d2a23d491e89a511d6284a2a9c4e70c0200f401d855310161e5c40188010ffe1bac2c088cb87ee233a401c03b00720b6c17788cb11e91d7e1e290b50ebe2244401895c922f23ac4d248039426233c436803b11d6269426e923d11ea1a5448d88031402111c4df48eb8a2a270a465c2950561224601d803d28e91d7e4ac83c5216a28242ff891110021ffc465891707ee1604491844729910f164db88910ebe29ac1e289f9060e1a8c475475f806e00e43af85c90b8e29ac0ba81950eba12e485c84fb0cca0c023afc75f0cae00dc01e89db12a60e9c1e187cd0972560c53549db878a27e4309850313e2276c34a831311d527c601b803d13fd1d7e1e289f9006e00ec01e803913e206543af88070fa6154c92d89db12a6184c28189ff869a42a412f8edc93e305d453549778bfe46848b68910878b0f144ff48458ff642da1e2c9b7078a145c4bb40838516020c2d481f10c9e21144e882f70dd50f1601b803d142a0f144a98603141626da1e2c3c52a8e27c2574c037007a180c92d4a15918e2242488c03b007a1a442a948c7861629aa1e2c63514d627c42fd8911078a231a488c30b1121231e48888c694170e9c38091050785244644f8910940f003400180df244a0332501c2a725d9007e00f913693eb007c9e949f3803e354a4f7c01f1685194600f865093d3007c94749e5803e2c524f1c01f172507ee00f81fa93bf007cacc436d803e0db24eac01f2185274600f915e939f007ca4444cb803e132a4dfc01f26a926ee00f90ba936b007c9a849a7803e4c424d0c01f250d266e00f926e9317007c8e9484b803e212a4bdc01f235d25e600f90c892eb007c8a540fb803e03ea422c01f1089124e00f849292db007c8884967803e442a234c01f08d1257e00f910692b7007c86a4957803e4332019c01f0065025600f809492ab0dec49449518d02565c002494d8bfe1a348874949a7b242824a3c01f073a44b249fc149026924e614593368b9b17f42e64081871202023a6c1530e9924de59d8ae8926b04244e74931809e528a494c03b227d24762fc943e92331bcc97c41cf809a073a484c6911211245602489e492271a4c68e490f8d16317246cc10711b113461bd84d0921703648f542c78d520b1a166c6a905990b2635482c891bf119c46f43b78dde2e2a0e7c1cf076d24263779226920f1bbc9a248ff8d2652e247dc68d263123de356928291e30e7ca4c48ef807a504a473c5fd29e908e600f83a10472452a472d4090a4253ea2abc6a90aad238e0a281050946230c9d140818a3a0202470c30b22c10bee38c90a5052e4c0c2e482fa8ccf199c8c7448d88ce135c246478d842e1e344f948df80ae014c26b86c3096d23760aa81530da5236e0e78a3291b3061c9e442cb8d520b2a2d1c5a321e523460509446919b007c85e48c9803e2d82461c73b0f8e033400883589183053c15482e486830cbc1bd8340917b00dc06c8714917351049da848a916f03840748ee4916b031c12e80a6915b119c361917c914f023404585be891b1a6c246489981c22e3a449c039006e3a52446c2170712055c075805e90cf4f9c09d48238d861a6c87e48219ee6062c76c47a7805600bc0be474d83024392387c0f3255d1be630b8249018609aa34bc03b24bd194e0a581368c77108c20d8c228c1b1ebc5a9871d10a613ec2e3870083a71854133826d03a607d2043c01f012a132c11c86e4810b007c07f90bb09961b92041c6050b524f8a040c151093a13243a68828808b007c0299152808706149f9401f8086007c14986a9062254aa00fc0810c1a011434885ff003e236412088310616229a040c01f127d0116021801f010602040228085010e1a9c4f7460da16a007c50a45258be60f9a021c01f11b224fc12090b5142a183418482970086281c2fd88a70a4a4c0a311c5fb2979183600f88fa8baf117c27d40438086007c0418081010a021c6b889ee8a4b211c85c85250601010e00f88d9008642d400f8a15127e07de2ff94bc8087363c18290b511ee) (ReplayFast.packedGroup 6 0x5340a28f8a9c4b38ec71c86869c473bdc78d8f131e123c541c392b0937f01444df4e2180aa025270fc1ef05d60b1270ece1d211e0e048414e1d87160df48444e179e3a4a4c7674e138d520bc43744e0f9c1e03840748eca9c1f3ae40728fec9bef37dc77f80d91d71382e0a981471e65382606d8f289c0349cc9098f169a33161c68c4df781c2036c74444278bf61a2c2134c5b8c360d2c4ed8c5a87370e6c19887b30b3a0dca6aecd5d08b537d616893ee8e93088c0a7874905d1378e06e8f00871f015c1c780949bbf04249cd4ddb829a06ca6ecc0dd01c63a1a6ebd291286d375608281389b93033439a8e209b8b3e0c6db8fac80df013c0374dbf81f2116a6ced143253a0e74247415b82b636726dec50f126b141c55b41b9837224d26dbc4f3092a36c64149263254d36ae1c984a91b53057c2794da7807a47a20adc15b0bde179428d8ccd034610420adce710dee146c0ad8e810a0a0ed424a851d1cf212a423c8e651cb20fc49fd4da18a1614446cfd47b196524561948257058d056e28d8e711d0219f433984b508f2056c6cf84bb13de084c23e84950346373c6da8e591b2620a40a289150ea5367e2f785dd0dee141423c921e82b719f4339815b02d212d26cece710a42381a138c38304e10fce1f9946325e613426cac0e50e2a1c9439a8731286e106405d4d8f8d520aec3434d8d9b1a363c11282172069363e6c6902f043641126c6c219044e088c8184d8ba06e085c8234d8983a243aa41cc83914e1361e1139506905f35640c7882e85c70b8c16b814b0da536060c381891d29356675d8d58801f09cc0074cb99972308c58987091781238e1be83f111c51e367bc8f750f1a3d6a6bfd08d1dd20eec83f4d7b9e3a0fcc8284d7787ea0fc47934d71843e088c81046898d123b3a6b5c1e315b5354e2858a9a9a3b0bbc6254c8d868a00ca62ec84d26092f4e09e816c9727161c24b4b8f8a8618442fa4b8ba17216e414c932e856f1aa415b4b61a45e445a00fc051003d0d6e19787b70f7a4aec1ad4b57872e4b32510c38914412d0e0a8815502ae3d2258dc38d02aa147c02f4b1580ae0e544ee4a9387a603e41cb816128824ec404a802b03e24dba50ac0f9072e510a2acc15522a90cce1da80b284170744105805507361564ab989670665284e0829388941f4a8c117882c9417144c6154a098a2e307a502c51517c128067ec85211f6d27fe7808fe504e63fb24fcc29705322d5a4f8c09308b527ae54e85151555279e58d85151649278e016812e93c3531468849db8d721ad435b8bd293ab26dc59149c98a0e311a4e1d4cd13c505b60df816c937f03c404a49bd9eda3d4c7a28ea51ebe3cdc0c0855293733fe4833852320c926de2838b2a936701541178094934b14847be499f82361a1c8fd817c933310fc21d809493271ecc45641b98372142c2878b7093172adc4c4d57f153525fe2118419152525ce55e8a7b08362a324b5c6c324f918ee31d9255189918ee31d8c11083a30324b2cfc71fb218dc7ef440b881633324aec5210a3e422a4acc03d007600dc76149539822252e2858c0e85ab1ae416a49458a0e320249acb8716f224ce2838b7e8f1b0dec3c64923a83a507c0be492181aa06b248dc227029203741c090c692232444623429597660a545b34917988e142461549118a0e30e2482c6c50a8a494414e935e91f3111c8e248f58d260c2463048eb860e207a277c1bf038627ca0e4c1cb039223ac4f984ef0a5a1942475c1cb039226d44f9844d26a5125e35888110ff6490c2b484970d9d235e0c68ec0919f1a343e087fb0aa21b440ee82db058d232e0489214917708d411d82ca912317f4211893290df0a5c6b548698a0e3452432c4d709a615fa431c2bf00b520b6163829d0411202e08293c8901300dc07191229007052c1bf84a109910bee18482fa9003177c2f383cd014e511a3bdc10902f5080630893e2801f085c3bd87390196003400782008fff042424e81368fab08c416347d1826212d23e7c3910806521a181c29902ea0c0a332c66505f91f360ab93ee8f2f05d44704795874e43d48c747918dee18b430385f48ebf181c326474b8a3e415a394c44126f51a66350848e8c430e7c22d4601838606fc04a45af8de642722adc347025600ca2a9c2d112690f1601b803d1dbe3b443668eda877f00dc01d803d00723d5c74b83dd1ea90ac636184dd2351020e2d4859880cf0e5c22a4063a16a018c5098601078a42d42a9806313ce019c48b4065838e4cac032853680cf1a6443684dd0d8645d48d486e70b5e16c450082f7119a262c48d858110da00f4995853712fe27544ae88e70fa2204446540638c02154c1e2803d00c6019c0e389eb10de1a6415885b1010626a426e86c3247a1b9c47c87ff0a6e0bdc4c0892113aa0a544b083bf0f2a239a041c0830ab62602041c699056217ec2c0892101061f4440883f711ad156e28989c8856314f449086bd22ea26a415884e70dd50ac6377803b00720b6c17788f90d260a5415887910e52117c4e443bf807600e416d82ef11f21a4c1584083a32a27243cb896080cf27ac43780831409018e30085530ebe1f342ad87d500c6019c4dc85810bf6071c01b803d09ce465429b894b082e0efc416834a899f09ec881406780c618042a9875f0f9a156c43281c709ce4cac29b86eb00cb)) (q (ReplayFast.packedGroup 6 0x2cac2848b16a197432c41450cd9052059c3b28ddaa1971d3c864d14d2a352aae55590c91532142c54550c98a12144455b4aab95862a3428b8aaaa1873fcc78380dd001d3da68408f6920991dee04e877aa17b4a4c7974edb9eda3ddc76d8f7a9c871a6c372476d9c861db285dd2972a3142de7c090171dba3a247ee4b3992a23bd43358b389a8b415469dc3f120a133d633a86731de92cf633f86831d852ce64a8929d092219f477a4b378d4a4bea53fc8a510ea078c43d4825904a22aa53cd57d15522adc2898a9890ab0f7c53c858f0b0621546a68b3d0b8629aa53cca790b0e29fc59b8a6b0b8634ea53cc8551a8a315c2e18b3893a7274c67a8a791a4142cea6890b30a2e145465350b399661464669509d8f5243fc6c14c3f8a8e15142f585e3187d426ea4881ba9bc30534092426382fe37820f8c1f104c541f656085fb20f9422e9b381ac898f131c0d64d539aa62b0c6de8aa89aa727ac6de8d529fdb293c0f18a649d17036c0708e8a9ec74a8c108829d058d08060f882009def3fb477b8f62a0fb2b0c5138ac114ce170c51d507b8052075c41f4fd59dc24e447ea504fa02e3ba40c08fdc929f42347d5908720fe0fc44a7503f814640f6086817c8fef0e843fb85b6a0730bbc195456d83fe15b281ac47b29d135de6288307170934ce6bb8d329fcb037c0758f1c9e533f947945031a52e06b2817c0e1017514d627e85349c0332340f48e009e270e7478940e581c6039482a482190423ffa7e6cfcd1d413d268c989af935e3d247a250259d52062c79b4a858bf617f45424df7843e086480d4dd99bb237da80fc18f031a3a92806d00d07f23c12808c14d028e3cda805c387070241ea757c14d02a63db274dceaf030205fc74d45d99fba3e040c28ee888e7178c23985d89ab308dc6ac4fe59f4e40fc16890649fbf273c1664fcd9dca062c7874fc381b603847474fafa0b209cc82045d98d0e11c42ec4f8b83163b3a007cff31e0e3dd47c8800f1fd53de693f92c09eeb3fe47c882d11fd53da631b907c9e8f05fc0c68fd29deb185c12985f4808301047a34ebd9d42259475e817f1de93d966b88d8a84e309c48194251862209426ecc0e71bb13d6e0c281871db10f2e33a92ef07953d5e30b826c937b26f47aac17f1e93062c75b4f439dd63e0c80c80b31fbd3cfe0a381531f3d3cf67d68f9d0c6e3e9a700c617048e09aa2ecc5d92b451536700854c8fdf1fbc951826a9e53415481f90651f4e3ca479dc0dd0292003a79cc2ef058d3cd610c90389e674ec44bc4f31a0ee3f740c48ee89e3f494c2824f1ba02e41dc0c18fdc9e2f120c7614ee59d9e3bac31b8ee49e2b01fc03d84f29e1f3c3c7b34f13919613ca787cf830c6e3df2784d08d20b218dc84a4f01a96e416a77fc39d08b509c60268e6b1d9e41348238f671f8e08641384ef79d123f0a043c0f1010d3bd67b386371f053bce8098f7d02fe3f62777cea31fe5272e4e590169dbb3e0480b817f1fb93af64b28ea102fe3df24fbc9f71ecd3ace2d380949d473d9c0bf8fc69d43432c7f945e182923a8a292c5e10a493a667798ff080833b7402081811d3139467288eb31d4206047a04eb382fe062c7594e519f663af40c28e509d1b3a347774ef39d9a062c7b243e38bb617ac1f14eed8bb617ac1f54c8d92ce323419c4edf939e0b22755d2b50821094616482c50d060942751c2d1001d395e14e82ca9c870df41c5904e9b03390c72b901d0442411215bc2b71c81272e4e58f4303023a8a6acc16b05f120be4178d591b023aac79c4edd80823cea757ceaf03163cf276dc22311dd3b4604992d080ef0f7c68c85fb00ee1c026afcfaf1ac2356ead78d5b02fe357a761cec308e93b2e30887f69d870ae474e4ebb9d4e062c79a4dcb9b96439275cca3b15820c245334a4195ba29bc1848a4084df176c2f6826e9c531a942a184811c52158a758c24d04ba17d2756c5db0bda09b2714c16502224a9423a4e0b9ede05fc7e64a758bb254e2130c63504c125fe7058e2892e718d44b9897f083a29d2130d3972591093e12782609d3f0e641a74e9d82ca472a1e5c3cb1acd3a5e05194109d1b062c7464e958a7614f469d4b898c365572131c6a525d5094613182508f1b1e347764a7f8c6a29fc2c78b88867300cc234833883eb512c35281f49d13376c743d0e925b134e60af943098ab053c9e043df98aa0f7c69c49f7829a27da73ac6932a2939ce027804d00923c3a735c039007a00dc74f4e41a89607547204e0f9c1e39aa714ce291e6205247a44e439cae390a707c0e71c1d39ae70780eb01c63af269bc039007600dc74b45958b2216542c48d3692a319b44a84e639cc60dca732c09d1b91398e2a3918c9cc3128c08484309c73012c71c4e5f8b7e16dc11a951086eb10341d883749c03039c700454d8a9a380272dc0e901b63c7a705c14d1c15378e0a3953b03651ef608393e08a9b03ac6f140bf870e15343de80be9caf089410e822310c2408a728cf4d08fa4042727c099006e1c9439880b89c8b035c22d8e0e9c87218471f4e418a921a1a430c8611b1938fe10f8227203d1ed601d854d070e1ed271cc04d00923bd2718c04b1c6138d602a822b01291ef63de87309c6750dc93a8eac8f7b1ef41a14e3180923bca671cb4319c538b607280e91d81346668c857e9c1303a47044e29829e) (q (ReplayFast.packedGroup 6 0x76423949af8c6a067c18280d109ae136423c91770a060ed41ce847d2286105c25e8495135e069c1ce847d0c6a450c59c8d7c935f3d0c4d7807683330ed41ce847d0c6a450c20b84bd092a0fbc9258d811bb206645578077166e12a46ff4d81876a0e7423e86352286100c6c089af034a2ce659c8dffa04a1a5e6ff8696935f3d0c4d782609d0b11e48de85049c3f129c20095129afb35f47c84aaf955e40620cfc0d1033e0c542824d8594260d6e0b387652635067e26b80d1092a0ed46c2847d1b5611e47b4835b033e34cc9fd8e1e86b70d6c7504e1fa106422431b90509b0b3cf402584d701a2125476184d509b211f47878145105236dc3a98167063603441ee8f6908fa3c3c01c84951d420d6c75e8e1f094e028c07390351b0a08947424ec39e7a012c26b80d1092a3b9401b847b09aa136423c847d1d863c3c0a2882901ca3da43a7875302ce1d0c5b582a31b0a0c944304d859b0a1c52761cf0f1f9a36da727c82911861d4a71fc3250dc9360675086351b020fbc1ec4e1d829a054c7b04d8d8442089c6c682cf2039351698d92df0ecd2cde70e8b371d9e41448268d451e3938767759089210235147974b379cd6402c1128b37000205347528f771de23516268809925e60332000c0590e4a000438a87390f8603342688f24966f01647bd8ee30eda3c9c0a68e4e955f3bac7c18aaf1e5d1f6e770818b1eed1db67bd818b1dc50d6e70e8f0f029a00e41da876d07ba3da43ed90551a8a416c82880e90a420d6ca7547db876a039c3ed908f211214841f891fc8fb70ed411286372826420a3b6ce1d1e1e053401c8ee51c1e3f343ed8b3720aa3514290876c8fb7423c84485210fb52cde1128637166e420a6bec89300963b047a990191fe640240a28829044a038c8e04697828e012c7b38ecf20b6413441480e103160e1c3a990f50d2e35f4151902104360b3c8194dff81ce051c1da8635228638fc7758f83031637fa71fc0e7028e012c31a9143079e39ac1da82251c7e3b0c7528f77070e1c8438a914d02ce04dc00680bc9d87051c025882903161d4ca358ee09c7f039c0a3863522860ed41e78e3f1bfe3a9271fc22501ce051c4148d7d02ce0e1c3b290e51dc1387e82a905b01d20e2c34b8e1784be40826ffc1b31bab1d943b38167229a505c09b4dc59dfe03cc0d64daf828e06ca6c2d469070e423a6bfc1470212240c09b4d2790524504a274b8582124e223c2cd3518a22e143c28d2683b307641044d67884244926aec5b724924af411788189aa3036c0da48e581d22392671d21b1ec527e60a68ce2852b27e414a40b1816205f2394c62f0e511ffe0aa87fe917b012445e48c1843e23025b5c14525e12cf60a28dd495a7088c71f49f58622387a400c5ef10011e462a28790929f18bc56942018b6208023a6c05113e9116e0a590fa810b0e7404244058c32429a1b6c6c506d9098e6d782631bfd0f6680793fb2011034618b80d083330fbc9258261217a3baa068c31b07b212040688199080a1d3425384ab08b650b41da894e8e9b0f64241c4831d0239fc761445b895606b2202c4d508ce18d46df83c9258e116c202840319ea06ac25d445b890606b425584a900b62cf41f584150bc649421ecc31b07b2066480b845b216d0f6618d863501a213546df819909b203e49638467253a12446a88095042619ac1ec83b512a22dac0d684a91f0200e43a64b6b84a60ffa59bc04f22491d367c0906920b23cb4843907f029e0374a09472f9efa41948158d851bb5116e07380e920a5034622d80d1090612046bf8e811cfe3b0c25384ab129d034622d81990c6a0e74068948f1dfe114403c80f3035a12ac08584a912f6120c76183eb8bca17bc20a40d1873a105c22d81990c6a12f4182913b08ce135c24083eb1b0203446ae860f0e5e06bc0cf88330b6e01dc84a472f88ce18d482781ab106616dc130909487d70c6c22d848107d606647768483035a12ac76143eb8bba17bc1f5445b8636066422d8e0f216d116e0cc84d50c6a1cbc22d80d7216d1cbe4e584d709aa13642338635076a2cdc3a6872f035620cc2db8b3984c237123a6c6351b021cba059cff31d9e3d9c0598fc68e5f37647ee90171f0241a4774944f0e5e1d324aac39d0e7b03f422c41998352066481f873d0332135c26a863512aa4a5c6df8f09081a0dbc453495589ae119c31a8b370756527c2db8f090c6a0eac94e8b391ace10040d393fe8e7b0664051903d033a13540cc8635258e046412f82cb1f023cb4834902d211a4bd41fa82a916d506660cc873d033a069c6ec848109b2434c16189590906043402c83ef02fa025c7408e7f1f56405c796906920b241fc7618147019a088c25387390e4a0dec843473d8332069c1f790fc85031e9c1b9419989aa136431a828109021cf40cc90d3057204340e184590f4e35fc4a78e8126960dca39ec1a71bb20a04086817d00521e9c26c90d305720b0c151848109aa3a047d5901720fe40b49a5814706e60844843895520810a0687981c321e6066426a8635092a116470b8f2d07ea4232067c0dd019e1cf414050fd892a385e7748f811e5a45947d5490ba59e385a16cc1b305b21d9411187351daa242c79050f59f3a221c7b350f3aa322aaa6c0c0f32955267e37b8313133d21864308d80a1d3000c9c450d5a1aa14442858b10a1ab) (ReplayFast.packedGroup 6 0x2b2c33c8e128ffb1a6c6e487fc9b9703846e54dc98cee12226e2d0771b4b405c0c78ee89b17405c0c68f809b032d145524d7f860e30a26bed18b16ce0c2c5cf4d7581f24a5a6b5cd6b01ce036c78c4d6b9fde037478149f181b63722465c8cb2aee27c417c4d678d3a19e48574d5da316291264bc64506552ee660d8bb9192d2556538895515b9356e993936f0c9521be35b86b9179d0bce37a886e85670bcc1594d4593e61b8a225c44b088a025269bc2470065349e80b851f212132fe112912297831cec93a4b3981b639922bcc57918a12b660798ad88bcf182c88945df8bbe179c3264b37a4d639b252bca57167d0406225810096673aec7c74a5794da35ac52b4b139d1a3c12557cfed15652a560f18a4e94974acc32649bd9d8e3d740c58fe8935f55bc073909a933f348462481e317d125569928ae08bdf314c5c38bf31a5217bc59a45798af234d24a6cc5118a629ac4a68c4885b3031422582d8921734bc62681e317d9241656188bf94a2078c533475f8c5e1d7a3fbcef104e63d7a3c2c62d0e9b183c96245c58f6617142b84729875e3802384cef904e63e6a378c62f08291a5e34b8ff101c63afa34bc0e701c23b32344cd13287a345a307c3a1073a193a2f7c2df0e1115e60f18bf085b3182416c4563810e007c326447f85322fb2228c05100ae10321b4cc51166651b45f843438c121bc2178c7290bbe1ec216cc3ed0c990ade8d085ff1232213a159c2f1012909c602981ac83b32f0428b8bdc833f1e14599419997ce14245e54119848200d2068c5791ed9021e028808680ef17ec59840018632000492680d1000219d408c8e7b073a11f431a9143117e00142a185450cda0c1425e8199033e3a0c6b98369070e076403b8e3f1c0907666e692e51b65067e31a8e7b073a450c2f185eb27b61d3408b8415076a25546b98e051a8a36ca0ccc6350002046473d839d01a2450c45f85430a8a0c1425e84d708fa06646ad80771cd906662a185450c6a098473641198c6a034400084790cda176c2a284d70fed000618d8000817f2c4458b850b162501d61be8e4e801f1a247b340018002135c05f80d10c6a003c23d84790332046436280748233034431a80bf09ae0004007847b08f2066423383a1228611f424a811883334a5c045826504be158c924411988f611e405183b5023205f4a748e250206044c6d28dcf1ce2381c72c80e72712012c0a383830e9e1d4c3dd91230686084c2a59248801f003c05f83a101a2135c23c847b0c6a066472f85048333003c068846700021b14282847b133d003e068847908f6000405f84d70c6a01d4362800f07da066430b9512833317742f783e68167078c579400f8c6a02fc068847909ae11ec03a86c504e218d406880bf09ae13640598dd91aba42a41d0847b08f201d40cf83d500021b140d383b508fa12544bf93ff15564a8c2b7800f2a2640946ba8db52196364a03ac5b70c1e1fda000c07501a218d405f84d7000211e423d83a122860c54282863507c20f343fb81ad240a1c3203ac63501a202fc26b800108f20e848a18dab00ea12540d5819880eb18d405f80d109ae00046d583a1228611f40d5840d1a66010477985210afe32fc61181e31781010654c8a9514c2078c5254001817e0e8406884d708fa000426c80411f6e3d4c7c891971b6d010600080bf09ae0e84068847d08f239ac31a84d9062e25fc02080e70566371403a8e9b1ca240941118521009644841c18fd480eb25fc24a8075036607643b28167056e0eec7d18db71eed0ace31a83b500ea26f411792a321524922000c0bf01a2135c23e8635095636ac23c827100023fcc7db900f1ea63fe47609009232e041c027814f0446038c1bd93c0800318d405f84ab09ae034423c8271000102ce23d84791aba0f549ae801e808311f431a804101663f1c7b38e451d1109c623f929b057a0acc96985dd24a100061d080d108fa057c23c8e6b0c6a11ec6d584a500a612540d58dd904e20b642288101136602547398213046a3abc69986970eda000472842d9876a3abc76d8f5505b109c60d58dd902be11ec23c8dab094a0e8423e863500823874059845102023bdc4d9827088a33bfc22888a707d60a84318890481670ed4059472f813a2392000c37d00011a5e7578d371bb21cbc6b382d886bb0cbc1bd835c85b33abc485869704fa0b6234bce6b00b206cc8928767229a26bc1bd8f250d2e3b824d7cfd71ef6513c77147058446362a34bd0c90ecd15e60c58ed48a073e2c7b344738a4206d20cccf0720263edc80483f3201d01d64bf849500ea3fcc76080e3033101d603a8f9d1d9e3f1c0708d7e80eb039c03a8473036501d60738f371f1201d475444738eca059c41481371baa042474942b79d4a20a475441d99c1e3e9c8098d7f1fb1067e40c8439136506667a98ec11f6e349c7c840bf8636034426b819f017e18d474285050e0a1bdc2288eff01e6022c23c846708f60e748a18199095636ac15b949d04d50666068819f017e18d428287050dee11441f78eff01e6035c23c847b073a11f48a184951b8a387c59b8d7c817f034423c84d908ce11ec26b819f073a11f431a9143060a12541da91770a06066422c92bd01ae26bc36281d91afa11cc7548fad1f46373c81280bf056e3e4a239c635073a450c34b41d98d8a36ac2bc857d0bca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c3098c8929ba1fe45a98bf321f22cd232fc307052e1a3c2e99583227632222e9c6f50ba5167e12386d50afd11fe22f9582848f189c018c0312a69020e2d491e48063439c04180310afe1a2c59a82410f2e33fa018c08317e60c2c0188247108e42e444f8b34848f4684690914924ae3222041c30b006221bc12380830afe078c5798b310c0617fc5f890ab133d020e185847f15e631843488083165911fe1858b312516180c2ff8299176e45245f44247848e0a5c14c8b4e848f4a2ca9e869315cd00c601882471a6a314c185847f1a5234bc69a85fb166a52f432f8b871a422fcc59a889f147e1eb223fcd351a5e17ec629830b166a52f45c3865f1a42167c2bf868b08fe545232fd1a108ff211c85c865e848f11fc6268c2f125e314430d85fb0d6e1e0442e8859100a1c644898b5f263e482c1828c49061e1a9c0f9824704920d1c2ad8fde88ff11fc66f49b1921615fa23fc30b08fd259614b8b92929f16045b048e190b2235e38c883f86164c7a2cfc6a90d82480a23fc86f0b3e313423f8b2e8b3f167c4378e650f0116eea9b85bb12ae0e7c20646f197161b76423931e806300c44f546db90ae477234ac6ad1c0101de345845f0f2900c634a807700621b6c18a869505161b7403b80310de2183c27981651db91e163c2864c8dbb1bc434a8077259600c436d831126b21b7485d46f18a0a1a5436ed54719991b6e145860f23aa0caa36ac1e30daa2f7234ad0b513d61a5403b857f0af20c2ca9a46d58a2a2f3a34ac0770afe387c873925d0bf6211c85c95351c3a2cc432fc89f17e515460c888d685e742b4317860b05e6154436d93168c8736b46fe45e7a76637ca2d8cf731ffe05fc7e945a7a3063fca23fc47f2515167e30d92588ac717b4a89455189260bce69893b084e3140c7f940879b1641da03bc07705161a6c276808700ee183c018860b199a18bc17893170daa16d44f9856304e1021e03b860b226213b40d4860f010e1e9c4918c310b6a55e43788ccc810f01dc1788ccc80ef01dc18c831d0c4e00c427684eb0d360bcc2a8859f0b4e422c4df808704624c822d3d509105d167e44589788ac33ffc7a384579ee60bf623e907685e713ac276807706320c7431386c9006205bc0d481a705e60bf4151836908ae0c2c497897888af3ffc82f8f231e7e036c0dd87690f420ba410c821f20764a8c81342fd8c4e34b40b782fc80ef00c403b86e108ae0caa17ec2f321ce387c2fd82fd0e02196432f88470b721ea459a916718a501de03b862708ae158423e8d5321ce54d470e8e1f0616090430f85fb1f62397c7e845519c3e439c2fd85508ac3115c03b84eb0c4e00c481c8dff1c3e20bc78d91431d7915460dc9535297a387222bc627060a0c4470f90e7263e211c0dc95352ab2387203bc627006205bc03b848126b21a6c81c82c30ac2115a03bc627006201dc81c8d2d0352069c7ff8059209241e47b9901120ee089401c847922420e1c836407782de0c4418b8e430d821aac182862711c20da42a880770b3e186c14a459f86d2154436e865923ee0a521b4c3691a69154636e82fc89eb35d41eb929d08a33a5c24842fd8e02211c2dc90b905fa314c626911517510dd64b28ea103023b92179cac3144e2944a368a6680ef336c6978815189a2cbc5c086bb103d00c618f8321034600c47688f15259627a46664031834605a40e1831b0062183c03b82f30b6a190c27789ef283a39444a7949d018e09b2179c8b12852390cabc86750bcd01de0d1859f1cb100c6313831b038606740d1816900ee105c1ce948f0062387c70e82f313620252179cd532a6a16042d385b113a617e462d8cfc806345dca9a8d531c3e274c01889d713b224341858691294900c68bb89d31c861b0404a82f304224314018802d20f6505439442f39c3a387c72186c10d5608f40ee81ef0bf214ec30f95350482469469681b90d2a20ac3d687ab100e2074179855109ea160c67b40778c4e0c6c0e1819d034605a42758ccd08a227a403b85051c3e3c242d3823506ea52542084077a412103461f83ab082217942f48f7921b200ac41f8cfb03de34b403b45e79a36179c9de4d1b886e33324d8c99113b214544d845e181ba1782470d17708af54d46a98e1d13a6090422b869111c133f669a8e5f2b1d279e350925280ef54d46a98e1f12ca397c0ba89e700ee33f24b6c6a9059219e4372433992da0ce2569cad31b1a408c10e90449a3315fc68c8d1a9ccb17ec9334e5f99fe05d46294e598c9e13bc728c99113b214644b84e4fa3c226cc721422d845a55aa722cfc301b23c1a71fc28b262d384e1ca93f1136536361128d8c92bb3fdc7a882a91fc107c63d981f1071d16b62d6895d1c7d16b64ae90148b5716b42d580948feb147c7db459f8b3e384ca56459f8c5e1044a56859f06e9155e53a82670c164c5c2ab82cf03a21cac3fa4c83886e18bca19936e8dbb17ec64146d78dba1b5c3434e3f8a3a404a3bdc77b268e49d26ebc0991bad1c2e3858d272a6a354c873830b20ed387e6498d2e9c3b279c59a4e13872a1032707c1050e2d35de8ab927493d727ac5614d2d9d7235dc75c830b061a2d7a5f8cc111912078c5db445798a234d46968bf10c36115a700c6b119c137fe83e8abc9ad735ac7f78f031fea3e342f08fe69bab036c15391a69b9f121c4884dcda15e) (ReplayFast.packedGroup 6 0x71c29284970105149614c830b24ae211c43784b92172195c44f93791655020e5868c810482020a24cc1c717ce117c5f3817506164c7c42384b929ba125c5dd42f5807e00c417a956309322f540f18b3f163a0c2c44f87ad2266267427384fb00ca1bac91c8ce689331adc18584990cb24a2c28a8b2689330c2c6308a0485eb00c401f849905ea14945d28a1f18691496292868b0a2a310a292c5152aa22e9a17ac4e705ea13ec5358525174a24ac03286eb129e2bea292c69f0d22145457e8ba70cbe30f4a728b6089f7139c360863118961df40324499893217ec1858b31107e211c5c58af089330c2c35b869485eb17ec0e385372656105c21d931f109e20141a585810dd6019417b82f5008a014449181ac884f09043128426892f10d429a441f9a1625945bf4353861612645ce8d1505ff211c14b8175217254ca13ac68b0d620a5c13a9228856f1ab447542afa32a31f2090c4e723b5020e185845f02ea183417f403fa2a200c4090803f01060abc15b851514110ade4898c2c81070c2c041835302ea107c5918cab19e20ea434582b719ca13048ee849718f91306330865b0cc6174c27d4497888e0a2c2ef911c883f144c22f817506163324358868b083e468437e8cc10b8e28b42eb824716dd107e4378bca86a7020c68a8cd70d160c2c92e886f17cd020e04185170a2a329c587868b04821e5a041cd9f0a322d7201fc031024200fc04182af988e282c61c4083807e2df44df803f8616020c01f8b23195618ac12081c717b6227c3d68857120e139c47c8c7c807f0abc289830b17ce2cac44f869b09ce1eb44c79133007e342a157ccb7162e117c0ba82af21f22f2a157c30b0f5e2d4c38e88532b06468463a91491981020e0e384e711f2107c24b82af0106130428b8c7706a6333a157c2af0983145c58c42af8a2e31dc5b88693055d125e1858b0f193a31bc120862910ae109e3018034883f139c28c841f0c06109c04184970a2a2c4224bc30b048214545df8caf05321a444184427884e2c44572852515dd109ea5e851516d1107e28a8c7087832d540f18b9a877b2bd40f18b48876f1c6c92e43a5812a124c2d143538d220abe18586da824300c41db8121055e33b46798c39135226b46558ce917120c2c1a98cf119ae05d434d84e70bf60ea498f884f108e201c3e98805097213ec22e8657074a31f427e848906760d349868ce4874b106c4738639067616042c183bd19c90d4e2fd868b0b0e1abca8a8427109e213489988050ff615ac2b4863929ee1b3c10b8353083e2312157d0f70b3a048637889d70de20edc01883c10ff20c2c09082af074a17ec28986131a290e962898d0a855f17ec5c486ef198626144c08cc90d761a2c2c384270dfa213c4269133100a1fec24b856b0ad218e4a7b86cf052e0a6410c835501d613049f741218d92018c2ea85131a160c2c28984e717ce04845bf82ef0dd6160441b880f214a1b52090c2990616144c4e686930c4639d4427884d0fa644cc4028793247e20dc68285810b1616248bb86eb19020b6c1d28121055d17561858cb708be05d498f860d108e12e427d85d5101a2f2a378c6f121ed2f761209098979f145462246f1937e1bc436ec5190db91bc628a851906161bc45df46dd8a2a32c21dbc3b70db92f2692e8bc9108d2ede30e841b123a239c1a083fa8dbb2edc61c8cd719e60c2c67686dd02ea2f2625c90b90ba12ede87b859d8b3a2e8e6688517194916762ce8b7d941230b25aeccd316b7078c5e6459d8b3a145c5e68a3f8d7228fa2cec30b177a327435c81750b390ede1db803095cf501466349bf8a2a244e28c8c208d2b39943d4459d8bf6186c3d491f710b2196491844f183e644a21dbc4f113ae13c43fc84f10d2a0edc5c9891321650ede2788695076e1674489c68b06164974437c2990d7e0c2c423827521721b5644f8b2a8b3b2e745a58623167d12665ce8e75167d0ede18586c10a8a1a6c2738c4b0dc60bdc18b859d1caa41d41db92f709323e82278c6d510de26fc48982a30a2a078c0e38d13138e564427849138a2a1adc5be88eb165121be4379339122621bc5ad886f1726287c57349138d6e1e0442c871912262d6e61285131881244e4898b5b0a262d72437c6b703c621bc5718b3f17271b0468e486f85321adc1858ae32a7a4a2c3498aea8dab21bc5c986d5174513c6354923523ea40e4278897897271adc571851917892b8e18585fb0f522cc442c871915c52e062c083bd18b12cbe2c0858f22ee3412596c33b1a0a2bce2c083bc84eb211c25c884d0dde117c13a4ae78a32309a51fc299061627ae5c591351975275e66585131a2d26fe28c8c289077145468947f99856144c62345258d7e117c0ba852487831fe466243a58bf60e9420d883b078202dc867486f8a322f223fcc5131a211b562898ba6856f14ec15b43b7852a1afc36a8b67076e316236ac6bf06161b540ba87f90d2614942e985c70bad1fe62898b6e8dab2dfc68283b78a7617fc1db469597ce144c5e54665861a0c2c5ad465f861a0c2c5ae4613a39e4cfc9fc42938526233a2e8c66529dd118629f846122b5167e33c86e6806300c46a945258d260c3437e83b7108e17449154345868a1492189d075093a3e82018c0312a69091e14b868f0ba500c6123857f0d2a00c42cf8ce11cbe33fc22f865f170e)) (q (ReplayFast.packedGroup 6 0x7ac4cf42e19afa4424535830706160f020fac1f50df105c634782e102e11b5602d882e8ccb0e341c39004877b19946bf83bc8d9f19a433784b481bf037c35fc3f524e91aee4b394768d431ad45ff445b8096116a34acf05019e3fa2349c04b0eca1da40b390e90e4919de079838e878b1b349544063878a018a330c1bb0ed219843924663807200dc00181371d211986026804b1f2a3e647cb86cd228916d67098573114d108e21185b4829f27e45a1814e8cb75254755459d8b3a3ff22bad11b0d8a562c1b9809121a5107e10886c50aea107a1c7c4030771030619887b3276208040f6838f018200ca271c0a309c5053e7fa814f02a63d3a271d2e1133604fc0be44e189c6138404a45df8a161ad413a45a58b4a3aca0ecc1d917e505462ef8f4b02a23ff232ac04d00923c322efc155029a3dc22dace0b1ff51676a968fce89f708242be8632898315fc5c38b4f03c62d7a24cc07d00f60be2243c1d120f5109e2b786328847108c0c1818d1e81108e7d981871e990ade5cb82b7167d107e2a2951287cb016c23e84b487bf0e2402f43bd8cca2db21dcc39108b10cde2598337096a0e5498343539fa63d6c7b94119823200d428d8ccc856f48745b18aeb056e2d4217fc30b056f227c897925c852f12646204119856e0462123c3bd1611046608c82470d422c0a123c119084e00d41458d7d048e0d0c2c0829719e62de461c8b2319ae0bfc91442979afa0a5c5cf8b9d24ba1ac425f868b23bd0a5e6be88690d6212fc34786cf107a1c6437f8a7c848f35f41238cf316f231f461c8b230b3a180c14b824117de05d466b4247806a24cc01a89b7048e23fc488411982320ade21380350a1e16d42858c2d16320adc6694275988223ac5934119823244ec08c8427006a35f432d89b706a6355459f8d11173209d463343538a3606e41dc835314fa1a3c9148275109a2cbc422435386a6355a1dccc6b18da17ec27d8c9e8233109c01a81190a1e0f7c59f8b750d5a0ee21efc51b07ca06e418383df0d5a23ac94043df99a631ec58f85fd07bd0f9628d8486877330cc4758b1c8233109c01a8119077233c45bc8cd719da31f461c8b230d1e0c1c14b8175074e17f4120861f09824e7a1dcc933128a0c5430a86f7266227844e488690d1e12fc14b830705ba146c21185fd0a0e2cac120861f07ca18c420f8f13259611e423e8e4d29b641ac7b78ed7077206149cf441f8bbe41c21f2c5070dea342c20f858707c9177e5f388cb05be41721f2c8271121046621380350a3635f42828e7d048e0f9466b8ced18fa30e459185fb0c3e04621f2c2470a3614141f289b6848f31b46ab82471a2d0f9628d81b90a3634341a984bf04ea42446888c811e260f92213c427006a19542ef860b051644c44ed850b16e22c644758c2c819f09cc06746558c4e109c01a851b0bbe324c32a850b16e1195632a9301108e42e42858b19248a30b232ac50b19a9177e01a850f084d16d628d81b8884f189c01a8d7d0caa18bc305954705161ec4a1a91311d2a16d461c8cf319ae2c8c63e842719d116d671f85b505ba22c4627860b051644c43f7851b0a0a410428385de8cab35f432a865b987233cc5bc8cd7164633b412085fb052e1a4c0ba8bee8cab00d46be8a7d14864c7c42390b90a0e188e62386d517cd184e6aa871f18ce35545cc94bd168d177e5958d0b03fe2f9a2ebcff11f8a060476645d59fee3f247b545d39ed63fdc0c58ed28b9b1fc4a6e45c78a4e14922cec68b0d262dda2c4c2152279154634593048a6b14546074525aa324d6482744fb8b02163c8bb8c588933078c5f0447f8cc2560a01ac031265200d21efc175074e00fca5d43658dba2e8a01fc655098100d601a803f06c90f0e5b08bb086cb30dc5e78c6c86073ffc76c81811fa50bd6abd85511041020e3548082855f3ba483b81911f0105ce1ef8d3e807f00c401f803502e50a6e31883650b4a541214ac677091d05ce0b98293838e125a0b9c29502e60ef45a6417382e60904157829319e6302c14d83028527078c14942afa836345a123c17519e6326c5cf86b108be11fc8c5824685371ebc38e82ae852b139c27d82930536090414a817506061ebc38e82af28da33ca157c51508fe326a14ac2411a2e271c68482951d6a01940ff80c90dd609e42c094f30f050a6e5a68b210a2a2ca214ac299038e271c68480650dd616041fb879b101e04c485281ad02de428a149cbd9181614545f2417399de20ec6ab41718d161b3a01ac03f006a18bc018843d299d00d617a803518ce301c676830b1a2205d422f860d113e2d1a041c2b30dcd00d617a8031007e00d45858c390062311c22f8bb30d7e250c0e385fb02e20c141868b67010605cc6358c1d0d1610d48ca84fd260a3164298884d0b1e47e20b9cc47074e0c345b38305128617ec0418c6b0d164c143ca884f109a06243e983c306761a9c62c89090b1e0a4a041c61f038e139c04190390a6e204413d84172a1905c601881c7092e307461c8031188e117c5d986bf1286250449e81c70dde4c7c427884d108e1f4c89988050ff612e4a6e816f02e605c40418c6b0d160a6c157915b052a0c442b085b126ce0c4a157c53f1c061c4c2e688dd285d020e27384fb00ca1bac91c8a6a806b020c5918cd702ea0c2c2fd82410c3e459c42b8691006a0abc67240838932) (ReplayFast.packedGroup 6 0x4641958275034e07dc97081f5011206a424a83a500022cfc15b890b0202129c1df85250a0a11ec1da8617017a4a8c20f85f104d50efe12f954f077e3e0483482a920590efe051847b292e056ca74410188ce4b844bf924709761b14108880f077e141427a8100874b119c970849509661b3c25a8605091e19cc3628505069a0f3c1ed841f076a0f742db8fcd017907d6044811904ea069c0fb81a921a64d642338091011e12d4362820f0b7e434c047810d25c205f4407848503ea141213ac32b011204648bd82751e92094c12f82810356046409f80531e923b743b98ef308ce125428283b5075e0f74854895f074a12a42d693490afe19ac48592ef1d7a15bc2db43a59a660f642068521017e130461188ff19790a0608c8edd08ce3d243b981ad2aca50b441990a90b6e3af459f82b7102a184c2ef890a84eb0c1408c805b08ce06b413a819f08fa129c140419f896a1aac3628aed0b5a15fc260819f121617bc347952084eb0464233805b0966491c25d848109aa000435586c51d962cfc15b86131216142c13a428d8c6633d2140ce7f0fdd06c63cb84d51245022614581b10112067418a832a81130a2c0d881a9034e067431a81190c160a04044851b23220a341a9897f1bb2430c13881bb0e0a524a1a9d35909661e9c2ba428d834e40fc146433789ba4602146c60b2322562a140c60b25c208f20fbc4d7230102f64bf8dd9218609c4812870505061e243c38751229a4e24414800d017a3a92080c97f04e20efc38283cf051902260d8819d011207dc0d481a70202141419b4101823206c40d3819d011207dc3cb860b0352040414086c50b4218b43be83a4850306c40ce81a7035202240fb8119066e1e9c08088130f2e18d414086dd0c1e248c1b9821305190cde5898b330ba626f42f08e98851b39ac4bf8e39218609c43b688110fb50a0623386f90c0907de0d3811921a64d642338091096612d436281f70a0a12220fbc813050102260d8819d065606a40d3811904be07dc046808b00f2022417880f9018a1944146862d066e16f46b781190b8a203a19bc6c309ae0cda0fbc1b1033a0cac94b903f04be094c30581a9034e04643cb92ad0f4e008c0fb85a1074907de0fb8581215245ec233881312fe0d4c0498373096612ec25e8673079605c431f83bfa186148479443538896255c3a684b283630a2c85a81b085b3414478e904d07e63f1a11ec5a3041107de327823d089506c60d8831b05b2155c0fb835303610b660d8831b03ee0b64aca92a306a50b6616c81b1063607dc0e181bf0c1211141a9805525460e9483d821086a706840d1880e85b306c418d81a1034607dc0e1864f0782203a0fbc1b1038e046428288130346068418d81f708fa0b643b986db06a50b66304881305b21b6c131d05f1e463e8481d85e1209107de23384b50d8a1b3c25988130dba123c38d8445072a193a0d8c1b104c60f1c0fb842c84c70cac305811903620efc1f6860f09b2014c09e805b1396097c12980f9012a08f431f89cb12a2098c52594da89b30fb408c81b10c6a125421689cb29be059409781030bae088c34b8783050605249428788885b06b4ab2954728590fb61df832b023206c431a85331a4e0fb4029813d00b606aca6a85d5029e272c11189af04be03e42168391136a2574260442da01a1a521f6c1ad09662bb42339560877f06c4a67862f209e55940fbc05b1db906c61958119036207dc18a83ed077e0f1c26f877283ef06c4195811903ee04f418a83ec85b30b6432643ed80aa182c1df83c70ee64ed407c844d00520e9410843c78c161ec21dfd4cf05b3193c316954c83ef06b425983ed0dee181c1e3877f0a6e113c5c841b186560c540fb811909a606c20f4c3f924e906c630581f708fa183c25e8635023245ec26c84790ae2014c09f8dab035614141da8813075e0b646468095074a07a41098729077e08f43b9858102e215347398a011dde0a0c3c787e1085a06c40bf85210f1910b62a69001017e47c421689fe8ae306b440694cf0c5e1c347bc850483ef0cac18a81f6878f06b425985710f9e1c3c57683c701561e422b8c4b3035a181c326864f0ebe18b493b84670ae200ac017869922e624820fbc11922f6046419583ed00b604f402981f70a6e113c22389df08ce3d24305825f276a08f4015863f0b56356c05341f782320cac1f6805b0a0a204c7a485050ee6097ca6785ad215218b42bf84c1129a267c2bc81f7017d0fb630581ad09660fb429b91910e1e2bb4386802904921b148bf862d0af609aa1f6c4b308ce12d43628aed299e18bc386857107da1412408c37b27091fbe7408f171db91ec63d887ef0b47168c108480f9f56410483490590bc23cb2406c7731e91201e7ed81811dcd1fe61138f3487cb119c1f247f18d364d223d8c1d72a1502fe05f90d5164a145c59a465f9afa34b4285865e8c0b1b3c90b448980b604349ac903f08ce12cc36784b5091219cc33a86c50ae218bca7087b30c0a02ba3cbc4d902d9091e1238b4c8f2b016c4b547839f1e3a9c0c08f868cbf197c344471f8776366a350c6ad0d721a8238dc05b08fa4d848eb84b28b8b11e42e284b28dfb1abc60146f98dba1bc6367848e8dbb11e456b40a780ba123c33580a68db735f4696851107790f0624391ee82e315fc69684c10bde067c3568170860f))) (q (q (ReplayFast.packedGroup 6 0x25ac41188ad072a0112003c02d063e001a04bc6ad265a1b4a03ad42d206100b685a802d0232135c04b402d800e025c08c8d5909a601d402d802d018206947a440c1805a03040d38074805b01d40d58075023204fc00392ad056e001c08c8075012e4a6c974813f02ba15f402d84bd092a11e423d850529f20ed41eb864f1a660f6418b802d1a3205c203ac09702a2149403a80ed0202046400390d108ce10b418b819e82a301d404b847d020306a4003809702d60c5c17c882f046610b41404075800e06b48688317010e001c04b816b05f208ccabb8317035a434423d807500c64a5ca10949507c217c42b14075800e06b48688063012e046425386c5000e05ac17c82332aee06b486882db092a5084a4b949d0a9a34cc03a83bd005a32e2078d3e9073622b204bc00701e2434404b831700c503c608c809701e204047a440f1812e046407886c304e103c604b8f49012e030408c800700b647340b184b3004e0be418e823b0e1e0dd432785ad1361030600381ad062e1b5204bc28d000e046404b85370a6603e4a4b83d7276a4ec4236942d005206b418b831d027a08b44648823023206b409e800705f2024c119828704d2525422a86150c2234f4916835101e216c204bc28d02320304a168151034a025a0a8c0c1285a04641468283018250b4146815107ae3b720a8c0c1285a046414680070b5a025c09e92010afe001c08c813d05f208ec75e864f121503060a8800702321b0c14680c112d6014c27140c185ee06b418b813f27d20a0c06088ac82a3046414680070932054416c82e1a16a1dca0a8c119000e0a3424c815105b34b0c27182b7862e3c6a0a8c00702320adc18b831d0a9a42d408c800708ce15fc14684950a0a34b42bc809703ea054409e81a725d2267c17c84230b3a19544bb821307bd0ade69385ad292e1dcc1eb81ad062a232c09e828705f10a36003811900b643448e6816308ce1e540d684b3096a00bc17c80ed285a1b14049913b06e610b418b8497033d086e10d806e8507119c3f841d3a17e074a13ac6b30df909c608c904f07ca3d22131c039007a3dda127c24f2ae23eda127c183031e3ada0d8cff91f96060476a417d81d251a2068c17d01a2096c82f40d181a23fe20becff9031a3db2080c05b0201050ea4b8062815f20d44ab86ea812339b4aa78a3481133d1c0c38fb680c7208480f8ec103223d4a016c9a5031a14848394007805a022408c8091038e134c29b853301fe13f40038bd300c60c6417a40a79f863914760406381fe134c23393b11e66031c142825d137610ec1c88397005213ec05340078122071c08c84d30a6613fc27e802d0a6e03fc044851b22f6125402d911b090a12cc9c086730d8a0d448718391284a22d48f38063080606b402c8319000e043486980af028618440788fff20be41d43fc90791d160f12078c5f705c2215490e4091805a0c8408c917b005a0c6404880f1034e42d40168119010e0a14144879708ce248c28281b106921bc2078c5b1216a197a048c02d063204648bd84670112016c078935921a61b3c25a80910d8a425c927824f0b5a4b348bb810d207e4b840be82492511093e2bf8d2d2a5d03c602d83190232119c0d680f1216a067e08c805b035a3c6c23e84b3033e0e3c2d68d2c83ef060c7a241f5869a1a9424741c19fb63b9c0c28f7e832f14442858cb2805b42d401641038a3a18dc849409788ce1b3c9a4402d823245ec04b831b033a00b4081814f9f023f740c390768207025c0e3831b0342068c01681c302064a8c28290a9076a0164133877307ba0f0432d8ad30db63c8c8248fa11ee6409c836907901ba05143da402da16a00b2067c2d920a900b60168119012e45ec0e3805b03460c6c13392a3020500b604b831b0232022404b81af023e45ec0df812f038e02d4067802d08ce016c0d18103017a08248f786c510664af41f28f088207197c13140cf967e48740cb875d0ec6214c92e8c0518ca2e2c6aa40cd9882145c612409786560c5404b40bd841e084404789e2812f022408c8495017a146c06781a703520cdc04b897f0206376406684b304e2053c0dd876502ce198c02c9025105204ec7b68f7f05a2088c1e28f5f0b6a3e0a0a7c119092a022405e851b019e069c0d48337012e040c06684b304e237644bf88931c6240548618ff90b6a088c1e29018819b033408185c70179040e06781a70232022405e80970352146c195849504a6099406694971aea10d41e484430f4e4ab4081846f029e12ec1b9897f20b2070407381bb0eca059c09b8faa8383430c70390da829f1b1414640cd817a4d3408c4075a0263d4c8078f071f2234cc03a4097834e0cdc0d4851b06561254869810d26b240fc88d83530122023c0a194b3038205f425985331bb2212c33986c507de10041fe92e10412121404b82490b7e2e3c127806310c2053c0dd86610eca1dac39a878b019a388c14185951e5d053e71c8d6b00be0e143329006819f07dc0d5805b023202f428d832b0112134c299853709fa01742338f4904a6097c13280f9019e12c40fa8b94819f3d2445c8097005203e4777814f08ce19a4362848f0422019c7b283ef019e039c64581bb0fee1d940bf8735019a3bf2067cf07019e3faa0fbc119017a040608081ac83eb36d46f4817f1c0d0406269911b096614dc3628aec817b) (ReplayFast.packedGroup 6 0x4b54195816b004e15142a185b71cf60b742f6826904660dcc6e98365285a2a3c1d24365804e15142a185e30bb64b542db8e7b05ba17ac062941f09b634ac1b24373804e0dcc52b438f84b60e3a1d2c4d306c90e3e136834d1cf6178c2ed92d505ba134c61f8364869b009c2f185430bb6151432685b685e7009c2a185450b6e4e72136c1c70a6d08e601385e30bb61402042c6810cea12d41c7801b000a00f42a2854707d251341de93870a9e1c5402f81671bf6371c5c28ddc804f08e401382f30a5a0214136888b110a142c16e42f385e6001419d83e3010a014411c8a8f04da0d34445888110fe106473442f3874a08e4042847d04da1a0c2a195c5215e0bca1d2c31b004d0bce42488f2847319b433a95c50dcd021611c802707b605a41e080fd073a02541d285db0cea17b433680851b461b9211cce7f07b6009c33a866d07c20bcc11c86e485e70e941ed83e104da19d434185450cda1b941798581058e11f49e78a31147a28645b082dc87c3009c19486e10bc6176c323826d000a0cec2a18e7b158e0bbc4e095b887b719b433a86e70783009c19483a50bda176cae343a5804e09b41ed84d7074a14b46a943a58cea19b41d283c10dc90e961ed80270dc208e41798e7f08fa0e921edd0ed004d0f061928026867b01ec19e4027804e0f041ed868307c20b1c12b85ed17562d021f0c3c107b62d0401393b92b410f6e18e83c087b30e7429392cc8797394c6d982ab1c310f06013832b05de009c4e095b685e719d42f185430bb61514336864d07961b92013c0271cfd0af69d78374804f009c23e86750cda0af41e083ed0cea19b415e86e51a820af401383c10a4e0f641ce85ed0bb6189c276826b05e6067a1ecc6750cda1b9401385430a8a53f411a83a487830af433a866d07821b921e3c005067619d4340867b0a8619b41888e4087830f041e38627000a0cec2f585db04b60f9c28243c789ce009a1e0c027057a0e942f185430bb6151449382350c9a53f21d2c26d0d9219d434086830cda38946d98e472a9e1d221bac5ed0bb609aa1a9c5e30d0219b46ce825b262d0af62a28547004e135c61886e1057a09b4002833b0a8656f4add95b915890d3613684dd187e29e2013c0272b09077e59d8ca0804f009c73f41bd821619d4340805326ce25ec39f84b0804f01740de8027275e19d42f685db0cda1b8c365826a804f4ed401382ef239906f602e81df281e4ebc0de826d04de21ac9ba888a83bf0d340ef805d042b4ebc13741dfa6ea001419d85eb0bb60d341f3835300ba4ebc0de826d0a860afc4318a3b14f62ae4444801b071e38440ef8214869b01740de93750cea19b4371834d0b024ebc0b1826d0a8615149268ac11572222c55d86911a8a2af430c8375099e56da1bac26d0cda19d4371834d162a1a0443184b70a9e2a7215ec005067619d4340867b0a8619b411982bd1c81047608e8def01c635820ded585037a0bdc13686750a86176c2a2866d0dc62844365823b23a2464422789d10e6601149eb854f110505c60b88004837b19b433a81bd0dcd0856002803d0e4245a48a68df91ba245ac6b041bd874a0d4c28d82ef275e1b24002803d0a8a152402d801b071e4da41ba81bd1bf637ac2c48dec837b09b43648005007a06f48b487690fce45bc70a82151c4d0d362f185db01ee0d321dec3bd2b120874706438f9af20e3a1dfc3bf191e37ea1a9c00507060e14733426d86a60f041ed8169078e001c34183fd05de0b1c85780fd0cea17b42ed866d07b21b9427786cb19f6237c1f0826c87b30ff41e086750d06150c2a2866d07b21b921fec311000d0fce002803d0e461e9417490c71c5d0f862f185eb199a1054003812b08550f6e1f083db07810fb636586e487c325441f08d5f0a8a151c1e0835309ae30c42f185eb199a06a420a43e187820d4c1e3839d2286067c92684ed05e50f1e00383c70cea19b48ff43c787820f1c1edc47d1cfd0f1e1e086e10bc61a0c2a185db0a8a0f1a1ecc2c7079708d4a7e43c7800e22ec16594fd124e19321e2c235058d0f0633a869d000d0d4e28d835309ba00d21a9c353074a19d42a185db0a8a19b437186e714220b74365823b02c647448c8844f13a251fc39980450a9e26344b443538a6e0e9433686750dce4ebc1a985ed0bb60ca413543bf82ae05546f843bdab1238ba1d2c681000a0cec376435386a613741cd43538d0219d41a994f1096a0e6e28d8034871f37ec0a58db886eb01340258dba86a719d42f685db0cda1b8c3738353064a0ca434e95b486a719b433a86e70dc61a04002833b0a6e0d4c07c83d714224ec44ee86ec86e7179c9d98dd1030e365a1a9c6750bc6150c2a2866d0dc614e4373839f04761b2c07c91d10fe64ec486f8642869b1934aa2433781f20f5c6274303871a52c216cc5e30bb60b6432442f980fe01f45c142f59c0a36cc0c5825b1ae50b66ad6864c84134a8c72b8208856f498c5b54295851e112a146c14902a63e42141ced104110a060a981571fdd09c64039014849f09cc81b41919ad235846f981911b2d08b683490910d9a42520fdc0290042009c12481fa83ef0e440cf40898b6202240fb8f52833f0f5c656417186f60e1472e41518c9a193c31685bc827f022c0479382818303042824119849e0c0a080c669052903b602e92ee8183321c24294e0805b)) (q (ReplayFast.packedGroup 6 0xe3e05b838f26090b6664a8d490c060e9c16c43bd98d632646a68c090616180c1d38299298e2d2a1d2c2eb05da27421c7c84f06762dea1bac12d13750dce9828365aa46211a14bc297167d0d4e28b9115178d0d362fd860315010c9e54a8ab2864729240f18a8284d721ec52f8a6f052a29aa121c7070486078c13542f98d16463c42787d3114a125414a88e715aa4cec54c407795522b845438ab700ee2b7a17ac6ad0d7229620ded25703790bce59f8be31886238488a42e3892a319c60e893d052a239c535933b1855090e1218ab285bb298c1848a36852f0a5c688422198ce088458242d98a7a2d1c63386250e0509d66008d4e848b0e9c2fe853d0b0e09140ba94bb2aa6302a122c3c318d90856002868b260a213c4028467092a17ec354848f042a29fc0208517150e0a5448e94ed15aa2b342c086c5296a46fc2ee8d8e842b1a2c98288470b72119c24a933b14fe091414a8215150d091636f8ad48487145455241958d164c1442390b90b72065418586df0c4506563458ba72aa2311a065c68b260a211c2dc83ef0dbe0af205bc68b260a21443b08847217212e442687fb109e20143eb87d3000e1aa44fd811f08ce125428d83a715d20a5416c8275061605d4ac18843032a064c32e846508c609041218245016e23740dd87650ece1cd438887bb01962edc4c281e3120109d63459305108e16e442788052266119c2fd8a6b0d8a12c41a886df08ce30ac5d98275123a2e0216cc68b260a211c85c84b9267629ac18581750ba10a563459305109a1fec42788050bf6317c48784051a8e53dc0268217084a0a52167cc6b0a2e309a11cc6af04710b3635a869f0f52195c2e68858857b1a2c982884d0ff6213c40284950bf6258c4b08c752676324430c858718be243c6a394f7111a18e214ac15707bd09d6a76827518561af499d8a6a84eb53b4615933b223e29aa137c00502c647b436b426b949e1454526423d8a2a2a9a11cc6192a9108865d68667182d085636f8a8283bf1ab499141bda63e2a020c8c6710b3d06160a381ba805b00b48bd4173a1d608f20b8d1891c9d0476641864e81db06049494091816a3912042c0d91bad01d6356827480bb01246ca40278d660b8a004c009140d006e45f857e800b39fc01386750d02001403f801b00ba14a464292be8037001400d807480bb00149eb802705f2015c02a80530a8a017203ac02705f2015c02a80530cea1a042a18545190a3c542a789a3132226544cb858527aa534a00dc027000a0be402b805500a619d43408545190a006c293805d8a9e2a5a00dc5e3000a01442f58057082a1a0433a8c850a363644a6580351101001603a805d0036009c2a185db0a8a19b4042809102e203b40b0832921424dfc16e8e530a0a15fc00282951cda4d8c0b9850b0616310a002c5db004e001419d85e30bd61a0c32383e71cda2454003936281db05c4048808500ba006c01385db0cda428408e81bd042a03b208ec5e30bb604720b8c075064e01d41918091010a006c01380eda6fe09ac2bf4091810a01d400d80270cea178c2f586810d9656ac1ca84b1081501d69268074810b11f402e407580ba02140b88ead00ea0b3c003405d8122176c33690a1030a0c9c02e4091812201740c283291945024602e818504ae06f419380ed0bc6176c323809081db06140c880270bc617b433d95b101d9064600d8504830b493402e808502e201d46d98d73030a06746f34171810a009c1a69465046a0dd2042c01b004e178c2a185db0a8a06f41a6864b1cf60b7459f88151d0638ac28585851a0101760b881df057a0644110823900ba0214493826e857b05c4110828b05e909ae702851f1ced088601395b100b90476323811c83bf006c0b8924d037a0a2c08e41718036178c34085db0cda05c40ef82210c9236747564221804e150c2a285b72b5a325a0efc1df003605c41a991c300e9077e9268027003605c4a32823506ea06f600d877282e3178c2ed864d023b009c59b8e6f0a423812048ce83004e001419d86830a861514adc82cd07962e32042c0ff073a132a03ac0270bc6176c324939c803701d41458091023a0bcc03a85270a3619d4341801b010a4e04a3f83e502b21f544cc40858d96021200dc09105e601d407f86cb0a4e14ac002803d275e058c11b955513320e4470c947f03be4d9c00d854f1c0a39dc74182211635047618c8074810b009c01a939c80eb0244295802705e601d416c832b004e024429582f300ea09ac08e85270bb6464439981710bc619244928ca1089a2e0c109808f05b20efca3f863505ba146c04290d30546069c01a83f30a9e2d12042c1bd010909ae17980910bb601d401385e30c9211345c1852b0fe6279409f40758a5601d413582bd065509ae01385450a8616dc293852b00ea0af49bf826a859f0b0c1ba426b804e19d42f685430bb609ac18883c7059e016c1f2808f157e434c2a78a9080eb17b42ed807504d24ebc195407581f20f5c188805b00e90bce048852700b90246136847d0122178c1368529004e176c17995b10c8e0d940c8939c86cb009cad885290bc6176c32382f5804e0bd49ce42f38122178c13685290bb64b548e182f2812309b423e826d0bb60e3c2f180270d060d9412b95b1059a191c048826d071e0d9412b8683059a009c6ac436584da0e3c29485e30bb6) (q (ReplayFast.packedGroup 6 0x3f1a21dcff3002a3e740af842b28623f1a215c14d02fe1cba212c0151f3a014c25e81a1007d005628d842520b2005482a8527085600fc1b980348857109482c801520aa149c82b849d007e0dcc44140158856415c1c4843b1e3a109482c851b007e015c82884a1002a1c5a215c42b088b11f482c443b80a210ec2154443890a413221dc42520b211f401f442d813202e2215cf67084a04147f980e90a364f842158495073510ae2128ff301d2051c28d94511051109628d842b20aa10947e3810920b214a482b849d07121c5a212d059084a413421590550a3614a424290571ece12741c48e0e8237046c95644258856415421283830a36066c78e8fe507ea1f62212c3b507761092215c52b20b11096aa18ece883f50b478e44198ece1d0c953440b81d2036c82a801f1e3910161c3905a85ef38ec07c83d3077d00169da9143033e182c00242b19fca1afa137cec10a3e3b9a11bc4dd0d8609bc8ba866f246e1bac11b864f089a113c46642378562137413786eb046e1b0c8ba866f246e0bdc01f89d108090ac626e840a84df0ac436181211162312c4c984670d361b0c26e826f13f5104628c888288170dcc0e44121888e0482202c6eb065214e21ffc52307fb03a41c483fba6da1322036c06d0369017604c804901c200dc02e916887e70e84565809487db3c441688ef887d3134c1f3c03f0a650886115822086eb0adc414437380a64672191c2a3000d0bce179851b006a29da17cc03f0a610bce63b8c790a1631f2135c6c30d36119c06542458a2a293a121c51b1aa508f65128a2f047a142c513423d848608f45114243a6ae28ba11eca1d10e228bc0e38a1b03c628ac26e80f10a650886951882c82db0bbc0b6421583be2aa43588ade83f7092469b41bd8d164d020cac62f0821050e28a8ab081e3139c01f40b78b02161c3ee40838646297a01fc4ff007d01de351800680cb050c044403f807e019455a8065007e14dc28d8035000e01dc224844301061a2203bc51b006a019401f80770d1101960788537016e00fc0ca8065089e00b4557406580ca065629b80b7000e0e940b6c28b2b0103c629b80b7087a00fc28d80f107362622078c035156d02de27e80f1016e00fc03b8ab1156e2acc3459551149d03c605b8077007e0a5c07880b700ee00fc0ca82f281e302dc01f8537082e320468880f100ee3452078c6030d1610148c78d0b109e080c3e98805196e520448e8b2d29d902de01f85370a3602dc21a8035131502de05b839b007e14dc1218a9b0d6e2ac407888470b721ea2078cab1260206f451c830505de40e46b383750dd502de1cd8065807e2ada016c82322f608ec016403f89fa00fc0328ae1047a01dc41c406589fa00fc29b806500ee02dc078843d0a2e0102078c4950a360d3452b85170082080c13580f10d160dca078ca8315a228ac1d38bdc816f01dc20b80f1089a07ec0b680b683f72a1c3018a73148a52f451740f195be1a2c54383a714ba29cc233851b15b607ec17c82030d8a4c1419d8a990962213c42382150c3a0d443e987d7217235741fd8b73113e26aa03bd23301e1019601f8537082e01941108243048a0d3462586eb0d82160428a8c5b154501961108a87074e180c53988a9114a1bcc20b8adb00ca2b7c34580770df605dc0bc884f0fa620145178b730c3e090431e881d1b8214fc2a0872c80cb2a1c1d386030de629e452e8a7300ca312c37586c10b022b5430c8a2f04eb14f4120881a81e345ec411879500ca03c2122c06514f1088621e8a7883f72a1c56d8adf080a2b5201fc4fd007e14dc28d81fb000e00d491e8bb90442145c57342218a3600d4003923d087a080c123824518d205d4110424584ea09149cc4221874e31a459f8d4b0bfa14f4a5d824683f700fc29b851b193631b4003803502da302c0fd8ccb07ce08846aa43e782ea17f430e8b4d048243e43d687af0b5e1c7423f41fb800e146c01a923d1aae05d421e82031aaa353caa98b4c800b00140fd4337800a0cda1f2c00525b90f8e0028d8e87c3001475843df800a3bd21edc00525ed0f2e0028e9c8417001410543c7800a20021e1c0052ae50f060028474877f001462743bd800a53a21c7c00529090d4e00283fe8237001408d42e3800a4fda16cc00509590b3e0029372859b00149284115800a0452088c00502210af60028840819b00142fa40cb800a1a1a01fc4fd007d020e3618082807f14dc20b851b000e00d40b680cb007e08840039233059a03340f18517176a0af45e240cd800e48cc1668517019a0af460642cd967e0d4c42c88d7059d00fe003816d007e088622680b793a2124c1759580807f001c9198221007e05d405b8c66807f001c91982210d1600fc9828847097242e405b830b0ba10af6345838e816f1a2c982884f0fa6119c28d8c1d05c60cec05b403f98ce32546628c73061600fc8ee8b46844331ac64c8cc9167e302418581750c060e9c30e8299007e4e7c1208b4a8197119c20b851b087a0884065830b02ea2f22110c4672676001c9198417087a0af459f82cd02ea2c1c5d78a6b16c216042c1859918ad05b609e812d05da05b2065d33b14d608840658c1684431a2c2028220859b119c99d80072466105c21e82bd0d422cfc5718c19059a29aa15ec46726760af4635817507790af6233933b07de146c34582d9057a) (ReplayFast.packedGroup 6 0x3fcc0d08f9d021201340a4804b0136017410980bb092a04dc3a787530e86039482b81a30636412446c8f6702f6120482a904d1fca51a205dc09b00ba02ec82b80e58a3a41641eb9054817702d47f98015063641246a98187093102d604d805d016a0f5c82c40b5a0aa4ae405a8f1d00b201340a9809b00ba05bc10980150062125439790591d460f74052847d0fd2415c82584c8816b01340d7809b00ba002416d8e3b016a1c3420483df065502d61e69058814b0f5c1ee905502fa413204dc05d076a05bc0268ecf01363fcc2d381532936226204dc1a31d9e026c01b805d076a013410980591e3a03640528ff303423e740a480b50e4a1cc423280ba816b06847ce814901b2023c0458093016a41541c5905b136640cc16883f5216102d605a904d079e416205ac46d0809029678e8ecf00ba0ed40b78015230603b41f78aaa80bb05bc004804d0116024c00a8e3b01ca016478e80a51fe6054c02e845304660fbc76785a7286e111c39b851f20b2415c23e810680bb3fcc06d815302de084c045809320aa047402e80b507de49d439c8725007200f482c84431ecd01767f98ecf0b4e017205ad0551fe6054c04e80c700560dc424a80b51f3a12a482b85ad2812456426440b581b6054c08493890d261d4c65a92b11c2e4122052c0e51e3a01640b78009009a084c047808b0126005471d81a11f3a052408480b51d9e031c01580a5046641547f2811d067e0dc424a81370ea651a4958904d204208d40f8433fa0aa3f9402681a11f3a052478e83ef21620b44819831b2412400a119cdbf195a10041df40b5809a02d40bd9054816b036405a8037009a06847ce81490426047438a873507ea38ca08ec3830239039607281a31fe504768268389092d039600480150f9e41540268213011e022c03e8521285a05bc8c18153002a1f3c76780e5006e41549c781b511120eec3b491691b0e4134210905b0f6616ac55e41079ece041c97140098126414408e82331f8e00247f9804d03423e7408480430ea61cec19f8ecf20b2005471d88d1000a3c74a319054867f41641198fc7006e013482880091fe606847ce810900861d4c0a4833f02f6039219fc04f04260cfc891404383423e740a489c48013084c026905104663f1c0048ecf230641640708037009e0df482d823520420cfc070803702a645a4891851f0e8e415c021847486fb01340a9804f04260e048924009a0b201340a981af023a41441098093002a38ec002942d0a0a415478e838706fa35ec0044387823a4144027804d0426024c00a8e3b000a50b435190550a9a001c09f837d18aa3d9a119d059034e0474828808b252e08cc0ce8ff2867f0dfc1bd905708f24132119cecf01c200dc7ce804d0426128c0d48f1d07f250dc39c87511262284c23f41e587a6413208ed05920a2013c026821303ca3b3c01b82331fe606847ce8149023a4154072837d0e2a067439a8fc728c60cfa08ec04d04663fcc0d08f9d0292079476783b520a20f3c826811d01b20cfe0d18f1c8467079476783b520a20134109815301c208cc82a83cf11de4132119c0e1006e4144027837d1a761484a6c41e5876a414402683d707ba415482681e51fe6054c074811c83cb4144197804d03423e740a48d3b023a3f940cd8e611f8d047610988ee809b023c0458093208e256c119823b2066416c18f8ff3091204741c3905503ca414402683b520b20f748268f01065e0cfc3dc87c328060fbc3868d7a809b415411d811d046640840458093011e256c81990590426022c94b8fc7009a05540a6847e809b03a401d804d0e2a1cd4a31841e83cb411c18f8ff3070e4154074823b0912047411990210076022c049808f12b640cc026821309621c843b8905903ca4a5c7e384b7090a27da25bd05b204252bc82641e5a08e08cc11d848920b2416c0f283dd296d0796823823b0912047411990210076022c049808f12b640cc026831f1fe60e1c82a80e9042612c4390877103ca0a8c00391248963051c0aa814d1f3a415ca138f66870f12240498015070e067c82c4387a08e12240498015070e450c82c43878c5e4daa17bc015142a4a7431782f6823b416c00a838b070e0e0482a904d20a2285494e833102391226823831f091212b67678ff30a06169c0c7940f20911226823831f1fe63b3c0708233204200ec0458093011e256c819804d0476416c109848920ae12b41c391b7209912b610990470116024c047895b20660134119902100760c7c7f98ecf01c244947f98155029a415c24cc4451ecd12260aa838d0a3e45a2224c49d027505ee71d8015012605ec2248ece82f712240d08f9d0292023c04980fd02f6416c11a89b3204240cc168819d1f8e042409a87550f4a23047b3848520b105ee237831b209206240bd838d092f46dc82b4489a09a11b482d8489033a3f1c232c18908c912261c3846f02f706847ce81490426042404d81a31e3a29a445e87530eb61cd409b817b0a2650da23fd05708eb11f47b3446d83423e74236810908df06747e3446d83423e74047809301fa26cc81982d1046a40840a48213026a1d543d282e5054a119618d90488893001482c444781b635dc6a8443b873e26ca00ac01520b11096113806e802b109482b84d3002a3e7421290570a52149c82a847d1ece10ec78e81a51dde146c7f980e90f7a))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c01280491e16017402a805307da3c4410c8ef90292015c79380591d1e00dc02f8ef1167a0a9c3a98f2304aa0024071880900de0dec797946f1e490126151804880bf0a8c19e405d80ae3c9c02984a31df1012603d802312f900563ab81670fda1d9403684c88013012478e80a520aa017c7e380a90e1e002482b805d001e3fcc28f8015096600c202fc0491e3a029482a800f1fe6028c76780e100be4534004905700ba3e740a380150212060444c83b50f9e414448193f4814b002408790568147002482b800f1fe6029482a85230145029602480c91e39028e00a80a300923c74a1680cf0eae1fb43a9800920ae003c7f9805d1f3a051c0259059014a147c03984c8819f002482b805d1f3a012478e800f1fe606a43ff8fc680bf012478e805f01421d9c0049057001e3fcc02e8f9d028e41649da905501d2519a02fc74f0ece002482b800f1fe601747ce81471d9e0384067904701ae017c22440d7801e3fcc02e8daf1f39033e0078ff31d9e03843b3805d1f3a051c25681b28013003c7f980cf2572012478e8009003e05940b590471ece012478e800f1fe600540d48fc71dde416406b87cf076a0f5c76780e11132453407640d780ba3e740078ff320a2128c41488870e9e0a9c154914d2092039481040cf80ba3e740248f1d0012005471d80d720aa007c0b2816b1ece411c06793c705a240cc079882909464142079c0f30f9e19dc20186091721033e7b380491e3a003c7f981670eca044c07080ce822701747ce80491e3a003c7f9857703523f1a06bc0491e3a06a402e8f9d088a3d9c082800f1fe603a477793e080bb01747b3844520ae035c82a810f801e3fcc28f801502aa00c424a83fe81af035c0248f1d001e3fcc28f805d1ece05640d28051001203cc04a83790722414424d855920b24edc2d340d780923c740078ff301d2038482a80cf9d9e032605093b520b101760248f1d001e3fcc08f805d01d2038482a8ecf014222e40078ff30012057c205405d80ba012478e81a51f8e003c7f9817f1bb501760078ff300923c740d28e871f8d012602e8495001e3fcc064905908fa3d9c02480db019e43347ce40cf8192017424a800f1fe6416423e8f670092036c254847920a241341fc837b11861dac6ed405d819201747e380cf1a723e72067c0c9001e3fcc82c847d1ece041402480db01de3782064c00f1fe6415c0aa8049002a147c6a887690fce033c1c480c8819f003c7f9804920ae055428f8d510ece453402e8fc720b2036c82a9497085a3b3a064c4c901471254018404980ba3f1c02481a71f39012600386a9001e3fcc82c805d1f8e036c00a8e3b0092411c25680a3292e4154064905708fa3d9c4718521077a41442538030819301747e3800f1fe641640249047095a525c82a814701b600542918081871200c424a83fa8093003c7f98147000e0a8c82c805d1f8e036c024801500be020423e905701924154a4b8ecf031e41241618d710f464f7422140c9828e148c1c48031092a4df409d408180be001c1518f67056e4f1a02fc2db0262001c00482d12066082400386a9001e3fcc82c801508fa415c28f803112d612cc2bf91b52796049c2da848503a235b202ec0c9001e05bc0d6805d01ae003c7f980db20b2042c0ac800f1fe611f42429057209a050428f8385092a156202ec0d7001e3fcc06d8049002a416402e80cf010211f42429021208e00c482b8281209a00ec10f8495070a017a083c2b9019503be3a180ed8ece376a06bcf67001e3fcc0a6816f1dde2ce40078ff31ece05bc77780db1bb6003c7b38767229a0fbc7f9801508560fe482a905120b207dc06b40e584be035e9738ece819f003c7f9800703060afc824404385a2010a040c00f1fe611f43a5405d82de003c7f980071d46060c16190488087051c93c400f83423e74004805d20ae05a40078f1d00a203bc00f89ef012a4154828839909464134a1587cb0eae20a424c400f833a3f1c02e905702d206847ce8009002a010c24a84a320a2015c1c989ef28b6035c01885070a1a41643bd847d001d010e064819d00ba415c021839d07320e4c0674043801218040ce81a11f3a3f1c084805720a20fe4040875300860c7c82340818e761f1ca1b946309a23b3c82a82f7209901760d08f9d033a3f1c02e905501fa12740df81090ca61d4c3e384bd00120c6c824905903463c74040839707224134828809b87f21342040c0151c760254002837311060624767405d893a1474510404d83a24f2a004c09b1ece0134004905702ae01747e3819d034e06a47f98f9d20b23c7424e851f01b60204509905502ce525c3b285030369026e004905700ba3f1c109819d034e06a47f98f9d20b23c7424e851f090a036c826838508b5023e43382e48013002402e846e8013023c049801520b211f47b380091f3a026c2798db70177125405ac00705460dd204dc4d71fe601747e380091f3a013482c847d1ece054c00a80310a424154a4b8ecf0a061064872400980ba3f1c004811302b9017602e804d002a026c05a8ff303423e740a48109017600c424a81370eae1fb407290571442132482a838503c9039605a8ff303423e74084804d0292005405d8031092a04dc3a7874301360174004807d1c76129c18d904911b23d9c1e08671021e05ec240847d057a0a7435d40bb816a) (ReplayFast.packedGroup 6 0x3fc02240ed81d211ca032c22b00c9006e11e8a6703be03b455e85fb15862cc4182861b038a294400d911505de217442c88050e3201b4a8f41c594ce077c0768abd0bf642d4696823d16622b0a076c031120a15fc36188b10d36119c432896b115a208c016898f246604f42d980ed05e2398a033c7fb0f821aa4acd8685119d01060208067038a145c55741c58492010485a8067038a072c56f41c5838a2b820e5c68b0c3a17f4982884f0fa62014a40891d0c720cec5798acc838b145c55a40679556019c273803f038a00b453c406795560ed431a84e70a6614bc0e5845500ce0e7c3fe404180822aac078824284ab071c0e442439532090c544424988362a641da89730836092454484d3082e09b2124c41b04871454545423586de533404741dfa16a2b0203ec0e907e24f92024c2ef09ce312c5c984fd1ace1bac9908049025a54dc11a807c82432aa412481df1546090c6c081212a8e2a742888a8884872a9c1798243153e1a440ef8aa30c160a2c5a28aa52262430455042438c06077c5518a63048616a46c04243847a170c2cc8a3683bf09541218a9d146e298c11e8275154e077c182940083bf207c31381de84eb095411e8a630bf60b7459842559b02293412a8a9f09e21664550858116c208f212ac627154e1a44aa88a4c80db1a9c0f9830f068e4c842f8806c84932d143138aa4847316042c18ad52496354a11bc01f267508be0da8afb15fa145458541b5961608bc0da9329161108be97f8afe836b06d41178afe836b2bf4585851b036a08dc5828495116608e457b851715f20a541018a6a84732c2c149851715f108de57e822f15fe2c2c28b934f15f108be97f8b0a836b2bf458581b50a162bfa0dac51b036a2c1c078c1c701e2260a0dac035047901fe061807e80f708bc0da807a845f18c41b5420984920ecc06641fb9c7e0e7ca6741f98a36324c4f041f7800e354a052c6b52a4a217440291330bf6170c345858703c608e42b58d47014a23dc0fc827f06fe1f320f8c555249e29c200fc36f003d03b614880ec8147057c07d400f801e028a036c00f00d9079600783f283a7003c1f441d1801e0be20e4c00f07cd06d600781fa8317003c1d2403f801e00fa078c00f01e105fe00785a482fb003c270417b801e1802097c00f0671049e00782b2823b003c2254117801e3232089c00f0391044600784ee821f003c2ad40fb801e251a079c00f28b503b600789f281cb003c49c40d7801e27a2067c00f13c9032600789ce8153003c2654095801e26ea03fc00f134d01f6007912680f7003c4d04079801e25e2032c00f12e9015e00780fa80ab003c2494053801e11a2019c00f00650146007809480472334007c023001e014402b840d1a6625c44c3850b12dd009699e93f880430194043400f80f201ec00780570042014403f80250e7a523c18f83ab06420c6c20a8053276a29d2029c05500a2014c407402580f602a402b80530a36009203dc0a9000e02a41888f1b01520c4401093b50231011e28d82370069009629684b30069003e0078023838e011a007c00f13b22434011857f03c624ba011c0a9001e237c01a400f808e0c6c023831f004a02a4023805500a2014c1908023001e24b418580cf24ca3e8479d903a808f011c03cc07b00f201f403f8922808f014c02881ac804b0094313893b0152011c0ba89c6808f0a2c012862711aa015c69289fd127621b431a80a900aa011c0288053000e0bbc0b6819d123e03248a78fbf1f0a3bec7dd891b1f79009601280d7142d009663f8021004a01f49279331062a0a2c9ec928d276a074a06bc91f1276078c50640cf80aa014c7d0903b05a2417a064c8d513fa07fc48f40a9815205bc06788aa815321f445580a9112a01540288053035a071c190888b001208f443c802304fe1c24a36850b0a221dea054c0c90152222a067c87d047a51b443c40c980a2015c8cc88811156209411b8410815322ac2858884814b1ab499a86de803f029492583a1103208bc36286310efa119c419815f012a5334233883302be492c26b86c50c621df41d08819045e02542208439003e492408b83eb0d4a0ec41d980a30541029692583a1103208bc36286310efa137c4cc89c281471aa44e780ca811f54a440c836f0536081c710813d115d01be18589ed261d01b6354824903f6044476f405f87224b1a02ec62504e901263348dc88047012479080531df201e4011802100da031c047806f1e4601747838147031a3bc479691cd0146017a047c08f00de3c8a047c07b00fa01e40368021018e185c0118025060a029409788731de20aac7858949011d02960248f2100a63be4151831d063e002478380e7028e017c77881051a85017e15180491e42015c79380551e220b0402f89291e15028e1eb8e0880db01747838e8f00f6008c036812f1de2062c439806f1e460aac7858849217e023e451830910f901be02483171e4101b6747805d01223c1c0248f2100a63be4151806d057e3bc4082818b1a8501b60248f2105de0a8c0298ef900ba3c1c0a38e8f012201547888f23031e21e444e82d3063a002410b826703ba07cc160888f1de223ec71b917080bb012418f8f208093012402e805500a60fb478882191df20524047405f86f60dfc79284811e55012603d802305460124785805f04be3c8c15388e880bf)) (q (ReplayFast.packedGroup 6 0x4140a2802f007a41bc283850d024a1d0439a94371e46100c545403d9ffe00447d080051b0a3dca017cfff00223e840028f73020a128c1ad9388800b001403e8fd2800b00447d08109005e011483980fd000a058401e804f283214b41ce829500a2008c09a905f05a240ec1148171264207da027c0111f42013c83a403d8eaa1e9401e9075005e011483980fd02c20e74028821300223e8414a800528321a6c3648e550046417c17382e905a20a8c81d83cb0d8202f201ec02f007a068c791403d80223e84084802f008a41cc07e8161013a00f403080d901ba3b64824809501f241b41cb83d32882014409f802b0b320d3a07cc04520e600bc0b0809520f21d543d2874f00223e8407c903b022a41bc1c8805720be0b4468341158ace075a07cc02f008a41cc07e816100223e840258e3504560e44837832f03ae1c4c2b28114807b02740088fa102961d4c3a78109005e011483980fd02c2012c07c9049012a41e49f69027046201441cb839120da41bc01e832f03ae086c3898565207604560e6820c81f300447d0814b0e7600bc022907301fa05840258d03207610ec83c838d044a4fb49ee8a69204e41b45498ed880ab437481d404585fa0112027c3130ca5011683a851d20ea0e240088fa1008a41dc002847d20ea0acc0088fa1005e11f483a814b090a41b40cd84fd06263c8caa1804f1db10016017819d0009013e06c851d07ea1c7a002c04f20da0bf483a838500223e840a584951fa6042432987570fda132424a82fd20ea00447d08fd30212194c3a984b3009e41b41c2814b005e05840258e550a36147483b9073072205ec00282131db2202453490491e46015433b407d833a00ba027c48520ed01166ef8fd2805f3ffc16482fd0392004418990751f423ffc0a38e55006212cc83b802f20e60e44242800520da3b641c280e107f500be0088fa120ea0c4c0a383fc802301140d081c9005e00440184045805e00440d08fff008a4d9c69c8f73081e3f4a017c1a11ffe41dc28f90750a4241cc1ce80110a36057c23e8f73029a11e41318da90d36092472a8d3902820f6c7e9802f022a1b6496c941520f2417c3a3842520dd011600881a11a721582008c04f20ea06847ff8155092a147c022906d070a13243f38769002241cc07481ba802301f4136801120de39541c880f9046601f4027804507ae0adc245407d83423ffc02790750a3e09b40aa8495008a41b41c284c90fc61cd4008906f033e3b64070871f20e601f42018a8d034a046203ec19f048501160d08fff009e41d428f826d092a067c02283b500fa41cc1e983cf1b8a006a03ec15501d2366a022c1a11ffe013c83a81550a3e125403e9073071213243f187e7008a1da4a1681a11ffe055483b848500c603b203ec01120de1ecc35281a11ffe013c83a81550a3e09b43e78f23008a1d943f18d510042088c2428dc4808b06847ff8f2301b6067c39a9275034e3f4a008c1a11ffe013c83a81550a3e09b424a819f06a20dfc26487e30fca1f0c8a684d106b241b4008807d20e604a402288ad0afd04a67ff83b507a60f3c76c8dc5205d011603e9073092a013c83a837f033e06847ff81550a3e13243f187c306b20cb4268906d06be1fa4022829327c90116109858d03d2011483c800928160874813407d892a067c027907506fe06847ff81550a3e13243f187c306be1594268906d0fd21f241a890e11caa03a403e842f0426162c31a907904d6427a027c1a11ffe04a40d08fff009e41cc29080e9054e12a4837826d092a067c00d8561034a3c8c4619178809f06847ff8e5503aa013c07380e101b641241488ed883ab06847ff8129829a115a027c2a7095241bc02784a5095612540cf81a11caa41dc23e847908f63dcc010906d04c6032c26887c50f861d0c3dd871502520d0410992d70546152c0ea9026854f12a4837837b0551092607082491db109b60d0934d034209b214dc52720ed0a4e07380e101b6412476c82931e45067e0cf81a1056a09b614d9076833f09b40cf803084db0b3c0cfc26d1ee60fbc0d08fff0a42147c839907720ea0e740cf82a71db23c8c0d28ad906663f4a167c49504da06847ff82d320ea0b6483983f5059e3c8c0d2808885b309b40d0802100350b4e1368f7307de06847ff82a71e4606947e9808905a61ef2136c2fd04da016a169c0e101b63b643868f22859f03a41c4855884db09b415ad07307ea06ac791426d834207249b382d30d52119c24a90751caa09b483784af05b20b3c1f182b50afe54bc478832a84db0b4c00d81a11ffe05541bf83f909923c8c3f381a50ed209b408c42d383423ffc164c51f20ee11f483a42bd800a3d6a15bc05b0d5247ca159c51d00610aae2949076855341b423c9076854f0fbc1fc8cf920dd07a682f821f03d2409a150c21f20bd0a6e293803e852b052493242939caa0a02148cf23050350b430b824d04eb0d4c386426d8376092607480db20ee41cc9db8f22844741dc24a9075007e088c26491b107ae3c7a111ce5506f20e24002907283d3417c72a82190446089c81d904903d241e2121d4371e45082e14f82c683d3540c105829f02560b22093c16b024e13ca00cc0390a8214fc00c41df8a8214fc63141d7a7ea104c250835c8397036c0f441c581f20142066c33128a60f449e5857303ae46b40664045872e) (ReplayFast.packedGroup 6 0x3e2100cc1d181a145c60741c584aa13740e282f283970c3452f41c58a6a3072079c1c3038e354c19081c7000e068423e831f034603ca0b8c175042503ce40792a306364c84163829d02e20a0a015cedd003e176476e80f5018e00ac08981c507323a7c079820107363b420e2cedd0bb2053c12f9119064a0b2c00341bb8bba17c4134416ba92a099c9468287262e0e7c0e2415582ca03ea066c3a102d60142038c01f1a4e007c80b9091019a1b0c364849505561da43f38070819b3eac15690910342069c0d58533202e3f74796857f01b605547408495037602cc3b287690e6a1f9c06f81cb09924234843838d070a425483f8727019a3eba156c1a11a4d0aae34e8007036d0aa69a48206817742d405d42a7a16a2552150d0b527310a6e85a9364852f42d43444295a16a2a12060d0b501810a4e85a8368852342d42bc4273a16a462a136d0b50ab909ae85a91a484c742d45f24261a16a2f62127d0b51951092685a8adc848f42d46774243a16a2ad211ad0b514b508ce85a8aa6845742d45704229a16a302a112d0b519e5088e85a8cea843b42d4665421ba16a3552109d0b51a2d084685a8d0e841b42d460d4207a16a141201fd0b50a0a134c01f418582c20612039c4e900e507de02581491be907a65ed850717cd01561b1805483b72a6456a83571551003e363800e81f31fec3c9958d29ae03e20eac30b03d1063637f87010cae19642e4860d0601061e2c0858f0b3201da0afc61f2481041e2ff8ac6804b17ec01240dd873e0f941a984588153093412e82570c8a0e7c22c8dbf253a435c0af409582ae1332049c6a9020d023e8d8842303aa06340c3851d1f69019628a8120808301940208a56803f0c6c18f819d03ee06840e383210422023c04a92a319c6283c1339495105a0b1c99082c50416081c00f8e3f01261a1425a836d0e7a11f40618f09211a3f7414b81750c7502560d0831f03460c8440781a10642002418d831f000a071c0fb89e7011e02540d187090422076c0ce849508ce00443fb847d025612cc25a93210a0a07bc1d780a902f5023e18f81a3033a07dc1908009092a06840e3801b047a083438480dd01b2023c52e40dd81ba09cc7e090370292451c3ac87530a122f02108c1a1063607dc18f89e7034600141908009000e053411e820d148202ec16f824f01b1083618d81c70642070c9518267090e0844a948aaa83ef0c7c8bd41d989aa119caba40b3845e02cc59a41978afe065c98e419983b236840cc408f8a162aba03bcbfd17be023c5e8807717ee142c28b8be9269e2f0a0f4c3110009075e27381c8811f2f7c28a8bfc80ef2ff40eb81f717d2023c4238a5303d248f45fc80770aa22fea047c5b9011d07de2858bde83d32f442878034811f186c36f910d0f022fe45fa86b717a22f7c285851717d22f0c11a843f011d075e0038a5280ef01dc52941d58a4214747a741b585da0bac02841a5a5fa27520cfc23b0789066e0e485ad006106160b2870a80cb019452b417d8b2e006a020c041150d057e84b8d6321dd05360038128829709845678b3e8107020c5434113800e1aa4248846b000e0c4415792ad029d008e08981d1089e11340114145ab1a29720a0c2990d7227aa094ca45147204a409fc50b0035007e1b7801f096504a60948a39148a145451b84d3026b071c01f4129948a28e4285801b148a28e428a8a37038e134c299412586220bbc145832b0d52044437586e50c1e4c840f7817a822b0414501402f81fe00ba07cc68f055903be1d68b00815f05f405740eb8fbe16ea06cc3ed1e4102f627584ed00a102ee5238a310612296a05ac8a115bd02a61b18032812b06d4185824680fb19c46b2407389ca01e2032c0410105018635683b72a49015e285947280ab0324166404f800e068c1888f1a809b1fac03840458ce619f425a403989ae48ca017c641077e0f241f04011816a36c2002c02f20ea00441898fa1000a3dcc08281450ca61d3c3a1948b06460492017c0111f4200147b98105005e146c0228fff04924f8401c804d20dd00e60178045000a00848398821007201cc7ff82490a3600447d08f73020a05141f884a311c604dc7918753285a1f24a2f404d800a011441080390726013412b80f701520a84813404d8072002410b8225043a40ec83c804d204d00e601780451ffe092428d80111f4200147b981450072012c02a802120e6013c39287690309015601780451ffe092428d80111f4200147b981450072012c8b4804f053641ca027c02f008a3ffc124851b00223e840028f73020a0e0c83693e1008a001423c8086808b0aac017c0111f42015c7e9802f20e600147b98105028a013c7ff816900aa001c0928db1230e1d043a3849509461cd4837839309e6011482f82d12076068c03282b11e4501560b480111f4200bc83980051ee60a8c5b583750e821d1c24a84a302ce41bc9e3839309e6011482f896d05a2015202bc02f20e600147b980111f42013c0ce8ffe809f0414074852127c202ec018404580223e840028f73028a00e402580570dc2002483c80eb071632fa017c39d005e01140088fa1000a3dcc00d8dbd1b6101167e980051ee6395415e814e805f0014022802f092a00147b980111b623e82017c005005e01160ce8020807b03bc092402f833a41dc01894971db200447d080051ee6))) (q (q (ReplayFast.packedGroup 6 0xdc0c780911f2240247f58385028100be086828b002a0c64002831d064240fc6d2847d005e03fc0588007034e0114259926d07720b1c20083c2805f00146d2847d294e11f40b78007034e48cc93685ad0afe0b1c14993150d9a077418340158632001418e83211ff2005406890690306063c7e58ed50352069ca4b847d1e7e26e483281d11cb602048334015863a39241908ff9007a3b5407b80150352069c7908f3f1f3e036c0d9876502ce01ec8318041271200344f888e507de4194024805f039200bc1dc405f8516134c02f407b81b606cc3b2816707f2128c4f8800d2711005618e83211ff23f2c00a8f9f03563c8406d809d00f6028c4f892751d5e1ce408593670f6e057424a90630136120483040a387de0fe467c906280f70c741908ff920ce072428f801a802b0c741908ff9028e04c47e5803d1daa39240d69565002a01ec3b28167170a128c8318409080e0f8203dc31d007a3b541908ff901da419483483d705160f6200acff9028e419c3ff851f093a005201ec31d06423fe4070803d017a06da01ec31d06423fe40708319000a063c03d906501a60a3c28f906920ce11f40518f6d1d5e3e7c082803c81a703fc28d851f20d2419c23e8eff1d5e0ed46e540bd8ece45349dd80b91f9602640d48f208177059403c40b7800e02d618c8005063a0296094802500920c248bd82a6813f0b140944097879e2d5a03dc5211ff101d669380fb25e901b6148868b14d601d4a9e8d28801f012403681c700f64afc1c980f3000e0e64089847101de05a471e8ed1038600c466683ab01ae056c69580d30c62003a03dc0f3000e070c4fa80bc80db03cc00381c300da0c7c0b4831b03ca25b2036c1c7257e0e6407982070225019e177800680af015c48b40498082048200cc0250082048400c8adf247a297414c8311047a0bbc361807b159a18442cc81f309e2471c2c082c515aa19fc342879b1c521f4200cc23d14ba1acc01282990d920c440248acd000a00641da80b504561a2c2fd88a90c3e019c27e9103121206f46e18ab7003609f413f8463098a130c6d3404984561a2c2fd809700490106020804915be027c56d806d0622001400c90ab00821254024821515be027c56d80a5003612fc11585fb016a06f2052c049013e010456d8adf00da0c440028019092a085485584fd00ce2b32036c06d013f0104115804915be1a2c24a8215004a0a2c05d95a5153208f455b845f0752297454c862b048208ac37a8299013e18b439587f3159a0e8c2e5409f953218ac56a81db0ad9025e11e8a5d053242ac00c955a80db010456d804915be08ac0128129053651c4426806d016a184403fc0f914b901b6020822b004a04a4a38884d0ff60514024c041016e071c0eb4041814a0914020802511ea04a40248125069a050c020802511ea04a417783110d6e186c3d4885d10b2201438c806d0a2a482c55640498082009447a8129024a0c44855807f009205f203fc02511ea04a485580410622125431a80491aa501de30b920700fe00ca020c025047a025c52c946d053201040e381070d6e18a43c08859054e0bec09483110e32216c3cc885d100a090437a800906560b6c17682d705aa04cc084821703fe07f456880e514ae17ec13f809f0696105c0e8931308f2482c3538076813f225c44d85810b322b243488cdd0b22118404f88fc812f01040e38107004a08f435b86290f02216415382fb02520c4442d87fb03c61a2c19582db012e1b4425e818703a2062c52b4107804a08f435b86290f02216415382fb02521c6442e880504f60a2c52b85fb1b0616042cc920b00ef01dc0f18ac88177006c28780b7926a006a034c5fb020d008e01180690105029628a82428107006c115850b048501a6012823d024a23fc09440418a1e006a011c4e70046312a013c6c102fe1b92012c0690036009401380f10241009e24f8a72804b01a400d81f114de01045398083004e105c21e8a6d0c36006401280b70e0d009e034801b038e29cc01381d0810710a4539404194e601a400d81c70082074421a8428808301a400d802789a61c1a00cc0190c6a1b2402040198d92020c53f83ef04021a2c377829500ca04a41829305109e213442390f1226620143cc87fb21720d944548a7314ba0a64013823d0c3e0904aa5815f21f202943188ab7074e16bc0bc817719ba14fc0ef8019159a09dc13c81f30d4e18440f6827b039e36640dd8209021d02960528ad480cb07dc18480bb14d609cc0918a6114ca142c00d820300c9048e0fb8309024609ca05dc0bb03ef07dc13940bb8d1e17ec05d920d29ed02ee15182df017507de0fb81f084031b2415341f783c608d2052c1e314aa078c43b8875014a08f20e5d30915bd050610c81f6822f2a941238cf1186a0c2c0a08bd681930a7c14e80c90662045a0a2c14515bd01ee52e801b05de0c4411585ff0a762adc905884f2266142454c823903d6077479c9321041629cc33f829d047a090430f83f70b5e2b54543861700f5019e188854b016a2b7c11585ff0d22019c62e41c5974230740e29117045d07160e28c132aae08320e2c1cb183230740e289528397072c2cc8c1d041a1a2c1098a6b0b36554460b41cb983a083434586b916b2080460b85fb0c36072c8fb420184be3044ad3820084bf252c60e42138b32253c11740f98d4a) (ReplayFast.packedGroup 6 0xc44032405b80760284188805f0026016c051809903a101fe07180e71d810196003814d00ca0c1411e802510562d4c429885f016200ec01182a7004a20ac5a9885f10a61eac0e591a12a8201fc566402380460122058ce750456445411a4065800a001c0a68025061202c40038049029a0a6c012830900ca0924078813f048502c602482a700471b0c01140af89363ea2006c16b0019008e011800c815b28a400640ab82a20032023c047001902a60fd800c814b05b400640a383160032013c02700190286145800c813f0654006409d8182003204dc337001902663c2800c812f05cc00640958c6a19da048c63501d502165d5800c81030474006407ba62e003203cc343001901d6088800c80e718d43104017802e0032035d547001901a6067800c80bf28b4006405dab2a003202dc28700190156395800c809b0e3c006404ba9420032022c6352539010e476800c8083204c006403f8c5a003201dc60b001900de21b800c806718d42db402f8a36373a016c6f500b9009e1459038802f0a2ca14401584760332006c00d038e146c0e98035009100360168015002e003459f802703aa319a013c0271215005e52b8015802e00b400a817d001a009c6268a3f17d9005623384d70d3600540068d2f18ce00bc456933b06a2205460386bd05322b6c1858175031a213c42382ef226642e460a83010b02173c2b4402f91a60052016c00715b6001c0be40278a16005200bc1f9006100566208be1001a344451f8ab08027000c1954011838e074c024400d801a09b410d400d8436003407882a1167d003610d82230a2a0842005c6a9246a059401340038016000c6c48231005e0c7413d82890516012409e80af00f202dc0f98a57054e01a400c82f5213a16040a583670af9000e00b800b04ae0a2c1908015051a08c40178319000a0c7401680a70006381c0088ec11e0e00dc04c808501720fbc39887450ea2202c09d8f53092a003480c801323c6109ca6183350785004e1d080ba801b012c1138d870606404c0aa90148007012c12b8daf0eca059c3bc800d1d1e00ec6f1893f28f2000c00983ef0066125410c8205224a15941aa837906ee3b8a01dc2d1006500363b3914d0eca059c05c800d013224fc95180d8805b005c0058257046200bc00a8319000a0c840d4802d00d600ec07088b71d6e4a8c76482d1008604540b38ea50eca055413781b68077002c12b8321005a38b403581a9002e092c12c8289002a0a34118802f0632001418e8e0700223edc809811502120d4c7a9943b01aa055405691c903920372016c1a9002e002c12b802f002a0c74190802d00223b047db81092776450449f402d805a3adc2a98033a5463b22016cdaf0ece45343b2816701724b9c006893f05a24a8c7e040178016095c1908015051a00bc7c88ea901c206cc3b3914d01724b9c04c8f8903523be2008cd891ee9002e1458285005e005418c8005063a0c840168153007e0104019803b054a087c00881b30ece1da43b887a100aa079c66c82e9039a002c2a586c92ad61c941bc85930b82410a008c041007e0054016815305160a1418c832101c2005c45b80110e1e2d94055935a80233aa477181a91d6e04242518011026e3a943ab81550fda3b9c1378802802f00b4074801506320014017803f008200cc15281a902a60c74190825d049a028400b86730cfe39c4163870f27fe06e403981c8802f1c341f782e304ea420c7d38fd90946042409b84310eaa005c3ba80548067386c02280e901c200ca022cf9303523ee470d81530366154c3b287672036059c8a69221170a4eec762825d094624dc8144041809a016401f8015005a054c0178319000a0c7402d8df7008200ec152804501b2036c892837900f204b405240419f26406c78582d101b601046f1405b850a00bc18c8005063a20b40524055854a087c0f0404d805e0c6418e82c5016900fe00a802d05120a140178319000a0c740d381ab007e0a9404f8015063200140178285051200b40d381ab007e0a9401d831d051601546fb805902a60c840ac936700a2125423384d506f20724aba912501b63f0c7048d931e56097405483970a3e157c7978d23009900fe0a98f0b1f7200fc04e8b3902b223941fc805120560e4481440558356069c002882d00aa016c01f4055800a0a94094402d86423f8c02a8015063200141528289050a00bc18e8321034e06ac7db8f0700be3fac46d8cd91ea61dbc3bb815926ce1cd43f68051092a00b423384d501be0de4aba90152026509404a901880bf55ac10781cd14663d4c0ac936703b2014202ac01506423f8c18c8005054a0a14017831d00aa3dd4416812880ab00541908f9102923f8c10f8319000a0a9401782e50f3a1e7c0b3877103c2004c0208138808b0b943ce879f02ce1dc40f08cd9002624fc7cd403f9f723c2c6ea8f5880673b14140902a805f001c18c831d064200bc08c8257058e0a741058089025a00fc84580a10e1a50b401980c9025e0d8403c403f86420c640178089000e04b418e811904ae4c84163867f1e3611f401f926d21c206ac1d7805500f100be190802f007b146c0e98034805f0c6418e8321005e018c12b82c5000d00be01781a9002a0c64002831d0642001c01881a7044200f40c2828500e900f600382a300620a2c190847d0336525c04b94a704de)) (q (ReplayFast.packedGroup 5 0x17ec987868b02ea1acc14c884d1bca456a007c50b16b50026000831f0032017c0058001003e003c0d083210036001c16381a303de4a8c0bd80091e51006602f8001003e003c1908019000e008415d81a30cb63332010c29d053e1aa40a78021006e01dc1a28f568043081c0154019833a0002004c009083a00641ca8102803302bc00c40038a120872000c0030016006c0328031004216b40128ef302b63d24044852104b6099400082072156094c7508ccd21ae00ca010c0030016006c0328031040e0ed41e783d702323d24161802d057e2564137827103621fd40ab818120123f8c1c2821f0042025480788ef00fe0c64004402180b23c1c05387250e62546a001c1a90005007602f8012800700c4005801b040e011403286a9003a000c23e802102b6008c08d86c52596017c0098039024d000e018800b0036081c02287a700060192022c4790131007601882070f4e0194022802100070074001805f00ed0086018847d00be0082022c031040e002c00d80650b5a00940ad8039008a00040318013018a06d2022c0650d52002c01186c7023500e61c984d5081a3332018c00b0092006c0058031000e1aa401c8045000240fc0434045a5ea392c02284508093349c005801a8063002c00d8d270016371400080312a32392c012403980be3c6a00cc40d0031002e02f800b00ce004a005c0670072001c00f81c3034603cc00581910dd6471c0cf8091199900fe01f830b263e21443b0819302ea2f342878be6807f098c114851504c100e600382ef0026001c01c82070d5242bc177801f037e070c00786790d0a01f43748dcd03ea0d240bf8d1e8073001c24690af001e446201bc2070552030c029402d8002392a00dc57f0522006c0168c52803715fc00d830b00c202ca00dc57f0d16006c0e286030062119c61d8517184608dc8878a6a803715fc148868b0072314c5d495510afe00e46298c3b00622ea4050951d00f200dc91d80b30b022d8400d40398afe0a44016c30b014500962d6847d25e9008e008805f00c5006e14888c700da2fac14c8a6a8033307c1278bbd147e32aa008c0110032090c11580b10a2a08ca00cc0830023012400880190035004600d801100462aba00dc01100362b5401f8ab701420154566853b0bfe482c427802500be01ec2c0823d03d624640ee8a9900d6017200dc0110142017c03280ad003600942b28adf0d162adc3778acd287217fc11e8a5d005a453c14c84f90f7d006e01180118092004401c80648033007c28581d300350046032802500320c9c0328019002204fa058c4d304a902be0578fa5093a4212051c05f000902661e785ac80bf) (q (ReplayFast.packedGroup 4 0x52005c06513ea00042f48009815205ea002c005001204d400480050a5200f2004c001000e00240b182bf0582002c194800c8017001c00482ef00360094003800900020bac00281630102081a004c009003a007c666800500020272004c005003a007c1e3820707ae00040d1809f1999000e14b8da10005001600480050016007c1908001001e0104666400f834203d4000942d018e00ec014831f012e203a005c1c70013002c9b380088017013c0d68131000e04ac03884c700150016827831b1e610006000851b006a000400281d280173b742418f1a8013013c0d64005838e0006000819d0012002c000801b000a0b847ee801f283200bc010801921210016000801f00160024000941904d6006c07e802f004200140398207063e08b2002c00b000250640108023199a03f4219800f097e42441e783d50009003e0058021001e08940f485fb00de0692011cde91cf200660ba84bf001e335a002c00b0042333400386a9000206bc00286ab0d8e040486b811f02c208fc01f80510532078c9ae89d30bf21a342c78023097e00641128cd7061613dc5f740239fb606f40b8400580160084003802303823f6c77384770126062400240238d5212fc00c800f08ba0894065848f06160ae40024021822e143c4344019897e003c1128cd703d2) (ReplayFast.packedGroup 3 0x22017c0028003000e35d400080a1007601940048027252e022c04680ad0155001e00480630012001a001c001000a00240d4804300ca009c01e801b0332065c001805705fe02fa004c19d0009001e00080a1000a004c40b8266800b000400280070012016c0e38004801300140008046800b0034000800b0142017c0428005040e003a002c001001a007c0058005009a3332002c0650bca0034002800113ea0022006c00500be0222005c00d001600040528064801b002c0008075002d002e00080a10be617a42f8800500be019400580691e3620bc00d809b04a2081c047804b018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31074 : (runProg 6 (evenMask 217) (s31074,get4 s31074 0) p31074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31074 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,Z7461,(R u1 Z4 1)⟩,⟨Z938,Z4713,Z938,Z938⟩,⟨Z2009,(R Z5501 u91 91),Z2009,Z2009⟩,⟨(R u53 Z2759 53),Z6342,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z164 68),(R Z4008 u78 78),(R (R Z7817 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4845 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2177 106),(R (R Z5686 u109 109) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2942 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z384,(R Z4327 u91 91),Z384,Z384⟩,⟨Z1472,(R (R Z5229 u87 87) u93 93),Z1472,Z1472⟩,⟨Z2388,(R Z5824 u109 109),Z2388,Z2388⟩,⟨(R (R Z3182 u46 46) u64 64),Z6940,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z654,(R Z4549 u127 127),Z654,Z654⟩,⟨(R u4 Z1828 4),Z5399,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z6054,Z2666,Z2666⟩,⟨Z3538,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3823,(R (R Z7511 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R Z4773 u78 78) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2042,(R (R Z5534 u93 93) u109 109),Z2042,Z2042⟩,⟨(R u53 Z2817 53),Z6410,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4043 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z4871 u78 78),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2198,Z5719,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6742,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z452,(R (R Z4365 u91 91) u127 127),Z452,Z452⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5283 u87 87),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u47 Z2463 47),(R Z5842 u127 127),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3351,(R (R Z6991 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),Z4610,(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨(R u68 Z1864 68),(R (R Z5419 u91 91) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2698,Z6126,Z2698,Z2698⟩,⟨Z3583,(R (R Z7256 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4796 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2066,(R (R Z5562 u93 93) u109 109),Z2066,Z2066⟩,⟨Z2895,Z6510,Z2895,Z2895⟩⟩,⟨⟨(R u86 Z257 86),(R (R Z4222 u87 87) u109 109),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1328,(R Z4887 u78 78),Z1328,Z1328⟩,⟨Z2252,(R Z5742 u127 127),Z2252,Z2252⟩,⟨(R u121 Z3027 121),(R (R Z6792 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4419 u93 93) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1736 u42 42),(R (R Z5306 u87 87) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5859 u127 127),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3412,Z7062,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z791 79),(R Z4639 u109 109),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1948 u46 46),(R Z5457 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2718,Z6194,Z2718,Z2718⟩,⟨Z3641,(R (R Z7331 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3895 u78 78),(R (R Z7711 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u86 Z1120 86),(R (R Z4815 u78 78) u93 93),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u57 Z2097 57),(R (R Z5580 u93 93) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2926 57),Z6646,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4270,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1403,(R (R Z4903 u78 78) u127 127),Z1403,Z1403⟩,⟨Z2276,(R Z5801 u127 127),Z2276,Z2276⟩,⟨Z3098,(R (R Z6862 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z583 68),(R Z4509 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1792,(R Z5335 u93 93),Z1792,Z1792⟩,⟨Z2610,Z5970,Z2610,Z2610⟩,⟨Z3456,Z7107,Z3456,Z3456⟩⟩,⟨⟨(R Z885 u22 22),Z4681,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1970,(R (R Z5484 u91 91) u109 109),Z1970,Z1970⟩,⟨(R u117 Z2741 117),(R Z6280 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3696,(R Z7407 u46 46),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3782,(R (R Z7467 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R (R Z964 u87 87) u91 91),Z4721,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2022,(R (R Z5507 u91 91) u127 127),Z2022,Z2022⟩,⟨(R u117 Z2782 117),Z6350,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4023 u78 78),(R (R Z7832 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4850 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u106 Z2183 106),(R Z5692 u127 127),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2946,Z6719,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4338 u91 91) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1507,(R (R Z5233 u87 87) u93 93),Z1507,Z1507⟩,⟨(R u47 Z2403 47),(R Z5830 u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3206 u128 128),Z6947,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z660,(R Z4589 u109 109),Z660,Z660⟩,⟨(R u4 Z1836 4),Z5403,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,Z6078,Z2672,Z2672⟩,⟨Z3547,(R (R Z7187 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R (R Z7551 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R (R Z4780 u78 78) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2050,(R Z5540 u93 93),Z2050,Z2050⟩,⟨(R u53 Z2821 53),Z6442,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4047 u78 78) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,(R (R Z4875 u78 78) u127 127),Z1302,Z1302⟩,⟨Z2224,Z5723,Z2224,Z2224⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4374 u93 93),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1649 96),(R (R Z5290 u87 87) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,(R Z5846 u127 127),Z2493,Z2493⟩,⟨Z3357,(R (R Z7026 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z4617 u127 127),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨(R u53 Z1885 53),(R (R Z5424 u91 91) u93 93),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2703,Z6146,Z2703,Z2703⟩,⟨Z3591,(R (R Z7286 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R (R Z7651 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4801 u78 78) u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2071,(R Z5566 u93 93),Z2071,Z2071⟩,⟨(R Z2907 u128 128),(R (R Z6532 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z281,(R Z4238 u87 87),Z281,Z281⟩,⟨Z1337,(R Z4891 u78 78),Z1337,Z1337⟩,⟨(R Z2264 u42 42),(R Z5751 u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3052,(R (R Z6817 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z554 4),Z4478,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u106 Z1749 106),(R Z5310 u87 87),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5865 u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,Z7071,Z3418,Z3418⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4645 u109 109) u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1954,(R Z5462 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2725 53),(R Z6218 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3647,(R Z7349 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3950,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u86 Z1124 86),(R (R Z4820 u78 78) u93 93),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5584 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2930 121),(R Z6658 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4291,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1420 u32 32),(R Z5202 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2281 106),(R Z5810 u127 127),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3102,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z590 68),Z4520,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1802,(R Z5365 u109 109),Z1802,Z1802⟩,⟨Z2634,Z5990,Z2634,Z2634⟩,⟨Z3471,Z7123,Z3471,Z3471⟩⟩,⟨⟨(R u86 Z891 86),Z4686,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1974,(R Z5488 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2745 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3729,(R Z7419 u46 46),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R Z7475 u46 46),(R u1 Z14 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4727 u127 127),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2027 u111 111),(R Z5525 u93 93),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6370,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4029 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u96 Z1228 96),(R Z4854 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2187 106),(R Z5701 u127 127),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2951 57),Z6731,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4349 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z5260 u87 87) u109 109),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u47 Z2409 47),(R (R Z5834 u109 109) u127 127),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3317,(R (R Z6970 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z669,Z4596,Z669,Z669⟩,⟨(R u68 Z1851 68),Z5409,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2678,(R (R Z6098 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3563,(R (R Z7201 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z7576,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2056,(R Z5554 u93 93),Z2056,Z2056⟩,⟨(R u117 Z2844 117),Z6466,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4196 u87 87) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1312,(R (R Z4879 u78 78) u109 109),Z1312,Z1312⟩,⟨(R Z2236 u111 111),(R Z5728 u109 109),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3002 57),Z6769,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,(R Z4398 u93 93),Z493,Z493⟩,⟨(R u65 Z1689 65),(R Z5295 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2502 u111 111),Z5850,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3375,Z7038,Z3375,Z3375⟩⟩,⟨⟨Z771,(R Z4624 u109 109),Z771,Z771⟩,⟨(R u117 Z1909 117),(R (R Z5429 u91 91) u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2707,Z6162,Z2707,Z2707⟩,⟨Z3596,Z7297,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1108 86),(R (R Z4806 u78 78) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2077,(R Z5570 u93 93),Z2077,Z2077⟩,⟨(R Z2911 u128 128),Z6562,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4246 u87 87),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1349,(R Z4895 u78 78),Z1349,Z1349⟩,⟨(R Z2268 u42 42),(R Z5792 u109 109),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3074 u64 64),Z6831,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4490,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1765,(R Z5323 u91 91),Z1765,Z1765⟩,⟨Z2582,Z5869,Z2582,Z2582⟩,⟨Z3425,(R Z7078 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),Z4650,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1962,(R Z5475 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2731 53),Z6234,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3674,(R Z7358 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3984 u78 78) u87 87),Z7754,(R u4 Z156 4)⟩,⟨(R u86 Z1128 86),(R (R Z4824 u78 78) u93 93),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u106 Z2163 106),(R Z5655 u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2934 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4302,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1435,(R (R Z5213 u87 87) u91 91),Z1435,Z1435⟩,⟨Z2287,(R Z5815 u127 127),Z2287,Z2287⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6900 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z606,Z4528,Z606,Z606⟩,⟨Z1813,(R Z5382 u109 109),Z1813,Z1813⟩,⟨Z2646,Z6022,Z2646,Z2646⟩,⟨Z3489,Z7132,Z3489,Z3489⟩⟩,⟨⟨(R u86 Z903 86),Z4693,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u47 Z1982 47),(R Z5492 u91 91),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2750 117),Z6306,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3735,(R Z7430 u46 46),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R (R Z7488 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R Z4768 u78 78) u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2032,(R Z5529 u93 93),Z2032,Z2032⟩,⟨(R u53 Z2807 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4038 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R (R Z4858 u78 78) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2193,(R Z5706 u127 127),Z2193,Z2193⟩,⟨(R u121 Z2974 121),Z6736,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4358 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5277 u87 87) u109 109),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u47 Z2418 47),Z5838,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3331,Z6977,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z732 79),Z4605,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u68 Z1859 68),(R Z5414 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z6113,Z2690,Z2690⟩,⟨Z3575,Z7225,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3854,Z7595,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4791 u78 78) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2060,(R (R Z5558 u93 93) u127 127),Z2060,Z2060⟩,⟨(R Z2880 u64 64),(R (R Z6490 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4210 u87 87),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1320,(R Z4883 u78 78),Z1320,Z1320⟩,⟨(R Z2240 u111 111),Z5733,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3012 57),Z6781,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z517,(R Z4414 u93 93),Z517,Z517⟩,⟨Z1706,(R Z5300 u87 87),Z1706,Z1706⟩,⟨(R Z2506 u128 128),Z5855,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3385,Z7053,Z3385,Z3385⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4633 u109 109),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1931,(R Z5452 u91 91),Z1931,Z1931⟩,⟨Z2714,Z6174,Z2714,Z2714⟩,⟨Z3632,(R (R Z7319 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3882,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u86 Z1115 86),(R (R Z4810 u78 78) u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2081,(R (R Z5576 u93 93) u127 127),Z2081,Z2081⟩,⟨(R u57 Z2918 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4250 u87 87) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1367 u31 31),(R Z4899 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u106 Z2272 106),Z5796,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3088,(R (R Z6847 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z574 68),Z4501,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1787,(R Z5328 u93 93),Z1787,Z1787⟩,⟨Z2602,Z5954,Z2602,Z2602⟩,⟨Z3445,(R (R Z7094 u64 64) u128 128),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),(R Z4672 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,(R Z5479 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z6266,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3689,(R (R Z7387 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3992 u78 78) u91 91),(R (R Z7768 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R Z1155 u31 31),(R (R Z4841 u78 78) u109 109),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2173 106),Z5673,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2938 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4309 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1444 u91 91),(R (R Z5224 u87 87) u93 93),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2313,(R Z5819 u109 109),Z2313,Z2313⟩,⟨Z3158,(R (R Z6916 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z619,Z4538,Z619,Z619⟩,⟨Z1818,(R Z5389 u127 127),Z1818,Z1818⟩,⟨Z2660,Z6034,Z2660,Z2660⟩,⟨Z3498,Z7152,Z3498,Z3498⟩⟩,⟨⟨Z924,Z4701,Z924,Z924⟩,⟨(R u47 Z1995 47),(R Z5496 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2754 53),Z6326,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3741,(R (R Z7443 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,Z7462,(R u1 Z5 1)⟩,⟨Z940,Z4714,Z940,Z940⟩,⟨Z2010,(R (R Z5502 u91 91) u127 127),Z2010,Z2010⟩,⟨(R u53 Z2761 53),(R (R Z6345 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z165 68),(R Z4016 u78 78),(R (R Z7822 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4846 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 Z2178 106),Z5689,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2943 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z387,(R Z4328 u91 91),Z387,Z387⟩,⟨(R Z1473 u31 31),(R (R Z5230 u87 87) u93 93),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u106 Z2391 106),(R Z5826 u109 109),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3183 u46 46),Z6941,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z655,(R Z4550 u127 127),Z655,Z655⟩,⟨(R u4 Z1831 4),Z5400,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,Z6058,Z2667,Z2667⟩,⟨Z3539,(R (R Z7172 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3826,Z7520,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R Z4775 u78 78) u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2044,(R Z5535 u93 93),Z2044,Z2044⟩,⟨(R u53 Z2818 53),Z6422,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4044 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,(R Z4872 u78 78),Z1288,Z1288⟩,⟨(R u47 Z2207 47),Z5720,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2979 121),(R Z6744 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z461,(R (R Z4366 u91 91) u127 127),Z461,Z461⟩,⟨(R u96 Z1643 96),(R (R Z5284 u87 87) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2472,Z5843,Z2472,Z2472⟩,⟨Z3352,(R (R Z7000 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z4612,(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨Z1871,(R (R Z5420 u91 91) u93 93),Z1871,Z1871⟩,⟨Z2699,Z6130,Z2699,Z2699⟩,⟨Z3585,(R (R Z7271 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R (R Z7632 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4797 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2067,(R (R Z5563 u93 93) u109 109),Z2067,Z2067⟩,⟨Z2897,Z6514,Z2897,Z2897⟩⟩,⟨⟨(R u86 Z264 86),(R Z4226 u87 87),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1331,(R (R Z4888 u78 78) u127 127),Z1331,Z1331⟩,⟨Z2259,(R Z5746 u127 127),Z2259,Z2259⟩,⟨(R u121 Z3028 121),Z6798,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z546,(R (R Z4420 u93 93) u127 127),Z546,Z546⟩,⟨(R Z1738 u42 42),(R Z5307 u87 87),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5860,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R Z7064 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4641 u109 109),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1949 u46 46),(R Z5458 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2721 53),Z6206,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3642,Z7337,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3930,(R (R Z7717 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u86 Z1121 86),(R (R Z4817 u78 78) u93 93),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u57 Z2100 57),(R Z5581 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4278,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1404,(R (R Z5194 u87 87) u93 93),Z1404,Z1404⟩,⟨Z2278,Z5802,Z2278,Z2278⟩,⟨(R Z3099 u128 128),(R (R Z6868 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4511 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1793,(R Z5336 u93 93),Z1793,Z1793⟩,⟨Z2611,Z5974,Z2611,Z2611⟩,⟨Z3458,Z7112,Z3458,Z3458⟩⟩,⟨⟨(R Z887 u22 22),Z4682,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1971,(R (R Z5485 u91 91) u109 109),Z1971,Z1971⟩,⟨(R u117 Z2742 117),Z6286,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3725,(R (R Z7410 u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3783,Z7468,(R u1 Z10 1)⟩,⟨(R Z966 u87 87),Z4722,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2024 u111 111),(R (R Z5508 u91 91) u127 127),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6354,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4024 u78 78),(R (R Z7836 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z4851 u78 78) u109 109),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u106 Z2184 106),Z5693,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2947 57),Z6721,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4342 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1510,(R (R (R Z5234 u87 87) u93 93) u127 127),Z1510,Z1510⟩,⟨(R u47 Z2404 47),(R (R Z5831 u109 109) u127 127),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3207 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z663,(R Z4590 u109 109),Z663,Z663⟩,⟨(R u4 Z1837 4),Z5404,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2673,Z6082,Z2673,Z2673⟩,⟨Z3548,Z7191,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R (R Z7556 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R Z4781 u78 78) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2052,(R (R Z5541 u93 93) u127 127),Z2052,Z2052⟩,⟨(R u53 Z2822 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4048 u78 78) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,(R (R Z4876 u78 78) u109 109),Z1305,Z1305⟩,⟨Z2225,(R Z5724 u127 127),Z2225,Z2225⟩,⟨Z2999,Z6764,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z476 106),(R Z4388 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z5291 u87 87) u109 109) u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2495,Z5847,Z2495,Z2495⟩,⟨Z3359,(R (R Z7030 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R Z4618 u127 127),(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R u117 Z1900 117),(R (R Z5426 u91 91) u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2704,Z6150,Z2704,Z2704⟩,⟨Z3593,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,Z7662,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1103 86),(R (R Z4802 u78 78) u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2072,(R Z5567 u93 93),Z2072,Z2072⟩,⟨Z2908,Z6542,Z2908,Z2908⟩⟩,⟨⟨(R Z302 u15 15),(R Z4241 u87 87),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1338,(R Z4892 u78 78),Z1338,Z1338⟩,⟨(R Z2265 u42 42),(R Z5752 u127 127),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3066,Z6823,Z3066,Z3066⟩⟩,⟨⟨(R u4 Z555 4),(R Z4481 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u106 Z1752 106),(R (R Z5311 u87 87) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2560,Z5866,Z2560,Z2560⟩,⟨Z3420,Z7072,Z3420,Z3420⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4646 u109 109) u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1957,(R (R Z5463 u91 91) u127 127),Z1957,Z1957⟩,⟨(R u53 Z2726 53),Z6226,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3651,(R (R Z7352 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3963,Z7742,(R u4 Z153 4)⟩,⟨(R u86 Z1125 86),(R (R Z4821 u78 78) u93 93),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5585 u93 93) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2931 121),Z6666,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4293,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1431 96),(R Z5204 u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2282 106),Z5812,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3103 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4521 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1803,Z5366,Z1803,Z1803⟩,⟨Z2635,Z6002,Z2635,Z2635⟩,⟨Z3472,(R Z7124 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u86 Z895 86),(R Z4689 u127 127),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1975,(R Z5489 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2747 117),Z6294,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3730,(R (R Z7422 u64 64) u128 128),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R (R Z7478 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z970,(R Z4729 u127 127),Z970,Z970⟩,⟨(R Z2028 u111 111),(R Z5526 u93 93),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2787 117),Z6378,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4034 u78 78),(R (R Z7848 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1235,(R Z4855 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2188 106),Z5702,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2953 57),Z6732,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4350 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1539 96),(R Z5261 u87 87),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u47 Z2412 47),(R Z5835 u109 109),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3319,Z6971,Z3319,Z3319⟩⟩,⟨⟨(R Z675 u46 46),Z4597,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u68 Z1853 68),Z5410,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2680,(R (R Z6100 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3566,(R (R Z7214 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R (R Z7577 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R (R Z4785 u78 78) u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2057,(R Z5555 u93 93),Z2057,Z2057⟩,⟨(R (R Z2857 u87 87) u127 127),Z6470,(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩⟩,⟨⟨Z225,(R (R Z4197 u87 87) u93 93),Z225,Z225⟩,⟨Z1315,(R (R Z4880 u78 78) u109 109),Z1315,Z1315⟩,⟨(R Z2237 u111 111),(R Z5729 u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3003 57),Z6773,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z503,(R Z4402 u93 93),Z503,Z503⟩,⟨(R u65 Z1692 65),(R Z5296 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5851 u127 127),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3376,Z7042,Z3376,Z3376⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4625 u109 109),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u117 Z1913 117),(R (R (R Z5430 u91 91) u93 93) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2709,(R (R Z6166 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3603,Z7301,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R Z7674 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1110 86),(R (R Z4807 u78 78) u91 91),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2078,(R (R Z5571 u93 93) u127 127),Z2078,Z2078⟩,⟨(R u57 Z2914 57),(R (R Z6566 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4247 u87 87),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1361,(R Z4896 u78 78),Z1361,Z1361⟩,⟨(R u106 Z2269 106),(R Z5793 u109 109),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3075 u64 64),(R Z6835 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4493,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1771,(R Z5324 u91 91),Z1771,Z1771⟩,⟨Z2585,(R Z5870 u127 127),Z2585,Z2585⟩,⟨Z3427,(R (R Z7081 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),Z4652,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,(R Z5476 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z6242,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3675,(R (R Z7361 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3988 u78 78),(R (R Z7758 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1135,(R (R (R Z4825 u78 78) u93 93) u127 127),Z1135,Z1135⟩,⟨(R u106 Z2164 106),Z5659,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2935 121),(R Z6674 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4303,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1436,(R (R Z5215 u87 87) u91 91),Z1436,Z1436⟩,⟨Z2293,(R Z5816 u127 127),Z2293,Z2293⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6902,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z608,Z4529,Z608,Z608⟩,⟨Z1814,Z5383,Z1814,Z1814⟩,⟨Z2649,(R (R Z6026 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3493,(R (R Z7136 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u86 Z908 86),Z4697,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1984,(R (R Z5493 u91 91) u127 127),Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z6310,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3737,(R (R Z7433 u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R (R Z7500 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2033,(R Z5530 u93 93),Z2033,Z2033⟩,⟨(R u53 Z2808 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4039 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1250 57),(R (R Z4868 u78 78) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u47 Z2194 47),(R Z5707 u127 127),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6737,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4361 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5278 u87 87),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2454,Z5839,Z2454,Z2454⟩,⟨Z3335,Z6980,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z733 79),Z4606,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u68 Z1860 68),Z5415,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2693,Z6114,Z2693,Z2693⟩,⟨Z3579,(R (R Z7226 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3858,(R (R Z7596 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4792 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2061,(R (R Z5559 u93 93) u109 109),Z2061,Z2061⟩,⟨(R Z2881 u64 64),(R (R Z6492 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z250,(R Z4217 u87 87),Z250,Z250⟩,⟨Z1322,(R Z4884 u78 78),Z1322,Z1322⟩,⟨(R Z2241 u111 111),Z5735,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3013 57),Z6783,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4416 u93 93),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1712,(R (R Z5302 u87 87) u127 127),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5856 u127 127),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3386,Z7056,Z3386,Z3386⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4634 u109 109),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1937,(R (R Z5453 u91 91) u127 127),Z1937,Z1937⟩,⟨Z2715,Z6182,Z2715,Z2715⟩,⟨Z3633,Z7320,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3883,(R (R Z7687 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1116 86),(R (R Z4811 u78 78) u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2082,(R Z5577 u93 93),Z2082,Z2082⟩,⟨(R u57 Z2920 57),Z6630,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4254 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1394,(R (R Z4900 u78 78) u127 127),Z1394,Z1394⟩,⟨Z2273,Z5798,Z2273,Z2273⟩,⟨Z3092,Z6858,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z577 68),Z4502,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1788,(R Z5329 u93 93),Z1788,Z1788⟩,⟨Z2607,Z5958,Z2607,Z2607⟩,⟨Z3446,Z7101,Z3446,Z3446⟩⟩,⟨⟨Z859,Z4673,Z859,Z859⟩,⟨Z1967,(R (R Z5480 u91 91) u127 127),Z1967,Z1967⟩,⟨(R u117 Z2738 117),Z6270,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3690,(R (R Z7391 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3993 u78 78) u93 93),(R (R Z7802 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1182,(R Z4842 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2174 106),Z5677,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2939 121),(R Z6694 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4310 u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1469 u31 31),(R (R Z5226 u87 87) u93 93),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2320 u46 46),(R Z5820 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6919,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z621 u15 15),Z4542,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u4 Z1822 4),(R Z5390 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z6038,Z2661,Z2661⟩,⟨Z3501,(R (R Z7157 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z926,Z4702,Z926,Z926⟩,⟨Z2000,(R Z5497 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2755 53),Z6330,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3756,Z7447,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,Z7463,(R u1 Z7 1)⟩,⟨Z941,(R Z4717 u127 127),Z941,Z941⟩,⟨Z2013,(R Z5504 u91 91),Z2013,Z2013⟩,⟨(R u117 Z2780 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z166 68),(R (R Z4020 u78 78) u109 109),(R (R Z7826 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4847 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u106 Z2180 106),Z5690,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2944 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4333 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1500,(R (R Z5231 u87 87) u93 93),Z1500,Z1500⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5827 u109 109) u127 127),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3204,(R Z6942 u46 46),Z3204,Z3204⟩⟩,⟨⟨Z657,(R Z4551 u127 127),Z657,Z657⟩,⟨(R u4 Z1833 4),Z5401,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2668,Z6062,Z2668,Z2668⟩,⟨Z3540,Z7175,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,(R (R Z7521 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2046,(R Z5538 u93 93),Z2046,Z2046⟩,⟨(R u53 Z2819 53),Z6426,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4045 u78 78) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,(R Z4873 u78 78),Z1299,Z1299⟩,⟨Z2219,Z5721,Z2219,Z2219⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6747 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4367 u91 91) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1644 96),(R (R Z5285 u87 87) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5844,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3353,(R (R Z7015 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),Z4613,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u53 Z1874 53),(R (R Z5422 u91 91) u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,Z6140,Z2700,Z2700⟩,⟨Z3586,(R (R Z7277 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,Z7641,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4798 u78 78) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2068,(R (R Z5564 u93 93) u109 109),Z2068,Z2068⟩,⟨Z2904,Z6526,Z2904,Z2904⟩⟩,⟨⟨(R u86 Z270 86),(R Z4230 u87 87),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1335,(R Z4889 u78 78),Z1335,Z1335⟩,⟨Z2261,(R Z5749 u127 127),Z2261,Z2261⟩,⟨(R u121 Z3039 121),(R (R Z6805 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4469,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u106 Z1743 106),(R Z5308 u87 87),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5861 u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R (R Z7067 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z793 79),(R Z4642 u109 109),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1950 u46 46),(R Z5460 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2722 53),Z6210,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3644,(R Z7339 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3942 u109 109),(R (R Z7722 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u86 Z1122 86),(R (R (R Z4818 u78 78) u93 93) u109 109),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u57 Z2102 57),(R Z5582 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4282 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1415 u32 32),(R Z5197 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2279 106),(R Z5806 u127 127),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3100 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4517,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1797,(R Z5337 u93 93),Z1797,Z1797⟩,⟨Z2613,Z5978,Z2613,Z2613⟩,⟨Z3469,(R Z7114 u46 46),Z3469,Z3469⟩⟩,⟨⟨Z888,Z4683,Z888,Z888⟩,⟨Z1972,(R (R Z5486 u91 91) u109 109),Z1972,Z1972⟩,⟨(R u117 Z2743 117),(R (R Z6289 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3726,Z7417,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R Z7470 u46 46),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),Z4724,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2025 u111 111),(R Z5521 u93 93),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2784 117),Z6358,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4026 u78 78),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u86 Z1224 86),(R Z4852 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u106 Z2185 106),Z5698,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2948 57),(R Z6727 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4344 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1519,(R (R Z5257 u87 87) u127 127),Z1519,Z1519⟩,⟨(R u47 Z2406 47),(R Z5832 u109 109),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3208 u128 128),Z6961,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z664,(R Z4592 u109 109),Z664,Z664⟩,⟨(R u4 Z1838 4),Z5405,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2675,(R Z6086 u46 46),Z2675,Z2675⟩,⟨Z3550,Z7197,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R Z4782 u78 78) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2053,(R (R Z5551 u93 93) u109 109),Z2053,Z2053⟩,⟨(R u117 Z2833 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4190 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1310,(R (R Z4877 u78 78) u109 109),Z1310,Z1310⟩,⟨Z2230,(R Z5725 u109 109),Z2230,Z2230⟩,⟨(R u57 Z3000 57),Z6767,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4392 u93 93) u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1659,(R Z5292 u87 87),Z1659,Z1659⟩,⟨Z2498,Z5848,Z2498,Z2498⟩,⟨Z3372,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4619 u127 127),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u117 Z1903 117),(R (R Z5427 u91 91) u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2705,(R Z6154 u46 46),Z2705,Z2705⟩,⟨Z3594,(R (R Z7292 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1105 86),(R (R Z4804 u78 78) u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2073,(R Z5568 u93 93),Z2073,Z2073⟩,⟨(R Z2909 u128 128),Z6545,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4242 u87 87),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1339,(R (R Z4893 u78 78) u127 127),Z1339,Z1339⟩,⟨(R Z2266 u42 42),(R Z5789 u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3072,(R Z6825 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z557 4),(R Z4482 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u106 Z1755 106),(R (R Z5312 u87 87) u127 127),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2576,(R Z5867 u127 127),Z2576,Z2576⟩,⟨Z3422,Z7076,Z3422,Z3422⟩⟩,⟨⟨Z811,(R (R Z4647 u109 109) u127 127),Z811,Z811⟩,⟨Z1959,(R (R Z5473 u91 91) u109 109),Z1959,Z1959⟩,⟨(R u53 Z2728 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3671,Z7356,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3966,(R (R Z7747 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u86 Z1126 86),(R (R Z4822 u78 78) u93 93),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 Z2123 121),(R (R Z5586 u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4294,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1432 96),(R (R Z5207 u87 87) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2284 106),(R Z5813 u127 127),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3104 u128 128),Z6895,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z595,(R Z4522 u109 109),Z595,Z595⟩,⟨Z1805,Z5371,Z1805,Z1805⟩,⟨Z2639,Z6006,Z2639,Z2639⟩,⟨Z3475,(R (R Z7127 u64 64) u128 128),Z3475,Z3475⟩⟩,⟨⟨(R u86 Z897 86),(R Z4690 u127 127),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1976,(R Z5490 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2748 117),Z6298,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3732,Z7428,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3792,(R (R Z7482 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z4730 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2029 u111 111),(R Z5527 u93 93),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6382,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4036 u78 78),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),(R Z4856 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z5704 u127 127),Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z6733,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4354 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5266 u87 87),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u47 Z2413 47),(R (R Z5836 u109 109) u127 127),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3323,Z6974,Z3323,Z3323⟩⟩,⟨⟨(R Z677 u46 46),Z4600,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u68 Z1854 68),Z5412,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,Z6106,Z2683,Z2683⟩,⟨Z3569,Z7216,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3839,Z7586,Z35⟩,⟨(R u68 Z1012 68),(R Z4788 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2058,(R Z5556 u93 93),Z2058,Z2058⟩,⟨Z2859,(R Z6478 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z228,(R (R Z4198 u87 87) u93 93),Z228,Z228⟩,⟨Z1317,(R (R Z4881 u78 78) u109 109),Z1317,Z1317⟩,⟨(R Z2238 u111 111),(R Z5730 u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3010 57),(R Z6775 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4406 u93 93),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1698 65),(R (R Z5297 u87 87) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z5852 u127 127),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3382,(R Z7049 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R Z780 u15 15),(R Z4626 u109 109),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1924,(R Z5443 u91 91),Z1924,Z1924⟩,⟨Z2710,(R (R Z6168 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3613,Z7302,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1113 86),(R (R Z4808 u78 78) u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2079,(R Z5572 u93 93),Z2079,Z2079⟩,⟨(R u57 Z2916 57),(R (R Z6568 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4248 u87 87),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R Z1363 u31 31),(R (R Z4897 u78 78) u127 127),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u106 Z2270 106),(R Z5794 u109 109),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3086,(R (R Z6838 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z564 4),Z4494,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1773,(R Z5325 u91 91),Z1773,Z1773⟩,⟨Z2598,(R Z5871 u127 127),Z2598,Z2598⟩,⟨Z3428,Z7087,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z845 65),Z4658,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1964,(R Z5477 u91 91),Z1964,Z1964⟩,⟨(R u53 Z2735 53),Z6250,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3677,(R (R Z7376 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3989 u78 78) u91 91),(R (R Z7762 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R Z1151 u31 31),(R Z4838 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 Z2166 106),(R Z5662 u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2936 121),Z6682,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4305,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1438 96),(R (R Z5220 u87 87) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u47 Z2306 47),(R Z5817 u109 109),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6904,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z609,Z4530,Z609,Z609⟩,⟨Z1815,Z5386,Z1815,Z1815⟩,⟨Z2658,(R (R Z6028 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3495,Z7146,Z3495,Z3495⟩⟩,⟨⟨Z914,Z4698,Z914,Z914⟩,⟨(R u47 Z1986 47),(R Z5494 u91 91),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2752 117),Z6318,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3738,Z7439,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,Z7501,(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4770 u78 78) u87 87) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2038,(R (R Z5531 u93 93) u127 127),Z2038,Z2038⟩,⟨(R u53 Z2809 53),Z6402,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4040 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1270 121),(R Z4869 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2196 47),(R Z5717 u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2976 121),Z6738,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z436,(R Z4362 u91 91),Z436,Z436⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5281 u87 87),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u47 Z2459 47),Z5840,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3337,(R (R Z6981 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),Z4608,(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u68 Z1862 68),(R Z5416 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2694,Z6118,Z2694,Z2694⟩,⟨Z3581,(R (R Z7237 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3859,(R (R Z7617 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,(R Z4794 u78 78),Z1018,Z1018⟩,⟨Z2064,(R (R Z5560 u93 93) u109 109),Z2064,Z2064⟩,⟨(R Z2883 u64 64),Z6494,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4218 u87 87),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1325,(R Z4885 u78 78),Z1325,Z1325⟩,⟨Z2242,Z5736,Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z6787,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4417 u93 93) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1734 u42 42),(R Z5304 u87 87),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5857,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3388,Z7057,Z3388,Z3388⟩⟩,⟨⟨(R Z784 u32 32),(R Z4637 u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1945 u46 46),(R Z5455 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2716,Z6186,Z2716,Z2716⟩,⟨Z3635,Z7321,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3884,Z7692,(R u4 Z146 4)⟩,⟨(R u86 Z1118 86),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2083,(R Z5578 u93 93),Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z6634,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4258 u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1397,(R Z4901 u78 78),Z1397,Z1397⟩,⟨Z2274,Z5799,Z2274,Z2274⟩,⟨Z3093,(R Z6859 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z580 68),Z4505,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1789,(R (R Z5332 u93 93) u109 109),Z1789,Z1789⟩,⟨Z2608,Z5962,Z2608,Z2608⟩,⟨Z3451,(R Z7103 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z864,Z4674,Z864,Z864⟩,⟨Z1968,(R (R Z5481 u91 91) u109 109),Z1968,Z1968⟩,⟨(R u117 Z2739 117),Z6274,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3691,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3996 u78 78) u93 93),(R (R Z7807 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1189,(R Z4843 u78 78),Z1189,Z1189⟩,⟨(R u106 Z2175 106),(R Z5679 u127 127),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2940 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4314 u91 91) u93 93),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1470 u31 31),(R (R (R Z5227 u87 87) u93 93) u109 109),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u106 Z2385 106),(R Z5821 u109 109),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3180 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4543,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u4 Z1825 4),(R Z5395 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2663,Z6042,Z2663,Z2663⟩,⟨Z3503,(R (R Z7162 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z928,Z4704,Z928,Z928⟩,⟨Z2004,(R (R Z5498 u91 91) u127 127),Z2004,Z2004⟩,⟨(R u53 Z2756 53),(R Z6334 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3759,Z7448,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3780,Z7466,(R u1 Z8 1)⟩,⟨Z947,(R Z4718 u127 127),Z947,Z947⟩,⟨Z2016,(R (R Z5505 u91 91) u127 127),Z2016,Z2016⟩,⟨(R u117 Z2781 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4021 u78 78),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u86 Z1221 86),(R (R Z4848 u78 78) u127 127),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2182 106),Z5691,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2945 121),Z6716,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4334 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1506,(R (R Z5232 u87 87) u93 93),Z1506,Z1506⟩,⟨(R u47 Z2402 47),(R Z5828 u109 109),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3205 u128 128),(R (R Z6945 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z658,(R Z4552 u127 127),Z658,Z658⟩,⟨(R u4 Z1834 4),(R Z5402 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,Z6074,Z2671,Z2671⟩,⟨Z3546,(R Z7184 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R (R Z7530 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R (R Z4777 u78 78) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2047,(R Z5539 u93 93),Z2047,Z2047⟩,⟨(R u53 Z2820 53),Z6430,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4046 u78 78) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,(R Z4874 u78 78),Z1300,Z1300⟩,⟨Z2223,Z5722,Z2223,Z2223⟩,⟨(R u121 Z2981 121),(R Z6760 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4368 u91 91) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1646 96),(R (R Z5288 u87 87) u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2491,Z5845,Z2491,Z2491⟩,⟨Z3355,(R (R Z7021 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),Z4614,(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u53 Z1879 53),(R (R (R Z5423 u91 91) u93 93) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2701,Z6142,Z2701,Z2701⟩,⟨Z3589,(R (R Z7282 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R (R Z7642 u64 64) u128 128),Z88⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2070,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2070,Z2070⟩,⟨(R Z2906 u128 128),(R (R Z6530 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4233 u87 87),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1336,(R Z4890 u78 78),Z1336,Z1336⟩,⟨(R Z2263 u42 42),Z5750,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R Z3050 u91 91) u127 127),(R Z6814 u46 46),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u4 Z551 4),Z4470,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u106 Z1746 106),(R (R Z5309 u87 87) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5864,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,Z7070,Z3417,Z3417⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4644 u109 109),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1952,(R Z5461 u91 91),Z1952,Z1952⟩,⟨(R u53 Z2724 53),Z6214,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3645,(R (R Z7342 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3943 u109 109),(R (R Z7726 u64 64) u128 128),(R u4 Z151 4)⟩,⟨(R u86 Z1123 86),(R (R Z4819 u78 78) u93 93),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5583 u93 93) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),Z6654,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4290,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1419 u32 32),(R Z5201 u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2280 106),Z5807,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3101 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4518,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1799,(R (R Z5339 u93 93) u127 127),Z1799,Z1799⟩,⟨Z2623,Z5986,Z2623,Z2623⟩,⟨Z3470,(R (R Z7117 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R Z890 u22 22),Z4685,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1973,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1973,Z1973⟩,⟨(R u117 Z2744 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3727,Z7418,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R (R Z7473 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4725 u127 127),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2026,(R (R Z5524 u93 93) u109 109),Z2026,Z2026⟩,⟨(R u117 Z2785 117),Z6362,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4028 u78 78),(R (R Z7842 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u96 Z1226 96),(R Z4853 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2186 106),Z5699,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2950 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4346 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5259 u87 87),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u47 Z2407 47),(R Z5833 u109 109),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6964,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z666,Z4594,Z666,Z666⟩,⟨(R u68 Z1848 68),Z5408,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,Z6094,Z2677,Z2677⟩,⟨Z3551,(R Z7198 u46 46),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7567,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2055,(R Z5552 u93 93),Z2055,Z2055⟩,⟨(R u117 Z2835 117),Z6450,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4194 u87 87) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1311,(R (R Z4878 u78 78) u109 109),Z1311,Z1311⟩,⟨Z2235,(R Z5726 u109 109),Z2235,Z2235⟩,⟨(R u57 Z3001 57),Z6768,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4396 u93 93),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5294 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5849 u127 127),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3373,(R (R Z7036 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z4622 u109 109),Z758,Z758⟩,⟨(R u117 Z1907 117),(R (R Z5428 u91 91) u93 93),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2706,(R Z6156 u46 46),Z2706,Z2706⟩,⟨Z3595,Z7295,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,Z7671,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1107 86),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2076,(R Z5569 u93 93),Z2076,Z2076⟩,⟨(R Z2910 u128 128),Z6546,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4245 u87 87),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1340,(R Z4894 u78 78),Z1340,Z1340⟩,⟨Z2267,(R Z5790 u109 109),Z2267,Z2267⟩,⟨(R Z3073 u64 64),(R (R Z6828 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4489,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1761,(R Z5320 u91 91),Z1761,Z1761⟩,⟨Z2581,(R Z5868 u127 127),Z2581,Z2581⟩,⟨Z3424,Z7077,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),Z4649,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1961,(R Z5474 u91 91),Z1961,Z1961⟩,⟨(R u53 Z2729 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3672,Z7357,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3970 u127 127),(R (R Z7753 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u86 Z1127 86),(R (R Z4823 u78 78) u93 93),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 Z2125 121),Z5654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4298,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1433 96),(R (R Z5211 u87 87) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2285,Z5814,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6897 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z599,(R Z4524 u109 109),Z599,Z599⟩,⟨Z1808,(R Z5372 u127 127),Z1808,Z1808⟩,⟨Z2645,Z6010,Z2645,Z2645⟩,⟨Z3488,Z7131,Z3488,Z3488⟩⟩,⟨⟨(R u86 Z901 86),(R Z4692 u127 127),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1977,(R Z5491 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z6302,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3733,Z7429,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3797,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R Z4732 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2030,(R Z5528 u93 93),Z2030,Z2030⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6394,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z175,(R Z4037 u78 78),Z175,Z175⟩,⟨(R u57 Z1242 57),(R Z4857 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,Z5705,Z2191,Z2191⟩,⟨(R u121 Z2973 121),Z6734,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4357 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z5267 u87 87) u127 127),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u47 Z2415 47),(R (R Z5837 u109 109) u127 127),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3325,Z6976,Z3325,Z3325⟩⟩,⟨⟨(R Z678 u46 46),Z4604,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u68 Z1857 68),Z5413,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2684,Z6110,Z2684,Z2684⟩,⟨Z3570,Z7222,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3841,(R (R Z7587 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4790 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2059,(R Z5557 u93 93),Z2059,Z2059⟩,⟨Z2878,Z6486,Z2878,Z2878⟩⟩,⟨⟨Z243,(R Z4206 u87 87),Z243,Z243⟩,⟨Z1319,(R (R (R Z4882 u78 78) u109 109) u127 127),Z1319,Z1319⟩,⟨Z2239,(R (R Z5731 u109 109) u127 127),Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R (R Z6778 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4410 u93 93),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1700 65),(R Z5298 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u111 111) u128 128),Z5854,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3384,(R (R Z7052 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4629 u109 109),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1925,(R Z5447 u91 91),Z1925,Z1925⟩,⟨Z2713,Z6170,Z2713,Z2713⟩,⟨Z3620,(R (R Z7306 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z4809 u78 78) u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2080,(R Z5574 u93 93),Z2080,Z2080⟩,⟨(R u57 Z2917 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,(R (R Z4249 u87 87) u127 127),Z334,Z334⟩,⟨(R Z1364 u31 31),(R Z4898 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u106 Z2271 106),(R (R Z5795 u109 109) u127 127),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3087,Z6842,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z566 4),Z4498,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1782,(R (R Z5326 u91 91) u127 127),Z1782,Z1782⟩,⟨Z2601,(R Z5872 u127 127),Z2601,Z2601⟩,⟨Z3430,(R Z7091 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),Z4668,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,(R Z5478 u91 91),Z1965,Z1965⟩,⟨(R u53 Z2736 53),Z6254,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3684,(R (R Z7382 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3991 u78 78) u91 91),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z1153 u31 31),(R Z4840 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 Z2169 106),(R Z5672 u109 109),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2937 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4306,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1439 96),(R (R Z5223 u87 87) u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u47 Z2308 47),(R Z5818 u109 109),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6905,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z618,Z4533,Z618,Z618⟩,⟨Z1816,Z5387,Z1816,Z1816⟩,⟨Z2659,Z6030,Z2659,Z2659⟩,⟨Z3496,(R (R Z7151 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z917,Z4699,Z917,Z917⟩,⟨Z1990,(R Z5495 u91 91),Z1990,Z1990⟩,⟨Z2753,Z6322,Z2753,Z2753⟩,⟨Z3739,(R Z7440 u46 46),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,Z7510,(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R Z4772 u78 78) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2040,(R Z5533 u93 93),Z2040,Z2040⟩,⟨(R u53 Z2810 53),Z6406,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4041 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1271 121),(R Z4870 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2197,Z5718,Z2197,Z2197⟩,⟨(R u121 Z2977 121),Z6740,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z440,(R Z4364 u91 91),Z440,Z440⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5282 u87 87),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u47 Z2461 47),Z5841,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3341,Z6986,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z736 79),Z4609,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u68 Z1863 68),(R Z5417 u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2697,Z6122,Z2697,Z2697⟩,⟨Z3582,(R (R Z7247 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3860,(R (R Z7622 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z4795 u78 78),Z1023,Z1023⟩,⟨Z2065,(R (R Z5561 u93 93) u109 109),Z2065,Z2065⟩,⟨Z2891,Z6506,Z2891,Z2891⟩⟩,⟨⟨(R Z254 u22 22),(R Z4220 u87 87),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1326,(R Z4886 u78 78),Z1326,Z1326⟩,⟨Z2248,(R Z5737 u127 127),Z2248,Z2248⟩,⟨(R u57 Z3015 57),(R Z6789 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4418 u93 93) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1735,(R Z5305 u87 87),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5858,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3390,Z7058,Z3390,Z3390⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4638 u109 109),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1946 u46 46),(R (R Z5456 u91 91) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2717,Z6190,Z2717,Z2717⟩,⟨Z3639,Z7325,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3886,(R (R Z7696 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u86 Z1119 86),(R (R Z4814 u78 78) u93 93),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2095 57),(R Z5579 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R Z6638 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4266,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1398,(R (R Z4902 u78 78) u127 127),Z1398,Z1398⟩,⟨Z2275,Z5800,Z2275,Z2275⟩,⟨Z3094,Z6861,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z581 68),Z4506,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1790,(R Z5333 u93 93),Z1790,Z1790⟩,⟨Z2609,Z5966,Z2609,Z2609⟩,⟨Z3455,(R (R Z7106 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z879,Z4678,Z879,Z879⟩,⟨Z1969,(R (R Z5482 u91 91) u109 109),Z1969,Z1969⟩,⟨(R u117 Z2740 117),(R Z6278 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3692,(R (R Z7397 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4004 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1192,(R Z4844 u78 78),Z1192,Z1192⟩,⟨(R u106 Z2176 106),(R Z5685 u109 109),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2941 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4326 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1471 u31 31),(R (R Z5228 u87 87) u93 93),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u106 Z2386 106),(R (R Z5822 u109 109) u127 127),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6934,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z653,Z4545,Z653,Z653⟩,⟨(R u4 Z1827 4),(R (R Z5396 u109 109) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,Z6050,Z2665,Z2665⟩,⟨Z3505,(R (R Z7166 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z935,(R Z4705 u127 127),Z935,Z935⟩,⟨Z2007,(R Z5500 u91 91),Z2007,Z2007⟩,⟨(R u53 Z2758 53),(R Z6336 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3763,(R (R Z7452 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31074 ok31074)
