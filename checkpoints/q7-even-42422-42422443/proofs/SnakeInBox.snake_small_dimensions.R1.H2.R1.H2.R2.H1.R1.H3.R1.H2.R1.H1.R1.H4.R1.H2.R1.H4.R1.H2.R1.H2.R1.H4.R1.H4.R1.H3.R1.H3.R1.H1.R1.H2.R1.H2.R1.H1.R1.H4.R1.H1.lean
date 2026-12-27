import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s13855 : Store4 := (node (node (node (node (node (lf 155659) (lf 17114325179) (lf 16175177957) (lf 125358687682646)) (node (lf 10403094675) (lf 1663115) (lf 8389566517) (lf 8486466143189543338036)) (node (lf 3825541157) (lf 1761367) (lf 3227913) (lf 15234875406)) (node (lf 483379) (lf 1892579) (lf 3219847) (lf 15235317828))) (node (node (lf 1646745) (lf 104466222547104) (lf 7449927727) (lf 138553901154406)) (node (lf 3825410071) (lf 8707854107422429315212) (lf 1040503) (lf 9298185936127558189114)) (node (lf 3959808043) (lf 1117015867454570696) (lf 3424567) (lf 1022435872735952918)) (node (lf 101716973625493) (lf 9076870068535266394278) (lf 1523770) (lf 14764761180))) (node (node (lf 13758505101) (lf 56630687948871) (lf 13577312605488510992432) (lf 131953475846196)) (node (lf 1269787) (lf 62128917192781) (lf 136905641238745) (lf 9150611998930776129622)) (node (lf 846773498378748044) (lf 16980353229) (lf 3424599) (lf 1022408385884373028)) (node (lf 8120639529) (lf 9150666052579048063176) (lf 138550143057966) (lf 118759604551736))) (node (node (lf 5436088337) (lf 13490512069) (lf 2007251) (lf 138553498501216)) (node (lf 12148056227) (lf 1761491) (lf 14020088509751603462204) (lf 1022401787203895308)) (node (lf 1450033) (lf 1585320401323098192) (lf 3285391) (lf 1022424879364341808)) (node (lf 68723570860085) (lf 1941707) (lf 113263388508236) (lf 68723570860085)))) (node (node (node (lf 1597587) (lf 12819341489) (lf 16980484325) (lf 138552827412566)) (node (lf 12013756563) (lf 51132458639373) (lf 16980582645) (lf 8855464075059188760628)) (node (lf 7046897705) (lf 14564384967) (lf 3244301) (lf 1022408384810631188)) (node (lf 12550824099) (lf 107598678076773038304280644) (lf 3441021) (lf 15235334214))) (node (node (lf 1812045835) (lf 13356277955) (lf 16175194343) (lf 139654083887216)) (node (lf 3825475609) (lf 114912858300559) (lf 17114800375) (lf 9371909871923351961676)) (node (lf 1400971) (lf 1117015867454455960) (lf 3522875) (lf 1022431474957811738)) (node (lf 6936804533563976614036) (lf 62129454243941) (lf 1835104) (lf 114358739402766))) (node (node (lf 95667176464522) (lf 1035941177416278210) (lf 1085498367919587504) (lf 126456320278586)) (node (lf 1318945) (lf 132506252353741) (lf 1121531563521802424) (lf 9372026971011221946454)) (node (lf 1062952877562298508) (lf 1843407) (lf 3440993) (lf 1022435873675477028)) (node (lf 16711622837) (lf 9150666052579047833768) (lf 113261777895476) (lf 118760409858116))) (node (node (lf 14026940559) (lf 14027399365) (lf 2023603) (lf 138553766936676)) (node (lf 1026919682362613922) (lf 5973368901) (lf 1139544861982818492) (lf 1022418279878557708)) (node (lf 11879702673) (lf 15101304993) (lf 3457393) (lf 15235153968)) (node (lf 12685107381) (lf 1958059) (lf 126457528238156) (lf 12685107381)))) (node (node (node (lf 335889) (lf 12819243169) (lf 2072813) (lf 139653010145376)) (node (lf 10201768082) (lf 114912724033677) (lf 16980549813) (lf 9298194940028278063156)) (node (lf 15637749927) (lf 8120901719) (lf 3277077) (lf 1022425976996937748)) (node (lf 33538661834773) (lf 9003074085041039229124) (lf 3383707) (lf 13959454800))) (node (node (lf 13624254603) (lf 6778626117) (lf 17114718439) (lf 98967723868206)) (node (lf 10805780631) (lf 13893198023) (lf 16577781975) (lf 9150611993433217990732)) (node (lf 11879669925) (lf 120960373571738) (lf 3457357) (lf 1022413883174158368)) (node (lf 9002857885867424645268) (lf 132506789404901) (lf 2031736) (lf 108862389141536))) (node (node (lf 1140973581) (lf 5436416071) (lf 1085497268139327664) (lf 117661569302606)) (node (lf 15100813457) (lf 8855446076609906966728) (lf 1024123) (lf 9298240002412830916708)) (node (lf 105015240155303) (lf 1761487) (lf 3424613) (lf 1022418281623388198)) (node (lf 1531963) (lf 892971) (lf 131953475846196) (lf 118761215164496))) (node (node (lf 11879587985) (lf 15638077641) (lf 1108019663920054450) (lf 138554572243056)) (node (lf 1035923583082487970) (lf 6241853461) (lf 1720444884832141374) (lf 1022425976460066828)) (node (lf 16174686377) (lf 123709890961617) (lf 3424627) (lf 1022435875017654328)) (node (lf 2072765) (lf 1071986468854513834) (lf 139651667968076) (lf 2072765)))) (node (node (node (lf 1253521) (lf 12416589985) (lf 7584211023) (lf 138553766936676)) (node (lf 1252047977019793426) (lf 8707854109071898132676) (lf 8121147479) (lf 9298077849736501100602)) (node (lf 12416589993) (lf 136903762043081) (lf 3277089) (lf 15234924564)) (node (lf 33538661720085) (lf 108203214782563847118798918) (lf 3506559) (lf 1044959922616074328))) (node (node (lf 147335631970314) (lf 125357748953282) (lf 16040714415) (lf 131953073193006)) (node (lf 14563877013) (lf 53331750412365) (lf 13872496543863466164280) (lf 9298194953222417596492)) (node (lf 15906250917) (lf 68725987057741) (lf 3391829) (lf 1022435873407041568)) (node (lf 4228177943) (lf 136904835899593) (lf 112161863598126) (lf 118758262374436))) (node (node (lf 2214731789) (lf 7047028805) (lf 811059) (lf 138552827412566)) (node (lf 12013838499) (lf 8855446076609906933904) (lf 14020088513050675347548) (lf 9372081028500401651824)) (node (lf 8781505959783715651750) (lf 53332555800657) (lf 3457383) (lf 1022435873809694758)) (node (lf 103916399648923) (lf 614443) (lf 113262180548666) (lf 127558113624156))) (node (node (lf 1543675923) (lf 13893214411) (lf 991349) (lf 9298239972726016966702)) (node (lf 2751782949) (lf 12544308438262711205908) (lf 3416479) (lf 15234859020)) (node (lf 16174686353) (lf 1013430876934635680) (lf 3375481) (lf 15235252284)) (node (lf 8523341883) (lf 7584194637) (lf 126457662455886) (lf 8523341883))))) (node (node (node (node (lf 1204363) (lf 17114325167) (lf 16980517101) (lf 126458199326806)) (node (lf 12013707411) (lf 1679437) (lf 958565) (lf 8855401024664405458996)) (node (lf 7046766629) (lf 48934106488855) (lf 3260681) (lf 1022399588717477908)) (node (lf 12550840499) (lf 1859779) (lf 3375485) (lf 1022431477910601798))) (node (node (lf 1646761) (lf 104465954111648) (lf 8523735119) (lf 139653412798566)) (node (lf 2214797333) (lf 8707854109071898083468) (lf 7986798679) (lf 9298239979323086733370)) (node (lf 1433771) (lf 1008925627905540248) (lf 3359035) (lf 1022438071759241238)) (node (lf 134702591025317) (lf 9076843046387410583718) (lf 1671244) (lf 15235514460))) (node (node (lf 112159850864778) (lf 12027736550504451858498) (lf 13577312605488510795824) (lf 138550545711156)) (node (lf 12550627475) (lf 101553310987325458780586000) (lf 136904835801273) (lf 9298185951520720978006)) (node (lf 1062952877965000868) (lf 139103322218701) (lf 3318163) (lf 1022418281489170468)) (node (lf 8120639513) (lf 9150666052579048063144) (lf 139649654702126) (lf 120958627840056))) (node (node (lf 5436219409) (lf 14027399367) (lf 2007219) (lf 126459138850916)) (node (lf 12148088997) (lf 1728707) (lf 139104597410012) (lf 1022405085738827788)) (node (lf 11216124826914795094032) (lf 1585320401323098144) (lf 3375473) (lf 1022431476434206768)) (node (lf 12685107381) (lf 1941675) (lf 117661435084876) (lf 12685107381)))) (node (node (node (lf 1597603) (lf 12819341473) (lf 15906676941) (lf 139652339056726)) (node (lf 7748434236364146507923) (lf 100344827939109294114947140) (lf 16712114405) (lf 9298185932829023305780)) (node (lf 11342766245) (lf 9076770979996205891734) (lf 3326221) (lf 1022413882368851988)) (node (lf 12550824083) (lf 107598678076773038304280612) (lf 3473789) (lf 1022435876628267088))) (node (node (lf 9597722763) (lf 14161584323) (lf 17114734831) (lf 138555109113976)) (node (lf 5972959257) (lf 14027448519) (lf 16712130791) (lf 8855446073854818779212)) (node (lf 12550791339) (lf 1810643) (lf 3350935) (lf 1022435873004388378)) (node (lf 9002857885867424759972) (lf 66527500755045) (lf 1867876) (lf 120955809267726))) (node (node (lf 113259362508938) (lf 1035945575462789314) (lf 8892402629997261095088) (lf 131953878499386)) (node (lf 158331889188880) (lf 132505178579089) (lf 9187586568371679461560) (lf 9372081014206750490710)) (node (lf 1062952877964951692) (lf 2089185) (lf 3490145) (lf 1044959919126413348)) (node (lf 16711622825) (lf 9150666052578913616040) (lf 117659824472116) (lf 120959433146436))) (node (node (lf 10805715085) (lf 14564270277) (lf 1859795) (lf 131956831289446)) (node (lf 1368103) (lf 5973368853) (lf 2089087) (lf 1022420478901846028)) (node (lf 16174686383) (lf 15101272273) (lf 3482023) (lf 1022420481854636088)) (node (lf 16980091067) (lf 1859787) (lf 131955086458956) (lf 16980091067)))) (node (node (node (lf 598033) (lf 12685090993) (lf 1941709) (lf 126459138850916)) (node (lf 98966248267922) (lf 121510062301325) (lf 16443547829) (lf 9372026952319524274228)) (node (lf 11879653541) (lf 66526963769431) (lf 3326231) (lf 1022431474555158548)) (node (lf 33538930286629) (lf 9003074085041039229092) (lf 3408255) (lf 15235416144))) (node (node (lf 10403045515) (lf 125907840311491) (lf 16040911055) (lf 113261375242286)) (node (lf 14563877015) (lf 13893165199) (lf 2039929) (lf 9371972922318135263308)) (node (lf 11879669901) (lf 1810525) (lf 3490125) (lf 1022418281220735008)) (node (lf 3825623063) (lf 136904835916005) (lf 2064508) (lf 114359947362336))) (node (node (lf 2214731791) (lf 7047028807) (lf 974947) (lf 131955220676686)) (node (lf 123156108083344) (lf 8265082710607389065360) (lf 1040507) (lf 9372026978707803340900)) (node (lf 97318524477583) (lf 2089175) (lf 3457381) (lf 1022424878693253158)) (node (lf 34638710399003) (lf 909411) (lf 136351522422836) (lf 120960238452816))) (node (node (lf 14027071633) (lf 15638143177) (lf 2007157) (lf 139654083887216)) (node (lf 126455112851618) (lf 5973254165) (lf 1720444884832075838) (lf 1022431474018287628)) (node (lf 1450129) (lf 123709890961569) (lf 3473779) (lf 1044959920468590648)) (node (lf 16980091061) (lf 1941613) (lf 117661569302606) (lf 16980091061)))) (node (node (node (lf 1384593) (lf 855787295642878112) (lf 7584210991) (lf 139653278580836)) (node (lf 1253401) (lf 8117504253868195217548) (lf 991351) (lf 9298086856935755857978)) (node (lf 15637815465) (lf 136903762043033) (lf 3260709) (lf 1022405086409916438)) (node (lf 93091568025198314593337364) (lf 108203214782563847118798886) (lf 3539327) (lf 14496325720))) (node (node (lf 1207006482650996746) (lf 125358017388738) (lf 1974385) (lf 138550143057966)) (node (lf 12416458905) (lf 62127843434573) (lf 13872496543863466033208) (lf 9298239989218691383372)) (node (lf 12685025421) (lf 8389369933) (lf 3424597) (lf 1044959918857977888)) (node (lf 11437512784544570687526) (lf 136904835899561) (lf 123156980039726) (lf 118758396592166))) (node (node (lf 3288473613) (lf 5973352521) (lf 111830139851395718072385586) (lf 139652339056726)) (node (lf 11476983971) (lf 8855446076609772716176) (lf 14020088513050675347516) (lf 1022395190134030348)) (node (lf 8781442908838841073806) (lf 53332555800609) (lf 3359083) (lf 1044959919260631078)) (node (lf 855787295844221098) (lf 109412288176133264657432618) (lf 123157785346106) (lf 855787295844221098))) (node (node (lf 1812111379) (lf 13758980291) (lf 8121131061) (lf 8855355988668131672116)) (node (lf 3288670247) (lf 12544308436063285182484) (lf 3514795) (lf 1022405085873045518)) (node (lf 1466419) (lf 827491) (lf 3408249) (lf 1022431477373730878)) (node (lf 69823216705583) (lf 8389501029) (lf 131955220676686) (lf 69823216705583))))) (node (node (node (node (lf 1335435) (lf 139650796044462) (lf 16175177933) (lf 131955757547606)) (node (lf 14161191059) (lf 51132727140421) (lf 7852564533) (lf 9298122882434240004148)) (node (lf 3825606697) (lf 12618104419557713788998) (lf 3293449) (lf 1022405086275698708)) (node (lf 12148170915) (lf 1859747) (lf 3391869) (lf 1022435875957178438))) (node (node (lf 109962438312080) (lf 103366442483872) (lf 8523735087) (lf 136355548954736)) (node (lf 3825410069) (lf 1695823) (lf 974951) (lf 8486466156383682871372)) (node (lf 1400995) (lf 1117015867454570648) (lf 3391803) (lf 15234940950)) (node (lf 134702591025301) (lf 9076870067985174806694) (lf 1687630) (lf 15571116136))) (node (node (lf 1171471) (lf 127008023109831) (lf 132506789224625) (lf 113262180548666)) (node (lf 12550627467) (lf 123709085556937) (lf 1121531563521933528) (lf 9371972927815693402198)) (node (lf 1062946280492531852) (lf 138553499295948) (lf 3375457) (lf 1022420480512458788)) (node (lf 12416622761) (lf 8855486620552901755048) (lf 102266661453876) (lf 118760007204926))) (node (node (lf 9731956877) (lf 14564270279) (lf 2023651) (lf 131956697071716)) (node (lf 15369314469) (lf 1728659) (lf 139104597409980) (lf 1022407284762116108)) (node (lf 1369155862660448272) (lf 15101305049) (lf 3408241) (lf 1022435874480783408)) (node (lf 1548475) (lf 1958115) (lf 123158993305676) (lf 1548475)))) (node (node (node (lf 106663500726410) (lf 12819308721) (lf 1941733) (lf 125359358771296)) (node (lf 1220629) (lf 114912724082829) (lf 16712114357) (lf 9371972909123995729972)) (node (lf 11879653543) (lf 1777753) (lf 3211535) (lf 1022418280415428628)) (node (lf 837768498751226002) (lf 107598678076771388835266596) (lf 3506557) (lf 1022438075651555408))) (node (node (lf 10403029131) (lf 13624729795) (lf 16175194319) (lf 139654620758136)) (node (lf 5973155865) (lf 114912858267791) (lf 16712130775) (lf 8486529206778466173004)) (node (lf 12550758563) (lf 1810587) (lf 3547567) (lf 15234973722)) (node (lf 9002857885867424759956) (lf 66528037642343) (lf 1884262) (lf 118757188632596))) (node (node (lf 113261375783055) (lf 1035945575865442498) (lf 1085498367919390896) (lf 138550948364346)) (node (lf 1297089471455625232) (lf 132506252353737) (lf 1121531562716496056) (lf 8855464099248444571744)) (node (lf 26941189316623) (lf 15101255887) (lf 3514795) (lf 15235055652)) (node (lf 16711622809) (lf 909421) (lf 123157382692916) (lf 114362497499206))) (node (node (lf 11879456909) (lf 15638012101) (lf 1859763) (lf 138553901154406)) (node (lf 6912598055) (lf 6241804309) (lf 1720444884832141422) (lf 1022421578413490188)) (node (lf 16174686383) (lf 15101272225) (lf 3359091) (lf 1022421581366280248)) (node (lf 1548469) (lf 1859755) (lf 136353133035596) (lf 1548469)))) (node (node (node (lf 335897) (lf 12685090977) (lf 1957999) (lf 131956697071716)) (node (lf 12080816274) (lf 130306155323533) (lf 8523817079) (lf 9372080995515052818484)) (node (lf 12416524453) (lf 8120967257) (lf 3211553) (lf 1022435872601735188)) (node (lf 33538930286613) (lf 9003074083391570215076) (lf 3441023) (lf 990910671921840216))) (node (node (lf 13624270987) (lf 112163609419970) (lf 16040911023) (lf 117659421818926)) (node (lf 10805780629) (lf 8781587041621250719886) (lf 66527500640313) (lf 8855473095452583051340)) (node (lf 12685025445) (lf 6510321741) (lf 3342673) (lf 1022425977802244128)) (node (lf 4228325399) (lf 136905372803303) (lf 2080894) (lf 118757993938976))) (node (node (lf 3288473615) (lf 5436416069) (lf 974931) (lf 138552290541646)) (node (lf 2617548835) (lf 8855378520966094717072) (lf 1007675) (lf 9372081021903331885156)) (node (lf 105015240155279) (lf 2089167) (lf 3506533) (lf 1022425978204897318)) (node (lf 94905178124558541550665770) (lf 909355) (lf 138550545711156) (lf 127557308317776))) (node (node (lf 14027202705) (lf 1663051) (lf 8389599349) (lf 139654889193596)) (node (lf 126455515512999) (lf 6241689621) (lf 17114718399) (lf 1022435872064864268)) (node (lf 1974449) (lf 123709890896033) (lf 3506547) (lf 15235219512)) (node (lf 1564735) (lf 7584194661) (lf 123159127523406) (lf 1564735)))) (node (node (node (lf 1646737) (lf 104466222612656) (lf 8523735143) (lf 131956831289446)) (node (lf 1677910037) (lf 8707800064226900869260) (lf 8523800679) (lf 8855401027962940342330)) (node (lf 15637881001) (lf 136904298930377) (lf 3309873) (lf 1022418280549646358)) (node (lf 101716973740197) (lf 108203214782563297027211302) (lf 1425454) (lf 15235481688))) (node (node (lf 147339658526733) (lf 125358017413317) (lf 62129454063665) (lf 102266661453876)) (node (lf 14563942553) (lf 62128917192783) (lf 13872496542763149099064) (lf 9372026965513663807564)) (node (lf 15906250893) (lf 15101305037) (lf 3490133) (lf 10738229280)) (node (lf 1515577) (lf 136905372803273) (lf 125356003328046) (lf 120957419880486))) (node (node (lf 5435957261) (lf 7047094345) (lf 2023669) (lf 131956428636256)) (node (lf 1351717) (lf 1728595) (lf 14020088513050675216444) (lf 1022398488668962828)) (node (lf 8781505959783715651726) (lf 53332555735073) (lf 3457387) (lf 15235072038)) (node (lf 846779546229620890) (lf 1958125) (lf 125356808634426) (lf 846779546229620890))) (node (node (lf 1812127763) (lf 1679563) (lf 8389566565) (lf 9298077846437966217268)) (node (lf 3825541159) (lf 12544308438262308438036) (lf 3383707) (lf 1022413881966198798)) (node (lf 434227) (lf 843875) (lf 3424633) (lf 12751495230)) (node (lf 8523341871) (lf 7315693645) (lf 138552290541646) (lf 8523341871))))) (node (node (node (node (lf 1597579) (lf 12819341497) (lf 1974509) (lf 136353804124246)) (node (lf 10403111059) (lf 51132727140365) (lf 958517) (lf 8486529193584326639668)) (node (lf 7046832169) (lf 12618104419557713788950) (lf 3195149) (lf 1022407285298987028)) (node (lf 12148170899) (lf 57731139018789) (lf 3416479) (lf 1044959921408114758))) (node (node (lf 1006739467) (lf 4765294659) (lf 7449731119) (lf 138554572243056)) (node (lf 5972893717) (lf 44535523106831) (lf 974935) (lf 9298122895628379537484)) (node (lf 1532075) (lf 1117012018962432152) (lf 3440955) (lf 1022405086678351898)) (node (lf 103915996881045) (lf 1908841) (lf 1753174) (lf 87970459942926))) (node (node (lf 1216014781417381898) (lf 963883583378350274) (lf 1085498367919587536) (lf 117660227125306)) (node (lf 102264984453258) (lf 132505178579145) (lf 1121531563521933496) (lf 9298239994716249522262)) (node (lf 1062952877965000844) (lf 1843415) (lf 3408225) (lf 1022431475628900388)) (node (lf 12416622745) (lf 9150634525732254580904) (lf 112162266251316) (lf 120959030493246))) (node (node (lf 10805715087) (lf 15638012103) (lf 2023635) (lf 136354743648356)) (node (lf 15369412773) (lf 6241853523) (lf 139104060407996) (lf 1022408384273760268)) (node (lf 1450159) (lf 15101305041) (lf 3441009) (lf 1044959919931719728)) (node (lf 16980091067) (lf 1958091) (lf 125358016593996) (lf 16980091067)))) (node (node (node (lf 204817) (lf 12819308705) (lf 16980484301) (lf 138553498501216)) (node (lf 1243022086067363858) (lf 121510062301381) (lf 16980549861) (lf 8855473082258443518004)) (node (lf 12416524455) (lf 6510288983) (lf 3195157) (lf 1022420479438716948)) (node (lf 1482805) (lf 128108474179749) (lf 3359103) (lf 1044959922079203408))) (node (node (lf 11476770955) (lf 1613893) (lf 16175194287) (lf 139654889193596)) (node (lf 10268893333) (lf 14027448463) (lf 17114783975) (lf 8855464088253328293964)) (node (lf 12550758539) (lf 1728667) (lf 3342663) (lf 1022408385615937568)) (node (lf 9002857884217955877012) (lf 66528037642341) (lf 1966192) (lf 120956211920916))) (node (node (lf 1187857) (lf 4899528773) (lf 1085498367650955440) (lf 138552156323916)) (node (lf 15100813465) (lf 132506252353681) (lf 1121530463204868280) (lf 9298194966416557129828)) (node (lf 97318524510375) (lf 17114603727) (lf 3375461) (lf 1022413883576811558)) (node (lf 1116994424494424216) (lf 893027) (lf 125356405981236) (lf 127556637229126))) (node (node (lf 14026940557) (lf 14564335817) (lf 1728691) (lf 136355548954736)) (node (lf 95668787273890) (lf 6241853509) (lf 14093884496544902529086) (lf 1022424876948422668)) (node (lf 1450153) (lf 15101206689) (lf 3391859) (lf 1022431476971077688)) (node (lf 16980091061) (lf 1663147) (lf 138552156323916) (lf 16980091061)))) (node (node (node (lf 1188989886728962064) (lf 12685025441) (lf 8523751535) (lf 136354743648356)) (node (lf 12080840853) (lf 121509793800333) (lf 8121147495) (lf 7896125300132025040954)) (node (lf 15637749925) (lf 136904298930391) (lf 3244321) (lf 1044959918052671508)) (node (lf 31339638464533) (lf 57731273252903) (lf 3473791) (lf 1022438076188426328))) (node (node (lf 7453250302387237781643) (lf 1026932878649893058) (lf 17114718383) (lf 126455514972206)) (node (lf 12416393365) (lf 1712209) (lf 13872496543863466164312) (lf 9150621000632472748108)) (node (lf 11879620749) (lf 8389402717) (lf 3375445) (lf 1022431475360464928)) (node (lf 3825524759) (lf 136905372803301) (lf 98967723868206) (lf 120957017227296))) (node (node (lf 5435957263) (lf 5973286981) (lf 811091) (lf 131955757547606)) (node (lf 11208532131) (lf 8855446076609906966672) (lf 2072701) (lf 9298240003512342544486)) (node (lf 7010555477762724118670) (lf 1843297) (lf 3424615) (lf 1022431475763118118)) (node (lf 94905178124557991190806554) (lf 811051) (lf 139650057355316) (lf 120960775323736))) (node (node (lf 1204243) (lf 5302231115) (lf 8121131109) (lf 9298122879135705120814)) (node (lf 1384489) (lf 12544308438262711205956) (lf 140204243271870) (lf 1044959917515800588)) (node (lf 16174686377) (lf 123709622460577) (lf 3252619) (lf 1022431477239513148)) (node (lf 4228341807) (lf 8389533805) (lf 125358150811726) (lf 4228341807)))) (node (node (node (lf 1384601) (lf 104466222612640) (lf 7449927759) (lf 136354877866086)) (node (lf 2214797335) (lf 8707854109071898132620) (lf 8523800663) (lf 9298122885732774887482)) (node (lf 1400875) (lf 136904298930329) (lf 3424565) (lf 1022431474689376278)) (node (lf 103916265447589) (lf 9076870068535266394310) (lf 1474612) (lf 1044959922884509788))) (node (node (lf 13758472331) (lf 1630279) (lf 13577312605488510992464) (lf 117659824472116)) (node (lf 14564139161) (lf 62127843434513) (lf 136905775456473) (lf 8486529212276024311894)) (node (lf 12684927117) (lf 16980386013) (lf 3408215) (lf 15235022880)) (node (lf 8120639541) (lf 136905372803241) (lf 136351119769646) (lf 120958090969136))) (node (node (lf 3288604689) (lf 7047159881) (lf 2007267) (lf 136354475212896)) (node (lf 1315079681179164706) (lf 712787) (lf 114852565098911132447113276) (lf 1022399588180606988)) (node (lf 8781505959783715618958) (lf 53332287299617) (lf 3506539) (lf 1022418282294476848)) (node (lf 1548349) (lf 1941731) (lf 139650460008506) (lf 1548349))) (node (node (lf 10134659219) (lf 1663171) (lf 1024117) (lf 8412679166894570913844)) (node (lf 7046766631) (lf 12544308438262711091220) (lf 3211529) (lf 1022431474152505358)) (node (lf 3959857203) (lf 1876195) (lf 3449251) (lf 15235268670)) (node (lf 12819325103) (lf 8389501005) (lf 139651802185806) (lf 12819325103))))))
set_option maxRecDepth 524288 in
private def p13855 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x224e03780428227044c07445658aca1362448c47f066e1372447c38f047922362a184b891170f3440647ef8fde1582444c5050af1096e12d878e910f1e143ac83970f31221628e84dc8ae709842b940df8a86165206ac0d501bd220e16f8604910302e404b487f817a0c8c00e80d2894b05f4252487d892a13c243dc3fb10d9213e24a886c886703741c54245886612c4122839e88c7079442741e78402079c0ed846309c921e624881ef09c921de0f085d090eb048c0a3415d8246057210dc0c9043521ce09183f090e308c41c6486f81ce06ba420c493108121b626c858f09e114e629c859290d712c423848698816124c3f2486780560032432c4ab0749072e24581ca90c712ac42d480783fe201a430c4a910b5217e188830690bb0c4417b485b891a0724264485981ce0e4a252c37d094a15c242bc1b30ae1201e095880685c714142c140cb85c6032a011c023003e0ca23f1c48d0fc5215600d801f01a5118e1ee83e31035076e22e846309ee0fa40ed4853803a08da423c2df108d2146073840d0729213e09381da909b060c238484b8b2613e426c480b87f611f426c40e181c2050a403c1e3100d1ec61158234860b08fc18243a38b1e136a0e5c4ab07661314263830d03960c1411f839f07460f7440580d707251e9e3d987b1054e1e9a424c11101dd211e18883048773102424784e287230ee41c848458ade164a41dc4091075147627c857a82c711dc1d584b8802f005c28e81628aeb0ff42ba484181ce06aa41dc48f0fc920c6019804a8fcf128c2cb85950ab215041cc8305074e0c3426647dd87fe1362026c0690099164603980d28b0f0cdc3f3458582360f122bfc17302de00922bec479062a12da0b2c0170a3a05922bac23107110f2608d83c88ae708a4125456b862212da291c4d10a4505a60b485848ad30b34418439186fe0e42281c4a30a05158626a87dc87330df41cc454d880e21022a5c4d30a950e261bd838889e3134c27845398b0e14e2282c5910a09146e2b0851a8a7b153429e45338a9a14ca1edc56b07b515462b585688a8715fc2be451f8afe147a29dc57f0a7514d62bf85508a5714ac29a452f8a5614ba28ec5430a39116e2ba845a8adb15cc22d45058ada116a00bc505002d13fe27f80168ab7134c2ad41d589aa07520ebc4d503ad136626884d889bf134426f438b86f60e2a1c6c37b071920961c0883a9027048c4124809821620223f0c42310250e961c083a487270dfc1c943a387020e8a1d0c38107410e7e1c0839e872b0dfc1ca45538802154a154c471011600de1f683eb006e205201ac069055200d22c2c12300d201bc0ad87f70289160622f8465098900d601a804a899f122c1db84c48723122c3f08390899b133422e84ce88430c742c0439b86fa1084252839a8a8f151c2c2439b81da0e6a421c35505a521060ba814a907f11f41fd84db89a2136a26ec4d109b91f7609087dc876b0ed42148448831b0634238459b8b3613f23f7c7ef08b520de07c875a807b005c41b803c907b05d4224483b88520e822bbc42f02da11222a9c37f09160edc1c8441d8ad6154a1ccc41d073114062bb8501002d20e62a8857f0b11160618f80248adf161c2b7845a8a1f160428748378a0e13fa41ac517019920ce03c809890630c7c167c2cf004914862bf85208ae315fc2b8845a8a0f1604283482f817a01c4012482d84261122415c213098d20a60348024904f02fc012417982f205dc012482582d610bc0ae482389aa07e42a5481b903613da2a0c57f0a81208605f81190a5b01d401245298a5a14a22acc56b0ab1203e26a81f9101d207e16b85828a8f161c2a3439d86fa0e7240ec49d083a13b228cc3eb08d60cc2281c24107310b9620184e4831709b40124189856e0e9c223412d825a0774172818903150b8e28c812f8a06005a096c3ef025a04bc171481b88d2076a40cc41709d91576217844c87b715741ed44f989f21612279c4d309e5205e00e802101a5156e21184f28a97128427844fb89f6152a192c417094213b2190c32100420c92277c42509a612840fe84ee89fb134c24e841d09dd13861ff847f09c103c61c0838501e109fe27e855b07b5062e0c5828104fe00322abc5570b2920561c183850019204e24f84ec9023162c298c56b0a61159622085850b0e15922b1c3c30ac5200e2098802901b134c277458f901a163a2abc57f0aad0e76120839c901f06040ea44ed89a613b2406c5910b05202e077843501e5202607784350fed140e2b08502836308a412441a98216035c07441518352118c0d84085821a05440774083810a020c23848078306076a402c10d0216050a158c2b1045a091a401c12707e11fee09187fa9003010c3ffc12308261ff613e83f08ff710d40ad47f98086104c0a147f78216035c07940f5821a03d221bc4a9086e080c27b47f58812123c27247f38396073401247f184e20092291c7f109be160c27e85230ada07541eb845a8fe30f3c1e8845b03aa1fbe2b8857f0a4d157e29983db09f6157a16bc5910a450b46168801d05ad1fb620887e88fd710440f881468fd307c427247e7861e0d823f2c37f07211f8e0e481ac8fc309ac2624545878615123efc5930a4b161c29247dd82fe07523edc26d07910f0e2c8858e85cb0cc423781dc85c70cc417182e500190f061e080230785) (q (ReplayFast.packedGroup 6 0x21ca11ec26b0479157e2af828a92470b7c42f492184fa0a7a48fc3a70ad5247619d85f0871312dc177838892370c4448cc56b122f245c17b42c5853e0b141504523830211fc16f8522922f0e9c11787e48a47129c29142e9896e0ba438644dd831a162426e418d893606320cdc3470c0906360be819a80170024005818c922b0aec145453d85ee116e29e845a8ad711e42b5485188f2214242ec2df10b9244e118870c8ad712642b548ab81ce1ff400388aa92230eb4367419b88f2066a437c26b04690f861f083ef0291217e24c885e858b0b1411c47fd89e6216413682348daf124c43741e9880a1ff205bc0b70ae5060e093818303d20772368c6d107561b5a487c5050a9d2436316860b10a3126418884ba88670ebc23b83f510a2230c0b085970866050a485c1751213101c22648a988ba22a2070c12501c122fe1fd847d0715229613e88029143101c093814290a3105c1fa88c3075e228227bc4a909ed099e091840707e1091e13382469067001409288aa87470e8c40642cf859a0b3a260c1bf093612e21dec3bd0981061e1fb81868e8b0f7c3a24515892622fa195c0190ae504b6195812c88a70f4c229407b814a01ea14ac2930529035607c80d4823b101c08e404780a2011a22cc26d08b1058e24b8162855f045c28a404d855e0132018c115006117761bb85dc8e1b0fd4452449d87be1c32197c41f065d027604e8832873312741cc484b816a15ca424c26110912026135830889e7124c42840d781ae20220d8c2610361061e42584f2801b061c00648bf81ce214414b88be90eb05ac43a481b824e0794100881a912f0d042734827879a0f4444b41198232209a0d2c0b7034914561368514834b0694041439389160e4a418c069055e20c2447c26d111d241e203844a87bb0f741f481428fe3046c3f848ef80de23ba006c185001900e606b8038851709dc145415f84c609220abc15f07d2055a14ac295005a1464017490588260a62481c5a9066e16ca480c38306fe008411c418b880a046c222818b053123fe19d85e4813f018404f80ca91df0a44021414b80de23ba0a0c14107c6052a47ec513048514561c783c680030334000851491f709b411c48c1918203a247cc297008523de05f84c304e60c9a478c06b008508a611482610469141e1db84010891019601580650085068e01687f8812302044784083810602420cec1a3033a11c2000c5070001226600c801d06511776137807305a500c60ce80e8805f00bc01883f083e717742e781e10c31065e0f9889880f701ec0cb808e91eb0da406948f3803a006c11c800b01d123c605c80908fe301d43f841a5834a234241bc5b50b4207ec2ce47e98922123c074476b8822117c3f4403380662052395c72b06be1ca2386c3ed106d064e0c987430ed6066438648ed80a61bfa41bc1490226051a053c705014e1ce20cac195014a023a35bc3a90d6d1d2e47688370e9503560cc80d48e2b02ac05187148e8b0fb41c083850e211c3e032802b0091044e1bf83850225018e05c832880ab018c02a86fe815f02bc03f809083271d1438781930e0d1d160ca81970e8923be149804291db040c07f874091d7016403086f28003143c00048e98bd20eac2f34805852e08ea3b3c14303430684466474f8f1e0d7c3cc4711900a03ca07dc7110ece03ec3ad4711820e03fc3a7414d84ca0532381c71106061c0a473c7a50c3b0dfc1c0861c91cb02d404b46258102025230ec6250c3a0eb41d78612919b0dfc1c288cc8133027c04c48e38086000c04948e188ca11ac1c0838306160aac12448df8f4a1e7425a87748c3b0dfc1c0861d0756185246ec381070a03ca46dc37f070a045c07448d98f020bcc3ce430986fe0e0c11c414d87020e0c184824a802f053400b48d78f3a1e4c1af873e851f0a3c1348236823b05c408e844891ab06dc38d462586fe0e0430b862511a70ea430f48d1816e025a467c06f05a5233608a80e891970204464c02d1029231e1bf83810042007c1e248c584e2111403a82d89187105c24a880c90b3124c42c48c1881a1f92424c2290471043e08780f2872b0e94424839e8467102c1198394917f104c0a448a588ee229245ac4a91169151620282cb00d60a7a1b1c315092a15141b148bd889e086426648bb8fe600941df84cc917310ac45a445182f2113e22883dd089d140e20282c9088d0cbe1be8502825b0cbc09648358a0220d245bc3af096d22d610084f691670cfc0f8851f8822139a175c80d07aa07520cdc51f0a8615c40cd82eb0975159e2a1856691630304198455587120a2c299c5330aa922be136823c915b103c43c48ab828605240b98042915311a40d548a19142165a453c0e7081a050a446c88d0b2922961d783888867107421948a387862032450c551088115162a284ec8ac7158c276489f81720c8a42cc40d10b1219619b852f88fe1362260c3bf004912fe26084bf08e10f2e1ee83e705390a8e1e2886507950a6e15183e10535144e297851285b701d416d489d87ba0f9c14f456587ee159244dc2530a01226620884e9892213a2146c28d052a0fc22b6c5590ad9042e06c80e88073042c0774001811e000401c457381020242286c02d008511661148573076608e2023c027008e00ec283850c809700ac032804a88a7114c22c8897901a1f7c0ea4895805e) (ReplayFast.packedGroup 6 0xeac1d3806f02ea165c2e086210bde08742148277023e241c2fe8333056e0d441b083130c1101be070811d001a01bc33840e1823a061c0068618810b0e9c25a83a3120d01be0fc818105d100be411818d030e003410f811d03f2126c2ca81630a8600bc3ff806f0afa048c20987ff09660b840eb406f8d161a441d5857c805f16542a1821f093600bc20381d10af900be0b1818701c616542a1852102ce003410f811d031a07e424d818101c215f40b38123028e01940a1849b074e01bc0eb8381086a1fec01780eb008606ec03581bd0109075e36884331221074608e8187001a07441d7866883a30474006867080df0194217844b02b601bc3fb8043070200ba0b1c47b037e061c006821f023a07e424d81810b2a14842a181bb098212ec07583a70626182430c84b102c618820c3c8230b2a150c10f849b030e038c42c83a70af9061e23d81bf043e126c2ca8543062a12ea092c33505fd047e1ec827481c7003408e8642801b1df40f08475031a07e424d8187023e0ccc006812501c607441e683ff034a203442c87db0b2e0e9c1d885b90ab20e6a0e8c33310d906961ff83fb0bcd038e07185c6824b17ac071c3ff10d9003608f833308ea06340fc849b0966060409280e310b2124c07384f310e61454119826d02ea0f240948883001a075a071c1f9093611d408f833310da0f3409283db043e063427581d1043605d40718315097606f40d240e3882605d425980e28437126c0fc8475023e0ccc0c3887b0c29049608f81f9093611d419983db030e1df40f0821f031a13ac0e8887702ea0c5425d81bd024a173c1bf83d70b6e10940d2c20504360d8a092c47510f5047e23a821f03f2126c08f83ff067221b208fc475043e07e424d83ef023e0c5419b83db096e0e9c42c887b0bcd047e1f7818d093609f4092817505ca0dfc453811f018211bc23381a485cb087c13e812507de11d40c681f9093612cc0c082e105ca048406082dd066e0f4a172c5bd066e21ea170c1750826038e091814301c60b92092c18708ea087c1ab81f90936049419b860505c20f42172c41302ea0b940a3439b873617a21f7c77d03c211d410f81f9093606042e3827d066e0f4c16e83d181820f4443643db8af615e427c83c311150e8e15b8360830f11d410f81f9066e061a172c42f0aee109c138806f078e0e041d1421d86f60ff410e42818592242a10fc11d031a074410f427584ea030210ec4d5084a04841ed41cf88ee22da08ec3ef039e0bac2d48315024a11e40c6880f0fea07e424d8181023a16bc46182e90b2a150c25d81bf06a219fa08ec31508f206343fa81f909360474208855b09ce16542cc83330a8613ec25d8361037e0af415c867a839f063427584b303a20b9422f880f043a0a040628204824b16a418a8479093612cc0c084d506020b7c1908825104504760fc81810bf60ba42fb4005880621e417281750f5a089408e81cf0fd2001409280430fd50fbe0c6833f0a3d0a06203817507de0f9c14081471126242a3e2c1c7059d1eb60ba814107ba050c44a890a8efb126c23a8220874700bc400418d83da07c423c81df031a0e8c2ea43d5880e15da1d1c49b04410b9e211880c844306040fc882709b60f541d1421f8b5216cc3fe83470b3e06040fc8479093613ac2698221019e1eb40ba821f040a1df4411836906da16543e382e70f89088627587ad125a071c0ba821f04411eb60c081f9104616bc2ca82e90a861eb2441c18711060f4a258c4b1086a0e820e7c01b0032073a09cc13102720fc2110c2050441087e0918407084e15dc0a18117059d02161128085043d24be164844e925b0894495c21f02da081229ec37b046214f23d6c5a70f5a16aa31bc4170846194a122c633048a18da494c645048a1922486c4790966175c0df890c90d7167c43585a691e3102c249889788f223c2407c40f112d099e23c837b04cd0e8e41383a287ab160c1ea82d7101d24960468150922705d445344538242114a0ebc38103ad21ce07384f3052e0502435c1bf10a1149e23c8526903f101c224445383aa207c26f43d3924a0f3c1e9845309b120962ca879b0ae11ff60f0818c8fbf0fdc26c42e386f60b8c40540bb8176034a2aec31108f215723edc1670fbd0bae208887884cf243c48941d785c221aa0c6c1bf03f2060424a84d505d6099c0c6400789e61ff442c80e70fb6001c00d811b104903060fc8181066203040eb84f085d30ba4461421d880621e40f881750442087405d81cf023b04541ee811c887310e4439485f90a206d442f47ff870210d43ff42e785ce15c20c3c417030d09fe090827e8fbf048c45341d78fbe075a492c4d10ade15c42c985891115247e24a8818923711e416f892492330e041e087a491e30b7c48d48a3805a23c22aec5050a6e15e448c442782da1572174c3af06f6125426984790b2e165420e854305d215c213fc42704ee09fa445c88b09b121c6203814690830cec3ee48258086050217fc3fd05fd14d629d85890fb90bfe0de823108f214d429d88710aea037425a8151011a0bfa3d6c91f10b11c3646887ac8a4f0ebc38682ef096d114e451858287af10bc3ff42eb8a4e1654175426787ae114a062c42f04cd030e06280c310291b5e2578824834b1b5c0d2884087c30f84150492788620e7a492c499111215aa439c4110ed6))) (q (ReplayFast.packedGroup 6 0x3ae291863481cf089422681c50f89038e13782d281c312bc49340c185920a7c14d889d04f623ec281408d85921132037c405088e062c226402f8c120cec2f14005800e04a423c849b0966060426a802f0b520c8418a879b000a0b7c282857910d5001601785a9062a12cc09483210f36001400384790936060426a85cb037e12ec3e0857b0ade0bb43864007801a0014003806f011a0cdc042408d801a0014003806f0666065c2f78335010b0d2c2d4406f866624740cb862e800f001400383370b5200be1a58162800f0014199806f0b650016094802f05be021431f800509ae00bc16f80070252126c25980c1087610ac10f85a906420c543eb8345080a047c405808c8183001401782df000e04a423c821f0b520c541aa80c10b1a13ec1b08657057a1942060c4d907ee1812042c005005e115c23c84d5037e078426e4005805e0b7c0948609096604a410f83210b520c543eb80070682021421581f1000a242c40b8073108502162598129043e0c842d483150fae00bc003834105be0c5425983210c0a178c16087d106aa0b42017c007025211e424d84b3030200bc042821f0b520c8418a80e30f3611e426a85710ade16242bd84d90afa0fcc1fb83a701821742042c479093613540c0802f05c6135c00381290966087c2d48321062a02141be83cf0f2a13641a285890a7615042a182f70afa08bc1d388690c02075c309408588f2135417185710ade16242bd84d90afa0fcc1fb83a7010a1854060c42b1079023630080e70c0900be01781290966087c2d48321062a1e6a017c007025211e424d84b3030213542b785050af614dc10f85a906420c542be84bb05ee06fc017808d03a211e42b7857b0afa0e9c18a853f0386075c060842b080620f2060c1c10319023611783a70936060426a80c1107619fc07083ab070e1a0410e87b8805f060423c84d50936141429b821f0b520c5417c808d0ade15ec2be83a7097612cc09483210a7e15c42a48007005e04c4075842b0fae0d1420283a3088d03ae24d800709aa060423c856f0a7e12cc094821f064216a418a857b097615f41d385050a6e0be4046802f0262075c0754131837a07bc0a881d70fee1eec0db8306805f11e426a85050a6e0c5417b856f0af615f41d384b306420bac01786c70856086c3ce87d70d860d141c381e9080a1ee40988448805f135418a802e843f0d2c003421d83521b5a10dc4010109074623c849b097606fc32140c18936060426a8685037e12ec2bd879b0add00be23c802f0d86124c2b880c10a92102c0e886a683af12bc182892683830eb41d58688831b1a1c017868e81c31a0c017867e800f04a400681c1000e11e4006849b030213540eb80e1031a0b8c071821b0b1214ec2a182f7096e08bc1d3861b08021f9424985d684371f742f8418d801a18bc0708129096606343cd87a1067e0c820c6c007080621e40948479001a126c0c084d50319075e23c80e103ae038c24d84d503020b8c003800d0bae039c30d41d783ae003431741d781c204a425981d706420d043eb41d7800e101443c812908f2003424d818109aa0d0c3d0818d8ade15ec48640e18622075a003c00705be075a037c40f0319001e23c800d0936060426a806f0ae2001c2c4821c80df03842d48315096604a4190879a800f03842d4831508f2003424d818109aa15bc2bd84bb037e01bc36c8695005e1b54003840b010b124c060406f81c216a418a8479093613540c085710a92075c48d800d00de021410d848f0812030210dc6b30da60746160836080df060423c84d50936141429b856f0af6075c07085a9081e01bc247889680df0c5423c849b0af612ec0df800d03021354456806e81830c5423c856f0181070e24784090ab90386094800d01c2070616f865a81c30d5c23c800d0936060426a81d1043603842c4853b0a8615c40eb831110a215ac17b81c3038209643d0879b06e20dcc3c8873d00c220d210dc1d10252003424d818109aa086c188821f0f420d943cd421f89aa060424d800d0252074410d831108f215bc48d857b010a21440df8007067e087a003c6d5000e1a5210fc3b9032e1a3210dc6cb0d921aa419f826707721b120e8c479001a126c0c084d5067a086c0e8821d89b20fdc314421b867a1e840eb831108f2003424d818109aa15bc282857b0a6e21440df821b0db21a5401788f10da9086e19e88ad077201ba0ebc129001a182a0e8c5890f4215c2094c35302c5047608e880a81cf05d40f684f301ce229c1ee854d025223bc48541878462061a08ec3ab023906360f784e8831309dc2af418785720a2a091c3f5075e073c2b3812282c700342da4007881a11e40f680068247106415e843e823f0c542c4858d0a8613ec2be818906c1047628e857c81d719b41d6867081c7126c0df81e1110a12ea070c4d90fba0fdc35e40c18a0a15ec29b89170af9021623c83af0a7a1af2037c6930d1a00be1bd8889039d001e25980e710b213cc455800710660e9c11483e9024612e41ca81bd11510036411821f093616542a1857d01c20ebc1d584d50302165423b849b06f615c416e806f04fa166427d8543005e003410f811d0b82189c3108315024205d421484bb01820ccc042406f8b2a150c10f849b03021354070837b08ee15c416e857d0936047410f800d030e00bc2cc84fb0cd2) (q (ReplayFast.packedGroup 6 0xc2c2f983370bea0ee428183030b0218743cc426b90121e02013c727004e232c404870505e21ce2013c33300ae0adc1f5837f07be0e0c14f86e3046e009c143803b04d6142c39c852b06b20b0a1edc33307d611ac45843d791be19bc1e9c7a505a61e4a1e8c3e507be111a1e7c2910f250c4e1f2837f07be0e041e0831308990f361bf838304750a461bf838304d20a421e4c37f070600b414b885311f1021e04388c8878f09a41844261817a034a124c26104910f1640b830887730da418482d11192021c39243ab86fe0e0c47d43a584de018a1d1c29306890e8603f881487130f7c1c4439d86fe0e04474438988be138a091c3810706048a170c85511b9054e086815301e105c60f688da82230f941ef817102220b84224411187120f7c2bb8427022208b21c4c46508be043c1c4439b87560ea433743898712131a1cac1b90e390e4608b8142848f11941bf838108be091c263438b87020e1408680f286e70dcc399438987020e1408880f286e72354397436383920c1a19cc3e507da084c103815884bf0ce439a425b84b6097c12e878a84b7096c3cc428f86fe0e0c14743398e5e0e5c39d424b86721e92087c381070a043a124c3810706092c1a8824886c318bc19b861086871d24179870686831bbc37a82f30db90ce63ae83970f110cae3d28781070e1d32132c48304c90b8e1718764862b09cc189c11b023d0c1e4668142860b0f941ef882c85ff0fb41ef8175028509961fd826485f3236438c42f784e6047a176c10d01e10ba6232845f09910b9e0f6822485230a4411b42e58e820e1c3a9417182d605c407842e38e160bcc3b042e1822203c216cc37f0702007400d83c485a710f43b442d187d60dfc1ef838304d20a6e14f823a848f132413985848067021c019424584e60f12119c89904de0b62116c271023d086e1f183e9089107be137882883b71edc3eb835f0fa506ce1ae835b0fa1068e04684ba831b108c0c6419d89121fb20c4c1f90a45048e131824a805f128c017411f87020dfc1e340dd874a0e841168246805f107c1ce4007800e0a6c06e802f046611cc1a585a9023e00bc1aa84910ca9001e119829b01ba001c239811f034616a2003c29b0922048c0c480070c990626169802e824700bc04282330536037418884990922048c338411f85be126418884d105a20cdc17185890a82150c18381b310a104761bd818881bb07bc08e845d005e22e406e411d81ba08cc0ed802f0536124c246834b000a126c21585a9011a0c84168811d066e162432485430afa0e9c070811f109210143e482310d2d037614d819d0436076c14d823308e60ebc0d181ed01b9076e248829b033a076a10dc0050d3907be1a9802e83b7001434f41c788260f820d1c34b005d06760ed802e830f0ff406c8335030d060e2038874805f00bc2da411d892e0cdc08e40dd811a16a41fd8865066e162c2c4841d0a76150c45f857d097a037422a81bd124a0be20a0c27d038d049624c884681bf0cd42f7408d862a16a2017c02f05c20a6c09285a90466124404680df0306201c0a0418389220a6c017808d123e19c206fc6a301be0c441a3869e811b00bc17084910c9a04942d481e3091a060c0938407033a05d406888a1028e00b402182c9011a113c1f38429055e0da414c4141805e0a6c09285a9046612440f781e30b2e00bc14d8233092211cc2128551083a19c41fa83af043611041c581bd02c203740a881410306049c0d141ef8b2a150c33c83af0ad60d1c33b41b583de247a017c29b046611cc017819b87f612541d5881d0b2e16542c9841d0a8613e41c4880a805f16b4119829b092a06d4278847307f621b42cb841d0b2a150c1c483a703de04942d48245068e1244017819a848b0a6c24a84f10b2a150c2a0823308e6134c1bd82df1246215c42841cf8852140a017c4290a0600ba0dac29b092a0b8409285a9039e16542768423084a0d240da41cf85360b8409285a903fa0d1c2a18541039e0b7c42f41cf8c8e201c31a41b58c8a201c31941a38656068a06fc495123e037c0e7412585c20a6c24a849108e6049440e84ed09e213bc1e6842305ca0c5443285890a82150c2be84bb074e06d44918245100e24a43234245848a18d2172c64d100e18ea092c2e105361254119849108e6117c2ca85930a8613e418a857d039e12ec1d582d10c9a19c433681e308520494452864e85c3003414d42dd893e181a168c3fb10c9061e2998186838f0cf414c41c586d20cc20cec46108be11740ba8225033a07140e382cf05a1039e203817503da039a0c4c23107fa0cd40c442d388ba22e2168c40707ba113215cc8450261062615c818884eb0fd419d823104ea04a214dc48d0b610a2e1d4832e84f70af443285470b0d09de03a82d484eb204448a4267867617b2132c33b01b220e426f422189420882119c4930b5508a61fb8864843f0a741a2421d8a3a04a20edc20103c6076a0f7c5970b2a10742a181ee84371254446891e83a3122c21584a903a107be24a852683d3099412541d782ea21c20e8c401076e141c2678391088e208426341c3893e20620e0c3b702ea113a0cbc2bd07ee0d842a384d8831b1254276414f82fa121c2b740db821a036c0a780ee83171224271408d880a02320b1c37f123104c624f82e6825311fc42040d9890615d2018c0d90061) (ReplayFast.packedGroup 6 0x13c1f68003042a08643fc4029855600a2015c3850706219a013c6f9004e00dc015805b001e1cc4027801100b6000411782e2805700ac01b80130246003c1c08015009a0e2c10c871b0e72097c39a83030c050136007838b06e6013439281b70eb901361c5821101610126000822f06fe06dc3aa875b05ca0c0c25a86c08027119423580130615011e000837f06860bcc04687170e060e1c360403b8ee206dc3ac402b80561be201bc027009e0984019c00f0e7d009e37c802706d600ae02e8792804f1be402e846508d6009c185834d00521e4a013c6f9001e009c0158037007600cc1b7871a80770dbc39c4037800208bc1f583df05420dd439f403380b60144007800106fe0e041b786fb0e621cd400a81530606097c35282310d7d00ae37c805d001e1cdc1b4878b00020bbc3c640278df2014402e83810706048c12682b30dfd004e13188e0802302d4069400f8026000402c80530022003c47586db002a054c37b86e700761bc41138397004e1b7c41886e100fa00ac01982430a260262019c03b0de20c0418186f506d609bc44f402b801e016401386df002623ac02986db0022054c37380150dee00ec37883970002089c02786dd00560c0c37a826f023206dc374402b91fa0272013c059001e014c36d8033001e016400880530db6054c37388eb002a1bdc01d86f1072e0fb423683810dc2009c37581dd0c92074c37681550099009e00780590022014c36d81530dce23ac00a86f700761bc41cb8001026a1b941c3837f0702198a007c01100c2013c1f6846d08be04dc01b80e902761d1c01581530eee1d5c00780490e52077402383a1004e06bc389877b0332074c31e4049826e1d1c46580d50e25011e03080370e3e004407481530eae013c02381b90ef5011e0158026801f018401b8011026e1d1c07481530eae00ac40a80770276003c28d8511008e1c7c0dc81b70ef608343b740478eee0e843898199011d00de02980370e0100ee1568028806f20c401583eb08d6052c198402987020e0c0af402782aa012200ac271006d004602f876880031e04404878106fe0e0c47d803b005200043cc80ff021e1d62000c02900760324014804701fe027c01d878100fe0a3c01380110eae0d7c0004011821e00ea000c0150022043c38486e70e9623340c78000808f027c0148015002200ec3c0807f051e009c3a78717008e23340c780cd00021bda066c03b005203260238137021e03ea04fc02900760684023c10f0e9500a63c0807f051e096c01380290f16011c04f80af0e41011e01480f30f0a011c013878100fe0a3c3c580610f321c5444d80cc808f1e0403f828f004e032446b402981ee1e04023837f070608ec3c0807f051e009c1af80ab052e00a437940f78f0201fc147802701ee01fc3c0828f04b6009c0558501019b145c066802681ef013c07488eb005623e2079c2490f01011e013878100fe0a3c3c780610e9e02ac023403b8f0201fc1bf838301e600ec07b88050ded03de3c0807f01e600ec232845f0996009c147837f070608ec14b86f50de61ba425a835f067a197a079c3ed07be0e041c280f3020e042408180ff0ebe1d0c3a881350e2103ce07b8381070a1dcc07e80f30eb500ee3c0807f051e00ec013805902b2011e12d88348077009c0ac878100fe0a3c12d874f00761dc4084802700b21e041bf838304760a0c01e403b804e1e0403f828f0e9e05641af876f021200a619680270f0201fc14780590e5600a41248782805300a41bf838311361424023803a80ff1e041e3807e834f0ba408f407f8f020dfc1c183df00fe0fac14d407f834e06c403f87990f3e0bc438b407f8f020a440d3807e836306c42b98518836324043c041a787561e020acc0ab029b02a43b840f181ee03c43a540e980c223b2058c751072a1db2037c37f070a21540744047850608ea013c027008e1cfa033c1a711b5011e3c083c50f0202c41b488090e0224041f283eb00ce011c03283ab005601bc02481670b020f941f683cf029a19bc46f820f042a1d140ac414d85a61e92023c3df07d6011a058c3c70f01011622388e6804f009c3c0830904d20e0415281b107060dfc47d8045101201fe232845f07a2131430e40458f1e0a9c3c34027804e1e041e3878106fe0e0c47d804507ca0fac03f82b50f0e0f941bf83df070217e413585f680ff0f941ef814d088e160447340278f02009c1e38792806f0dfc1c084450b09009e11f804507ca0fac15b82b5004e1e0411f837f070623ec1c085f906fe17dc1f283df0e76097c1d485fb0716112a013c02707d608fc1f28045056e0ad43c080370f460fac23583c9052e0eac2f081c5056e17d41e882c10bf500de3c0802707d608fc1f28045056e0ad401b832d070217e41bf85f707ca0fac1ef8383053e08dc136826b0f3d011e14f83cc806f1e0411f83eb07ca011415b82b5006e011c232804508d6117c23682a901620c2400e88f505a1011e11f846508d60dfc1c1880900fe0c2c2f9828706d208ec2fa8283061e011c37a42878f2e0c0c391408785be0bf2013c2510f020f6c013833307d608fc1f28045056e0ad43c0837f07be0e041c185f70bf2021c14f82370bc209b414386f704d70ea422385fa810f0ccc1f582b708d60cc403583eb047e0f9402282b50f02119423580870a1a1dac2fe826b0756)))) (q (q (ReplayFast.packedGroup 6 0x1c60388000829b117c232814d099103e63a680f90eb905360a38154815702ac0a6873882af000412a82570f15029e38a80a681a3119422f83e50992081c08784f7067203443bf4155800208bc17c415380160c8a00ac015098d052e0e48880828f072446840ad8ed60e8a055c0ad01561cca0a1c33d114502061f5846b038901c612782570f09007e04085a88037006c00f88e2802301c4008413f855e113a018c03103b904761bd811c827b14ec04141218482049208ec4d502fe121c3f7410784821f9a082c2df0ad903be217816b121103a6137832281cb072449580c681a316740fe85b4819b216c23487e2818311d442740a58f461e741ad873e810302040ed40a385960b1c012408183661ed41ac87b280d30cdc19a86ba809f000414482850de501061f283df0626111a00bc00104b2093c3c340138d9a08c4355400b83ca004c256800b08be005c26383bf02220f941f683df06360d4c0ba844d03de056c2c882050445005e2618304802707941a980ee80170c6418d857f06a607940f68041063212b409e800b047a067420383450182009c00981df014a113c10d83d5089210b407188cf0bba013c03481450352033400b88ff034a17342dd80e90bb5005e04087bf0f961ebc3ec87ab0f6e1ef408382590146005a066c407089210b420a83b5019a0344307400b8916154c3d8800b10dd0346326811d0bf903361ea863a814b04f40ce8041068a030425680270636004c0ef83a7076e08f407280d1014a1794132860c814b11fc2618407076a06740ef889101021efc3e587af0f86162c05281050ab208841d38649077a0e6402780cc81a30674068860e81cb101c1da80e5077903460ce83b7074e0344485842d027d047609081fb09a6050c27e85930a4a158433e811d0d15050e35c811d0d9d04fe2f78619030e17f2068c3a7076e04fc04082b70bde175430c85c103f6034209fc6990d420d440c3869a8083010406081df027e1682020c13d080a0ed4060831b03da010422783d50596067418c81df03da1fcc130822303ea18ec32686430ac214a42cd866c818307940f68143027a077c06040e5880e10bc0b484268183101c0ce836106360c642ef85d701ca03042f84041880e0edc1de82cb0082242c1e583e911e60512072c3b50c460df423f84d107fe137c2c180e5089215dc21685c304fe17fa072c3a7076e099430d40c1895a051c22785770596170c3f9802501ca186c1fd80c0828f0edc1de861b05960fec21380c10b85050e0ce8674827b0794077c01301de04f432581df027f11fc110413d8026067433840ef802619ca074c1fb008d004e0f8801281130dfc1c0843b01d2058a009c30d06a216cc2d485a508fe004a006c5b10b6a00342d0402d811200b2054c3bb01510136137804c81cb122c1dd84c680872264119804281bf03bc06f406580961c3c0328279087102a607280a88267158c22140df8d6e1ac2063c1c90449014e06f8053106900b601681d9018d048e2d880050b41046e15d85fc81f703ec1a5832081f70d2c1aa80fa821710ec1c0837f048a0f4a07dc19d01f5040e2ce85a10b6603042cf40fd87be0fac14c401d87be0fac1504019803a006419340fb8b4a169c2d480330b6503de099813d07e103ce1ef83ed028d010e482804281df0ebc1d686ac80c32304085806081d303a433383ad0cc503a61d788d280170e0c0054061870a11c2029c06100a5037e06f87d504a61f3206fc25d04a21f3a029c0530f510156287805481bb098c1cf40d5837e03b406a40d980ea111413882d4810f0b7c22d808681af07244548151004e216a06ac4a103750346242817f07fa0364118854f0aaa0b5c1ec81d4819b093c0b240c981a2033c06483bd063a0ddc22840c981a2033c45d83bd059a22f2061c479034503060fb8046817709b41158238816301f40c280ee80f301e40ca40a9881a0e4a04fc4ab0766122c263409d86f606640c8890f071902661db885881270cbc2ab87e0805f07f4017404982ea01241db80e5089e15a416781cd099900be076802f0aae04c2047c26f0a59011e0bf8046811b120c0cd408b87ce0372041c47910b9020619b80de80ff001c426407d800e06aa03bc007035d01be00381ac80bf05d40f288a080bb1014060405b87f2245202cc273023620ba02bc0c30a31015612a8061015213fa013c0b9004d01460b3815d02ae035c1ee404d80ea1fc408c84c6809310041db8392808f12040f08452807f12043ef403b874e159201bc1df09c100ce1fb827a805708742b540279102001c0414013866e065a001c7250066000c1b78033009e098401d876b006e000c019802708ca11b422f8013024600ac4818797007e04dc00a81ab09962394023403f806600ac01b804f07be0fb40a1846d08be00440d6806e8057000c01b8033004e04fc009812308be1194170881710aa069c10584c9005500ee3b580030746009a01bc03300060dbc02780ba8007009c001804f000208bc1f5846b07be0a642868330800700cc013804f07d611ac001850d0ed607141a2402b807601240584003804e000c236846b007e2054196808a8007009c01980030056020402783eb016a11ac0e280d2805702d4236845f0056024c01b8137042e06aa001c033004e000c0158219006f015437e80570ec5000e0d08033004e) (q (ReplayFast.packedGroup 6 0x16cc2da87e10b1e00fa005c34700160e9c199834b001e005c00a8417069213b42c9801109f2006623f87de802f19bc2f586270056181200ac49505b9003e316862f0c1600ac2f8400b86960d1c1a483a700160ecc0074011802217ba007c00f0b4500460088626802717842f180930bd100461fc85970b26154427c843f0252046a007c5ab0b6616bc13a85a48017169c2d685a5012616d2001c17d00050016242809c800707f406a40018006005400083891205000600580050006000411780fd06ee005a005c015000a00041f283df002e0ddc005844700260042005c00b07020dfc1e0800506ee09cc020400580060004117801b01fa0064137800f0016018c01283a700060004117801b01fa0064137800f00161194235846d06fe117c0118329017e0074037806100ae001200ec0190036003c012800b00060c84000822f01fa0e9c00e83e507d60a541a8813b103e010a012c003000208bc00d801d001e006400a803d00160004011802505ea1c5a00dc00f002a00a42d48335003500f600180548053005400c800f00160c8444c8023004a1cec014878f06a2038a014c35d0b51009600582f680370e7400585ec8033000c00780a50b51003e0018389001d0046005801902c5003e007836b00210066005838106fe037c357839b0d69003e008801b002a000c000822f01fa002c28c83470032003c28687a5009e0e7200dc00b00220f941bf83df07020c5401e4017800201ec00ac0030f450046001801102aa0f9428c80e70c4900460aa80110006005405b8518802b000c005837f07020f043d188df001d004600183eb06fe0f7c1c180550589003e133862a8007006c00b8113004a003c10c8003009a00540088192802f006c00780250432000c236801100dd00560898001045e0dfc19585ce801f006c022800f004a000c026801500160e9402c813700160e0404488df0c3e19bc0c182ed0b7e03b43ae4015809a006c00781a100160004117837f011205d400a400f80060f7c22f84e5008a000c2368067001e01bc24e400f8036009402280670052013400b80a7068a0a0c087875d0e7e003c07f87a4802f01d400b4067804a02b2001c01b042e006c012800b009a000c1098045074a04d402cc00b000208bc1bf88df0656185a00bc26f0231000e02680450052005c00d813500b2084c0bb816d022203c4033808f013602cc00180cb06e5019e00580010702237c30f871905e6221a022c00b008a01361c0837f0036002c0ba83c0803701a403380b5004a164400d806900ce0094005804d102e018a033c01b00d20fb41ef87670449006e034807300160f941ef8071089a019c11683ed07be07b40a28293003501ce005837f07020f04038406980d201c600583e507be1124473406980160554139811f004600961b3802480b3002c473402586ca009201ec44d0781009619f8025007a212c02c403d80d2009401e846d01e6127410c806e80d300940a180598102009201ec215042e00f2012c32d07da009423681dd00160d2c006404d87da0f7c3b3803c808b0f941ef8044800b11b403b800b0326171400285d2804b00940aa804d042602ac09a8157015e0e2c001835700d21cfa026c3ed07be00f40d08144807b002c1f2837f07be0e0422683c107ad009600583e506fe0f7c1c0813b089a0d2c1e085b507a6002c337837f070219ac338808d0cc9004e142879280170164009814d017a00f4039826f004a002c1ef846507da117c0268391098d01660a6801308ca117c03e8059029a01f423283e507be117c03884c680b30164263407d8026086426183e507be111c000822f06fe0f4c30a81c9119a0caa03dc2ef0f3900f6009821900160fb41ef83628017004c06880bd001600f41bb80e8807b119422f807b007a131a03dc0d100260f941ef805900e3113416c8013017a034c1b68012807b0854009c01300f600f4236807100fa04dc1f681d7048d01c603d803d048e004c08982fe807b05340a5803d00f6004c236809100ee04dc1ef845f029a02fc000822f08ca0fac038804d053901c6009845f07be139403883448123053426183df002601ec089845f09ca0004117846d06fe08342318779065607ca03dc013044a072400983df07da0c1a00ac32b0c29004e009846508be20ac1c0814d0026005405c837f04e605e42c2406981f220d201ec00100d21e8a009c14d002609bc01e800b113e005600a800100d30bd438c4015802a1e8a009c3df07ca01ec2258015000208bc07e803d03160f4c3d18069002501ee01e814d00160f941ef8273089a231c19140559196146201ec015029a00f40488518807b05341b5801507be0534000822f07ca0fb422680fd007a0f4c08584c305b2045c02a850d028900f6000837f0c2a08c42f5400b862e002a00ac46508be00f403d801508ca117c01e84c702e2053403d819d06e20fb41ef83a3028901ee01e846508be01ec263401380020dfc009407b829a00f4139811500f60674000822f07d60f7c09d821e80f7091c0a6831f02f10156000873f0f261d3438c872d0eea040402a807a822b053413983e507be1134463807102a500f603883810706053400581e9098600f4000822f06fe043c125832b0c2501c61b2814c807b0004117846508d60dfc22f8115033e0182007c00f000208bc038803d0681) (ReplayFast.packedGroup 5 0x9a004c007076e0cf402e4007819224bc164833d06f20c7c18e817880030d4c0fa82030412083401b803906aa0674254816f02e605d40c084d50002194c33886390cae11fc25382df0012108432e83370a46078432080070052131c1d380350cd610c4045801a8013067433884a9099221842458641007e1992000c21104060824106803906aa12a40b7817501f61324266848b003e002427a83790046003c13882a305621164000401f8072083407d84cd095221840fa8211040600dc1aa819d02c2231400f86550cc2196415e830f0fa1007e01d8333003d00ee1fb803b03c2011c075403b8c62106c01d40398402048a007c0f50072036c21884af001e00f41a7827701b2037200dc4a9000e131c13983230172006c0a8403f83c20472007c413001e052201dc4c9099a11cc01d40018002006c0e34029821a00a201ec2db04e2098c07040378402168201ac37d09460414197403183ce00ae0ce8122805300e4058402183920082013c44f11ee0892012c3650011005e0778017006a204a004c33f0011008e06c8028804305d4173400986ce0022000c00101ed006e00081388033000401340178002031200ac0011149004e000807e8023000425f400f80020a32005c0011005002619e834b068e0ccc0058017001216d400a822f0692003c01088370022182431585fd010614e409840118b62030443e83ff0b2a04f42f1400f8c6e003c27640098666002c2da83490011003e2cb85930a6213e400785ef0bfa016c313400f803614ba004c0250b66000425085af001e206400480110b26218c1d3888f09f2004c01b80d6802f0d1c00b802b001616cc1a4801500460ccc31b85af09da163c00c402b802e002c11785f100560d1c305402b8c5a11e431783330a6a020a00bc00b004a005a014c20d0999005e00b800a80370fdc1ff85ea802f0d1c19983490b5e005c007c01b001d00960248175115e113a010c16d084e113c20088ae8013025404b80090041008e485817500be10a409f4021804208d200dc1ed0199005e000801104da22bc1c78235001202540f180d680170d2c1a3800b0b6a0ccc19683490b66005c00d801d8252168a00dc583078606342d240178b62154c00b801b0b4e0b7c24f847f09a616842d581f903020dec15c401b8be617640c481df03c203942e4401780be05d40f2812700620892008c1470999002e199800b0696005c33786290bd6189c23f83ff09b2160c1e18010802f0d2c2da800b0666005c199891f0b2613e400c85b2802f18ac00c858307860d1c00a881880230d240c685fa8017002c1a58347069216bc26681c90666003e2d2859f0b4e))) (q (ReplayFast.packedGroup 4 0xe00e8005000216d400985ad103a000c2ca8541001216c444885a906920d1c2d281210b4d000e00280130b5a00042da881d0b2a1484005859f000e10b421785a50b3a000c01785b1001e169a005c1df000a002c1f489128017001413e800100160264006401388520ec40e785a91122001c42c859e800f078400a85a0800b16ac00985af07f600042da88650b5200142d8808d025216b42d18429050100161fd88650b5200241a380070192169c2d1833b04620014010859e800b00042da849f05be0fec23e837b09a600140be80868013224400485a9000e168a009c47d06f600042da84d30fbe20fc0ef801f0b6208a42d483470692169c2d282df093e070c2cb85950b2615642b8828b02f616b425580130b4207842cf81c90032216a009c1df000216d4269812d0026053c2cf401f800206d42da4001810a00042d783530b4e00c42d9803306aa1692000c00106a6169a000c085060210ac01885b306ae0cdc00f88b509ee10dc0e885a103ea00042d5852307f6077c08180c710fe218200fc42b1036048a00cc01900dd006e20b813280230da4012400f895a02a40e084cf0636028a004c33b09c1001e19e82c9001e00241bc806b000e033c1de400f8012001c1db82c9080a0c5c18f827d02820cf405d83bd0a8a0cc4008806d005a) (q (ReplayFast.packedGroup 3 0x1e00285b3000216d4001858307860c942a585af03ea005a002c0010b6a00142ce842511660bac2cf819d0b62125427685950a8606fc0614005805607ac09581ff02ce1fac03280508007007400085b5000616bc0028007068e169c0e185950a86150429d849f07ee134c20583490b4a11fc16f84db001216c400581c90b3e072c25285ac801700042da809f020e16b2004c1df05be0d242d2827d000216d424f80110622248c42881250ad60284084823f04a60e9c004800b056e0afc14c812f045e144403c82fa801706f400085b5003605843e8836f044900261a4835706d60db4490804b00a61e9a003c2290b51) (ReplayFast.packedGroup 0 0x50b6600042da80030b060f0c00384ef0b39)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13855 : (runProg 6 (evenMask 217) (s13855,get4 s13855 0) p13855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h86 h91 h96 h106 h109 h111 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u2 := (R (R (R (R Z3973 u14 14) u15 15) u78 78) u79 79)
  have u66 := (R (R (R (R Z3974 u14 14) u15 15) u78 78) u79 79)
  have u3 := (R (R (R (R Z3975 u14 14) u15 15) u78 78) u79 79)
  have u67 := (R (R (R (R Z3976 u14 14) u15 15) u78 78) u79 79)
  have u27 := (R (R (R (R (R Z4736 u14 14) u15 15) u78 78) u79 79) u91 91)
  have u42 := (R (R (R (R (R Z4741 u14 14) u15 15) u78 78) u79 79) u106 106)
  have good : Claims4 f s13855 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u96 Z1583 96),(R u117 Z2780 117),(R (R Z4870 u14 14) u78 78)⟩,⟨(R u65 Z418 65),(R u117 (R u109 Z1917 109) 117),(R u57 Z2953 57),Z5385⟩,⟨(R u4 Z984 4),Z2189,Z3353,(R (R Z6098 u64 64) u128 128)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u121 (R u117 Z2544 117) 121),Z3868,(R (R Z6626 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z172 68),(R (R u96 Z1656 96) u128 128),(R u53 Z2819 53),(R (R Z4896 u14 14) u78 78)⟩,⟨(R u4 Z554 4),Z1975,(R u57 (R u27 Z3012 27) 57),Z5575⟩,⟨(R u53 Z1038 53),(R Z2289 u106 106),Z3575,Z6214⟩,⟨Z1328,Z2661,(R (R (R (R Z4737 u14 14) u15 15) u78 78) u79 79),(R (R Z6697 u64 64) u128 128)⟩⟩,⟨⟨(R u86 Z270 86),Z1782,(R Z2881 u64 64),(R (R Z4948 u15 15) u79 79)⟩,⟨Z599,Z2044,Z3092,Z5804⟩,⟨(R u86 Z1123 86),(R u109 Z2382 109),Z3719,Z6350⟩,⟨(R u27 Z1403 27),Z2713,(R (R Z4782 u14 14) u78 78),(R (R Z7726 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R u68 Z1848 68),(R u121 Z2933 121),(R (R Z5040 u15 15) u79 79)⟩,⟨(R u86 Z895 86),(R u121 (R u109 Z2121 109) 121),(R Z3184 u64 64),Z5966⟩,⟨Z1182,(R (R Z2475 u47 47) u64 64),Z3823,Z6462⟩,⟨Z1507,(R u117 Z2740 117),(R (R Z4838 u14 14) u78 78),Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1634 96),(R u117 Z2784 117),(R (R Z4874 u14 14) u78 78)⟩,⟨(R u65 Z430 65),Z1942,(R u121 Z2973 121),Z5404⟩,⟨(R u4 Z990 4),(R u111 Z2220 111),Z3375,Z6118⟩,⟨(R u121 Z1279 121),Z2581,Z3876,(R (R Z6650 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z180 1),(R u65 Z1689 65),(R u117 Z2833 117),(R (R Z4900 u14 14) u78 78)⟩,⟨(R u4 Z563 4),Z2007,(R u121 Z3026 121),Z5679⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z2294 u106 106),Z3596,Z6270⟩,⟨Z1335,Z2667,(R (R (R (R Z4744 u14 14) u15 15) u78 78) u79 79),(R (R Z7026 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),(R Z1814 u67 67),(R Z2907 u128 128),(R (R Z4974 u15 15) u79 79)⟩,⟨Z758,Z2070,(R Z3101 u128 128),Z5813⟩,⟨(R u86 Z1127 86),(R u111 (R u109 Z2429 109) 111),Z3760,Z6382⟩,⟨(R u96 Z1433 96),Z2717,(R (R Z4788 u14 14) u78 78),(R (R Z7811 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R u68 Z1857 68),(R u121 Z2938 121),(R (R Z5045 u15 15) u79 79)⟩,⟨(R Z914 u66 66),(R u42 Z2138 42),(R Z3209 u125 125),Z5986⟩,⟨(R u86 Z1211 86),(R u111 Z2484 111),Z3829,(R (R Z6490 u64 64) u128 128)⟩,⟨(R u86 Z1531 86),(R u117 Z2745 117),(R (R Z4844 u14 14) u78 78),(R u86 Z1531 86)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u96 Z1640 96),(R u117 (R u86 Z2788 86) 117),(R (R Z4888 u14 14) u78 78)⟩,⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z1963,(R u121 Z2979 121),Z5410⟩,⟨(R u68 Z1006 68),(R u42 Z2245 42),Z3417,Z6142⟩,⟨Z1294,Z2607,Z3881,(R (R Z6669 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),(R u42 Z1729 42),(R u117 Z2843 117),(R (R Z4921 u15 15) u79 79)⟩,⟨(R u68 Z577 68),(R u111 Z2014 111),(R u121 Z3039 121),Z5695⟩,⟨(R u86 Z1103 86),(R (R u109 Z2346 109) u125 125),Z3675,Z6302⟩,⟨Z1340,Z2693,(R (R (R (R Z4748 u14 14) u15 15) u78 78) u79 79),(R (R Z7473 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R u4 Z1825 4),(R Z2911 u128 128),(R (R Z5003 u15 15) u79 79)⟩,⟨(R u96 Z804 96),Z2077,(R u57 (R u53 Z3110 53) 57),Z5858⟩,⟨Z1160,(R u111 (R u109 Z2438 109) 111),Z3778,Z6406⟩,⟨Z1447,(R u53 Z2725 53),(R (R Z4795 u14 14) u78 78),(R (R Z7836 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R u68 Z1863 68),(R (R u121 Z2945 121) u125 125),(R (R Z5052 u15 15) u79 79)⟩,⟨(R Z966 u67 67),(R u42 Z2149 42),(R (R Z3234 u47 47) u64 64),Z6002⟩,⟨(R u86 Z1221 86),Z2491,Z3837,Z6514⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R u117 Z2752 117) u125 125),(R (R Z4848 u14 14) u78 78),(R u96 (R u86 Z1541 86) 96)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u96 Z1649 96),(R u53 Z2809 53),(R (R Z4892 u14 14) u78 78)⟩,⟨(R (R Z515 u3 3) u15 15),Z1971,(R u57 Z3002 57),Z5530⟩,⟨(R u68 Z1013 68),Z2276,Z3472,(R (R Z6166 u64 64) u128 128)⟩,⟨Z1305,Z2634,Z3885,Z6682⟩⟩,⟨⟨(R (R (R Z249 u2 2) u14 14) u22 22),(R (R Z1762 u66 66) u106 106),(R u117 Z2848 117),(R (R Z4933 u15 15) u79 79)⟩,⟨(R u68 Z587 68),Z2032,(R Z3074 u64 64),Z5700⟩,⟨(R u86 Z1115 86),Z2362,Z3708,Z6330⟩,⟨(R u27 Z1358 27),Z2706,(R (R Z4772 u14 14) u78 78),(R (R Z7560 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),(R u4 Z1834 4),(R u57 Z2927 57),(R (R Z5027 u15 15) u79 79)⟩,⟨(R u65 Z845 65),Z2081,(R Z3179 u64 64),Z5871⟩,⟨Z1177,Z2465,Z3789,Z6430⟩,⟨Z1479,(R u53 Z2735 53),(R (R Z4815 u14 14) u78 78),(R (R Z7851 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R u117 Z1900 117),(R u57 (R u42 Z2949 42) 57),Z5308⟩,⟨(R u4 Z973 4),(R u42 Z2159 42),Z3331,(R (R Z6026 u64 64) u128 128)⟩,⟨(R u96 Z1228 96),(R Z2506 u128 128),Z3858,(R (R Z6566 u64 64) u128 128)⟩,⟨(R u27 Z1566 27),(R u53 Z2756 53),(R (R Z4854 u14 14) u78 78),(R u27 Z1566 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1588 96),(R u117 Z2781 117),(R (R Z4871 u14 14) u78 78)⟩,⟨(R u65 Z421 65),Z1924,(R u57 (R u42 Z2954 42) 57),Z5386⟩,⟨(R u4 Z986 4),Z2198,Z3355,Z6102⟩,⟨(R u121 Z1268 121),(R u121 (R u117 Z2550 117) 121),Z3873,Z6630⟩⟩,⟨⟨(R u68 Z173 68),(R (R u96 Z1657 96) u128 128),(R u53 Z2820 53),(R (R Z4897 u14 14) u78 78)⟩,⟨(R u4 Z557 4),Z1976,(R u57 Z3013 57),Z5582⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z2290 u106 106),Z3589,Z6218⟩,⟨Z1329,Z2663,(R (R (R (R Z4739 u14 14) u15 15) u78 78) u79 79),(R (R Z6698 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z1789 u3 3),(R Z2883 u64 64),(R (R Z4950 u15 15) u79 79)⟩,⟨(R u109 Z644 109),Z2052,Z3098,Z5805⟩,⟨(R u86 Z1124 86),Z2388,Z3756,Z6358⟩,⟨(R u27 Z1404 27),Z2714,(R (R Z4783 u14 14) u78 78),(R (R Z7729 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R u68 Z1851 68),(R u121 Z2934 121),(R (R Z5042 u15 15) u79 79)⟩,⟨(R u86 Z901 86),(R u121 (R u109 Z2126 109) 121),(R (R Z3205 u125 125) u128 128),Z5970⟩,⟨(R Z1207 u32 32),(R (R Z2477 u47 47) u64 64),Z3826,Z6470⟩,⟨(R u96 Z1527 96),(R u117 Z2741 117),(R (R Z4840 u14 14) u78 78),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z1635 96),(R u117 Z2785 117),(R (R Z4875 u14 14) u78 78)⟩,⟨Z436,Z1945,(R u121 Z2974 121),Z5406⟩,⟨(R u68 Z999 68),Z2239,Z3380,Z6122⟩,⟨(R u121 Z1280 121),Z2582,Z3877,Z6654⟩⟩,⟨⟨(R u65 Z202 65),(R u65 Z1694 65),(R u117 Z2834 117),(R (R Z4901 u14 14) u78 78)⟩,⟨(R u4 Z564 4),(R u111 Z2008 111),(R u121 Z3027 121),Z5689⟩,⟨(R u117 Z1064 117),(R u111 (R u109 Z2322 109) 111),Z3613,Z6274⟩,⟨Z1336,Z2668,(R (R (R (R Z4745 u14 14) u15 15) u78 78) u79 79),(R (R Z7033 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),(R Z1815 u67 67),Z2908,(R (R Z4975 u15 15) u79 79)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z2072,Z3102,Z5816⟩,⟨(R u86 Z1128 86),(R u111 (R u109 Z2430 109) 111),Z3762,Z6394⟩,⟨(R u96 Z1438 96),Z2718,(R (R Z4790 u14 14) u78 78),(R (R Z7814 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R u68 Z1859 68),(R u121 Z2942 121),(R (R Z5047 u15 15) u79 79)⟩,⟨Z917,(R u42 Z2140 42),Z3211,Z5990⟩,⟨(R u86 Z1212 86),(R u111 Z2485 111),Z3830,Z6494⟩,⟨(R u86 Z1535 86),(R u117 Z2747 117),(R (R Z4845 u14 14) u78 78),(R u86 Z1535 86)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u96 Z1643 96),(R u117 (R u86 Z2789 86) 117),(R (R Z4889 u14 14) u78 78)⟩,⟨(R (R Z490 u66 66) u106 106),Z1965,(R u121 Z2981 121),Z5414⟩,⟨(R u68 Z1008 68),Z2248,Z3430,Z6146⟩,⟨Z1299,Z2608,Z3882,(R (R Z6670 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z1744,(R u117 Z2844 117),(R (R Z4926 u15 15) u79 79)⟩,⟨(R u68 Z581 68),(R u111 Z2021 111),Z3052,Z5697⟩,⟨(R u86 Z1105 86),Z2348,Z3677,Z6306⟩,⟨(R u27 Z1344 27),Z2694,(R (R (R (R Z4749 u14 14) u15 15) u78 78) u79 79),(R (R Z7478 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z339 4),(R u4 Z1828 4),(R u57 Z2920 57),(R (R Z5008 u15 15) u79 79)⟩,⟨(R (R Z806 u78 78) u79 79),Z2078,(R u57 (R u53 Z3116 53) 57),Z5859⟩,⟨Z1161,(R u111 (R u109 Z2439 109) 111),Z3780,Z6418⟩,⟨Z1450,(R u53 Z2726 53),(R (R Z4796 u14 14) u78 78),(R (R Z7839 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R u68 Z1864 68),Z2946,(R (R Z5053 u15 15) u79 79)⟩,⟨(R (R Z967 u67 67) u91 91),(R u42 Z2151 42),(R (R Z3235 u47 47) u64 64),Z6006⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2493,Z3839,Z6526⟩,⟨(R u86 Z1544 86),Z2753,(R (R Z4850 u14 14) u78 78),(R u86 Z1544 86)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u96 Z1653 96),(R u53 Z2810 53),(R (R Z4893 u14 14) u78 78)⟩,⟨Z546,Z1972,(R u57 (R u27 Z3003 27) 57),Z5540⟩,⟨(R u68 Z1015 68),Z2278,Z3493,Z6174⟩,⟨Z1311,Z2635,Z3886,(R (R Z6685 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z1763 u66 66) u106 106),Z2859,(R (R Z4935 u15 15) u79 79)⟩,⟨(R u68 Z589 68),Z2033,(R Z3075 u64 64),Z5703⟩,⟨(R u86 Z1116 86),(R u42 Z2365 42),Z3710,Z6342⟩,⟨(R u27 Z1363 27),Z2707,(R (R Z4777 u14 14) u78 78),(R (R Z7626 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),(R u4 Z1836 4),(R u57 Z2929 57),(R (R Z5028 u15 15) u79 79)⟩,⟨(R u65 Z849 65),Z2082,(R Z3180 u64 64),Z5954⟩,⟨Z1178,Z2467,Z3801,Z6442⟩,⟨(R Z1495 u125 125),(R u53 Z2736 53),(R (R Z4819 u14 14) u78 78),(R Z1495 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R u117 Z1903 117),(R u57 Z2950 57),Z5359⟩,⟨(R u4 Z976 4),(R u42 Z2160 42),Z3337,Z6042⟩,⟨Z1235,(R u57 (R u53 Z2512 53) 57),Z3859,Z6578⟩,⟨Z1568,(R u53 Z2758 53),(R (R Z4855 u14 14) u78 78),Z1568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z1605 u79 79) u91 91),(R u117 Z2782 117),(R (R Z4872 u14 14) u78 78)⟩,⟨(R u65 Z422 65),Z1935,(R u57 Z2955 57),Z5388⟩,⟨(R u4 Z987 4),(R Z2210 u47 47),Z3357,Z6110⟩,⟨(R u121 Z1270 121),(R u121 (R u117 Z2551 117) 121),Z3874,Z6634⟩⟩,⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R u96 Z1658 96) u128 128),(R u53 Z2821 53),(R (R Z4898 u14 14) u78 78)⟩,⟨(R u4 Z560 4),Z1977,(R u57 (R u27 Z3014 27) 57),Z5675⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z2291 u106 106),Z3591,(R (R Z6230 u64 64) u128 128)⟩,⟨Z1330,Z2665,(R (R (R (R Z4740 u14 14) u15 15) u78 78) u79 79),(R (R Z6710 u64 64) u128 128)⟩⟩,⟨⟨Z281,Z1808,Z2904,(R (R Z4968 u15 15) u79 79)⟩,⟨(R u109 Z645 109),Z2067,(R Z3099 u128 128),Z5806⟩,⟨(R u86 Z1125 86),(R (R Z2400 u78 78) u106 106),Z3758,Z6362⟩,⟨(R u96 Z1431 96),Z2715,(R (R Z4785 u14 14) u78 78),(R (R Z7790 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R u68 Z1853 68),(R u121 Z2936 121),(R (R Z5043 u15 15) u79 79)⟩,⟨(R u86 Z903 86),(R u121 (R u109 Z2128 109) 121),(R (R Z3206 u125 125) u128 128),Z5974⟩,⟨(R (R Z1208 u22 22) u32 32),(R u111 Z2481 111),Z3827,Z6474⟩,⟨(R u96 (R u86 Z1528 86) 96),(R u117 Z2742 117),(R (R Z4842 u14 14) u78 78),(R u96 (R u86 Z1528 86) 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u96 Z1637 96),(R u117 (R u86 Z2786 86) 117),(R (R Z4883 u14 14) u78 78)⟩,⟨Z440,Z1954,(R u121 Z2976 121),Z5407⟩,⟨(R u68 Z1002 68),Z2242,Z3384,Z6126⟩,⟨(R Z1282 u91 91),Z2585,Z3878,Z6658⟩⟩,⟨⟨(R u65 Z206 65),(R u65 Z1698 65),(R u117 Z2835 117),(R (R Z4902 u14 14) u78 78)⟩,⟨(R u4 Z566 4),Z2010,(R u121 Z3028 121),Z5693⟩,⟨(R u117 Z1067 117),(R u111 (R u109 Z2325 109) 111),Z3620,(R (R Z6290 u64 64) u128 128)⟩,⟨Z1337,Z2671,(R (R (R (R Z4746 u14 14) u15 15) u78 78) u79 79),(R (R Z7166 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),(R Z1817 u67 67),(R Z2909 u128 128),(R (R Z4977 u15 15) u79 79)⟩,⟨(R (R Z784 u14 14) u32 32),Z2073,(R Z3103 u128 128),Z5839⟩,⟨Z1135,(R u111 Z2432 111),Z3763,(R (R Z6398 u64 64) u128 128)⟩,⟨(R u96 Z1439 96),(R u53 Z2721 53),(R (R Z4792 u14 14) u78 78),(R (R Z7822 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R u68 Z1860 68),(R u121 Z2943 121),(R (R Z5049 u15 15) u79 79)⟩,⟨(R u27 Z935 27),(R u42 Z2143 42),(R (R Z3232 u47 47) u64 64),Z5994⟩,⟨(R u96 Z1217 96),(R u111 Z2487 111),Z3833,Z6498⟩,⟨(R u96 (R u86 Z1537 86) 96),(R u117 Z2748 117),(R (R Z4846 u14 14) u78 78),(R u96 (R u86 Z1537 86) 96)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u96 Z1644 96),Z2806,(R (R Z4890 u14 14) u78 78)⟩,⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z1966,(R u57 Z3000 57),Z5417⟩,⟨(R u68 Z1010 68),(R u42 Z2254 42),Z3470,Z6150⟩,⟨Z1300,Z2611,Z3883,Z6673⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z1760 u66 66) u106 106),(R u117 Z2845 117),(R (R Z4928 u15 15) u79 79)⟩,⟨(R u68 Z583 68),Z2026,Z3072,Z5698⟩,⟨(R u86 Z1113 86),(R u42 Z2359 42),Z3696,Z6322⟩,⟨(R u27 Z1347 27),Z2697,(R (R (R (R Z4750 u14 14) u15 15) u78 78) u79 79),(R (R Z7482 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R u4 Z1831 4),(R u57 Z2921 57),(R (R Z5010 u15 15) u79 79)⟩,⟨(R u1 Z814 1),Z2079,(R u57 (R u53 Z3123 53) 57),Z5862⟩,⟨Z1163,(R u111 (R u109 Z2441 109) 111),Z3782,Z6422⟩,⟨Z1469,(R u53 Z2729 53),(R (R Z4797 u14 14) u78 78),(R (R Z7842 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z379 68),Z1871,(R u57 Z2947 57),(R (R Z5056 u15 15) u79 79)⟩,⟨(R (R Z968 u67 67) u91 91),(R u42 Z2154 42),(R u111 Z3257 111),Z6010⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2495,Z3840,(R (R Z6530 u64 64) u128 128)⟩,⟨Z1553,(R u53 Z2754 53),(R (R Z4852 u14 14) u78 78),Z1553⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R u96 Z1654 96) u128 128),(R u53 Z2817 53),(R (R Z4894 u14 14) u78 78)⟩,⟨(R u4 Z548 4),Z1973,(R u57 Z3010 57),Z5555⟩,⟨(R u68 Z1016 68),Z2285,Z3550,Z6190⟩,⟨Z1316,Z2639,(R (R (R (R Z4734 u14 14) u15 15) u78 78) u79 79),(R (R Z6686 u64 64) u128 128)⟩⟩,⟨⟨(R (R (R Z254 u2 2) u14 14) u22 22),(R (R Z1764 u66 66) u106 106),Z2878,(R (R Z4938 u15 15) u79 79)⟩,⟨(R u68 Z590 68),Z2038,(R Z3078 u64 64),Z5704⟩,⟨(R u86 Z1118 86),(R u109 Z2376 109),Z3713,(R (R Z6345 u64 64) u128 128)⟩,⟨Z1394,Z2709,(R (R Z4778 u14 14) u78 78),(R (R Z7629 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R u4 Z1837 4),(R u121 Z2930 121),(R (R Z5038 u15 15) u79 79)⟩,⟨Z864,Z2083,(R Z3181 u64 64),Z5958⟩,⟨Z1179,Z2469,Z3806,(R (R Z6446 u64 64) u128 128)⟩,⟨(R Z1498 u125 125),(R u117 Z2737 117),(R (R Z4820 u14 14) u78 78),(R Z1498 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R u117 (R u109 Z1905 109) 117),(R u57 Z2951 57),Z5361⟩,⟨(R u4 Z978 4),(R u42 Z2161 42),Z3341,Z6054⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u57 (R u53 Z2518 53) 57),Z3860,(R (R Z6597 u64 64) u128 128)⟩,⟨(R u27 Z1571 27),(R u53 Z2759 53),(R (R Z4857 u14 14) u78 78),(R u27 Z1571 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u96 Z1633 96),(R u117 (R u86 Z2783 86) 117),(R (R Z4873 u14 14) u78 78)⟩,⟨(R u65 Z424 65),Z1939,(R u57 (R u42 Z2956 42) 57),Z5403⟩,⟨(R u4 Z989 4),(R Z2212 u47 47),Z3373,Z6114⟩,⟨(R u121 Z1271 121),Z2576,Z3875,Z6646⟩⟩,⟨⟨(R u1 Z176 1),(R u1 Z1663 1),(R u53 Z2822 53),(R (R Z4899 u14 14) u78 78)⟩,⟨(R u4 Z561 4),Z1984,(R u57 (R u27 Z3015 27) 57),Z5678⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z2292 u106 106),Z3593,Z6234⟩,⟨Z1331,Z2666,(R (R (R (R Z4742 u14 14) u15 15) u78 78) u79 79),(R (R Z6945 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z303 u3 3) u15 15),(R Z1813 u67 67),(R Z2906 u128 128),(R (R Z4970 u15 15) u79 79)⟩,⟨(R (R Z646 u78 78) u79 79),Z2068,(R Z3100 u128 128),Z5812⟩,⟨(R u86 Z1126 86),(R u111 (R u109 Z2428 109) 111),Z3759,Z6378⟩,⟨(R u96 Z1432 96),Z2716,(R (R Z4787 u14 14) u78 78),(R (R Z7793 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R u68 Z1854 68),(R u121 Z2937 121),(R (R Z5044 u15 15) u79 79)⟩,⟨(R u86 Z908 86),(R u42 Z2137 42),(R (R Z3208 u125 125) u128 128),Z5978⟩,⟨(R u96 (R u86 Z1210 86) 96),(R u111 Z2482 111),Z3828,Z6486⟩,⟨(R u96 Z1530 96),(R u117 Z2744 117),(R (R Z4843 u14 14) u78 78),(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u96 Z1638 96),(R u117 Z2787 117),(R (R Z4887 u14 14) u78 78)⟩,⟨(R (R Z461 u2 2) u14 14),Z1961,(R u121 Z2977 121),Z5408⟩,⟨(R u68 Z1004 68),(R u42 Z2243 42),Z3413,Z6130⟩,⟨Z1288,Z2602,Z3880,Z6666⟩⟩,⟨⟨(R u65 Z207 65),Z1712,(R u117 Z2836 117),(R (R Z4903 u14 14) u78 78)⟩,⟨(R u68 Z574 68),(R u111 Z2012 111),(R u121 Z3036 121),Z5694⟩,⟨(R u117 Z1069 117),(R u111 (R u109 Z2334 109) 111),Z3651,Z6298⟩,⟨Z1339,Z2677,(R (R (R (R Z4747 u14 14) u15 15) u78 78) u79 79),(R (R Z7169 u64 64) u128 128)⟩⟩,⟨⟨Z334,(R u4 Z1822 4),(R Z2910 u128 128),(R (R Z5000 u15 15) u79 79)⟩,⟨(R u96 Z803 96),Z2076,(R Z3104 u128 128),Z5855⟩,⟨Z1156,(R u111 Z2435 111),Z3775,Z6402⟩,⟨(R Z1444 u91 91),(R u53 Z2722 53),(R (R Z4793 u14 14) u78 78),(R (R Z7832 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R u68 Z1862 68),(R u121 Z2944 121),(R (R Z5051 u15 15) u79 79)⟩,⟨(R (R Z964 u67 67) u91 91),(R u42 Z2147 42),(R Z3233 u64 64),Z5998⟩,⟨(R u96 (R u86 Z1219 86) 96),(R u111 Z2489 111),Z3835,Z6510⟩,⟨(R u96 Z1539 96),(R u117 Z2751 117),(R (R Z4847 u14 14) u78 78),(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R u96 Z1646 96),(R u53 Z2808 53),(R (R Z4891 u14 14) u78 78)⟩,⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z1968,(R u57 Z3001 57),Z5523⟩,⟨(R u68 Z1012 68),Z2274,Z3471,Z6162⟩,⟨Z1302,Z2623,Z3884,Z6674⟩⟩,⟨⟨Z225,(R Z1761 u66 66),(R u117 Z2847 117),(R (R Z4932 u15 15) u79 79)⟩,⟨(R u68 Z586 68),Z2030,(R Z3073 u64 64),Z5699⟩,⟨(R u86 Z1114 86),(R u42 Z2360 42),Z3707,Z6326⟩,⟨(R u27 Z1349 27),Z2703,(R (R Z4768 u14 14) u78 78),(R (R Z7485 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),(R u4 Z1833 4),(R u57 Z2926 57),(R (R Z5025 u15 15) u79 79)⟩,⟨(R u65 Z840 65),Z2080,Z3158,Z5864⟩,⟨Z1176,Z2454,Z3787,Z6426⟩,⟨Z1473,(R u53 Z2732 53),(R (R Z4798 u14 14) u78 78),(R (R Z7845 u64 64) u128 128)⟩⟩,⟨⟨Z387,(R u53 Z1874 53),(R u57 Z2948 57),Z5283⟩,⟨Z970,(R u42 Z2157 42),(R (R Z3259 u125 125) u128 128),Z6022⟩,⟨(R u96 Z1226 96),Z2498,Z3854,Z6546⟩,⟨(R u27 Z1564 27),(R u53 Z2755 53),(R (R Z4853 u14 14) u78 78),(R u27 Z1564 27)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R u96 Z1655 96) u128 128),(R u53 Z2818 53),(R (R Z4895 u14 14) u78 78)⟩,⟨(R u4 Z551 4),Z1974,(R u57 Z3011 57),Z5557⟩,⟨Z1023,Z2287,Z3566,Z6210⟩,⟨Z1325,Z2660,(R (R (R (R Z4735 u14 14) u15 15) u78 78) u79 79),Z6694⟩⟩,⟨⟨(R u86 Z264 86),Z1765,(R Z2880 u64 64),(R (R Z4943 u15 15) u79 79)⟩,⟨(R u68 Z592 68),Z2040,Z3086,Z5802⟩,⟨(R u86 Z1119 86),(R u109 Z2377 109),Z3718,(R (R Z6346 u64 64) u128 128)⟩,⟨(R u27 Z1398 27),Z2710,(R (R Z4781 u14 14) u78 78),(R (R Z7684 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R u4 Z1838 4),(R u121 Z2932 121),(R (R Z5039 u15 15) u79 79)⟩,⟨(R (R Z885 u2 2) u22 22),(R u57 (R u42 Z2086 42) 57),Z3183,Z5962⟩,⟨Z1180,Z2472,Z3808,Z6450⟩,⟨Z1500,(R u117 Z2738 117),(R (R Z4825 u14 14) u78 78),Z1500⟩⟩,⟨⟨(R u65 Z415 65),(R u117 (R u109 Z1914 109) 117),(R u57 (R u42 Z2952 42) 57),Z5384⟩,⟨(R u4 Z980 4),(R u42 Z2162 42),Z3352,Z6078⟩,⟨(R u57 Z1242 57),(R u121 (R u117 Z2538 117) 121),Z3861,(R (R Z6598 u64 64) u128 128)⟩,⟨(R u96 Z1581 96),(R u53 Z2761 53),(R (R Z4858 u14 14) u78 78),(R u96 Z1581 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13855 ok13855)
