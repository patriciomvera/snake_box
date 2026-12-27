import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s20453 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94566926385196) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 117656200806486) (lf 12013838499) (lf 12013838499)) (lf 5436416069) (lf 13577312605488510795824)) (node (node (lf 1812062219) (lf 10604232734) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 8191201122429109239820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14430150867) (lf 3227913)) (node (node (lf 14161207443) (lf 12483280954) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 7010501419716539875348) (lf 134702591025317) (lf 134702591025317)) (lf 119311441764505) (lf 3342661)) (node (node (lf 837756402512576650) (lf 86869874933790) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705583) (lf 6493992592248802672672) (lf 69823216705583) (lf 69823216705583)) (lf 1099008066820260036) (lf 3506559))) (node (node (node (lf 1204363) (lf 8926396470) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1130507970141470742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13893198019) (lf 1728691)) (node (node (lf 79174300680324) (lf 11677384750) (lf 79174300680324) (lf 79174300680324)) (node (lf 91277957943850287122169894) (lf 7305586271203111387150) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 48933972254741) (lf 3293461)) (node (node (lf 47832447049751) (lf 13825343566) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 6493974572352735019030) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 9224371956382669815962) (lf 3408215)) (node (node (lf 17044242358287) (lf 8486529181489698734110) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 7969822190140798730272) (lf 1564833) (lf 1564833)) (lf 7584145481) (lf 12080021511))) (node (node (node (lf 122887) (lf 1035944471454072916) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 972881979761164350) (lf 3825541157) (lf 3825541157)) (lf 52232104501263) (lf 8523817079)) (node (node (lf 7600842271574514024582) (lf 113261777895476) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450033) (lf 7305631307199385174030) (lf 1450033) (lf 1450033)) (lf 52232775720983) (lf 3260709)) (node (node (lf 5972893719) (lf 14362312790) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 7969786155846221561878) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 69825364353055) (lf 3359083)) (node (node (lf 88521357582479) (lf 95665565122606) (lf 88521357582479) (lf 88521357582479)) (node (lf 8338874188302428700867) (lf 8191210142822503530532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941707) (lf 14228185172))) (node (node (node (lf 1384583) (lf 9060728956) (lf 1384583) (lf 1384583)) (node (lf 3959775267) (lf 5903651734897633214476) (lf 3959775267) (lf 3959775267)) (lf 8781650092016033906830) (lf 2056379)) (node (node (lf 14026940559) (lf 15301640246) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 7674674275065304383502) (lf 12148170915) (lf 12148170915)) (lf 135804116066455) (lf 3227961)) (node (node (lf 14564139161) (lf 15436071014) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 6936696432321592819738) (lf 33539064504365) (lf 33539064504365)) (lf 1777873) (lf 3408249)) (node (node (lf 8191210140077751713934) (lf 125352379449420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 7674737344151785357360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389501005) (lf 1089660)))) (node (node (node (node (lf 548871) (lf 837768495663366196) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 119855224160346) (lf 29140078370853) (lf 29140078370853)) (lf 663625) (lf 974947)) (node (node (lf 13624254603) (lf 102266124582956) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 5682263785514463297550) (lf 130304007577765) (lf 130304007577765)) (lf 14698602707) (lf 3195149)) (node (node (lf 1220629) (lf 14630469708) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 7010609506107596963860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14564368537) (lf 3260743)) (node (node (lf 981886983751221386) (lf 927828393113272350) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216672799) (lf 6494001599448057430048) (lf 69823216672799) (lf 69823216672799)) (lf 9003074083391570215076) (lf 10604290078))) (node (node (node (lf 1597587) (lf 963872583764852794) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1130525562596212762) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14698504331) (lf 8121131109)) (node (node (lf 43432789811215) (lf 116559910174766) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510351) (lf 5903651735997144842254) (lf 97318524510351) (lf 97318524510351)) (lf 119311307530389) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 117661971955796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279136281) (lf 7231844335302459260950) (lf 66524279136281) (lf 66524279136281)) (lf 8389304397) (lf 3211609)) (node (node (lf 52228882915343) (lf 86869741010974) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 7674701306558673305632) (lf 1548449) (lf 1548449)) (lf 8121098281) (lf 442375))) (node (node (node (lf 1171591) (lf 1026940570734198874) (lf 1171591) (lf 1171591)) (node (lf 466985) (lf 5534662810227242549260) (lf 466985) (lf 466985)) (lf 114912858300559) (lf 8523800663)) (node (node (lf 3288473615) (lf 125356405981236) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914660876304) (lf 6493992582353198022670) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 103367511432038939215151126) (lf 3309863)) (node (node (lf 3825475609) (lf 14630649946) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559987) (lf 7969822184643240591382) (lf 105016045559987) (lf 105016045559987)) (lf 14967038159) (lf 3375473)) (node (node (lf 122606352326799) (lf 954862085371232308) (lf 122606352326799) (lf 122606352326799)) (node (lf 97926681115941660810297348) (lf 6936804530807277813808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1859787) (lf 14630821978))) (node (node (node (lf 1384581) (lf 10603642910) (lf 1384581) (lf 1384581)) (node (lf 12550774955) (lf 6789122472035066576908) (lf 12550774955) (lf 12550774955)) (lf 44535523155985) (lf 14093884496544902529086)) (node (node (lf 14027071633) (lf 1015862) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 7674701296663068655630) (lf 1482805) (lf 1482805)) (lf 9076770979996205891734) (lf 3391803)) (node (node (lf 32437673615371) (lf 1015928) (lf 32437673615371) (lf 32437673615371)) (node (lf 1423171021246464044) (lf 8191075029336124031002) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 827491) (lf 3219847)) (node (node (lf 158331889238040) (lf 8043744299713359953998) (lf 158331889238040) (lf 158331889238040)) (node (lf 127008023060679) (lf 7010609525898806263864) (lf 127008023060679) (lf 127008023060679)) (lf 15906668716) (lf 1032199)))) (node (node (node (node (lf 548899) (lf 981883683739484212) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 125352648048740) (lf 125905692565667) (lf 125905692565667)) (lf 14564270279) (lf 2023669)) (node (node (lf 11476885643) (lf 117659287601196) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 5682272792713718054926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14698569875) (lf 3162383)) (node (node (lf 117108257235091) (lf 983116) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930791) (lf 6493947550754970746902) (lf 34638441930791) (lf 34638441930791)) (lf 6107586587) (lf 3457359)) (node (node (lf 34636831121435) (lf 8043744273325080887326) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819226783) (lf 6789194540624220913696) (lf 12819226783) (lf 12819226783)) (lf 1108016365720846534) (lf 11543814188))) (node (node (node (lf 172037) (lf 125353251864652) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 1130525562998865952) (lf 127005338427555) (lf 127005338427555)) (lf 5436448781) (lf 8389566549)) (node (node (lf 113810124972175) (lf 126455514972206) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105872015) (lf 7305604285601620901902) (lf 105015105872015) (lf 105015105872015)) (lf 1098997070630109380) (lf 3195163)) (node (node (lf 711652314142883974) (lf 14227996756) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11511308765289750265880) (lf 8191075027137100775446) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 69825364451415) (lf 3391835)) (node (node (lf 52231030431767) (lf 94566322110508) (lf 52231030431767) (lf 52231030431767)) (node (lf 1450145) (lf 8191291205416773091360) (lf 1450145) (lf 1450145)) (lf 909411) (lf 12482723847))) (node (node (node (lf 204817) (lf 119855693922394) (lf 204817) (lf 204817)) (node (lf 11879653541) (lf 7674485122781442850828) (lf 11879653541) (lf 11879653541)) (lf 122609573945487) (lf 16577773782)) (node (node (lf 5435957261) (lf 12080611380) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 8191102044336818536462) (lf 11879686313) (lf 11879686313)) (lf 122610110881943) (lf 3359023)) (node (node (lf 10805780631) (lf 126459138850916) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276699) (lf 7231979443291280621590) (lf 105015911276699) (lf 105015911276699)) (lf 122610245099679) (lf 3482023)) (node (node (lf 105014032031887) (lf 1035926878664048692) (lf 105014032031887) (lf 105014032031887)) (node (lf 954873085387358340) (lf 7231970450385677025328) (lf 954873085387358340) (lf 954873085387358340)) (lf 9224444023323630321834) (lf 15301927012))) (node (node (node (lf 1646737) (lf 116558836432926) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 8191093036038052151308) (lf 12550758563) (lf 12550758563)) (lf 14027448521) (lf 3162371)) (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 8191327224318187470862) (lf 64325255864341) (lf 64325255864341)) (lf 48934106603593) (lf 3522875)) (node (node (lf 10404224882845061103626) (lf 783713204634501150) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 103916399665325) (lf 7674638252865355120666) (lf 103916399665325) (lf 103916399665325)) (lf 1876195) (lf 3441021)) (node (node (lf 10805829785) (lf 981897976786665550) (lf 10805829785) (lf 10805829785)) (node (lf 127008023109831) (lf 8191327249606954909756) (lf 127008023109831) (lf 127008023109831)) (lf 8523735143) (lf 981871589111578654)))) (node (node (node (node (lf 1335429) (lf 113258623778870) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 8456732784) (lf 125906229502117) (lf 125906229502117)) (lf 1663051) (lf 2023603)) (node (node (lf 9887652990688889487364) (lf 11543707692) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637904994343) (lf 6789077437138304417806) (lf 34637904994343) (lf 34637904994343)) (lf 5704933397) (lf 3408145)) (node (node (lf 954846693886673028) (lf 117661569302606) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 7305604289999667413014) (lf 34638307581975) (lf 34638307581975)) (lf 1126021967331868874) (lf 3260753)) (node (node (lf 52229017165847) (lf 8486484145493424947230) (lf 52229017165847) (lf 52229017165847)) (node (lf 1564861) (lf 7969786161343779700768) (lf 1564861) (lf 1564861)) (lf 9076870067985174806694) (lf 11677319175))) (node (node (node (lf 1220741) (lf 113258758275150) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 1130506872374657072) (lf 2751782949) (lf 2751782949)) (lf 44535523139599) (lf 16443547861)) (node (node (lf 6420178585566483398790) (lf 11677974574) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 6789122473134578204686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1098997070629994644) (lf 3211553)) (node (node (lf 963857191810515078) (lf 119861129461846) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716906541208) (lf 6789194535126662774806) (lf 101716906541208) (lf 101716906541208)) (lf 69825364451359) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 981879285088993324) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13356277955) (lf 8191147092427720228900) (lf 13356277955) (lf 13356277955)) (lf 614443) (lf 13825064965))) (node (node (node (lf 598057) (lf 9060712560) (lf 598057) (lf 598057)) (node (lf 1400875) (lf 5903633720499123699724) (lf 1400875) (lf 1400875)) (lf 8191291231262545068174) (lf 1040507)) (node (node (lf 82209907429036952849072140) (lf 13825065014) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3691421747) (lf 7674638246268285353998) (lf 3691421747) (lf 3691421747)) (lf 118211661586583) (lf 3309873)) (node (node (lf 12416393365) (lf 15301853284) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 8191237156723686408214) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14967054497) (lf 3506547)) (node (node (lf 8191075032088930599054) (lf 8456699958) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 47834058006599) (lf 8191201142220318539824) (lf 47834058006599) (lf 47834058006599)) (lf 7584194605) (lf 1089656))) (node (node (node (lf 7379454317793767374980) (lf 126454441230366) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 7674638245168773726220) (lf 33538393350181) (lf 33538393350181)) (lf 5839167571) (lf 3514795)) (node (node (lf 12013707411) (lf 126456320278586) (lf 12013707411) (lf 12013707411)) (node (lf 93091568007182266614972436) (lf 5903651739295679725588) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 103972048106303450790821912) (lf 3547567)) (node (node (lf 120407194820747) (lf 954849988058906654) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638576148527) (lf 7010609509406131847194) (lf 34638576148527) (lf 34638576148527)) (lf 1876069) (lf 3383707)) (node (node (lf 2617548835) (lf 981902374027870294) (lf 2617548835) (lf 2617548835)) (lf 1646665) (lf 16040911055) (lf 94566925910060))))) (node (node (node (node (node (lf 548869) (lf 94566926483500) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 117656200904790) (lf 11476983971) (lf 11476983971)) (lf 5973286981) (lf 974965)) (node (node (lf 9597722763) (lf 95669054717996) (lf 9597722763) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 8191210129628363997196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 14698586323) (lf 3260681)) (node (node (lf 12013756563) (lf 13825065036) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 6936768486617095995412) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14564384969) (lf 3162439)) (node (node (lf 981871590588432522) (lf 7896134291938117009438) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705567) (lf 6789140497428692369440) (lf 69823216705567) (lf 69823216705567)) (lf 1099008066820260004) (lf 3539327))) (node (node (node (lf 1335435) (lf 102263507484730) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 972859989528608790) (lf 1368103) (lf 1368103)) (lf 14698537163) (lf 9224480056518695862450)) (node (node (lf 94567463469188) (lf 102266258800686) (lf 94567463469188) (lf 94567463469188)) (node (lf 91277957880799342247591950) (lf 7674521152677973508110) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 5704818709) (lf 3326229)) (node (node (lf 84022336846697872777953286) (lf 13825409102) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515577) (lf 6789122477532624715798) (lf 1515577) (lf 1515577)) (lf 6107603021) (lf 3424599)) (node (node (lf 34636696870935) (lf 1026907584512950302) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685090977) (lf 8191183119025716002848) (lf 12685090977) (lf 12685090977)) (lf 8121098341) (lf 12080701492))) (node (node (node (lf 188423) (lf 116557158940756) (lf 188423) (lf 188423)) (node (lf 335909) (lf 999903577525436478) (lf 335909) (lf 335909)) (lf 100949364644900102929465414) (lf 8121147479)) (node (node (lf 1187857) (lf 116560312827956) (lf 1187857) (lf 1187857)) (node (lf 62125695688749) (lf 7674566188674247294990) (lf 62125695688749) (lf 62125695688749)) (lf 48934106488855) (lf 3309861)) (node (node (lf 2214797333) (lf 14362329174) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 8191147084731138834454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967070935) (lf 3391851)) (node (node (lf 105014166282391) (lf 1026916380874407982) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 6936768496512700645414) (lf 1613893) (lf 1613893)) (lf 1941675) (lf 14362001413))) (node (node (node (lf 1646727) (lf 94568603549726) (lf 1646727) (lf 1646727)) (node (lf 3959775243) (lf 8191048000041778364428) (lf 3959775243) (lf 3959775243)) (lf 1712209) (lf 8389566525)) (node (node (lf 10805715085) (lf 15435874358) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 8191183109130111352846) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061571270) (lf 3277113)) (node (node (lf 7969822190145161576596) (lf 983152) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860085) (lf 7010483408616565243930) (lf 68723570860085) (lf 68723570860085)) (lf 1777825) (lf 3424633)) (node (node (lf 1318945) (lf 126451891093580) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 7969885249331675054128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389500973) (lf 1015815)))) (node (node (node (node (lf 155659) (lf 98964972601396) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 1035953266674679908) (lf 55528894341157) (lf 55528894341157)) (lf 729161) (lf 974899)) (node (node (lf 10403045515) (lf 11543347244) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 5903624714399380570126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14430134467) (lf 3244301)) (node (node (lf 10182836929063844724740) (lf 15301640268) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 8191210134026410508308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 977398781112287384) (lf 3293511)) (node (node (lf 1302559) (lf 8043735266125826129950) (lf 1302559) (lf 1302559)) (node (lf 69823216607263) (lf 6789149504627947126816) (lf 69823216607263) (lf 69823216607263)) (lf 1892455) (lf 10603446279))) (node (node (node (lf 1597603) (lf 981886982274367546) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 792721501991600160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5436448843) (lf 8121131093)) (node (node (lf 43433863667727) (lf 117659421818926) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155279) (lf 6493947546356924235790) (lf 105015240155279) (lf 105015240155279)) (lf 134704738771141) (lf 3277079)) (node (node (lf 118207768879251) (lf 119860995244116) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279119897) (lf 7305631311597431685142) (lf 66524279119897) (lf 66524279119897)) (lf 191323345469524) (lf 3227993)) (node (node (lf 52231030431771) (lf 86869875228702) (lf 52231030431771) (lf 52231030431771)) (node (lf 12416589985) (lf 7969849211738563002400) (lf 12416589985) (lf 12416589985)) (lf 13282196221107966115880) (lf 1105974))) (node (node (node (lf 1237127) (lf 119855693824090) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 5903597691702104670220) (lf 11342766245) (lf 11342766245)) (lf 122609573945543) (lf 8523800631)) (node (node (lf 5435957263) (lf 126455917625396) (lf 5435957263) (lf 5435957263)) (node (lf 11879702701) (lf 7010501416418004992014) (lf 11879702701) (lf 11879702701)) (lf 103367511432038939215052822) (lf 3326247)) (node (node (lf 5972959257) (lf 14630715482) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559979) (lf 8191183113528157863958) (lf 105016045559979) (lf 105016045559979)) (lf 14967038111) (lf 3408241)) (node (node (lf 87421577519247) (lf 963869283820683316) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115943860034904068) (lf 7010591507102250238000) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1859755) (lf 14630838362))) (node (node (node (lf 1646725) (lf 102265185058846) (lf 1646725) (lf 1646725)) (node (lf 11611234443) (lf 7010483400919983849484) (lf 11611234443) (lf 11611234443)) (lf 62127843418185) (lf 14093884496544902398014)) (node (node (lf 14027202705) (lf 1032246) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 8191210130727875624974) (lf 33538930286629) (lf 33538930286629)) (lf 9076798002144061472918) (lf 3440955)) (node (node (lf 50031738740763) (lf 1032312) (lf 50031738740763) (lf 50031738740763)) (node (lf 1423205656064065580) (lf 8191093043734633545754) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 843875) (lf 3375485)) (node (node (lf 158331889238032) (lf 963883577471844430) (lf 158331889238032) (lf 158331889238032)) (node (lf 118211393151171) (lf 8191210153817619808312) (lf 118211393151171) (lf 118211393151171)) (lf 8523751535) (lf 1106046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026919680013271092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 126452159610982) (lf 125906229436579) (lf 125906229436579)) (lf 14027399365) (lf 2007251)) (node (node (lf 13624369291) (lf 119858310889516) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 5903633721598635327502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1744981) (lf 3211535)) (node (node (lf 117110136283283) (lf 1015884) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930775) (lf 6789095455934860443670) (lf 34638441930775) (lf 34638441930775)) (lf 52232909905947) (lf 3490127)) (node (node (lf 52229017165851) (lf 963857189192777758) (lf 52229017165851) (lf 52229017165851)) (node (lf 105015911243935) (lf 6936768493214165762080) (lf 105015911243935) (lf 105015911243935)) (lf 1108016365720846502) (lf 11543830572))) (node (node (node (lf 303109) (lf 8926396492) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 846773493613166640) (lf 783718705347707014) (lf 783718705347707014)) (lf 5167947789) (lf 8389566517)) (node (node (lf 96217938911371) (lf 11677859886) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458745999) (lf 7674539167076483022862) (lf 131404458745999) (lf 131404458745999)) (lf 972894631594852500) (lf 3490079)) (node (node (lf 7895918115861830975622) (lf 14228062292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511308765289616048152) (lf 7010501420816051503126) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 52232909938719) (lf 3490139)) (node (node (lf 52231030431759) (lf 927836089560449068) (lf 52231030431759) (lf 52231030431759)) (node (lf 855787295642878112) (lf 8191327234213792120864) (lf 855787295642878112) (lf 855787295642878112)) (lf 909387) (lf 12483354682))) (node (node (node (lf 335889) (lf 125353251962980) (lf 335889) (lf 335889)) (node (lf 12416524453) (lf 8190993956846249820172) (lf 12416524453) (lf 12416524453)) (lf 131405666967695) (lf 8120901689)) (node (node (lf 3288604689) (lf 12080627764) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 6789194530728616263694) (lf 11879686289) (lf 11879686289)) (lf 119311441649815) (lf 3457327)) (node (node (lf 12416393367) (lf 15301738596) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 7674701301061115166742) (lf 105015911211163) (lf 105015911211163)) (lf 122610245034143) (lf 3391859)) (node (node (lf 122606218076303) (lf 98964368916532) (lf 122606218076303) (lf 122606218076303)) (node (lf 1026930679425286276) (lf 7305757426680649449520) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194661) (lf 1089648))) (node (node (node (lf 1384601) (lf 117658348077086) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 6936768482219049484300) (lf 12550758539) (lf 12550758539)) (lf 14027448465) (lf 3195139)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 5903633724897170210836) (lf 33538661720085) (lf 33538661720085)) (lf 66526426882133) (lf 3277117)) (node (node (lf 102815008776339) (lf 810734802667208734) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058221) (lf 7969786158045244817434) (lf 12685058221) (lf 12685058221)) (lf 1892579) (lf 3473789)) (node (node (lf 10805829777) (lf 981897976920883278) (lf 10805829777) (lf 10805829777)) (node (lf 7896134315035445444742) (lf 8191291221909447508030) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735119) (lf 86870345089054)))) (node (node (node (node (lf 1138823) (lf 116557158711350) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 936825694951440396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5302231115) (lf 2056403)) (node (node (lf 9887797105876965343236) (lf 11543740460) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 6936651389728249266190) (lf 26941189316623) (lf 26941189316623)) (lf 46734814781461) (lf 3178773)) (node (node (lf 954862087049461892) (lf 119860592590926) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 7674539171474529533974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1126021967331868826) (lf 3342673)) (node (node (lf 34636831121423) (lf 981871587702292510) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819308705) (lf 8191147090228696973344) (lf 12819308705) (lf 12819308705)) (lf 7584145509) (lf 11678048302))) (node (node (node (lf 1351813) (lf 113258624122958) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 972874283179769904) (lf 3288670247) (lf 3288670247)) (lf 52232238784583) (lf 16443547829)) (node (node (lf 7600770206283894702214) (lf 12080037940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715651726) (lf 6936696425724523053070) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1761367) (lf 3244321)) (node (node (lf 1677910037) (lf 125358687682646) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 6936768487716607623190) (lf 1531963) (lf 1531963)) (lf 69825364418639) (lf 3457381)) (node (node (lf 88521357615255) (lf 1026915281362780204) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624713411) (lf 7010591500505180471332) (lf 13624713411) (lf 13624713411)) (lf 109412288176133264657432618) (lf 13825064967))) (node (node (node (lf 79791760605869320014184452) (lf 8322482181) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 6493929530858903093260) (lf 3154485291) (lf 3154485291)) (lf 8781587041621250719886) (lf 1007707)) (node (node (lf 9731956877) (lf 14227767350) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 7969786151448175050766) (lf 3959857203) (lf 3959857203)) (lf 135804653068487) (lf 3424565)) (node (node (lf 14563877013) (lf 15435956326) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 8191327228716233981974) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1827025) (lf 3539315)) (node (node (lf 8191210140627843104918) (lf 102262903865402) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47834057990211) (lf 7674701315354766327856) (lf 47834057990211) (lf 47834057990211)) (lf 8389501029) (lf 983047))) (node (node (node (lf 1138699) (lf 10604118046) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 7969786150348663422988) (lf 26941055082509) (lf 26941055082509)) (lf 6107603027) (lf 3383707)) (node (node (lf 14161191059) (lf 12483166266) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 8191048004439824875540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 12691900403601495359512) (lf 3178821)) (node (node (lf 120409073901723) (lf 981871586225782814) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148511) (lf 8191201130125690634266) (lf 34638576148511) (lf 34638576148511)) (lf 6778560549) (lf 3408255)) (node (node (lf 2886000675) (lf 981902374833176662) (lf 2886000675) (lf 2886000675)) (lf 5436416071) (lf 16040911023) (lf 837764097616855084))))) (node (node (node (node (node (lf 90119) (lf 95666438012974) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 119855089844314) (lf 1351717) (lf 1351717)) (lf 598085) (lf 958563)) (node (node (lf 10403029131) (lf 98967589650476) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 7674728317161321299980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14295916739) (lf 3293449)) (node (node (lf 14161240211) (lf 14227767372) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 7010555462912068419604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564384921) (lf 3211591)) (node (node (lf 981886983952621714) (lf 8043708244528061857822) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638307647519) (lf 7010501426313609642016) (lf 34638307647519) (lf 34638307647519)) (lf 1062975421309026468) (lf 1105925))) (node (node (node (lf 1597579) (lf 927843786745823290) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1130491477735243802) (lf 30239724216359) (lf 30239724216359)) (lf 13893197963) (lf 2007157)) (node (node (lf 94567664820356) (lf 11677564974) (lf 94567664820356) (lf 94567664820356)) (node (lf 91277957943850287122169870) (lf 7969669057857863204878) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 102762974708232082422267924) (lf 3162391)) (node (node (lf 84023517438318590189256710) (lf 13825441870) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279136309) (lf 6936696430122569564182) (lf 66524279136309) (lf 66524279136309)) (lf 8389353557) (lf 3490135)) (node (node (lf 52228882915351) (lf 1026907584781385758) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 7010609512704666730528) (lf 1548473) (lf 1548473)) (lf 7584129097) (lf 442373))) (node (node (node (lf 319495) (lf 1026938371710943318) (lf 319495) (lf 319495)) (node (lf 3825606697) (lf 1130525565012131902) (lf 3825606697) (lf 3825606697)) (lf 100949364644900102929465358) (lf 8121147447)) (node (node (lf 1140973581) (lf 117659824472116) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688745) (lf 7969714093854136991758) (lf 62125695688745) (lf 62125695688745)) (lf 52232641372183) (lf 3211559)) (node (node (lf 3825410069) (lf 125358956118106) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 7010591492808599076886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14967070927) (lf 3457387)) (node (node (lf 122606352326807) (lf 95665968316462) (lf 122606352326807) (lf 122606352326807)) (node (lf 55531042086981) (lf 8191147093527231856678) (lf 55531042086981) (lf 55531042086981)) (lf 1958091) (lf 14362001415))) (node (node (node (lf 1187973) (lf 95668115193886) (lf 1187973) (lf 1187973)) (node (lf 11745468587) (lf 6125039685380314759180) (lf 11745468587) (lf 11745468587)) (lf 44535523156041) (lf 14020088513050675347516)) (node (node (lf 11879456909) (lf 917558) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 7010609502809062080526) (lf 12550824099) (lf 12550824099)) (lf 8191327264458147414166) (lf 3309881)) (node (node (lf 1269787) (lf 1015920) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 7305631313796454940698) (lf 68723570860077) (lf 68723570860077)) (lf 1712289) (lf 3449251)) (node (node (lf 1297054836638023696) (lf 8322416716) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 98531217821735768226848774) (lf 7969930285327948841008) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7315497005) (lf 1106044)))) (node (node (node (node (lf 286731) (lf 927840488210939956) (lf 286731) (lf 286731)) (node (lf 88255274414891845003001860) (lf 1035953266943115364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 13490512069) (lf 811059)) (node (node (lf 11476787339) (lf 113261241024556) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 6493920524759159963662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430134419) (lf 3260685)) (node (node (lf 10182981044251920580612) (lf 15435874380) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930803) (lf 8191327227616722354196) (lf 34638441930803) (lf 34638441930803)) (lf 6376087627) (lf 3342663)) (node (node (lf 18144022454295) (lf 954849989938020382) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819325103) (lf 7010510433512864399392) (lf 12819325103) (lf 12819325103)) (lf 6912794663) (lf 10604306462))) (node (node (node (lf 7158066364012550996100) (lf 1026922978548154426) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 855771896774901792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5436448837) (lf 8121131061)) (node (node (lf 81605370651179753903570950) (lf 119858445107246) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 6789095451536813932558) (lf 131403519221903) (lf 131403519221903)) (lf 119311307415701) (lf 3293463)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511025036863824265240) (lf 7674566193072293806102) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1826911) (lf 3277145)) (node (node (lf 34636696838159) (lf 86869875327006) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515697) (lf 8191210140623480274976) (lf 1515697) (lf 1515697)) (lf 909421) (lf 12482723845))) (node (node (node (lf 1368199) (lf 119854821228549) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 6493893502061884063756) (lf 11879653543) (lf 11879653543)) (lf 131405666967751) (lf 7986667575)) (node (node (lf 2214731789) (lf 12080513076) (lf 2214731789) (lf 2214731789)) (node (lf 11879702697) (lf 8191093037137563779086) (lf 11879702697) (lf 11879702697)) (lf 103367511432038389123694614) (lf 3457325)) (node (node (lf 5973155865) (lf 14630748250) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559963) (lf 7010609507207108591638) (lf 105016045559963) (lf 105016045559963)) (lf 14966972575) (lf 3441009)) (node (node (lf 105014032031895) (lf 963869284625989684) (lf 105014032031895) (lf 105014032031895)) (node (lf 125908377182403) (lf 8191183127821809025072) (lf 125908377182403) (lf 125908377182403)) (lf 2056363) (lf 15301910628))) (node (node (node (lf 1253521) (lf 10603823134) (lf 1253521) (lf 1253521)) (node (lf 11745452195) (lf 7674566187574735667212) (lf 11745452195) (lf 11745452195)) (lf 62127843418129) (lf 14093884496544365527102)) (node (node (lf 7674638256168252850316) (lf 12482871354) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 8191237152325639897102) (lf 33538930286613) (lf 33538930286613)) (lf 9076798001593970114710) (lf 3473723)) (node (node (lf 50031738707987) (lf 1032316) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 6936768489915630878746) (lf 12685107381) (lf 12685107381)) (lf 811075) (lf 3391869)) (node (node (lf 1297054836638023696) (lf 963883578277150798) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 127007486173379) (lf 8191327247407931654200) (lf 127007486173379) (lf 127007486173379)) (lf 7584211023) (lf 810734803271188510)))) (node (node (node (node (lf 1138821) (lf 98964972896308) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 126452159676518) (lf 99517413531813) (lf 99517413531813)) (lf 14564270277) (lf 2007219)) (node (node (lf 7453250302387237781643) (lf 126455380754476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 6124994650483552600078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5973385299) (lf 3244303)) (node (node (lf 117110136316053) (lf 1032268) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 6936669408524805292054) (lf 31339772698647) (lf 31339772698647)) (lf 104576584825607806998102042) (lf 3178833)) (node (node (lf 18144022421519) (lf 963857189998084126) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015844126878) (lf 7010555469509138186272) (lf 105015844126878) (lf 105015844126878)) (lf 1071983720075411622) (lf 11677319173))) (node (node (node (lf 565253) (lf 8926462028) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 1022420481317765168) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 100344827885064449117683724) (lf 7852564533)) (node (node (lf 113810124955787) (lf 11677925422) (lf 113810124955787) (lf 113810124955787)) (node (lf 7010555477762724118670) (lf 8191048001141289992206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1098997070630109332) (lf 3522847)) (node (node (lf 963853893275631750) (lf 14228095060) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622761) (lf 6494001593950499291158) (lf 12416622761) (lf 12416622761)) (lf 69825364451407) (lf 3244381)) (node (node (lf 86441664369572614550798358) (lf 954857687324721196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1597507) (lf 6936768495413189017636) (lf 1597507) (lf 1597507)) (lf 909355) (lf 1089612))) (node (node (node (lf 335897) (lf 125353252061284) (lf 335897) (lf 335897)) (node (lf 12416589993) (lf 8191020978444014092300) (lf 12416589993) (lf 12416589993)) (lf 122609439662223) (lf 13872496543863466033208)) (node (node (lf 5436088337) (lf 12482723894) (lf 5436088337) (lf 5436088337)) (node (lf 797232803100295312) (lf 6936768483318561112078) (lf 797232803100295312) (lf 797232803100295312)) (lf 135804250415255) (lf 3211569)) (node (node (lf 14563877015) (lf 15301804132) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 7969849206241004863510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 122609976598687) (lf 3424627)) (node (node (lf 122606218043535) (lf 126451891093558) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670170696942895236) (lf 7674692308155511570480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389533805) (lf 1106032))) (node (node (node (lf 1646745) (lf 119857371365406) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 7010555458514021908492) (lf 1417261) (lf 1417261)) (lf 114912791167120) (lf 3293443)) (node (node (lf 10134659219) (lf 119859250413626) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 7010438369321756573716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 66526426882073) (lf 3309885)) (node (node (lf 120407194820755) (lf 1035914782559354910) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916332548268) (lf 8191147086930162090010) (lf 103916332548268) (lf 103916332548268)) (lf 1859779) (lf 3539325)) (node (node (lf 1319071) (lf 113258020077646) (lf 1319071) (lf 1319071)) (node (lf 8486430125394151096454) (lf 8191327250706466537534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735087) (lf 86870479306782)))) (node (node (node (node (lf 1204359) (lf 119855693643830) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 999876089734742028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6107537483) (lf 2056371)) (node (node (lf 9887797121270128132100) (lf 11543756844) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637904994319) (lf 7010438366023221690382) (lf 34637904994319) (lf 34637904994319)) (lf 5973385285) (lf 3195157)) (node (node (lf 954862087250813060) (lf 125358150811726) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855638) (lf 8191048005539336503318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1126021967331803290) (lf 3424597)) (node (node (lf 52229017165839) (lf 981871588507598878) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564857) (lf 7010591498306157215776) (lf 1564857) (lf 1564857)) (lf 8121016421) (lf 12080021509))) (node (node (node (lf 1613957) (lf 963886877416013908) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 882806688678707256) (lf 3825541159) (lf 3825541159)) (lf 44535523106831) (lf 16443416757)) (node (node (lf 7600842263877932630150) (lf 102266661453876) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 7010483402019495477262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 48934106587159) (lf 3277089)) (node (node (lf 2214797335) (lf 14362214486) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399003) (lf 7010555464011580047382) (lf 34638710399003) (lf 34638710399003)) (lf 52232641437727) (lf 3309929)) (node (node (lf 88521357615247) (lf 1035922480617537580) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161584323) (lf 7010609514903689986084) (lf 14161584323) (lf 14161584323)) (lf 1958125) (lf 13825531982))) (node (node (node (lf 1187975) (lf 8322482183) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 7010438364923710062604) (lf 3959791659) (lf 3959791659)) (lf 8781650092566125297806) (lf 1007675)) (node (node (lf 10805715087) (lf 14362001462) (lf 10805715087) (lf 10805715087)) (node (lf 3959873587) (lf 8191147080333092323342) (lf 3959873587) (lf 3959873587)) (lf 122609976533143) (lf 3473717)) (node (node (lf 12416458905) (lf 15436021862) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 6493974574551758274586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14966988961) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 119855223881804) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 56630687948871) (lf 7969849220534656024624) (lf 56630687948871) (lf 56630687948871)) (lf 7315693645) (lf 1106040))) (node (node (node (lf 1006739467) (lf 10604183582) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 8191147079233580695564) (lf 33538393350157) (lf 33538393350157)) (lf 6107619411) (lf 3178761)) (node (node (lf 10403111059) (lf 12483231802) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 6493974571253223391252) (lf 101716973740197) (lf 101716973740197)) (lf 12691900403601361141784) (lf 3195205)) (node (node (lf 120409073868947) (lf 86868935409694) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 8191210137324945391642) (lf 69823216705591) (lf 69823216705591)) (lf 107598678076771388835266596) (lf 3441023)) (node (node (lf 3422871587) (lf 981902374967394390) (lf 3422871587) (lf 3422871587)) (lf 5973286983) (lf 16040714415) (lf 981879285692973100))))) (node (node (node (node (node (lf 155655) (lf 98964972421172) (lf 155655) (lf 155655)) (node (lf 29140078338083) (lf 119855224062042) (lf 29140078338083) (lf 29140078338083)) (lf 5973352521) (lf 958515)) (node (node (lf 11476770955) (lf 11543167020) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 5534689832924518449166) (lf 97318390292645) (lf 97318390292645)) (lf 14295916691) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 14362001484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 7010591491709087449108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564368585) (lf 3227975)) (node (node (lf 981886983952621706) (lf 927828392173748254) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823216672815) (lf 8191093047033168429088) (lf 69823216672815) (lf 69823216672815)) (lf 1099004218327990436) (lf 10603446277))) (node (node (node (lf 1335443) (lf 954865384510095418) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1130507970409906202) (lf 56628540203047) (lf 56628540203047)) (lf 14698504387) (lf 8389599349)) (node (node (lf 1171471) (lf 113261375242286) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 8191029986742780477454) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 119311307530437) (lf 3211543)) (node (node (lf 84023517546404981246148614) (lf 13825458254) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136297) (lf 7010483406417541988374) (lf 66524279136297) (lf 66524279136297)) (lf 8389353549) (lf 3178841)) (node (node (lf 34636696870927) (lf 1035914783767707678) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 8191201133424225517600) (lf 1548465) (lf 1548465)) (lf 8121098313) (lf 1089590))) (node (node (node (lf 581639) (lf 117656670568534) (lf 581639) (lf 581639)) (node (lf 401449) (lf 972891875365814352) (lf 401449) (lf 401449)) (lf 114912858300615) (lf 8523800679)) (node (node (lf 2214731791) (lf 119858847760436) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 8191075022739054264334) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 103367511432038939215151174) (lf 3227943)) (node (node (lf 5972893717) (lf 126458467762266) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 7674674279463350894614) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14967070879) (lf 3285391)) (node (node (lf 105014166282383) (lf 927840487606960180) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926090784102505085681668) (lf 8191210143922015158310) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958059) (lf 14362402902))) (node (node (node (lf 1253509) (lf 98966650126366) (lf 1253509) (lf 1253509)) (node (lf 11611234467) (lf 6493974566855176880140) (lf 11611234467) (lf 11611234467)) (lf 62127843434573) (lf 14093884496544902529118)) (node (node (lf 14026940557) (lf 983094) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 8191201123528620867598) (lf 12550824083) (lf 12550824083)) (lf 9076798002144061571222) (lf 3359035)) (node (node (lf 32437673615379) (lf 1032304) (lf 32437673615379) (lf 32437673615379)) (node (lf 68723570810925) (lf 7674566195271317061658) (lf 68723570810925) (lf 68723570810925)) (lf 122060287901856) (lf 3187075)) (node (node (lf 1297054836638023696) (lf 954876378217087054) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 118211393167559) (lf 8191291214212866113584) (lf 118211393167559) (lf 118211393167559)) (lf 15906676909) (lf 1089662)))) (node (node (node (node (lf 548875) (lf 954862085975212084) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 125352647983204) (lf 99517413499043) (lf 99517413499043)) (lf 14027399367) (lf 111830139851395718072385586)) (node (node (lf 13624270987) (lf 116559775957036) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 8191020979543525720078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14698569923) (lf 3293453)) (node (node (lf 83418980840614172431630340) (lf 917580) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 5903651740395191353366) (lf 31339772796967) (lf 31339772796967)) (lf 6376087579) (lf 3457357)) (node (node (lf 18144022454287) (lf 954849990743326750) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325087) (lf 8191102054232423186464) (lf 12819325087) (lf 12819325087)) (lf 135805189808295) (lf 11543085061))) (node (node (node (lf 106501) (lf 102263507779642) (lf 106501) (lf 106501)) (node (lf 88859811120685952419553286) (lf 1130507970812559392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 44535388872717) (lf 8389566565)) (node (node (lf 81605370723245044590043142) (lf 125356003328046) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105904783) (lf 7010456380421731205134) (lf 105015105904783) (lf 105015105904783)) (lf 134704738771093) (lf 3326231)) (node (node (lf 118208171532435) (lf 126458065109076) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511308765289750364184) (lf 7969714098252183502870) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 52232909938767) (lf 3342681)) (node (node (lf 52228882882575) (lf 783720901484331052) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515681) (lf 8191237162221244547104) (lf 1515681) (lf 1515681)) (lf 892971) (lf 12483338298))) (node (node (node (lf 1630343) (lf 119855693889626) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 7010402336126691033100) (lf 12416524455) (lf 12416524455)) (lf 114912858267791) (lf 16577781975)) (node (node (lf 3288473613) (lf 12080578612) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 7010510423617259749390) (lf 11879702673) (lf 11879702673)) (lf 122610110881991) (lf 3522861)) (node (node (lf 10268893333) (lf 14630764634) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 8191201127926667378710) (lf 103916399648923) (lf 103916399648923)) (lf 122610245099727) (lf 3457393)) (node (node (lf 122606218076311) (lf 981883683135504436) (lf 122606218076311) (lf 122606218076311)) (node (lf 125908377215173) (lf 7010609521500759752752) (lf 125908377215173) (lf 125908377215173)) (lf 1663147) (lf 15301640199))) (node (node (node (lf 1384593) (lf 113260301500446) (lf 1384593) (lf 1384593)) (node (lf 12550791339) (lf 8191075021639542636556) (lf 12550791339) (lf 12550791339)) (lf 12396576851988690042896) (lf 115457101795695841518534718)) (node (node (lf 1204243) (lf 113262180548666) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 8191291195521168441358) (lf 31339638464533) (lf 31339638464533)) (lf 1777753) (lf 3506491)) (node (node (lf 50031738707979) (lf 774706005648179230) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107373) (lf 7010555466210603302938) (lf 12685107373) (lf 12685107373)) (lf 811043) (lf 3416479)) (node (node (lf 158331889188880) (lf 963883578411368526) (lf 158331889188880) (lf 158331889188880)) (node (lf 127008023044291) (lf 8191210156016643063868) (lf 127008023044291) (lf 127008023044291)) (lf 7584210991) (lf 963857190602063902)))) (node (node (node (node (lf 1204357) (lf 8926101558) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 8322482288) (lf 125905692598437) (lf 125905692598437)) (lf 14564335817) (lf 2023635)) (node (node (lf 1155085) (lf 11543642156) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 6493929531958414721038) (lf 1433647) (lf 1433647)) (lf 48933972369429) (lf 3326223)) (node (node (lf 810731505810817156) (lf 116562057658446) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508519) (lf 7010456384819777716246) (lf 65424767508519) (lf 65424767508519)) (lf 122610245066907) (lf 3211601)) (node (node (lf 34636831121431) (lf 963857190132301854) (lf 34636831121431) (lf 34636831121431)) (node (lf 12819341473) (lf 7674638256163890004000) (lf 12819341473) (lf 12819341473)) (lf 1108012517094375590) (lf 11678031918))) (node (node (node (lf 1155205) (lf 113258624057422) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 846773495223779376) (lf 1384489) (lf 1384489)) (lf 1695823) (lf 7852433461)) (node (node (lf 113811198828687) (lf 11677958190) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651750) (lf 6493974567954688507918) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1098995421161226388) (lf 3178785)) (node (node (lf 963857191877664902) (lf 14228111444) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622745) (lf 8191102048734865047574) (lf 12416622745) (lf 12416622745)) (lf 52232909873183) (lf 3318163)) (node (node (lf 86441664369572614550765582) (lf 963864886579478572) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4765294659) (lf 7010555471708161441828) (lf 4765294659) (lf 4765294659)) (lf 811051) (lf 1105996))) (node (node (node (lf 598041) (lf 8926494832) (lf 598041) (lf 598041)) (node (lf 828759099802173604) (lf 5682272791614206427148) (lf 828759099802173604) (lf 828759099802173604)) (lf 8781650092566125297862) (lf 1024123)) (node (node (lf 5436219409) (lf 622646) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 7010555459613533536270) (lf 1466419) (lf 1466419)) (lf 122609976631495) (lf 3260721)) (node (node (lf 10805780629) (lf 15301836900) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 8191210135125922136086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1827033) (lf 3473779)) (node (node (lf 7010483411371519295630) (lf 8322482230) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 7969840213335401267248) (lf 1630279) (lf 1630279)) (lf 7584194637) (lf 983045))) (node (node (node (lf 1646761) (lf 125354929586206) (lf 1646761) (lf 1646761)) (node (lf 33538393350187) (lf 7231916387398939181068) (lf 33538393350187) (lf 33538393350187)) (lf 1728595) (lf 3416479)) (node (node (lf 10403094675) (lf 125356808634426) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 8191029990041315360788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12691760790363645214744) (lf 3350935)) (node (node (lf 102815008776331) (lf 86869472100382) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 8191183115727181119514) (lf 1564735) (lf 1564735)) (lf 1859747) (lf 3359103)) (node (node (lf 1319057) (lf 116556554960980) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 7969930296323065118788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449731119) (lf 810742499852582956)))) (node (node (node (node (lf 1597575) (lf 125353251864630) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 792716004433461270) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6107553867) (lf 1859795)) (node (node (lf 774698310208405636) (lf 98967723868206) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770711055) (lf 7231799294908138962958) (lf 34637770711055) (lf 34637770711055)) (lf 5973385237) (lf 3277077)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 6125039690877872898070) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1126020317460381850) (lf 3359063)) (node (node (lf 52231030448159) (lf 981871588641816606) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564849) (lf 7674674284960909033504) (lf 1564849) (lf 1564849)) (lf 8121098343) (lf 12080685108))) (node (node (node (lf 1105927) (lf 1026937272199315540) (lf 1105927) (lf 1105927)) (node (lf 335911) (lf 999900278990553144) (lf 335911) (lf 335911)) (lf 52232238784527) (lf 2023543)) (node (node (lf 7600842271574581174406) (lf 12080218164) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959233624260750) (lf 7231844330904412749838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 52232775721031) (lf 3326241)) (node (node (lf 3825410071) (lf 14362280022) (lf 3825410071) (lf 3825410071)) (node (lf 33539064422427) (lf 7674638250666331865110) (lf 33539064422427) (lf 33539064422427)) (lf 69825364418591) (lf 3342697)) (node (node (lf 122606352326811) (lf 94566322405420) (lf 122606352326811) (lf 122606352326811)) (node (lf 14161600707) (lf 8191201135623248773156) (lf 14161600707) (lf 14161600707)) (lf 2056429) (lf 14228168788))) (node (node (node (lf 1253511) (lf 8926511228) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 8191029985643268849676) (lf 3959808043) (lf 3959808043)) (lf 8781650092566125265038) (lf 2056411)) (node (node (lf 11879456911) (lf 14630469686) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 7010591488410552565774) (lf 12550840499) (lf 12550840499)) (lf 135804653068439) (lf 3424567)) (node (node (lf 14563942553) (lf 15436054630) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 6789122479731647971354) (lf 1548349) (lf 1548349)) (lf 1826977) (lf 3375481)) (node (node (lf 8191210140627843072142) (lf 1035953265466703948) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98530627489893313900199942) (lf 8191210149419573297200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315693613) (lf 1015813))) (node (node (node (lf 1812045835) (lf 10604216350) (lf 1812045835) (lf 1812045835)) (node (lf 33538124849165) (lf 8191183108030599725068) (lf 33538124849165) (lf 33538124849165)) (lf 5839151123) (lf 3211529)) (node (node (lf 12013723795) (lf 12483264570) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 8191075026037589147668) (lf 101716973625493) (lf 101716973625493)) (lf 14564384981) (lf 3227973)) (node (node (lf 120409073868939) (lf 86869740716062) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638576082975) (lf 8191327230915257237530) (lf 34638576082975) (lf 34638576082975)) (lf 130307497435301) (lf 3473791)) (node (node (lf 11208532131) (lf 117656066588758) (lf 11208532131) (lf 11208532131)) (lf 598087) (lf 7583965233) (lf 1026915281966759980))))))
set_option maxRecDepth 524288 in
private def p20453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183a343c7590c1d1a163ab860e81b31a6406c405b8d0e016a33fc68500b519f633f805a8ceb19f402d40138cea004a339c67300250d0632e8340868f19741a343438cba0d0a1a2c65d0689301e32b8c068cdf196433745158cb61452621c04b18852ff60248bfc989b092c6264c4f809a313a63bc57118ed311e0278c4698c717f46314c6b8096320a620c5f318d530fe32f8c40986f198461f44db8072136a601c039186d08ce0268232846b013411a43f7809e0fda1fac04f07e90fce02783f2843b00ec10e476d809a300a28ec65f0a39146e32f851a86bb19841ae45218cbe148228cc65f0a31147e32f851e8aeb197c3b640a3806e028a050c03701410f062ba83c0823700e408d41198072046208bc039022d02f602480bc8183012406045998ae61662099c04b026504d602581348273012c09c4137809604da05fc049017d02e602480b88177012405d40a5806e0292098c04b0261047601c811c8b0715c42c145878ae2161a2cbc5730b2d16562b985948b2715cc2c945918ae6164210dc03b0435087e01d821e844300ec11043d3807a0f4a1e8c03d07a10f5601e83d486ab19841aa43578cc20d5a1acc66106b10d6e330835a9823195c60845858ae216122c4c5710b1132fe0248cbe8ce319c4009408f8172023404785d08b97172c13982710c461236245848d00592ffe5e18bc9062a2cea389c6590be611143378bff0e2532fe0708449011e02ea65ec5df04160a0265dc04f09c932de65b8912970f2e1c57f82ef174532e600d801d030532de49a8523129919ee32b867a8eef195c3bb4823904614a44134c538c5e176c332c6570cc91b363a886cc9817097c60547778cca314c3bb47118ea21c42373c5310ccd19ee33d86e68e77197412f837906811b7639d87510db91b463bc86d0996732cc02d46818eba1a0402d46bf8e36079c37b86be8edf054c03c46a58ece1a923a9c76f0ea6183a4f8c1e713e21aa2394c7290d3b1da434e4cb580b60264659cca90cfd1cae395875d19631aec0f74caf81e20492621c15502611a266218688995b1df436fc7650dbd1d563b287550c1d32ae3ae872a8d231d9c34849f18eba1aea25cc9f1097227ea4f8c5310a7627c238bc71719531da43444c49862a31223fbc36506c61fda4f6c0e900f11a0e27e818780b61a0c3964185830e00840c244b98a6a27b2259c4b30c2612e21dfc3bf077212c2653c65d06fa3212190c64d06411c8e3b28722994b17ac29886490e811bc637c86f098b319741be8c589947197416e837b06811dde3bb86e70cd31964334860b068116fe2e085bf0a313286611876a97fb037c05d432182420c825fdc66117f60d6c5fe82e505ce31d264fc6bd193b1a0c02d4bfb8cc2173c138827317f5326e35d86e18eba1b82372c7370dc9326623e84c8991b13fc64647458bd6199a2ddc7450b7531c6330862105ca0b9c6388520992f123c0164c95893e2fd2649c6610a3618841ae476d8906146233bc6770ed9324623386008cf719ec3b58664991f1984137838d06b131f663e8722991b12042734c8b8c2a188425a4c8989de12d260ec66102fe10a460e8c868cdb19643364c878cc209cc0bf835a990b192c3354c8381fa04e2640c485090e00b2636c66102f631b2275c2c10c011396275861709c931fe2fa86590c960e1c3344c7d8eca1df263dc425084200b263cc6590c8e17c43344c778496160a3a0c7430ccd1cce2dd876b0ef21d0233cc6790e651cc63b7873098eb10a46384c73812605f4638c4270059307e60f873098df00a40c145778aea15dc0164c6d891215442904c6b8c9214ec333470f8ea21c3a634cc010e91319e2f58c658cb219a2631c0b704de0e4c15d4c6184de0aea61cc5710bce30e262fcc530eed317612d82c30541316e3be866698a319bc62882a098b30b741a04c57815604840dc4c5584be0b741a346678cb2199a629c7790ed51b4e3a886d298a31b4c3a8877e989f08cc2fd8234989b013411985fb0755312e01b80fb022d3126198805b0dc61a0e3a38682988f0ee41fa430b8076092c0ff821e86070c0c30a830a988b1a74621c7690d713106244851a81f703ec07c8622987f0b7c1aa4c3d881e113423a4c3b8c3218842714c398cc209a42e84c3781ee045a26dc0f702b2045a26bc4db09ae188a61ac483030530ce07b82ff022d30c61ce83ad1729027e01b809e8757092c61843a387360eac1d18bce986301340ff8234803301341278235003201e2000c00f000a000402d83df0cfa1c0e3b38702985f196432583890cdd30b630783410eaa1d943754c2b82f630a61c78c1a984f120c609c65f0a8a304a612c5fd08c105e60ba817900593026244865f1812148421383f498471de43734c218cb20b743258347181a19a260fc6770ef53076310852097f32fe42904c1b8cc209a41b783588afb15a431a85df0af9306616f83088b0315c42c04c178cbe302260ac16b068d06d609081b48a9f197c2a74c1388461462608c6330bc60d9c3324c0f8cb219ac33686030b5a1992606c77b0dd31dbc374454f8912108c2a7851898170b6c1a0457d841615f238ac6910ece1c52604c423091214823a1c5bb0ef61dbc3a14c078c4e17843324c0585ba0d12601c2e5046930063bc877697ff19e43c04bfd8a3e18841ad4bfb8a3e2fe624784910059) (ReplayFast.packedGroup 6 0xf34452852708ce106c4568601086a2fec0be817f0582025c13e802d110609c4458c5e7052116fe2df88b10b3e22d22dfc8b70baa36844538da70cb236446d488ab0c9231043be877b0e3a19dc3328da3115236ac30c88a1116a16fc25a84b117f2227c16c8ca5064a136c6018655147e053c3aa84bd16952fe61e185d51b221dec33b86650efe1cf438785eb0b4622bc452852708ce106c4568601086a146413e85c117f2220a2dfc5d51b221dec33b866506be1df438e84ef1b32168c1918325115e227c18388a5095a149c2c085bf115936ae4538da11b5222ac6208da311521df438e86490ae6198431188a105be0b94173889f1b5613bc45a83251b3136ae25a84b1022e01d403987250466165a6d4c5730cc2193c31182df05ce368c45484ff09ce12d40a781169b4f14ec29a88ab115a122429685350a8222b4432817b0a353696636817b0b9e0d726d0cda3115218e46d088b49b4722dc29488a49b43168c4574d9f82f60d5a6cec6f10f0631926cdc543187d36666c886549b2f31942da8340892f1b6c38e875505ee125c32a4d958c9e1642342c5bb0d09364e69a8c649b23364445b43dd87ba310429d877f0e22110a6c8c6271169363e12e83409b1b0a3414982d3014132961af83631822228c6528882836b0e240da4d8b8c320c126c4c54309c5306616f8c19060a056408c4d878432179c1464d858c9622826c1c63306c619926c0cc690ccd35fe2f38bf88b9719842e54d7d83421a4a6b5c0fb1ad535ee09a8d79820203fc3114d778106036c05046978e1a1a5a6bac26d046235ce2fd82b69ae3060467e80b89adf1284078810e8d7f035435f846e9adb0b94138835a9ad7055c08c4d698b1a08aa6b3c5e70b053596002809a9ac7163411583e50e1a1b2a6a7c02f01a219d233ecd4f0cf91cae02c805500a61cac27b445f80da028222cc45908bd358630886170969357e07e8c429abb0ffc3404d5b866a0eca120c2410066010c09f8c9c8957051c07884c3024d129e25384ab0c453566078810c9aaf092c1194d55895a04626a9c0f702313546079810c9757021405046ed8dda102c5d54d4f8d3a04326a6c09103051bb62b0840917511a4e03e80ad013632a434946698106036c05d460d8cba18242dd86ed0efe19a2304c6090c1a352e6328d49981a0d026a3c0e70141351624484e68c17182c1a04d438192031c5cb4d41810202b269fc0d501962ada69ec49f021934ee2f186310cc934e630c862109cd34de12f82a49a6b1c743be4d3382b60472698c2e706b534be0a881369a5b02140c14d2b8116060a052c0db014934a60d08abc9a4f1b6c17b4d2586ba0b9c09c4d0388f2340a691c26f06b9348607e81329a3f0b6418e4d1d84b633e268dc63d0c451da62fa87689a3317e432783f10b21345e1c487469a2b0b643aa4d138b720d1a688c38b1a211d661b187589a2317d43364cd986de3362009c6f50025343e1b188cc9a1b09941484d0b84ca0aea2e5c2df0b9630da684cc7d1931314631d8c509a0f193c3114d058c76160267ec38d19f9340e09084f3099134060a7813097f308642c145f78bee2fe267fc27306b133f61378cce99f709741b28ca299f302ac2fb82a499ef04e463580ff06ad327e64f81e499eb1a0434a4cf38ade19c2678c5cf052133be090864d193133b616e834299d7055409b4ce9896a12cc673c63907a5339624084b499c70b7c1834ce196b606545784cdf82a204c266ec5fd0ba1336e25a830709de0c8c32a4cd984d20d5266bc2df0c45335604680c099a709a46674cd184e209cc6404087810e027a667c36d186d0ef61de83d0999b0e346414cc98b22165c2de85fb18ee33241194c5f98be1992665c201043533260ff85828e4b0ee41f946878e4a1a1a663c48109611bde1e386f700b5331613782be9987022c05c4cc181fa32be0a98130994b09a41ad46d98db219fa642c159022d320e137835498bb022c0604c5581f6045a628c2190609312e0458bfc9867022c05d4c31859e0b3403c40bf81c202fa610c2d305a201e260ac0fd0261302e2a184890a31302639184c6980b037c05f4bf984b616ea22cc5c508b11de632c8ca48ed31964628408f8092023a3b3c15718951d9632f8bf88ec7013c604475d8cba30523adc37d18411d6632e8c0a8eaf010c65747518bde31723a7c37918a91d1e32c8c848e7f0ebc618473982b230ca085c03102150836019820c878f00d41e343c9806a0f2204ec02f013902660178098813700bc04d41278086049a092c043024904a602181288247010c091410f8062043a056c041015902be02080ae84570114115422d808a08b2114c04504510f2e01a83ca845f0114117410d8062043238fc65d18090f8602383e087c7011c1f143df808e0f7a1f2c04707c919ae32c866a8e331de438f46c18e8e1b02346c7470d191b5e3a386d68e131d1c38c47078e8e1c2237fc75d0dfd1b1e3ae86c68d531d7435446f98eba1c1a367c6f90d9d1ad637c86b48e4b1ce439246b38e721aca2ddc7510b751cf63a8874e8e3b1d943b146db8eca1b6a380c7650e391bde37b87008e6f1bdc39f472f8dee1cba38dc6f70e351c3637b870c8dfb1cdc39e46f58e6e1bd236cc7370db11b2639b86c88d871cdc36146738ed219ca358c7690df91a663b486b08ce31d9c338460f8eb6)) (q (ReplayFast.packedGroup 6 0x8fc5e1823304ca0a440298021189e18e471c83cf08be385406d839d1a15015611b8027047e2f0c11a8243176a007400b802100a63204249805501de28d451c82e902260bf4581858f021e2f4c351872f00b2002c5eb405983ca2cec02c8055098613da057cd771a15014e1218bb5015e0bfc58182e901de137c02a80531b5a07ba057c237004e00a40578243176a38e419c807507a102be05780270c2208dc11f8bc3046a313c2c840af83da03ec58180af09bd03ee11b8027146a28e40ac80fb067208e46d98bc2815f07b40b08bd7046e008400e8017004e00a451a8a39015e12341f4823f178608d4327862304860b8c5da83d11c710fa611b83e91c6502be0f28b3b00aa014c11b81ef0d6e1ae4352869d015e01d4206833917a20ba46b741ed82c22f5c0f2805500a608dc309861513e20ce403a806d02b205745818107172638fc71e80af83ca2cec07780af17b2130470540af80520fcc21b81e516760154029823701de009c6f68ad51c5a048c0f686b70d2202bc14b822504662f0a71fc6130c22079459d805500a612ec2738e3d0eae062c7168de915a938f635286b703dd27c63098611146a28e417e8243176905860f28b3b00aa014c11b80ef003a005c0b0841100f2142c0fb84bb099e2e4c5ec819913e2382a71dc455017538e610d8dbb043d38de71a8a7283cb08dc1248bc902a607924f6c01d002e104c4f64e3581c602820e2c4bb097e04dc0e28bd883cb0ce417480f5160603f45b6810101de28d451c824304922ed45e481e505f938ce11f8e2e9c0f02ec56a41e583ca137e1d78b9283cb054c02a805302161a7435c81e50326381c26f8bd8885f10bc718c0a114e538be11a8bc29c5b06540c78b3b01fa2db2715c493094238a61e88bd09c4f0ee420683d09c4b0344217809a9c43194c7104e2380fe026a710c3af1791387e1fd83de9c3b04f40c689f10249386e241851e9c27105403c4e078316063409b8b3a8017002c2ab8bd88d7f35dc56a442d81fa04d2005c5631726002c06a83b4801713fc2b18b931bf6386c0f3800b076b15845ea400b8d721a7435b869109fe158c5c98dfb1c36141c2848493076a2f442568b03021a3824077800b01e22db47038b3b15aa072c09943b58d7a1c2435c86b1080210b435f83c71c2610dc1da83f317a537ee0c58193033237ea70dc563172613fc2848143027a2c0c59d80f5026937ee59d8dfb16d9386628781a910e9385e241851a847308f411c8bc905fe2ed26aec0471ab9385600b801d00f10c0607d811885fb0c0417e86229c270fec21d846e9c2310cc04d4e0f8086063464f43bb87760f4a706c2fd043d382e0cc8dce9c13050c6a84007806207bc35c86bb0d3a1a04003810c9c0f10fc0ce80ac9b53092c6d44e05887a02b2701c073026d19f6018867c9c0300c40a384070cf937fe47b88c906c6255a6fec1d11985355607b8d549bf705546904df990de21d429a8880996f00dc07180788893112422985d0855b32dc1568df90a5224226fcc92b055b1494293890485530aa415685d09bef01c40504df5839e34826f9c4c3024919fe07982ef02150cb633f86e5065937c60798147093e37be086872909ed37b622a83f29bd708e40fc820c9bd311546194de78e0e327400183de9bcb034c64f4de3811a0aa405e4c4583ce31140864725881a11543924de1806a100c64e49e38b36278a041c0db010602e26efc03b006e0a4a371cc9d0ca61b8c1994ddd829e03d408c4ddb80e6085408e4dd9810602f26e4c5710ae637226ebc1570239375608b84b49b9b03dc08d4dc99b9237346e9c59f0b4625426dcc14f1b71374601080a09b9f04f40924dcd8ae215cc4adc95b0b3a254a6e5c4510cd11e7e3cf87a300f137262b885731b8f25544b1859b12b91b5633986d48db31b641634dc586160ada6e1c253043d370611182b89b7f17ac3208c649aff18ec6bf4187830e13da6dec5bd0b860aea6ddc5e70b0136e607a81169b6f05542698db58822142a6d9c58f046936c6211845c9b5f136427086229b5b1ae434e810a9b5703d40a781349b5307fc10d4da781ca027a6d1c24d0b2d368618585929b33186430a8581077233226c8c2e504e20d526c2c17f19fd2efe0ad8c0295032a045df827b17b10786025804903c132c60bd85bf1961325e2e78271192e146268dcc8906b532c60bd8c8906b916fe31085be9913173c13882730ec931c63258c649833193c2e54bf98ae6193c4564a3f82123222456c4811a3522ae62f866689e313c445948a982a604da3cbc06d026113c627888b88b7f14842148c7089e313c42df879711591e661078c188f2f309c6d188a88f2b0fc432784e28b7f16fc45b46e78c921b9a278c8b70baa17ac4538da709e222d445b8d910f2e1e6c32086670efa1dec39186770cca0d7c2df88ad0912120c5fd88ab115205ec5fc45bf8a4e229228bc51717f513c64538da70bd616fc2788d850ccd13c651f88a9116e17546d385eb1b221e643cb87950f361dfc3be877b0f021cf439186770d661994292835f115a2fec2a1854702ca22ac432864908f222841c48121036a06e426484cd018e052c21e84f10c02091c652c68119612fe64328d03114128fe2ab88b70baa36846d385eb1b221e5c3cd84b1078622d432086670efe1dec387873d0cee19942d1835f115e) (q (ReplayFast.packedGroup 6 0x3ec5eb8e1d097608e207dc01d002e056c709400380aa000c0008409000a2e4c06a80f5167603dc5b6818d004e2b540958bd301f610f434a86f9079e0f82095c055006a2f440028b9301aa000407a8b3b01ee2db40c680ef0052103470e8787097607642a683f280ab014c00080f716da03d459d80051726102402a40fb81023812074c02f00ab035409e8e0e800b000400e8157000a2f5402a8e15196e29cc20480f716da03d459d80dd15aa030c07d8bd3087a03a207dc0f716da03d459d81a1005e010c02980ef005203ec5eb81410cea1a443528d41024a10dc25d83f281f703d459d80f716da15645ec843f01d310c46be405580aa158c5eb405587f201c40028bd5000203d459d804301ee2db402980210052050402a8bd3081a2f4401a805901d212ec2608bd902aa32743968e21093a13f2074c03501ea2cec0a0804300a603bc09286ab02be327202cc18b034a068407d4055800203d459d814107f201c40028bd501ee2db40778021004e130c02a87030d4a37cc0c581a115aa0f3c05d843707c9015607a8b3b02820fe4038804300a60084003cd4f1c610016000815701ea2cec00e801700b203a44f68bd700f22f441fc840f17a6130c1db80070df612740024007804e1c0c17e40058002009c1e485790af62ed410f811305fe2f2432989328003014c077801d002e2c0c14a800117ae102c0ae8055000e05440028bd501d227b403c8bd1081e12845e980470cf90016581800117ae127c0ae800702a201540008bd708160a54581805301de008400e80170cfa04340238041000a1a7c5e98ad50d1a037403c840d17a2389471b400780aa05740008bd708160a545818053172604ac5e884a1000d04ae07e8b6d0816014c077849f0cfa3114023804103262f4c56a8bd909ba1c9202ac00117ae2c0c24f80548163035406380cd17aa2b540b08a7280ab02c45e980c302ba00045eb840b052a2c0c077801d002e015403c815302a22f245c9865301aa031c066845f17aa2b5453984bf02c22f6202ac12b01622f4c0ae80fd16da00045eb840b052a2c0c010841317a20edc0ac805485fb0f3c1f1416183aa372a0acc0c3019a03146a88b9315aa1a6c0e080bb0e0610dc22883df097e2f62095c15f17a902c6061815d00022f5c5818021093e0564095812f1c2a103c1f38bd5017602c20acc295160603bc08680c302ba00045eb840b052a007400b86a30e5e05645e8840d00f2054c5e4865309f90566061815d01fa2db40008bd708162c0c0148161172605640638bd515aa07ce207844f07e505860ae80c30042054470a840f17aa034471b415d80022f5c20582951606014c07780291676010c0ae8bd1094219f40b084bb0982130c5ec8bd302ab05542078bd501aa03440658b9314e62b5422a81c90cd1058608686a30e5e102c27b415d9676010c0008bd708160a54581803100a603bc0f9815d1726127c08681610d362f5435281e50ead07ce021805301de00a425d84c109862f645e9840d02aa07ca0aec3b517a6103459d804300022f5c20582951606014c077802909562f240ae82fd1c2912ae20580ef0ca6127c22fc10d0e5213e21dacb3b00022f5c14a8b0301de0ed425586a70d3a34f21dacb03052a00045eb8b3b00860ed422f8dd114e51316386805a88bf009c59d800117ae0a54581845f0466131406880c517aa2b544f682b102ba131e5e7831317911316021840b00a603bc24f867c88bf2cec5e183e997fe0c641d143cf8b16163471743b58816014c077802900e20bf606181f39c5619f20b0c0d5030d057e068816082ab0fcc2258ded17aa02c60658ad4800315845ea840900022e4c06a815f17a610442778295160600c4029802905fa0fcc21b81f3167603f40aa8b6d1c2a02c456a80411c5a33d46a041f381aa2f4c018805301de00a451b8a33008619d464e867d0d4a1a7c085863703e62f646f68ad51c5a049409184790c9a131c16c868683e703540f942fd81aa134c2678b3b03e62f62058cb9301aa2c0c018805308aa02c45ec81f31676134c6fd878b193d07ce0218199193d057e0af83b483cb062c01081991c5a2f6456a845101c202ea0afcb03052a00045c980d50062014c6ae86bb00022e4c06a829503dd0006000855917b100060f98bd303ca2cec021805917aa10240af8295160600c402984c50876000420a8bd1076e0f7c38186751a9e05860658160800310ec262804300a6007400b8cb700f229cc06180dd1a9e000456a8691035e38120f9c1e51676010c02c8bd50812057c14a8053003a005c2088cb700f229cc06180dd1a9e2b54348807d0ab22f640d7843f015907960af801d002e03f40808b6d03ca2f4c208807901ba2b540f985590a3638645ec41e580b22f54204815f052a2c0c02980ef003a005c014804700fe2f4420a8079018619f424983d080ff011c07e8b6d081200c402981e514e601fc0688cb31c49016620b8058852b2c0c0a28bc90286137a145c437087610f45ec8ad503aa02ea11cc4c109862f643928bd28017002c2854237801636da11ac4a31c5107b614585c3052907960108e3482c31afc539415981aa050c02980ef0042128433e8c45008e01040c5819317a603ee56a8e3b17b101660af80e91c2901566fb8a7280a7014c1248bc880a7090c5da8027046e015410d821f0bce) (ReplayFast.packedGroup 6 0x1b0464e872f00aa2f6402c83e507be00441db820d17a215e42ce800b07aa2b54249805709f204dc5eb84d5094d0166000806f004210dc2208ad500ae02ea02ac003167603d4581803100a6011c0028001001a2f0c1258bb5049e2f2407e8b6d0cfe1a7c64e806f004202c45c98055051615745ea405580062cec07a8b0300a6001434f86a10dca1b0434d8703000200345e1824f1792092c5da82ef07ca0f7c008820d0b3a0cca006c00500062cec07a8b03000201cc037805301de008402a8ad500ae02ec05c8437052e01f45e4800d0b1a0f94382870b0e061a743648727021608bc192813709a213ec5eb400d97b201f45e4805515aa00040378021008e015c05d80b9052e10dc111800500062cec07a8b03006203f4039805301de009c12b858d1ac60f9400681fd0e0a1c2c3818ca90d3a1b2437e8675045e0c5c09b8c1700b2042c17482f1064a16ac2bc807f04ea088203fcb93000a000c59d80f51606000403b80ef005228dc519810d09260f445e8849b078a1d4c04e807f01b101f602a8ad500420004037805701720a5c05d843700a6094c5da81f91ac501660018b3b00aa2b5402b8021000201bc05c80fd16da064c02c80f516060a5c05d8437000a014c0778a37146634642c68d6312ea0f944cc800d03f607f418883170e0a144c34e8699021604340b88637185901660018b3b1c06000202bc003167607540978003167603f45b68bd90202146c287893880ab000c59d800100de008402a828b08822f545ec80031676011c00280f5160600c4029855d172638b40638c9e80ab015406d400b800201bc010800a80ab000c59d8047000a03d45818031000201bc02980210e0619d4005c0c51c6100160018b3b01ea2c0c07e8b6d000201cc037807700a6008402b8051028e05145eb8bc9049e08dc1298bc317a62ed42c681f9001612ec09784d117b2001456a81a901021104056869707c9001605d80b9086e0a5c6b14003800201cc03b8003097600140a08018800b000c0008077097601cc002801980162f5a002c0030976010c000807700a600a426184c117a62f641f981551bda112c56a8bd5080e00145b680f7160600c4340868b01f60002003c07d000d001600184c117b2130c5e98029000201dc25d83f308962f542038ded15aa10dc0aa8043023e014c07781a11a821a543548681024600cc5da825304962ffa001c003000a15945c94007818a026a001c005172600040778bd50006015c09d813f02822c0c5e48bd701ee093c5b68bc3000e0e8c0d183190251001e0008253176a093c5e1806f00ee008401486ad0d4e1b0c358800717a215ec21783cb1bd6124c1748dd6800f12b41e8400380860004037805301de008400c8b0301ee2db4204815f000e015409286ab0d5e1a940018c9d0e5e353c5e8803314e6027c5da8ddb092612b427b8bd680ab0004037802103160684703400782be0064581840900860004037805301de008402a81250d4a001a02ac43701ee2db40028b930086047c000806f00a603bc010818b034201640d18ad517a62f3c05c8de705621aac02a8126803300145c9800100de01dc02980ef0052006408780d1019629cc56a86691bb2062c0de81c9038e0a5c0928b6d17b22f3c35686a70d561b2434e870701d22f0c18c822f0452162c00883f517a610ec70f410f803200c40028b9300860004037805301de008408887570256062c127824b01762f245da8ad505de10240d78c9d17b21a7c087849f0ab22f5a088c6ab0062014c088412b978600145c9811f01de0fa409340198062010c029801902be04462048c9c81d30004127824b179219fc5da40198d56057c07781270eae10dc018801916da041408180e88033062c021800100de014c01081a100b22b545e980b907f6131400c40e98eae03bc09381090062010c08f800100a6041c20486810cea1a2c38180e915aa03ee07d8a73086201f404d40fb80de2eaa074c18b086e00145c9811f000201bc01080b900322f4c22a8bd903622f3c158805587462ffa00cc3e50b1600642c68bc2803301cc037807700320ac4263400580860004037805301de008409e800516da03dc581803100aa2f5406a8409193a19d435587030eae382c0c581971c5a2f645e78ad51bfa0ac405d8de9178610dc5e980db8b1a0f9202ac00516da03dc581813d000201dc077802903ca373c353869d021a124c11a400581de06346e786a50d6e04f40f44003806a100464e400181de000407b80f516da2cec0028b9301b62b5406380e900062f5c70e815b0976002a001c0e9000a2e4c06d8ad5000203d459d80f716da000c5e980c7027a0634077802903ce387435b84bb0d220fcc21b8d40800700145c980db15aa031c0018bd5000203d459d813d01ee2db40c6804300a603bc6f983fd0d5632746f0802f17a229cc073805481d300145c980db15aa031c0018bd5000203d459d813d01ee2db40c6804300a603bc207841708262f4c5eb8bd11be6378435540db80062f5407080db1aee29ca06dc00101ea2cec0028b93027a03dc5b6818d019a079c02a8bd1006a000407a8b3b000a2e4c09e804300a61aec35e86811bc20fe45eb815b1c2901560018bd5000200a42098e1502220f42001c0051726000407a8b3b01ee2db402980ef01aa10240748a7300aa00d45e8800301b6)))) (q (q (ReplayFast.packedGroup 6 0x162a057c2cb015d1b261be82dd0a32147c29681650d9219aa37cc02703011326118817883d311e4361877d0e461c740f441eb8a7e08820f4c64509e60f9418984c880a307a402881ea8dd735e409c46e586ce095a367c62b0d9d1b761328d868d4f09741b286a719420d0227bc65d04ba106c27b46cf88f213cc52087548d9330341a3455182f615442df8da4861b0c341f246c38c821d12360cc1f0dcd1afe2f586e68d6b021471a42fb8dba0bea358c38b18c9129627984790c561c0430484a48d0b0e042fa825f1a95143632c86850eaa143462d46af98121df2356c5c705211aae2fa8010857b0ad415e85188d5317cc2a0866682770e0c1b182db025604ec6c146a786ca34ea2e9c5d30b751a963be8746884f173c21384291bbe00b2051c0a3078a022428f467f82f6154461f43fd8cfe0ff2306c03b00720c220a7c5f30836183207ac14f01e91a8e5ca8b3d032a2b5a23dc47b0c1d1a860bd83c68c1f1964307469f8bea319234cc5eb0baa095a34bc6eb0d2d183e114860f0eaa1bc434bc77d1b2d08a62db82288d2b17ac008469383be076c04580bc8d23125c3b8468d832a2b4a33fc03d007616221fec3fd0b0507fe0ff828e8cfb14a448a4107809e12346d7810685ff0b8417f43d581c6188a15fc26f06ba0d6417282e707aa17142148427057e013401646758a4a253a334c17b06b118de2fe845c8c130f0c2c045ad878638e22cec40908dd0a9e0228041054d163e20d85ba8b1b013402785988b17191416c84968aff08644a94227844e1d422bdc71708dd15e629488d68abb14a447641b982ca06e21f9c4230a8a14721f2c62b07e5015e02b8547056902be13283e5015e06f414644978c56125a2acc41507a1144e01d803703d9143e0ce8ad689fb191468a44f997362d740d28b2089ef17942dd44df957e06bc59444dd965e06bc56244d395762c940d78ba689a313445a7819d153513460cc819515cd05660ac8ba3164606bc55c415982b22d2c0ce8a98899f2bcc57f81af1515131e5378a4b035e2962262c26905be0dc41ad44bf92ca12b64b484ab8b3e257a253c5ed1921126e0ce8a9688bf2f340cc8b3888a309bc1ac444b991216fc1ad44418a36147431085cf06b510ee5ec819316d910be50b8a0f0b3a284a20bc5a31429100610282f885273634042829287fb084c01643f9804a31ba1d1c3930745016e02d871b08dd0fd6582849f17b90fce32184f30ca90fbe102858287d3013c1f7802c87cf039c02943e5852235dc04a40af815e0a421f1c04b0092077a1f0ce270b010f7e0bd854707bb324c2e7851c87ab18841a7851e857f0adc5fe82be879f30ec62184ec879705ec2a38c890b7e0d721e4c54d016e07721e3c26f07260d721e2c08501450ede3088d8a876b17ec2c943a384de30da099c17b1a3503d607a8132862f22a409b814f060d0bfe31082e318ea148217ec3ed08ad0bc628d851d09220af6214802c856b123c2138518856319946508ca285530d9444742a5852a35b209dc2570ed616d409d42958046009c0c142678046099c6c6428b86ce096c1618c11197a09ae367877484af317c632424b9b0632843ac423985b60d846c7415d8cb205720aac5d502a908de1398c9682c3192c0b0410d88160432008c641002101f629f807c836b14fc0da423581ea3402117c5f307b908a62d8860884431934681415f85ba057a106c5eb18e1015e213805683fb031434941fb847e35a206dc41301b507e61298e0c83cf056c6aa41e58196350a0eac0d71a7d074e32e874e839300e439c41c789e2228a0e2c1571aa5070606f8de2837b07fc6264171881a311a0b0c37d1b3a31620afc25d06fa0d020aec56b0e8631e20acc19503322b8a071c2e301c5055662f8c70828b051c6f7413b98460d02095c5ad0b5e352a094c2510435049e31c8586824b17f466141238c9e165a088c21b1a0a0872087c0e108a2074c619410d849205343404009806a1bfc3408009078d042e06f8cc282031c5423740fb8b7a171c146401f803e0f4a077c6d70d79024604980910ba103a60428d4681c70b8401640db8afe0f4a06cc1ff1aad02c63b2817d005902b63308cd6813f0aa406f808e813b103c1fa409b8136265c4c4852f133d026e04d89ef0a6e27f204dc53d0a6627ca04ac2bd0b8e0ad2040c5ef054901fe3bd86e919d901f60da86b50f0630ba02cc53f1a2e06d4359878080af0094014848f0302147a02ac0e300a7021404f40198baa360a008c62711550036135809480173254585400584be1d6a001c13b1ab10006000807700e6003425d801900062cec07a8b030016127c002400b87fa01545e94005801a00140018b3b01ea2c0c000807300a603bc0058bd3008e12fc5ec867d016207145c9400b801600040028003167603d4581805301de043433e86a3008a1cbc5e184fd049e194c5e4400b8002003425d8003167601cc0058bd501aa032c5c98ad5038204da005c029000201dc00684bb07e6113c0058ad4801b00445eb8003167603d4581849f00222f5c0068bd300aa00140018b3b01ea2c0c0778dee802300340088bd280ab000c59d840b046e2f5a008c003046e2cea006c3ff00062cec07a8b03000200345e1824f1792092c5da82ef008e001401880fd16da03fc039807700a600a451a8a390cfe1a6c34f86a30e06) (ReplayFast.packedGroup 6 0xe7c1c881d314550aa61be89350c4e0aa40aa428992ca12f414484990c4e03c432288971a1e15fc459860f059618f4078837d0c8a120c61389210be631943be86df0e3a112c34b811305c6336a34bc87b0676015c13287d30faa0b7433e85bd0b82147c6058181127a022c6e083208cfb0a34148820f005a109c042851e8cf312d425b850707a515fe2bf860f929217c6293890e8aff1bec3bf825f09061b2448785c10832173c21485b30afe36322eecd130a29163e2f0858e8b6715a42ee847a8b6302ac0908a9c88971b7c1be82dd03ea0e4422544bd81e20cec048893089330d94144447b8cba17d412f85ba882b197412e85d90b750f9620a84b686870f5c2ca4229816e0e4416585fd1a1504ae29f89fa81e304ac1f28c2706be0a24078864505ba1a14114847b068605ac0b288b7044225bc1b98972844307d4110434381e20d7c144812b07ca309c114847b0c8a0b741be83430de211e43c18dbf194e31e429689ff090213fc3ca89d106e626f223dc9cf06e626e2114c35f02be1bc43c18ca70a5a09740b085f10bd604ac1f28c27051208a429889ff090213fc3ca8a1284530d7c13a828904510f961af8645051203c424c837d08f617cc632877b0dd20f94468449986be0a2412e81610bd617cc4fa447b938e0dcc4d944798de21e0c377867908fa14c433785b30a290f961af815f07c90ff6273864f02e10f961b9889a825704ac1af83e5051227dc2f5816104ba0dcc4da42898c8a0a221f2c12b06be191407889c90513189c17f40f18c5a03c20a7c5471c2d03c61af864506fa0b7430786970e3a1b7c36d812b064a0bdc32a831d01e2102c25e814482570d7c315814f06fa191416e812b07ca0dcc23d82299372281412e8288829f191417f412b8c560d7c1be864505ba183c114847905fe04ac4ff89cd0bd60dcc0b0825d136d04ae322835f0c560bfc16e837d02560f941b983fd13ca26fc12e814f09290ff61be8dbf0ef61ba467681651b350f96322835f0c560bfc11488d085ff0b741be812b0cca1c3438a42898bd60582143c64f076907a6037806d0671074e16188b682770a1c14485d08123024424982ac812307a41be809102760bfc6df877d0e3a074c4a083e5064a234217fc37d05ba1964322862b05fe274c4ff832508f20f943b0875f0ea630042d88c6485ff0df416e86450c561c144e584791a1e183a09dc1e901220df416e86590c8a0ff409d89650bd6168c6df877d09320bfc44d84a59afe255a17fc71d04ba25043f087e512ae1d6c1f2863b02ca0c8c17f8307021212942e0851c893318ac2a385570ab62654367847909e60e7c3aa8a470bfe28ea1fec09103d625040f5837d05ba1a9c49e88910b4635fc49d41758582361a048c37d012205d40e989650b4636fc3bd86e9047221fc2a18d9b18160ad40b285c10b9e33b444d8ddf05261f946ff821102f1074e38283c882eb02441be813b12ca17ac2d18dbf0ef61ba42a18d9b18160ad40b285c108521d6c0e9825d093207d40ba83fd0722270c6bf89ae87fb0f8c1fe89c3015e26ea24cc9a51afe25ba24ac54f13e9112e16580af04ca0ecc2de82b706461a9209dc2dd06fa1a9c294890f1116168c6bf890a81230df416e809102762594225849484730df411c88d0889736fc3be89130efe1c442f5818b0cb21914315854108ce106c221859f07ae112c1ca870b12bd112e2a18a430eaa150c2498d9b1b9a1264585413b8c8a18ac09d83c98a5222fa048c3c90896168c0c589570c7635fc2f5859f1b36302c0b285c10b8a1d6c048825d137912562a78924889725941e4c54306fa0b7432c86450c561a9c38c85eb0b4636fc3be85290e3a366c60582b502ca10a43ad85b70eaa125432a83230f6a1edc485888b01c63142002c5f5000907ae1c481ea83d307a447f852511e90c361618d1c84430e441e441e9861a1c6c225867d03d225b4390865706ee33dc37f8d851b221f9c3f58881128600b411082b483d31c841bb86ff1b0a36441c488730f1a1e240f4802d0a5a0ad233ec44b06ee1bfc6c884890a861c9c33e886110be0af2393c7270a8612241bb86ff1b220e243a787f30fea0af23a7c72707121d1e294886c88971c6c22587438cfa25b239cc26911611ca62cf89608897112c3908729128207ac43f47298a52241c0f5886c8897112c393c38f0e4d112e3948645089621fa397c64f09cd112e2a187e50fc2112c0be89130912153c60582bd124a106417284670a82333438980ab09e11ca62a18c1d0a52168c3da87b70a9e366c605867f056a242c481817d0b8231cc436854107fa0b946c888bf199a0e7419288a5018202ac571472782f631b42e783588e4b14a44be4721871e05ec2a381f507c61bfc65881db00ce04d238dc71912c90f2e1c783ca8e3314a4487430d8aba23fa110c12109e611e4322862b0a5a155c1108a230e421c643a9875f06191c5e1928d1e87fb18ec1fe47158256095a386c76b0b6a308c62c458b84b60b0c14145738ae6162a385c5fb1b29024632f85730b160244171818081ff03fc09c46a584460c6a0f5c1eb0a7e1c8c35241558bd60552383c6db05e91c161b18228839f073c67b470380da0b52380c3eb07811bfe173817d06ad1bf669387708df70e1c34f46dd85961b722c5c4891a0d08a6192837d05ba190432e86970452)) (q (ReplayFast.packedGroup 6 0x14fc392898c891f123c29f853b130d123e4c9854113d50f3e30c83ce82e3122432f84ff091e12d425882df17f208d40b8448f8906385c2ba84ff02fa08dc2e085c9082b105425a84b30c720eea223c8fb02f614b41ee838f11f5105627f865f1b72300c20a84e500da111a1ddc4ff1b3612241dd8075081a300c30484b4887f15dc32f84c90c46123c2418799005907f621f81fc888f103c61e8475088e1742362c0dd0d6f07a41d946b18d620e241c389708d6327041c5897689fb0b7c27e466f82a637d20b8c17109c9181e2f186e48b6b0d9c45544798172330c67f4347831e2baa0aac53108fa11e40aa83470ef616d433744258c0e19921eac4c90cbe172421483d48563178c15840b5884a02d4230467b8586059a2e9c5690ba5176e2b485db0e66314a1a2c67b06891a9e64d81ee8c071ddc30186071a91180e63286030eed057e1b2815e8d4b0df4106469b8baa199234bc4c901b208cc12783048b0335b41ab83590c2a186417385c30b8e09cc2c08591077200b2138c2e504e20d72349c0011a022ffa342cae5174a06545a6467d879a12da08dc11b1b9a34c2339c4c905be183460c416d994205b22b9c5690ae519c61b6835a8c7b33f4477463b8006237a12bc38704ad17de2fa86b08bbf15842b18bb08b6f1c6449845738bbe17da264c5730b6e13242d189648b6f13242b985b70b461c62307c38b070e21a2305c3eb08ad182630986111b11177600188e88b730d9447845b78ae6132431e85a3126113c667e84f0894b129449945ad916a31fc473459b8cda19ac2da860a8aff1dfc68845738c7a15b62b689328adf166c4d3450d86da14322b6c4a512d114ae12d808185860202158c25d06ca0ac217fc64b05fd132631d84c90c7a24b2288c4230a41132626485290c76242a286c38f1b3d13f61b68356899318ec4ab44a78be614d433344a58a52244224cc8f50472237a208c59f0b3628421fbc41107ed11ee0458180889719243a244278c82199a20cc17b029d105670b85670803055c601436b85ce0d7219fc06d022d0be61f6865085531c1c3b8428d84de3372144c3730db9080632f857283f308040fc42598d26037c0ef423b917e14a4468423980061d0a0fdc07503f508ae05b8c2483f701b423a417585ba1cea0b7c003129d05b612f834082cf175c253415d87720f4a0aac6e90e6217720a2c6391b7503c62eb89b08123168c48540138c1210d2001c37d051236fc3bd86770bd6191416e815d02ce000c31381550baa360c2938013067e144428688bf1afe15a4485401380060a241be815d0a4e17546df877b0cee360c0b380f1000a22fc2d1890b0dba2292001c16704ea0574048837d051236fc3bf80f10c8a0b743f187df02ea05bc0b6800311a2168c4ab86dd122622dc2eb841d0d0a11ec1b5856d0ade004a001c16d02de1f7c3f1849306fa36fc3be871d0dbe1b6c32282dd064a18b42d1831d0caa255c2d386390bce160c48982050bae107417c82f5028a000c19f87790d3615b4679417581e2001445b817511a21b740e9c5a312ad05d616e837d1b7e1dec37483470b6e001445b877d0dbe191432e83250c5a13f418d84bf08fa088c154416782ba059c24c81698a4e222a0b3c15d06fa0a246df877b0dd21dfc2f582dd0cba226c12e85d90eb61d740b7816d10fe07d40b385bb083a244a0b3c87f0fbe1f8c144837d0ada15bc0e9415d81220df41448dbf0ef619dc0fd85d51b0608e40ae88c70b4635fc4a2415d851202440fd82390c4e0df40aa85d51b7e1dec33b8d830efa1b7c3bf873d0bd603c4322865d0676120c613805702ea059419f8d9b1c2e147c29685470b8210642e784290b4605742dd8d8d0ada15bc0b3863d041e08643e886790226109a0b3c37d05ba1e743d088c1117e23144338467094e059c0b483210e2619cc14d823b0d8a08aa0bac289012207ec11c862706fa05542ea8dbf0ef619dc6c186e90efe1cf43be80f10c8a0b7419d8005068e09642dc828d0b4618f419d8057184e120c36f837d05ba05d416586dd0896144c48e87d10cf2242c43b811308ce150433e87130b7a170405382b91816088c190893a82eb229445788a702ea129a146cc271182227c16588bf0b72096438785a31bfe18e42f3828d0522084410b80970afd08e61be85d50932191416e833b1126120c6138057111a222c233841b0802059470b851f0a5a151c2e7871310c608e4055888288030df424c8c27111a17546df877b05ba222c20d833b00ae1ba400283471106096411ccc27111a1e4c3c88dbf0efa1b7c3bf873d0e2217ac3228467094e0b042cf88950bf608e443185410e26110c05383d705721c2c1118321112108e62fd85470722385c26482b683f70244144823903f6168c25241fb8122124c1be82891b7e1df436f877f0e7a1c442f5864505ba253444d8483184e09742ec89250eb61b240b284191c2e366c20a89130a5a151c4a0856f08ce129c295887f0642110c16187350d8e07ea11cc23911a218b41be8dbf0efa0b7432283250e3a168c36d865509de25344ab84830c72179c25a8583021210022bfc4670b5a10d211cc37d1b7e1dec374823911350aa6143894081230aa41be82891b7e1dec33b80f10676024449a85d51b06230c25ec5a31afe24b2154c28901e20cec04882a883a719c435b8051145a) (q (ReplayFast.packedGroup 6 0x179600a8c308bc3005461045db802a2fea2d7c01518f5166600a8c728b1f0054640402d802a00b203cc01500f1161630f86170c36184c375457b81be1b12180c15b0601111e16f844684cf150c13343cf8c420f3a2aac67512d902d62aa80b48777186c1dd433988ce0ce2146c661051912a60cf84a887e303841f8448b89161c022bbc4c919c502b626480ac860b1324182430989920c22183c4c9060d0c5e26483168ae7195c2c7456b837608d2289c36711a513b633b86e905b6360c2d7834089d3066c0d68b2c8983184430984e888d3052c0a486548153106c23480a9088912a6024804b0943066c0cb8aa6892f03f43cb8cc2891b056c3838300887b25a4488852712950fc622780ba8457198416f8bf8825f02dc2fe8393198902d600a85fd0c9e0fc42cc822b016a08c463d848d025e13b2213c53b0a8226421ddc15b09520c0219cc41b0bda110a154c487186903ee1658d0b012a06f407d428f8bb2096c1618280824f04f40a48a9880d7005430c862107761c04016406984de0ada033c39d19b1019655c8b8b05362e4201ec01500961dba01dc19b035a2c8201bc38502422cf41d68b44802f0bbc5c040158fce1f843da80150a521efa00ac7b5002a005c31c875d0f99005e00b85270f91005601b8843002a15ec4234015802a201401b88431066196432485271096005c6138639106e214c21e841b188220042b9877e80730d9430140378a521ed200ac7e7002a1f843ec8627006e00e401d881b0006209c67e880f18220d9c105832505b20aa201dc03b092e1f8201dc7e70fb2000c01d8cfd0f5d00ee3f087d90fce190401c85690cb200dc01d8529101500ee6088367064a0b643484039806e1f9c3f087d90c4e190400a865900ce00f403480650ee21c740938339007220fc40f8813064a0d9c2138654807300ec3ec80390fcd00ee09380650ed630043b8871d0dbe01ac3f387e10fb2189c00a803b007a161c2c286110c2618542de828f0942201c4048815101636fc1c485230fda1a8440844a180ca1dc438e87e70fc21f64313864109421954192849689431f8401b836700d2019c093833900ca1dc43f387d90c4e190432c803d084e125e2948816884f1b6c19282d9092e0bdc2508a3c851f190440d8841101e210c2c9832505b21b0c11186550a5a0c7c277811f0982139c41e41278fb2005401d803d099233f42c3883f103e08e441640658fc200dc2f187d90c4e0054032406b8fc200dc2f187d90c4e005409380658cca0d940328cfd104501963f087d90c4e00dc2f1866500ce0194034806b084d049e3f387e10fb200dc32080150cb21dc42cf88530ad600ec01e859f0b0e13244108843102a0d9c2bb4037806e1d143c840378fb200dc01d81270ff60994165882f051e179c2d1882c824f1f9c3ec80370076000c3fc82650596208414785e70b46207a01cc0030f4d005628980150eb61794093862509921f9c3ec86290e2a1dac60087710e3a18e43208039007a12cc2bd84ef0bc219542ed8c270e491c56608866506ca20222edc7e704ea196438a85f308363104414884504ba1fdc2ed47158eb21f9a314c5e10fce1f6409384c90c4a18543ad80150bca190401c803d199a0d7c33287710ed61c7460087c9184e1a84259857b09de19543908c410d521fba2f0c5270eb5049e00b875b0fb200ec01e81270a26149c3ab4513807a00ec09387d910aa168c42b443d98821dfc39e853b002e18942f985e111560d7c28982c102ce1f4a00ac75b007600f400a86390b12179c40180170a4e1ff200bc039007a1d4a00ac7d90eca005440085a30ffd00563f38037007609943a282cb0e2a0a3c1b985c1002a005c24185470a31005e3f3882b0006207200ac641002e00540c08e1b10922144425882b10221fc431485eb08791d963ad87650eba149c42a47658a4e215a3aec5a30fb11d6e41a803b007a1d6c09388308eb7168c41942f5864a0b6417a4759904a000c40c47579096168c424468788fa1a1c6774753890612da3a7c27d17711cce30a87328e8b0dbc38a473b835206845984735958e069454947338c4212da398c6110c2e12da393cb631a522c9a392c81d10220c944274721903220ec192880c8e2b0b2c289457b807200f427f84b2887b0e0c16d83630e291036003843d0af50576206815c8e1b05cc17383c6860334cc26483008e0f12a425786228e0b17744b446ff8b3e23e20aac64b05ba0552155c0df05551bee0f780ef058d1bc649f86ef91ba000c47946e58862244236ec7b30fba000c3d546cf8a4e246a364c3a107520d52363c5271315183629185291339182606981ee85570aac6fe45cb91a625b41b189008b93143444e45b78a9608d2286c90106ca25b224ac24501a60b22247c2510439111e264860d0b95109e1b3879e845f106c11744158be6109a178c59511f105e615a817905e10f2e16f850c82e323ec0b88415143227fc42b88590a7e0f2c4d44415888e2862133c5750b92173c2e084ff1c2e122420a42118bce08441334447888e150424a44479352215c1c789a910b215420b8c8fb088e259c24781710c110eee025804f09d905c660583bb0a8214b42118839106e05c438c89e6877714b430884c90b6e15d427f8c8d0c720eec11a84b28c13111c43d457785b20c9424b448f888e259c49e848f184e) (ReplayFast.packedGroup 6 0x5561be8154884f14d42134421890a19f20e5c1cb092d0eee30b83ba820f108424540138bae004a013c027020d1036068840c8fdb065c59f46a38d46064c0cf8a268d4729140c88a288d1b1a3459c427b970609ec534403b8d4600ec54b8197156d143e5ef850f17291ed644c88890006221a36eca8d15a60bbc56445ab881216aa353c6dd0fd514be29786a7123614ec49c452f9286253c29789268a431ed429047a797e617fc5ef4217842e1e9a34ac87f110221f42ea8694899719243338c7d0995062607b8bbf05be06223f3cd810c01021e60d808706b11e465308a59034a29ba37dc0e1198514864f189e08937120c29041e58baa175c48941d183a231720eac1e50f2103160ea80c483cb079424d8b4289f31bec27c47e181a2035c0658a4c8e770b9401641d581a61cea007c1d5001d1f4e3e987658fc2063c3b247e19566063455147d992261b1e23389248c1b18344c786c712f11836306897b0c1a14944bf476f8ede1f640c7818d152d1f6655b81a116411f4e5968ac303422d9a3d7c0ad0f5d1f4643e85a310ed1f3615a83f88f932f645c981991675147e6c881730a3d038e07183068a17056c6a9443380e201b42854035806a00bc21946fb8df606640c68b748f7f25a447e8363119d12de12884b68f5b167c43e46ad8b8233c22dec5bd0d59163e2c787ac8f6b168c2cf89de8f63374c6e347af82b63152216c42d03bd19f631c867c8f5b18e433e802c8f4f18e46b3445b8b5e116a20bc02d0b1e0f0200bcafd002e2e42078c5d50bb203c2208c411082e28322d2c6330d3516862d285a08f17065c0ca8ae88d031a040c8818d16791a065b78197162110ce3408a76801310cc00445a581a61e2a2d0c78b01ae033c536456f97ce066459f44658ade268c2cf89a0863316942d385a114150c4e189831917150f961f284648adf168c2b747a183462d823cec0430f391e1e0ce8a9089d32a8c2748b528e4f03542048ca483ab034c0ea44658e4e119455481ad161d0c461888b1e801f003c0ea46fb9622064c5a146f7831a065c0cc8b7c8d17034c37d400f81ae1e1a004c0090f42003a340c5ff1509003e01a86810d1610cc708800f0ded1e863458d648f3b01140208a948f332b7c0cb8a988eb32e5c5b8818d167d1b8e12486e28e0f1c1c53344b780921d62251c23d17110f9623284a30336065c548401f896e0f9400f80788f2f094412a83028f171e2c06680d514f11e2e53380d1172d03163c58ab7018a299a063c0c70f321e5a3cac79515851e6606880cb14951e5e53680c51585031e06680d5018e29423cac4e9175107960ca819915b907560f281d515b11e4655b8b21035e2e6a3c5c0cd018e29323c4c31506591e1e0648ac28ecb065458d473b8192033c5254735833a065457b4705832a297a371c40b0dc507360e68c6a8deb073411a42f385da0bcc5dd45d18e0a23fa119c24d0465163637a83688a3f33fc01643cf85ce0f3a00ac35706b2005430c85c70b190a966c8838f0549128e58b8b63032a2aba232c465034e06440d18a9288cb1c9c0c7818d153910961ea873b031a064c55343d587aa1cec39a43d595522c3c0d78b688643128c219890485c3000c4b3405785be23fc16f88ed05be14a447888d51202192c3d687b10f660dfc17082e30c42186416b88fd0c4e149c47a82bd184e174402b852d0a8623bc43583d50cd623cc2f9841b0242147c3bf877d02ca1c4436f871d00b202a4190831d08d208f4652846507b2110a1bfc42505be0dfc47f87b305c20b8c31085d10e8a149c4764425884a0df44b6837f0fd60b8417182df0c421d9429385d10e8902be1b980ae884b23a43d5837f05c20b8c310842511be17462a382bc884b0b7c293876486ff10941bf838306f70dec475437f91020df4434437986f20dfc1bd88a086f321941bc8868884b0b7c43588d5071224020b5c36504ba178c212834082ab05ac0aa457184ca15c42f385d08f07149c485403984ba00e23bcc5eb02c309741b281608eef03dc69647758c2a1884258473b831e1cea381c0730e051dbe5558b5d032a2c423b2c8d7122a0df4476475d86f223aa3adcb7715f60bbc5b541f180ea045c1f2416383e2058a3acc0df00f11d3e52a8a7f05de29c2239c47308e201e213cca810e9e09e413f8a7c8e9f1d3c53847579bf214e42a0891a8d4f14c429a8918866709240a486a706651d4e1c381c68e8b253c47a837d11bd1c96038807705a90c6e325831a8e432c740ca8ab4855f0abc65f85d085ff18cc1b182fe8e2b2ef45f482ef16111a961228ca48aa7154c30f407f80fe1a92383ca5b032a29320b9c2e702e60d5a380c3250c8a1952375c9670d8b168c4b546a1871a02ba348cc77046519d64b589590b46259a1f2c3e5096918a618282e1046513b61b184ec888f0db4223462584a20c1223ac26f071a0aea089c3cd022600b2019c5d90065039e07384748b1702140c0458183f6159a21ac02f006a106c2eb8467086915f62e2857485f70bec2be42198bce09a41b884c504320a4a019c02f0066162a00ac0150b0110fe00a843e87ab00541ea4179802a05e230fc01519610af600a82bc8aa300542a84107802a041a15fc015057d0fa600a83e88267005409940e3802a038a058c015016108de00a82368c37005466845bf802a16fa28bc0150a2d))))) (q (q (q (ReplayFast.packedGroup 6 0x70e20e851482a305440e182e3846a04c417183068eaf18443fe45378eae37e44a78537124d104e0f685bd0d5a104a0ddc0fd0376337a430c7b51139217e5f682ed161921264838533130118a6090871685032124621424d849a18a2135c5e30eba09ac1404859809632ea42bc849027115fe22287110afd215631386410d31071e45c81c71142000c45a462981b218a237ec63318220d9c37e475d8bc61992343c75d0d0e26aa357c6490dce14c423e86ae883f107c28a46438ff2250c321896a8feb1b043fa445988b22bfc54581a915f1116622c8a8f031e2bea22cc19d03262a221fbcdb108b217e41fb483b8dbe1c5a343c68710751d76343875d13251ffe14589448ebb14fc298899a8d0f14e429f89f88cfb113445c875d120111363a988d507022282213c7ff0cfa1a1a04dc09b089a026c21385310a72260a16dc16505b5214e6d583068e2f191438b4841908223b2428c32511b520b60fd8c14889b109c41642b3817e0acc157413b889a04ea427c0e11865126e6e4849a89cf3724273461b9b92186a157cdc9055d0a366e4828c8277372409d43bb9b920eea246cdc909190c066e48300813f372404f40279b92009a056cdc9015911266e484489097372445648499b9235e23b3cdc91ad5023e6e4808e8c4737243b344d79b92135a0b1cdc90c4504b60968115066e058a423c335066e11ca422c937104f209c499484388d23292420c8d7000624420c3c0d5030d1d4e1be8752907f21e429c8946907b190432588e6906320ac4148880843b0f3410e412b825620c241dca070a66280241cc36d0aed08361c4820c906f066c5a2483595be2b3c18a8a9c906714fc620886e905320a4439853110e91b06360888906c622120bbcd9102ed20c65018533141120be4ca8531133920b64f4853f1309201640284ce905720a44a18533129d20a629c853f127104ae29c812a904f236c00188f0904b23f41be88e689bb209426e819d03322a92412cce1176520460458d70900f091c36c4637884618da37bc8070326066458a46878ffe1a1c40886f7162d19f60cf8810868f19f41a381ab033e06cc55443478cfa0d1c5b481a7158d19f641288270cfa2d8a413c193033a2aba412c347175918c632486310d31208e2a0853f12310dee1bd8900901317ac2f989208a2b14c428a42db86c60b6a2b8c1650ae10c5e07f83168d0f064c404426d8bf609b2326c64d0d0d10fe16f843e8073178c01c46a186de1a82410c8f9112a0d944af45b78b6e36aa251c2450945207e00e805f0231206e0c28d4d186d130e5f084c3167d126e264849a8fef00bc37146f982921be23d0c5bd03da1ab461c821e8df304fc0a68b2e83431be43d08ab903422c8a3d0c18f031a2a620cbc7f7032e1e845924801973a0c545c64197832e064458a47f7974a2d340c68b788b17050440087f717410cfe19f80a08a3f03dc2c541778a3e05dc01647af8c82364c32a44e7895e1eba08ecdb91b9a34cc08e807509cd0226036808884072c145e582ef176d07fe10181fe8ec71904325881a89cf122427284e70c9e1d8a1bac39906e92076308861309cd206e32389d48edb18e40ae474189fe0ab2202c409081610145fb414182960502380c0d9037a3182188c31116450bce1798b0105d62c1a127c24f189d061e20381868d6f13fc64544fb880e13ea32cc62d0e01187e32c85f504b61d022dfc38f0c3d145623e851484a7011402d412f871e318c09783a7059a1db4641403d84a600f2217c38f07bd04ce0bd85bf02650b4e2fd82ba85730b4c35b42858bb20b0c12d828484db09b415c4411882210ba34fc6410d3d206629d88aa8c37333c30d80ac8203032c0808d40902f14b41bb861f82f6078430f4815871e334a12bc63304ad204e1c784fc8eab193416e87548f5f19843d7449b8c3235ea216c11f1a110a7e21681dc81132eac050808909350a7614e829f1789105e2d7841686eb0d741ba480796c2069459247ff8ffe201c5d6481190122d8c0d88b0e901f114423c4571901e20340d18aa6882715c41328dc4877b104c1de480f834e20323ffc8070ffd20365758b7d03422d5a405cbf516b6068c5bf412588ae049422c41f387e200940f94347901606441a3480b96fa066c55a4807900e1bdc58e819f162d20260d281ab164d201e0c8818d16ad201639a8a8e8e0b29bc3828a5290072bac5ab819517590b6e31982db068905060a0814d164520060a4813d16911ffe5b481a316611ff630b84b08ff7024448847f591fe23441b0889a8c1f0e241c188d486f30de430746c58d8a2562307c1c70c1e1fd23fcc6490c962372289c96d0a262272371c14d0dc51fde09f8b2e8feb22041c288ea8fe716e4447440f8826103c1e042b984620ae2360c36506ce22f22eec8ff0bba25a2196c3fb065914562f586c10a291fc60bd85da8fdf2c2c5f582ef17811e1e56381ad16611c86390896a85c3258c47d82e111c91da632087688bbb17744b64721926e240411c88ea8df32c4c556819516bd1a8e01186f88cfb06a455e44d3924e248c477800311b110962128ac1165606845b24425884a2ac40ca8b18884b063c0c68aa087ab10941ea872103321e1a268c6a3146228940d58a2e892f03f4696440d90fa2204435800310d1073e1fd840c839b07340e7448b89a2134a212c1650849) (ReplayFast.packedGroup 6 0x18c0af8165036a11a42d48ca489571dac60084a988ce17ac293891b0c92199c419842f09a5052e63288170ccd04f664f814b027a326224cc6f1128503ee1c68cfd0cc20dbc07d445b82e605da17fcc8705fd111e49f86ef0432111a225c3830071111e2d1893a881b12041fe8db90e7503d6240804b0c9e03d425843b59b7213546b043398b3e254207ac15d0b2101d645e88f30f2a23c2014c0f519d604e409b8585096a12cc014807519cd0c7e0908325168d02c60bf80b08477217c5f8422f8dae1bca0b3c1670e86012a0b3c22f0c82059c3a08543085e057c11d8965063e1d7c60086a9124a3464255431f83ca1f7c3f18641009618ac27786550b3e169c4af8d19124a1f642a0803f01a6177a11dc1670e8210bc0af822f009613bc2a78641063e08ec38c431f8ebe300429486a9120508ee2cf823b0a52243211dc4890c9e02b4294823b0cb2235a11cc5250932252a0b3c167045f13fc2b6416782ce23fc025816b847223a20b3c04b0aba012c093c2390af1012e27f893709fe24cc32084ef024e24d4313822f111e05ac32a8323126217ac42a859f02ce00e41af85b9125e230c02b86610c9e012a0b5c7610ebe1ba433b8c01182205ac34f88c309e223c2117c4ff126624d409384ef1262189c2f585a30f5e24b46bf88511185059e31686410c0d049e27f89330c82141428184ef02ce236c4138753085e049c6318cfd1256245c46184a71a6a19620b3c15f0712236a047c5c70b860384047415f90fe08bc3b58c0111020ce40b384ef110221fc2238863045e1dac61187710e3a21a40af886b19fa219c32c887c82cf21fc440887b045e1dac60087710e3a21f43618dbf0a5a059c43988291066108c2ba887109e621a41bc840d0cb233f44334167910221ec43f822f0ed6300443e8dbf06ee1b0c2968641089621e43b886df0c9e059c0e38869081a10fc43383b505b20c94111831f1a32047c6a28df882cf112c43c887f10f6111c431822f0ee61cf41618d1910de059c436444b8f5a21ea223c40d0cc221fc117876b180222041b7886918fe071c1a0c38d19fa03ee16580fb1aee104a19cc1c718fe21a2117c87b045e1d1c438422f8fa221f4117859f10f108be2ea888110fa189c332835f0c8218e411784471c2e15d4613833910da21bc30c864f08ce1034439805f199a14ec10881c7007e0b0c43143398cbe0ad470b85750906058c049801a845f2204296834110f6116c439844b0efe1c4439e886d0a4e14a443a88710a8a21bc2338339045e0f5c43c869506be18e4436840d1992018c30c817d02fe33340e3867b10c636ec10883cd005911ce6f287270c01116e2a1844790ea149c436434190ee21ec2d1887c82070b741a0401b8036040a21fc01b088d109600d884682ef006c0bb44178036116a099c01b02650f8e00d861a87b3006c20b439180361fc2071c01b01c50cb600d858e8627006c2a94311803611ca089c01b022502d600d80b485ff006c21f4179803605e215ec01b0ce508de00d82bc83c3006c2a840b1803602c20dbc01b046d060600d8516824f006c2f2407980361782031c01b0bb5018600d85ae80bf006c2cc402d803600b202ec01b00f1013e02783131001013e1888b26809b06b458e404b891a0c1a024c199157900fe2f587e6803b02ac1c2883480371f943d5806100361e6c1c686a68037006c030806300ba1e34026804900960a5c1ca801d0f8e04845538b3707420e7c14d81d4803b1fac325801b0faa17ac031806106ee19b43be871d10b21f7427784ff0c4e196432a881f0f460c8c41c401b8fd61f542f5806300c20ddc336877f0da601743c6805f009e0074025801b071a1eac0e38181007e1f1c2a185490f961ef4292830d0f821e4c27f8481098a13046ea403f807e1ef42a2876c807f01743c6806100361eac0908377071a071c0c087eb0faa17ac031866d0f021acc3c2804f009a00fc024804b01562a540db8aa1044a0e742ad81270eca03541ec8ca483031fac3ea85eb00c619b43c086b300ba1e340b28cb90a8a150c3de8c570f8d006e3f587d50bd6018c03083770cda1dec3d984ed003a017400d81810f1a1e1401f804900960784212839f073a155c2ad876f001e06843ee87d3048a1be4001832c83c30e84030c06100c701743c687eb0a7214fc2a087cb0f8e153c3de406180ba1e34024804b00c2018c40184a90f0d018e024805d0f1a012c03085710fd61f542f581e30f5601f43e3856310b101862af805d0f1a012402583e519721f542a2855b0f7a13a423387b680bb1fac3ea805d02ca018403187b302f61f2c0fa83e30a9615343e3841f0f79018e030805d02ca1fac3ea85eb00921eac17f8161000a1e8c3c9879b06e603ea030c05d02ca0e443f5405d8fd61f542f585d500be017403080630f56192c353838f102630a40f0879f0f2614b431985b48edb1f2c29387b687230e3c1c887b3038e00143d54425809e012402584248e77358467284b30eda138a081c1030e76060226fc4df033a066454f479580ae212a2f9c8df0a4e235a2bfc5410be602ac2bf46a5975e2bb40ca8b5887fb139440e848107fa331a069c14901a61a923c5c1ab034a2d32274c7950f1613a2441c5fd08e921965ca8ad7031e2dba3fecb4f031a2e9a22cc3d5046a1162140c28109aa33aa0b6c16d0cc9)) (q (ReplayFast.packedGroup 6 0x59444d83c70cf6071a005c00b002625b4073841b0096175c4b485d1008e10640af404791d219042bf85410712071c01f85a30e260e341608957014e18e404a8dbd0e02160a005c01312da25a432080e7083617b402585d7126a168c4ab8047113617444748133085e071c0af8cfd071a15040f583891282150c0b3811d0015011e2f3896d00fa1772009c0e70836012c2eb81450026011c02c80750ef619dc2d18529125a35fc2f388c31b0623c403ecc2b0d42072203ac0590c8217b420a8dbf18821aa4296815f029612641bb816703ea159c2268c0b1b3605e40748265059617042e281ff056d0166320805900ea105462086a90a5a044c37840758efe1dec39e86770a52301c44783670fe619ec27888c280b3122402c877b0cee14a4603859f111e24bc1b387f30c9e02b446140598c8236fc354837702be078402c87730a521fcc60340598c821aa40af8dbf06ee078422685d70bda1cf430082c10c821aa40af8dbf06ee07842a180f51aea05e2023c4a500270514073841b0bda012c2eb80130fae1f6c023889900b201d4467863304ce190c49f8667007e22ac3bf877d06be1efc38886df0722018c221815f02ca239c1ff838900fa0b6409080d3063901d60a28013008e2264073841b009601d4262817b02be15fc2784075828a004c023889900b2039c02588fd00ea22643ed87d70cae106c2f685d70c8624fc333803f0efe1df43888443088a239c1ed80c9048e35fc4aa85690c5e174c2d9875504c60984163847f0da901d647e848309fe150c6cd8c0b11ce1cec1fe81650b82001437a80af038d0166073852d0a8206042ba8e1702be099c2e085cf085205940bd817911ce209447e820f00fe0d7c6c640478026120c0a2865f01ce17b402580470992028c0b1863f00b214b42a08181187e057c0bd88e702c223f202cc5ed0bae199c01f877f0ef60b0c33b81c719fa23f41b284f70c0a1a6a023c013028a039c4678c110ed630046208267127d004e073814500b2004c2f685d7008e1b0403a404780b2099c02341138b7e057a023c04b01ce05142cf8113083617b42eb80470efe1dec388873d0cee180460382c106be0e440c0815f088a15fc05381c70bf611d2089c0e7028a016400985ed0bae232c44a836700eb099c0e640598026051407385ed0096175c02c807501ea167c44a8641026613c207ac6ff0153000c2cf88e281470dfc01c805680eb197c25d84c905d2124c3278201045601d41bf80390f69016600981450c82189c24180e7083617b402585d7008e1dfc3be877b0e1e1c4439e871d0cee10d43008c070b3e16a42d382c106be028c07a81f10b460e44031811302be059449d87cf11c21504054805883e31bbc3da853b04fa09dc2b98a1b0ab62872089c48305be0e440318c8702be05f42bf8541038e110c22283d7014e09b402f802d065a044c1e040f58ca202b4410404781ce060420a4013828a039c02580130c4e190420d85ed0bae03d4223853b188200fc3bf877d0e1e1c4438e8435088611142d1804707fe03242d48d7f11c2000c47b8419098a057c0b280599086016207ac4c9092635fc3d880f50a8615f2009c14501ce17b42eb8267002607360c0801080270d7c13a81450c82039c20d85ed0096175c1338181082a00fc3bf877d05821c3c388871d086a110c22285a3008e0f5c1ff80c90b3e07341b18013127637fc47084190cb2057c27a857f100d004e31c85e70422004c04b8d0d0e7216f434882f0839b22ec46480030c72179c10b8211117a004c04b87a08393057c2bf81c6828b039c4b586270a5224dc2d189590c7207240e687710db607c46bf8d6711a608140a282f511d507c64b585a312b207240e6876b18461dc438e85d70c72120c44e867b038e23ac0f888d3064a0b6432c8a3f0df907c63138cfd1202143467d82dd04ba057c1a28165029d07366038145113a144c33d84f10a1905161af81451afe08441e685cb00c605f40bf802c83931d343a587490dbe19dc3688c070392179c6bf88d304ce172c4a184190d42057c47583790c51072644e85130a1a106467e837902be0c340e341b58a8214f44a1418181ce14b429d85410a5e385c378817b02bd04ce1618601007e1d242968c010b7e11b2073c925026614b44918627124e149c48d854702be150c0da804b0bae236432282bf038e17bc269803f11560b04161835f0b4614a444680630302247448b873904d208446bf85e7052607340bf817d0c720cb40f880e71182072418f42bf924e0a5c49188d90c8a04cc296804b0bae1b0c2938003007e134c3be877b123618f41c6871d0cee06d42a382bf1182196460884f502be05942d4868b00b104ce49388d909a6119c09981c7071a11ac294891688db17dc0af413392461d2c3a486771802301c293820d06be246c099815e88d7249c2f589230096175c300859f0582247c6ba86cf0aea017c70b44678bd6248c02585d718fe0e1c3bf85290a4e168c42a873d122e246c48e835f0c0215d470b82c300be084444641b58a862462025c467124e11ac26486c708ce06d448c84630a52149c02589171236150c6728c3f0ace15ac1fe446b8d8e119c0da89190a52149c48b8267123506d625487810d661df438e84670a4e246c2558529122e19243dd87b908da11ac4918627180e0d7c46c84d30832) (q (ReplayFast.packedGroup 6 0xd1c0c58427023e071c1bc81cd0af611e42e581630f7e1c5c656869e838b07145f740bb868e062c05d80df101e04ca05dc3470316109c26883b3195e008405d857b01c213241408566838b2dec0c88ba681df124c15683f30015006e00d80ef16ae158c5aa81c507fa153c154853912960ebc3298b448553253c107896c838b06d44158c271046249a00dc0ef16ae28840c58427164e1f340ce8a9d01160aa400d81c5109e11c42b08ce8838b01f45ab80ef16a6159c21884ff055d006e3e6808b003603dc0c1802d184e044c4278c4b18ba159c6ba8651091903be0778b5703162bd40e2842700fa2c9c3e6819d153a0acc427847106420f445a842b38ace0c842ac8b50838b2bd45ab856316aa127c49b853f0a7224a4100892a81df0acc6eb81c5099203bc15642b396ae062c2138b271aa603dc6e6819d00da204454e40798a12141c03c42719206002c490420b808604fc3c441f9841618d417d40f581ea0aca0d6c27103f20d72057c0af16462ae40d68b9c850f002c4884231850e1c2c11883e8824b389c1e883bd00e2049215fc12110761df215bc6db07de02c2157c9150a7e241a14ec4f903a20752149c3b101d90806100809d8a8630fc0b382770a86153c15a82930ace20b404e429384ee05fc2a182b5003605f40db86c884030b8410085c11815080614982010a86158c2a7881d09ca0ff41f0829980161fea149c2010a86153c15a8167013b150c244872f09ca02742b3420184ee0802148c441072e0f7213bc54f0cfe04ca100c5430a9e366c0dd8d5f0b0230520d2c5a31afe238203ac201034901362b88075009a2ad2139c19b03222aaa136c50f04da06cc0cf8ab684db2b740cd8b9a815f1e640ca8836805308d4057802884cb177413282678a4e085a132c8f5087a18ec4a742558a6e095429742618332295a12ac1f5048f059c2b3422b9212002c4a44133826604ac170421595c62a3c1778acc82f305e4429421185da36e4585420f8a4e245202ec337066a0172004c49d0011080614e8ad105322b72088c02b022107e6139802c82b70954312413382660b82095c00b12290466307837a8013100c0044115846a339202cc059036206cc0d58a9081db09a407683a106b103b635a801281b7242448a8903083e243a037c06f0f41026e122823d1789004e0f6826504da07e42bb826904c218641aa835b04ee0e3c11a85bd0d5a083c07b8cfd01b60a4439c833b00260e8430b86ad0a32026a06dc08b18ba1bec157802d05f2115a04dc235013607540af409b818a08d40f6821505d2185c30886ad0b7a091406d82470c9e026c08c81150962158428380ed00b904663ce81190c1a13743fb87048233056c6da859481b708d432880db02b613fc08c40db8f3a099c208409b8c9e04ac04d820108c211741f680db0455004e0f6820f05d21ab42de827512c62394193801302e21a1c14982af074203140ea848b04220b22157c08b18ba1bec305802c8527266c149897c8027258c19483a1055e0c54598801316850abe5c78013178909de13482610c320d541c781f904ca09a4130861906b60d5430b86ad074215dc11a80f70a3234ac0ac815e84cb09a4130861906aa07b4148838f04ee0992149c52713510806100884913b9036e2b080db0ead09de30c835b0802046c5df87cd0eae036c2b3426584d2098430c8355071e0d6c30b86110d5a1ce428c83f904c909862de873903da09842c9830b04db33f406c42678b160c64232852102b2137429385290ca6213434142658cf20ab2130c73904c1098e19285a311c109863d8895b12c507e6134873903da07e41ce8354848f05742ca422f899e1cd45438199100903e626d8c8501f20d5a115c5270a5224aa10ecd910d45085e4208914825704ac41789ac842308bc1b44201920e14fc298897a828b057c1bc81c711d6051449341ff949e29740ca8a6a83e323f41b28968839b23440e688c70a4e22fa0e6c8d1039a309c1e488c2839b233400588be8393244c0058964834b2f1c5ef829b15d5068e32e8754816318b417a405f80be02c2096c501025906061dd84e6811f173404741798c3a126a0bbc65b0c9901ae030806a804f0084013416391aa22ec1b188e882af06ec0ab408787160e144ec405580aa021a0abc35705ce337a0a5c2f30e29051605588348267002c420411d823a2d3c5bd81a317dd04763c58b7903622c52089c4ff07f903d622982af011e1122077c65f0a36385c30b876681cf03740ab84fd022e00841738d230171032600d8ccc805700ac10e40af89021cea051c7370d9501fe07b833e80fb01f403f8199033a29746bb8a9c80ff200c6bb8a8280fb2eb45938a6b035e35dc55e4075901a016602c81a9034a2a7202ccaaf035e2c5a025cb4d073e2cea009c49501de1822005c04b01ce002c009841b00b2149c4a588df000623d4330807511260dbc1a088df000623d4134836f038e15fc2cf85a302be251c4a2838f02e6179c1aa8d9902ed01d600580e70096004c02c85271296237c00188f50bda175c156807519fa071c63f8c690cf501d64638367002214b429781670819016602580e70016004c023c527129d004e4b6894d0bae17b44b486410a6a129c3bf873d08361c4422183d70b46255c2cf895f0a4624d431c85d11992011c30c864f02be25041c7851519b2) (ReplayFast.packedGroup 6 0x25840438132800b19d44b686270baa00640404003800625b44b58627008202044b385d5000a1bac4ac80198512071c475867d05ba028a002c00312ce25ac4b68041010207342e580190ee21b142f388eb02861c82001c081007a071c2ee80030106239c00281650136252c0a784a48137099c2ee40838bba020401e81c70702020c170400380060104040803d038e0e0432485f518ca1dec2ee84ed039a0dcc3be86df0976057c18b839505c2026c16e8121063a006c191855f0765026e0d288e68007020401e81c7070219242fa8c650ef6177427681cd0efe1b4c12f804109760b041d88d3705c2029c2ea86031afe000c0af809b072a33e41f2853f09a606142a2880280071cf42fa85d50c0210241c086d31a6e097c32e818b0006174c2d184390856239c0808004800723840018954807b1774020803d045204ca01ec0410102030c0af853f007a073414486490cd61df417080cd000605544aa894b0c5e15a40d18477182604ca066c8e70107020c42a40c3808202041c1815f04520df4324880905c2177441288d90baa020c313881880830104489804112ca03340c3800a8083030c06680d50102037c07280411012309c164404181aa178c12e844b0a4e057c4a48041029e0b6c0e640e5819a035448780df818602042f581610072235c066800b0a4e309c3a240d59136225c445800b0a4e309c44940cd8bba211429482168187020444e825d0b9225b44b5862700861d740e3876b184623ac158871f02be059411081328147020c0b6409b86be0d8c18b81cc810323fc2ae809b11da23fc04088f0813723b400588fa810f02d408c815e810704cc2ee8083042e149c61388df02de23d2023c0471229020e04188ff02d624d2041c087024e021c1b28083039a12f44474087810e23b2041c5dd06c623b404180878a5223c2041c00b0103149c61388f4808709d42e4896d1202189c3ae876b184605d4475404187960b8201ec4ed0ef60d8c2cd8ca1181d00c644981691135003e488800b12d210f461384a48003000416181c6800300f4000815f00620e7400783df087900f6007835f0bb20db44b581c711ce25a441e88cf0bd6095a018c00102be09d40fa800f071e364421783b30e0608cc0e38969129600c43bf877d0ef61b4c39e87230cee3044467896b04b61f6c3eb88e70bb217ac41e838701021d441138601019608944ae8409057a24fc0bc8531027a013a018c5ad12d5003e4b588e712d21de447e4001810e062c000835f001e010401883ad007a037c23c81f0807b09d41af818b0106233c1188d91007a04a405782eb0085020e13a870306be062c174824d05c60f94057808305aa09440ad879700860b7c13f851f03fd020e06180e503fe00bc19986ed164e2e3402ac23d0415010e5c28b33032a2b2a018c041001e00041af8087031600c40f8808314ea11e407086e517b50106007800106be021c0c5827507620ebc5e585630aca07dc4b487d70fb607c402a8bdd17b611e41b387e10dc5003e1d0839f001d00f61af803c801f062c1ca800106be0e74007803d846a15dc467836712d1003e1ce818b000200f45c88b21027e01042ad8557172e2e6420380430106003c4738121062a13ec5c4872d01b209045c04043827e010c2d08a67005e09fc5c080d91712128c62440419642062c0ea808314ce09fc5c080d917120c54473403d873a062c000835f007a075427c829d08be020c37d8437029216842b781ef0d761af437087090082296c218859c808305240cc827901b22f1404d8315066100f61ce855b0aae162c01e875917ca2cfc0ca8ad903a211542a484c3127d00f62ab818b01aa07bc35e8709007a2d040c6819516e62b6c62e808308aa10dc53d8be308620fec237403d81aa07bc35d8cab000213ec4738121167200f442d885d021900f61b383328003021c0c58275007a0e64103855b0aae157c1ce839f17aa2f5c5e48001172603540a681ef0d761b8465584fb097604e459d812113ae27644e080a3065d00f601e83a9019a0e9c018c18b04da00ec1398b9515ae156c2ab85b718d601045ed8bdd07ea2c1425d872b006103360c58083007a0e9c53a8b95074a03345e5814903de1ae435e8ca90d3a1c2407781cb18ba1bec0c98b3d086e10c40cc846f05de101c2ab8bdc81df2e5453a80cd03161a045b782351c462c140778e08807b062c5e787030762063c602810b007a065c2a48136831f2e940c58ae50d0a063c60a8b78810f062c35880871389081e1cc83a1073e2e4c3e48bd90876072c0ce8ad48147096c2f782c30bb23044319828b0ee609ac34c86d30e7a081c1048647054218042d580a304590bbe5ef83a717dd08c61b3836113b502ce2fd870d07263184059823085932524163c5f112c90ade660836b195d09ce432827316ba219413981a7156d06be0998187984e09920a1c639056d00c60a18031030d01260d78048856709bc66a42af830a206c07b883884c3137c35241c585be0bfa0dac6f70ffa2dea0c9cbdb0fda2e5a08fc791023e064c130411f94be063453140cf819e32d205dc2e7005900f60da811f099213441a3818b084e08d405d83170502159c070844f08e230ec184803d060d06d60e281b5033e06ac5b041b5974a064c5bc4163904606d4493411f89a20d1c6bb811f191e1fd41658412823f)))) (q (q (ReplayFast.packedGroup 6 0xb9c0a78d910c4208dc0af80fb006a0ae466180490766198400d8db918d6357c29b80cd079e04ec2b34041805603ec0af8c1b029e0084296803504d207a41d682b7075e330c009814d00f900ae0a78c1b004214b401a808700f203aa012c1bb06d6337a011c11b180602243bb4021829e00ac07d8051073e00840128041018201ec0118545054901060128051073e00ac0a780350082040c00981ed0e720a642a282a5043e370c07d839f006a0e842ad80d9038e057c0e68073182a019413182870a8a10f2020c02500420144015804100ce0e8401a807f00dd019603280ed0bfe1a32037c103013a31ac07d81c702be053c01a81cd01ca15140058271050e235c48380ab064a048454c406786a2019a020c14f006a00ac0af8021004a0fe424b8777030604140e680a10d6a01c40f480e50aae33a41564025804201441cf802b01f6053c01a8d6d0046009405081e9012100960a7826906b60b9c6b68063006a004c3d08073022e02141564023806a35dc03780b8804301441cf802b029e00d4134802500460084020806306b600346bb87a10e7201dc03983d3022e1ccc156400d829e01041cf800d073a02460a7826906b6018c01a86610c3218540af81cd02220ab421e832501221adc64588570ac60682048cdb90c460682042c55719150036356800c808300840118025073e053c01a817f010a040c3d0873900ee01cc1e98117055a10f439885a300820ce2028c02b01f6057c0a78035039a306c66c86150c4202440288d850116157c2ab80af01320ab407c84b4815f31ac08a82ac813302bc08883250879014608182e703061514028809d19ee0de40e3815f001609c446b85b1120d024666c82e70c42053c6c88c1b0056024411b8182812300ac07d8379029e2fbc66c82e71836057c01a81cd01160a4c0ad880304222faa015c14f006a0e3c0438c2900f20ae4015810318520594615854b0a9a010a041c48719d101ee1a68d770185010e00580db120d00d608184c5006a05f408786171826086414c4035902a057c1348371186e0e7c67e82df04321314174833b04ea0a9434b8067074215dc11a80f70eee060c08181270b7a01ec04585570ab6010c01a8707022202640418692806b071c00782c5006a105c0058090806b162c3ce815d080a00d465280cf14d21e74383824501a61b64525829b14c9056e0af8caf02aa0e74401415589421e1a0a7c36f027d025e21381db02bd01f604b807c829b01240cf81b31525052e56b81ab1555050e1d48b68827f000c1008264827b080400141398e7a180420486d3054e1b3412d80330ea214ac0008225019600645158b910b760ca4215843900b504de0af838f000a0e3c1bb85d10bd61ed401c8080826b071c161889a81770b9405d412d8406005c0cd86dc814f04dc09c806d014d04a61618030824f0db400941118be623a2024c1b10091043e1b881c4810f0dbc043410b83161162083c53302ed040e1638949020e042c19d81710832309c4b1810311ca057c49e89210242259c1c48d170efa1e0436f86b30e2e073467e836d038e018c05581b88217040c00141078e3624c2081c201129103ae15c802b9756004a00fc01f035e040a00fc01f0762040c03c839f08b605cc2428d91075a059c2a5856700560ee41e68c3b09c613942478305076900ae242810703f604d200fc02b02060e7c22d8485004a042c0b98d9101d6071c16782cd08a2320c30a8189065a142400f40eb80f20e7c6c8845b02e6042c01580eb008e01e414b870302060e7c6c8845b02e6042c01583ad01aa17d41648001021e168c4a284210302045c30c8c37076e056c2e18110821f01e408180d50c8600ac2ab839f1b22116c0b9810b01d613bc1d880010a4e241c08785310dce10b412c410f804a241c35785a307ae242c1e683d881d700946d382c1128225944b681c91136244c4a6853101e2192401f810f083a071c30f855708622872015c103073e116c242810b02e6364403c83ad024e071c3818135079a00ac1dc848f025a045c6b08da3097e073409488930ffe2522015c39f08b6040c0b9848500f21c0c09a81c702160eb41d882d501d6159c2a6822b0056072209ac757096602b408b402b80560f34094812d876e0f8a094c1cd00620b241458782824f01e40858103073e116c24281731b22320c1d1861505ae073408784b50962042411581c907860f34018878306ce07e2087c12f0bfa02dc03083ed0a9a118203cc10300f20b2c0e382d10762043c00180810cfa0b842ee854b0baa159c12581cd025a0c44099410f820601e4165839f1b22116c0858cd90466185430c8775077e0f342cb82c91ba610f2085c39f03c2042a086c555126d042e1cf8173076230ac189866902f6070413781d70e0604d2081c10300060e44156410384ee0ab2080c941024223a2077c839072903b65708b47032a2e7a072c48b02b20bb411740df85be0c12066c14b06060732061c2ab002502f60fa80dd19be029e01080b88147057c3f483890f51026e63585850a2101462bd80bc800f08543a78b87000e1a240284087871e0ec407681bf1835020e2c6868e8087168408780c4808307b42de87391b4100f60f58886803311a4393400380061262002c96b12da000c24c80810c4e001444e85c904ba010c3ae81c70ed6308c47581030b3e) (q (ReplayFast.packedGroup 6 0x1cf436d86df0e3a02c417b831b0cb2090c08481470712102c239827b002d01066df86c3071214b40af802118c602cc25c403d98fe23a200ac0410086144c01e80148087003409f4041827e073400a8201001a0d9c018403d839a0d9c1af813f001a226444880d5111e14944498391007a057a00ac969095a00ec4a0801503a500ee68c81c8806b17dc1c5877f1a321b4c1868924802b04fc0068513095a25a432081cd002a0ddc1c78c6702be0afc474401586be04fc00a8165006a253400481c8806b070c489402d827e323c0b281c91226002468c894d03862502014c3110085001e001839300520e9c44180210a5e000c1c981dd03be09bc006818b053e36ac036815300a600b46418103001633f41d381cd057602540de8006805b0e4c1a78028805718a4474402984de007c6c882bb012a093c1d9402780120fe40af8103000600342ab802706a609bc6a681c701fa03dc01582ad0e4a020a013c55b000600341e280c7001210dc0af810301e2190c2ab852d004e071c0148377073e0e74635858b005a0004161825b0e0e0aa4017c02f007e1da421885a90b4e094a016c003001a00c2014c1c7052a057c001800d01e214b466781cd005200ac11a866f1bea0ecc039835f043604b409a800f05861aac44e402b825200ea014c003199e07340af800d075a1c0c6908098804f057c001838d110633f41d681cd18d60262012c031001200aa011c13d0309008609e842f027a004c0bf817d0042008c15a80ba80430e84010402380420ea40db83548043080408180210046004c0048025000631740458013056a0322012c00900460d7c0af8163001607240f28271122a17b400889108047009400480270006002c70b81db0882241c4898905122a0ddc1af8630804300a40af802500420f54011834d0005008e15a8023004a0f5408180090006017c01683bb0a162efc0f384af0a32170414c82130b1100b601283d5056a000c0bf802d01c60142016c025073a0082011c0250042040c004856707320e7c011800d0005008e0ea848b07aa0f9c011827d0057002c4454029804a009c0ec4025804a31ac009400980520fcc2a282b5001200ac1d4821d00be04fa015c0090a8a309c01482b507e600ac100802d0ace0fdc2198cc2805b057c37d8c6b004100262a28423184e00a415a83f31826049430b802b02be197c1cf839d074200b41808ddd0ace162c07486fb018a07540ac802309ba09841228008805b0e641d0839d00560804014815f07e6309c2a280ef027e05fc04d80510df602e42198566805715141008029013617f461383f308460ad460986130c421244092802b011611ec016800d051a0e3466685e9074e35d403483ab0b0d00ae2a2802902be18dc2b28021071a000a014c3f3004f05ec09e4025885e000a011c4c70e0a06640ce8a48804300ac0104013820604fc00983b1004e057c01481a9052200d460d80410296008c012826f038e0b0c44e85391125010601a801303ee0ea4407402980260e840098565009208d4020802700522c2c5f984071be212ec69740298026159402483b1046a0104013815f034e0ebc0148add15de035c5718a8f048a03cc24f80a31c0100a6014815e8093057c01a804900b20472024c01302be00d401180dd004e0d7c4078081067a0ec408185650f4d0106009815f0ac601041d0880a8083004c020839b0026158c11a8041072e08ec02681cc8083004c2b1802702be2fd40d38af10053012408c4027806a004c0af80630046009c073804104c9009e0328063008200d40098563005220c429b8d39103a13941f58027035a04fa032c15f006a018c011801303ee078c5be8143101e0462031c013006a04fc1d4815680b30ea40094049817a09bc0124041806a0f7409f40358742004e00980298cc204fa009c0290026057c1ea82ad0a3630fc2c24029806a057c009802907a900d6009815f07aa059c6754013806a004c11a8097001a0e640af8013046a025c1cf84f9006a35dc08f844100ce06d201ac003002608d410081670ace139422781130069004e009813e806b177411c88448027004c02c8035012e059c1c684e5089e02fa01ac059002630fc0af800d006a0b9c16f83cf026232bc0e6844f00e602fc29b8ccb071a1fbc5c381910eb500d6006803509b213841f880ad011a0dd41ad4035808200d40244059848e004e6bb815f00b204fc0318097023e019422081b5073e13e4009806784fa00c2032c14f027e025c1a4834b06e9018e0318ceb0acd018e09f81f3006a018c032838d014d019665f851d027e057c0068031073e0e3427c81c70586040a031cd25012d016602c856700060b7c031809701ea170c3384063800633f4053405980b2000c26284c91aee057c1408097023e0e7c01884f904fa0db40da405980060db4031404d87360e5c0a8404987320d6a020c3cf06ba00d62e385cf056609bc0478456805705340248a9d033a2c9a011c059009900860aa8802801b00ac01a80210a5a053c020838f073e004c1ce800d04d2008c6bb815f00a231ac04e849680a303940e6400d80560e3c010852d029e0e7c0098d7702be0104134810b07aa0d6c2208d6d021203fc17383cf0d6e389c29b800d00d500ae0158041829e008429682928057010401580fb06f2306c66c802b004214b43e680bb0126) (ReplayFast.packedGroup 5 0xe741cf80df1672287c06c8b35061e194c0838b41129e155c010400b800a002c00180070796253c1078008801700143fc8003000e204c0b2838f06da007c67e81c7079620542f5800903ea0ecc6ad83370052002c63f83870efe1df436686d30e3a00c400082c300661d4431382a717b61cfc11f8018801717cc0044005802200140058081002a209422680a9016a04ca00ac005000e002c04085eb001200e44308d7f0f623464099400b800a004400382df0a9608040fa81670ace33f41b6838f002a071c00f82a5186e116c30b83b30d2e173c207805d084a03840058075045614d448140058022062c0038005001a25ac09b836d057a1ca200ac38f087d004600382010022020402b8661001a33f41b68379054a1a5c00a896b0b3e25845fc810c802b071c0b3820102be20f42fb877f0efa1b34369873d0e3a005401880138026071c2f780090baa001c01982c30002180415385a90c4e118c00c85670e7e0e841574015838e17dc3bf86d3000e13242a484d70016222c18680010b3e048c48f40118676008c009854902650026004800312d2167c01d895e801307244b6800d002204d40788969095a0024320894d002a118c01f85311a32250200ac00712da0db40e48009054a253425685f912d2190400882df1a32250435f853108fa1df4391801502be040434b8343099900562fc838f02e6153422d806105f9004667e8007827e003400a81cd002e16943b58c01000e071c0158c7f110e00ac00381c70bde073400a80170b4a1dac60087710e3a1dcc39e86d30d9a18cc07880330586096c14782850002180412180d10c8200442d384630bee14b4016815f086e07d42b384ef0caa0cac01a805b03fa011415140358d9a10c4142402d8a5a008412a4007800e00ae00b812b0012011a003c5eb039a005400b80f1027e00ac0088007005a002c2cf890c805b14b4010812f0b3e20fa003c52d004216943b9873d005a346441881f5016e001a016c52d004214bc29b81f502ce159c23184eb016500ae0e68015002e16943b58c010056057c10688e68057005c01581cd002a16943b58c01027e10bc41e894b0d7e129c49f8d19124500ae0e680150b4a1dac600813f11ce1d8c106815f085e04bc4a584a71245005e4b68969095a226c0788017038e04d401e81c7039a18b44b686410bd61f7c3f180150efe1df4366873d0dbe1c74147860104860064016815f071600d40158940805b04fc4b681cd071e07d447483250ea61cfc5ce4017839a25a4316813f12da12b444d85eb0fbe1f8c078801504de0e3401683a9074e0e9447482d31ae60b6419280a5044636a4020877f0efa))) (q (ReplayFast.packedGroup 4 0x223a007c00500060034005815f000e33f40e380110ff217dc3be871d0efe1cf436985ef06f20db418b80090baa195c06f80d9001e24fc3e288910f86237431382c30ea2180409c822500320e7c027400f800e0014001836d01be0814006800b00221fe467e8379038e0c5c0af853f001e00540908b45004a0e7c1618b38802b17dc3bf873d0da61b342f780090baa239c44386270f5e0b0c12d852b061a0a0c0a08601019600ba007c0110016057c29f8007000a000c1b680df040a003467e81c70ff217dc3bf873d0da61b342f7837900121754174800f0f4a239c44382c304b61d4429582830c02032c2d38653086201540e784ca801f0014001800d0022001c67e81c70016057c0908015001e0b0c0f580d5111d00560028003000e33f40e385ef00121754005815f00221fe42fb877f0e7a0924006877d0e3a1b4c1bc836d062e195c153804b0c0200545908663027205243c78726802b000c67e836d01be036400681c7062e057c1cf87030e4a12dc27e801b003a009c13840118016001c002800319fa0de40e3836d062e057c16f8661128623ac090800d113a0b0c0088ccf09fa087401b801b167a170c2e385cf0d2e0c8c2af809f004e0512008c0050006001c67e81c7001a2274161800912d6189c00588eb02be250c090836d062e) (q (ReplayFast.packedGroup 1 0x1dfc39e86d30d9a17bc1bc836d0012175400682c30066000415386010b52189c00c873f001e157c2b1802100250036001800d1132221c06a889103d6) (ReplayFast.packedGroup 0 0x206002c0af80050006001c67e81c700221fe42fb877d0e3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20453 : (runProg 6 (evenMask 217) (s20453,get4 s20453 0) p20453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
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
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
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
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h14 h46 h52 h64 h78 h91 h96 h102 h112 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s20453 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4174 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z5813 u120 120) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u4 Z1831 4),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4750 u14 14) u78 78) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1098,Z6845,Z1098,Z1098⟩,(R u121 Z2112 121),Z3353⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4825 u14 14) u78 78) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,Z7086,Z1329,Z1329⟩,Z2272,Z3641⟩,⟨⟨(R Z646 u78 78),(R (R Z5001 u102 102) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1568,Z7399,Z1568,Z1568⟩,(R Z2607 u116 116),Z3885⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4354 u91 91) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,Z6200,Z915,Z915⟩,(R u117 Z1909 117),(R u121 Z2944 121)⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R (R Z4769 u14 14) u78 78) u91 91),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1151,Z6910,Z1151,Z1151⟩,Z2151,Z3418⟩,⟨⟨Z512,(R (R (R Z4855 u14 14) u78 78) u120 120),Z512,Z512⟩,⟨Z1367,Z7190,Z1367,Z1367⟩,Z2347,Z3718⟩,⟨⟨Z716,Z5042,Z716,Z716⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7439,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u52 Z2672 52),(R (R Z3987 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4570,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z6581,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1995,(R u57 Z3000 57)⟩,⟨⟨Z333,(R (R Z4788 u14 14) u78 78),Z333,Z333⟩,⟨Z1182,Z6939,Z1182,Z1182⟩,Z2196,Z3493⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4874 u14 14) u78 78) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,Z7233,Z1469,Z1469⟩,Z2421,Z3801⟩,⟨⟨Z736,(R (R Z5219 u91 91) u124 124),Z736,Z736⟩,⟨Z1706,Z7536,Z1706,Z1706⟩,(R u117 Z2740 117),(R (R Z4012 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4732 u126 126) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),Z6764,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2029,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z6986,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2235,Z3583⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4897 u14 14) u78 78) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,Z7297,Z1505,Z1505⟩,(R u128 (R u112 Z2497 112) 128),Z3859⟩,⟨⟨Z757,(R (R Z5695 u102 102) u124 124),Z757,Z757⟩,⟨Z1788,Z7667,Z1788,Z1788⟩,(R u53 Z2761 53),(R (R (R Z4042 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4258,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z875,(R (R Z5837 u126 126) u127 127),Z875,Z875⟩,(R u52 (R u4 Z1837 4) 52),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z208 65),(R (R Z4754 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,Z6885,Z1115,Z1115⟩,(R u121 Z2121 121),Z3373⟩,⟨⟨Z440,(R (R (R Z4841 u14 14) u78 78) u102 102),Z440,Z440⟩,⟨Z1339,Z7128,Z1339,Z1339⟩,(R u112 Z2281 112),Z3647⟩,⟨⟨(R Z650 u78 78),(R Z5011 u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1572,Z7411,Z1572,Z1572⟩,Z2611,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z6284,Z938,Z938⟩,(R u117 Z1917 117),(R u57 Z2948 57)⟩,⟨⟨Z290,(R (R Z4774 u14 14) u78 78),Z290,Z290⟩,⟨Z1158,Z6917,Z1158,Z1158⟩,Z2166,Z3425⟩,⟨⟨Z519,(R (R Z4859 u14 14) u78 78),Z519,Z519⟩,⟨Z1404,Z7194,Z1404,Z1404⟩,(R u46 Z2365 46),Z3726⟩,⟨⟨Z720,(R (R Z5052 u120 120) u126 126),Z720,Z720⟩,⟨(R u128 (R u96 Z1648 96) 128),Z7455,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u52 Z2684 52),(R (R (R Z3991 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4626,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),Z6714,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,Z2007,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4793 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1208 u32 32),Z6947,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2212,Z3505⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4879 u14 14) u78 78) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1474,Z7243,Z1474,Z1474⟩,(R u112 Z2432 112),Z3826⟩,⟨⟨Z740,(R Z5380 u126 126),Z740,Z740⟩,⟨Z1736,Z7633,Z1736,Z1736⟩,(R u117 Z2747 117),(R (R Z4018 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),Z6782,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2034,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z378 68),(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,Z7003,Z1288,Z1288⟩,Z2239,Z3591⟩,⟨⟨Z613,(R (R (R (R Z4901 u14 14) u78 78) u124 124) u126 126),Z613,Z613⟩,⟨(R (R Z1521 u14 14) u32 32),Z7304,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3868⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z5717,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1799,Z7688,Z1799,Z1799⟩,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z4047 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4282,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R (R Z5860 u124 124) u126 126),Z897,Z897⟩,(R u68 Z1853 68),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z218 65),(R (R Z4759 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1126,Z6901,Z1126,Z1126⟩,(R u121 Z2128 121),Z3382⟩,⟨⟨Z470,(R (R (R (R Z4846 u14 14) u78 78) u102 102) u124 124),Z470,Z470⟩,⟨Z1346,Z7176,Z1346,Z1346⟩,(R u46 Z2302 46),Z3684⟩,⟨⟨Z708,Z5021,Z708,Z708⟩,⟨(R u96 Z1587 96),Z7423,(R u96 Z1587 96),(R u96 Z1587 96)⟩,(R Z2660 u116 116),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4490 u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,Z6340,Z956,Z956⟩,(R u46 Z1939 46),(R u57 Z2952 57)⟩,⟨⟨Z316,(R (R Z4779 u14 14) u78 78),Z316,Z316⟩,⟨Z1172,Z6925,Z1172,Z1172⟩,(R Z2183 u110 110),Z3443⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4864 u14 14) u78 78) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1419 u32 32),Z7199,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2413,Z3735⟩,⟨⟨Z724,(R (R Z5136 u102 102) u126 126),Z724,Z724⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7476,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u53 Z2726 53),(R (R Z3995 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4642 u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),Z6725,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2012,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4797 u14 14) u78 78) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1219 96),Z6968,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2222,Z3536⟩,⟨⟨(R u68 Z577 68),(R (R Z4889 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1485,Z7257,Z1485,Z1485⟩,Z2440,Z3830⟩,⟨⟨Z745,(R Z5410 u126 126),Z745,Z745⟩,⟨(R Z1760 u102 102),Z7644,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u117 Z2752 117),(R (R Z4028 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4741 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),Z6803,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u112 Z2061 112),Z3317⟩,⟨⟨(R u1 Z389 1),(R (R Z4816 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1304,Z7028,Z1304,Z1304⟩,Z2244,Z3596⟩,⟨⟨(R Z620 u14 14),(R Z4934 u124 124),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1531,Z7337,Z1531,Z1531⟩,(R u121 (R u117 Z2538 117) 121),Z3876⟩,⟨⟨(R u96 Z790 96),(R Z5730 u126 126),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1808,Z7760,Z1808,Z1808⟩,(R u53 Z2817 53),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4326 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R (R (R Z5871 u120 120) u126 126) u127 127),Z908,Z908⟩,Z1871,(R u121 Z2938 121)⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4765 u14 14) u78 78) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1134,Z6906,Z1134,Z1134⟩,(R u46 Z2143 46),Z3393⟩,⟨⟨(R Z488 u78 78),(R (R Z4850 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1358,Z7181,Z1358,Z1358⟩,(R Z2342 u110 110),Z3692⟩,⟨⟨Z712,Z5031,Z712,Z712⟩,⟨(R u128 (R u96 Z1636 96) 128),Z7429,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,Z2665,(R (R Z3983 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4540 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z6456,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1981,(R u121 Z2980 121)⟩,⟨⟨Z328,(R (R (R Z4783 u14 14) u78 78) u127 127),Z328,Z328⟩,⟨Z1178,Z6935,Z1178,Z1178⟩,(R Z2188 u110 110),Z3470⟩,⟨⟨(R Z545 u91 91),(R (R Z4868 u14 14) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),Z7227,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2417,Z3763⟩,⟨⟨Z731,(R Z5170 u126 126),Z731,Z731⟩,⟨(R u65 Z1689 65),Z7509,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2735 53),(R (R Z4005 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4716 u120 120) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1023,Z6749,Z1023,Z1023⟩,Z2025,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z358,(R (R (R Z4802 u14 14) u78 78) u91 91),Z358,Z358⟩,⟨(R u57 Z1239 57),Z6976,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2230,Z3550⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4893 u14 14) u78 78) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,Z7269,Z1497,Z1497⟩,(R u112 Z2487 112),Z3840⟩,⟨⟨Z753,(R (R (R Z5507 u91 91) u124 124) u127 127),Z753,Z753⟩,⟨Z1770,Z7649,Z1770,Z1770⟩,(R u53 Z2757 53),(R (R (R Z4038 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4746 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1087,Z6823,Z1087,Z1087⟩,(R u57 Z2086 57),Z3337⟩,⟨⟨(R u65 Z421 65),(R (R Z4821 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1312,Z7053,Z1312,Z1312⟩,Z2266,Z3620⟩,⟨⟨Z640,(R Z4992 u102 102),Z640,Z640⟩,⟨Z1564,Z7353,Z1564,Z1564⟩,Z2560,Z3881⟩,⟨⟨(R u1 Z814 1),(R Z5792 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1818,(R u117 Z2844 117),(R Z4130 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5816 u126 126) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u4 Z1833 4),(R u57 Z2914 57)⟩,⟨⟨(R u65 Z202 65),(R (R Z4751 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1099,Z6853,Z1099,Z1099⟩,(R u121 Z2115 121),Z3355⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4838 u14 14) u78 78) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,Z7108,Z1335,Z1335⟩,(R u112 Z2273 112),Z3642⟩,⟨⟨(R Z647 u78 78),Z5003,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1569,Z7400,Z1569,Z1569⟩,(R Z2608 u116 116),Z3886⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4374 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z6213,Z917,Z917⟩,(R u117 Z1911 117),(R u121 Z2945 121)⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4770 u14 14) u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1152,Z6911,Z1152,Z1152⟩,(R u46 Z2154 46),Z3420⟩,⟨⟨Z514,(R (R (R Z4856 u14 14) u78 78) u124 124),Z514,Z514⟩,⟨Z1394,Z7191,Z1394,Z1394⟩,(R u46 Z2353 46),Z3719⟩,⟨⟨Z717,(R Z5044 u124 124),Z717,Z717⟩,⟨(R u96 Z1644 96),Z7441,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u52 Z2677 52),(R (R Z3988 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4574 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),Z6589,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,Z1998,(R u57 Z3002 57)⟩,⟨⟨Z334,(R (R Z4789 u14 14) u78 78),Z334,Z334⟩,⟨Z1186,Z6940,Z1186,Z1186⟩,Z2198,Z3495⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4875 u14 14) u78 78) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,Z7235,Z1470,Z1470⟩,(R u112 Z2428 112),Z3803⟩,⟨⟨Z737,(R Z5301 u126 126),Z737,Z737⟩,⟨Z1712,Z7568,Z1712,Z1712⟩,(R u117 Z2741 117),(R (R Z4013 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4733 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),Z6776,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2030,(R u46 Z3177 46)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),Z6989,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2236,Z3585⟩,⟨⟨Z595,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z595,Z595⟩,⟨Z1507,Z7298,Z1507,Z1507⟩,(R u128 (R u112 Z2499 112) 128),Z3860⟩,⟨⟨Z758,(R (R Z5699 u102 102) u124 124),Z758,Z758⟩,⟨Z1789,Z7668,Z1789,Z1789⟩,(R u53 Z2762 53),(R (R (R Z4043 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4266 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z5854 u124 124),Z882,Z882⟩,(R u52 (R u4 Z1838 4) 52),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4756 u14 14) u78 78) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,Z6886,Z1123,Z1123⟩,(R u121 Z2123 121),Z3375⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4843 u14 14) u78 78) u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1340,Z7142,Z1340,Z1340⟩,(R Z2292 u124 124),Z3649⟩,⟨⟨Z705,Z5013,Z705,Z705⟩,⟨Z1573,Z7412,Z1573,Z1573⟩,Z2613,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,Z6301,Z940,Z940⟩,(R u46 Z1926 46),(R u57 Z2949 57)⟩,⟨⟨Z301,(R (R Z4775 u14 14) u78 78),Z301,Z301⟩,⟨Z1163,Z6920,Z1163,Z1163⟩,Z2176,Z3427⟩,⟨⟨Z523,(R (R Z4860 u14 14) u78 78),Z523,Z523⟩,⟨Z1410,Z7195,Z1410,Z1410⟩,(R (R u46 (R Z2371 u14 14) 46) u48 48),Z3727⟩,⟨⟨Z721,(R (R Z5053 u120 120) u127 127),Z721,Z721⟩,⟨(R u96 Z1649 96),Z7456,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u52 Z2690 52),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4634 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z6716,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2008,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4794 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1210 96),Z6950,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2214,Z3506⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4880 u14 14) u78 78) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1475,Z7245,Z1475,Z1475⟩,(R u112 Z2434 112),Z3827⟩,⟨⟨Z742,(R Z5386 u120 120),Z742,Z742⟩,⟨Z1738,Z7634,Z1738,Z1738⟩,(R u117 Z2748 117),(R (R Z4020 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4737 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),Z6784,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2042,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z379 68),(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,Z7006,Z1299,Z1299⟩,Z2240,Z3593⟩,⟨⟨Z615,(R (R (R (R Z4902 u14 14) u78 78) u124 124) u127 127),Z615,Z615⟩,⟨(R (R Z1526 u14 14) u32 32),Z7317,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3873⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R Z5721 u120 120),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1802,Z7702,Z1802,Z1802⟩,(R u53 Z2808 53),(R (R (R Z4048 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4290,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,(R (R Z5864 u120 120) u126 126),Z899,Z899⟩,(R u68 Z1857 68),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z219 65),(R (R Z4760 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,Z6902,Z1127,Z1127⟩,Z2136,Z3384⟩,⟨⟨Z476,(R (R (R (R Z4847 u14 14) u78 78) u102 102) u126 126),Z476,Z476⟩,⟨Z1347,Z7177,Z1347,Z1347⟩,Z2308,Z3686⟩,⟨⟨Z709,(R Z5025 u120 120),Z709,Z709⟩,⟨Z1593,Z7424,Z1593,Z1593⟩,(R Z2661 u116 116),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4498 u102 102) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u91 91),Z6453,(R Z964 u91 91),(R Z964 u91 91)⟩,(R u46 Z1942 46),(R u57 Z2953 57)⟩,⟨⟨Z321,(R (R (R Z4780 u14 14) u78 78) u120 120),Z321,Z321⟩,⟨Z1175,Z6926,Z1175,Z1175⟩,(R Z2184 u110 110),Z3465⟩,⟨⟨Z541,(R (R (R Z4865 u14 14) u78 78) u124 124),Z541,Z541⟩,⟨(R Z1420 u32 32),Z7206,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2414,Z3739⟩,⟨⟨Z725,(R Z5146 u126 126),Z725,Z725⟩,⟨(R u96 Z1653 96),Z7480,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u53 Z2728 53),(R (R Z3996 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4678 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),Z6728,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2013,(R u52 Z3072 52)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4798 u14 14) u78 78) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1222 96),Z6971,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2224,Z3540⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,Z7259,Z1487,Z1487⟩,Z2442,Z3835⟩,⟨⟨Z746,(R (R Z5413 u120 120) u126 126),Z746,Z746⟩,⟨(R Z1761 u102 102),Z7645,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u53 Z2754 53),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4742 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),Z6819,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u112 Z2065 112),Z3319⟩,⟨⟨(R u1 Z392 1),(R (R Z4817 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,Z7038,Z1305,Z1305⟩,Z2245,Z3602⟩,⟨⟨Z637,(R Z4950 u126 126),Z637,Z637⟩,⟨(R u96 Z1537 96),Z7338,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3877⟩,⟨⟨(R u112 Z793 112),(R Z5731 u127 127),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1813,Z7784,Z1813,Z1813⟩,(R u53 Z2820 53),(R Z4114 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4330 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z911,Z6005,Z911,Z911⟩,(R u53 Z1874 53),(R u121 Z2940 121)⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4766 u14 14) u78 78) u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1135,Z6907,Z1135,Z1135⟩,Z2145,Z3412⟩,⟨⟨(R Z491 u78 78),(R (R Z4851 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1363,Z7182,Z1363,Z1363⟩,(R Z2344 u110 110),Z3696⟩,⟨⟨Z713,(R Z5032 u120 120),Z713,Z713⟩,⟨(R u96 Z1638 96),Z7431,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u52 Z2667 52),(R (R Z3984 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4542 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),Z6473,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1982,(R u121 Z2981 121)⟩,⟨⟨Z329,(R (R (R Z4784 u14 14) u78 78) u91 91),Z329,Z329⟩,⟨Z1179,Z6936,Z1179,Z1179⟩,Z2189,Z3471⟩,⟨⟨(R u4 Z548 4),(R (R Z4870 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,Z7228,Z1447,Z1447⟩,Z2418,Z3780⟩,⟨⟨Z732,(R Z5181 u126 126),Z732,Z732⟩,⟨(R u65 Z1692 65),Z7513,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2736 53),(R (R Z4007 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4721 u124 124) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),Z6752,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2026,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z6977,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2232,Z3566⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,Z7284,Z1498,Z1498⟩,(R u128 (R u112 Z2488 112) 128),Z3841⟩,⟨⟨Z754,(R (R Z5584 u124 124) u126 126),Z754,Z754⟩,⟨Z1776,Z7654,Z1776,Z1776⟩,(R u53 Z2758 53),(R (R (R Z4039 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4747 u14 14) u78 78) u120 120),Z175,Z175⟩,⟨Z1088,Z6824,Z1088,Z1088⟩,(R u57 Z2089 57),Z3341⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,Z7065,Z1313,Z1313⟩,(R Z2267 u48 48),Z3632⟩,⟨⟨Z641,(R Z4994 u102 102),Z641,Z641⟩,⟨Z1565,Z7359,Z1565,Z1565⟩,(R u52 Z2576 52),Z3882⟩,⟨⟨(R u1 Z823 1),(R Z5794 u126 126),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u4 Z1825 4),(R u117 Z2845 117),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4238 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,(R (R Z5833 u120 120) u126 126),Z864,Z864⟩,(R u52 (R u4 Z1834 4) 52),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z206 65),(R (R Z4752 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1100,Z6857,Z1100,Z1100⟩,(R u121 Z2117 121),Z3357⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4839 u14 14) u78 78) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z7109,Z1336,Z1336⟩,(R u112 Z2275 112),Z3644⟩,⟨⟨(R Z648 u78 78),Z5004,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1570,Z7402,Z1570,Z1570⟩,(R Z2609 u116 116),(R (R Z3894 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4378,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,Z6236,Z922,Z922⟩,(R u117 Z1913 117),Z2946⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R (R Z4772 u14 14) u78 78) u102 102),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1153,Z6912,Z1153,Z1153⟩,Z2160,Z3422⟩,⟨⟨Z515,(R (R (R Z4857 u14 14) u78 78) u126 126),Z515,Z515⟩,⟨Z1398,Z7192,Z1398,Z1398⟩,(R u46 Z2354 46),Z3722⟩,⟨⟨Z718,(R Z5045 u126 126),Z718,Z718⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7444,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u52 Z2678 52),(R (R (R Z3989 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4598,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z6592,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2001,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4790 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1189,Z6941,Z1189,Z1189⟩,Z2207,Z3500⟩,⟨⟨(R u4 Z560 4),(R (R Z4877 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,Z7239,Z1472,Z1472⟩,(R u112 Z2429 112),Z3806⟩,⟨⟨Z738,(R (R Z5311 u124 124) u127 127),Z738,Z738⟩,⟨Z1729,Z7575,Z1729,Z1729⟩,(R u117 Z2744 117),(R (R Z4015 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4734 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),Z6780,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2031,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z6992,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2237,Z3586⟩,⟨⟨Z599,(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),Z599,Z599⟩,⟨Z1509,Z7300,Z1509,Z1509⟩,(R u128 (R u112 Z2500 112) 128),Z3861⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z5703 u102 102) u120 120) u126 126),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1790,Z7673,Z1790,Z1790⟩,(R u53 Z2763 53),(R (R (R Z4044 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4270,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z888,(R Z5855 u126 126),Z888,Z888⟩,(R u68 Z1848 68),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z213 65),(R (R Z4757 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,Z6889,Z1124,Z1124⟩,(R u121 Z2125 121),Z3376⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4844 u14 14) u78 78) u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1342,Z7164,Z1342,Z1342⟩,(R u46 Z2297 46),Z3651⟩,⟨⟨Z706,(R Z5017 u120 120),Z706,Z706⟩,⟨(R u96 Z1581 96),Z7414,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u52 Z2623 52),(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4398,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,Z6313,Z941,Z941⟩,(R u46 Z1935 46),(R u57 Z2950 57)⟩,⟨⟨Z303,(R (R Z4776 u14 14) u78 78),Z303,Z303⟩,⟨Z1165,Z6921,Z1165,Z1165⟩,Z2177,Z3428⟩,⟨⟨Z526,(R (R Z4862 u14 14) u78 78),Z526,Z526⟩,⟨(R Z1415 u32 32),Z7196,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2401,Z3729⟩,⟨⟨Z722,(R (R Z5056 u126 126) u127 127),Z722,Z722⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7458,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u53 Z2721 53),(R (R Z3993 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4637 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z6719,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2009,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1213 96),Z6956,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2215,Z3531⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4881 u14 14) u78 78) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1476,Z7248,Z1476,Z1476⟩,(R u112 Z2436 112),Z3828⟩,⟨⟨Z743,(R Z5388 u126 126),Z743,Z743⟩,⟨Z1746,Z7640,Z1746,Z1746⟩,(R u117 Z2750 117),(R (R Z4026 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4739 u14 14) u78 78) u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),Z6787,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2046,(R Z3235 u64 64)⟩,⟨⟨Z384,(R (R (R Z4814 u14 14) u78 78) u102 102),Z384,Z384⟩,⟨Z1300,Z7013,Z1300,Z1300⟩,Z2241,Z3594⟩,⟨⟨Z618,(R (R (R (R Z4903 u14 14) u78 78) u126 126) u127 127),Z618,Z618⟩,⟨(R u96 Z1527 96),Z7333,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3874⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5723 u126 126),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1803,Z7724,Z1803,Z1803⟩,(R u53 Z2809 53),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4298 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,(R (R Z5866 u124 124) u126 126),Z901,Z901⟩,(R u68 Z1859 68),(R u121 Z2934 121)⟩,⟨⟨Z225,(R (R Z4763 u14 14) u78 78),Z225,Z225⟩,⟨Z1128,Z6904,Z1128,Z1128⟩,(R u46 Z2137 46),Z3385⟩,⟨⟨Z482,(R (R (R (R Z4848 u14 14) u78 78) u102 102) u127 127),Z482,Z482⟩,⟨Z1349,Z7178,Z1349,Z1349⟩,Z2321,Z3689⟩,⟨⟨Z710,(R Z5027 u126 126),Z710,Z710⟩,⟨(R (R Z1605 u91 91) u127 127),Z7425,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R Z2662 u116 116),(R (R Z3981 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4502 u102 102) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),Z6454,(R Z967 u91 91),(R Z967 u91 91)⟩,Z1947,(R u57 Z2955 57)⟩,⟨⟨Z322,(R (R (R Z4781 u14 14) u78 78) u124 124),Z322,Z322⟩,⟨Z1176,Z6929,Z1176,Z1176⟩,(R Z2185 u110 110),Z3467⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4866 u14 14) u78 78) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1431 96),Z7215,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2415,Z3745⟩,⟨⟨Z728,(R Z5155 u126 126),Z728,Z728⟩,⟨Z1659,Z7502,Z1659,Z1659⟩,(R u53 Z2729 53),(R (R (R Z4002 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4686 u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),Z6745,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2021,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1231 u120 120),Z6972,(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2225,Z3546⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4891 u14 14) u78 78) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,Z7260,Z1495,Z1495⟩,Z2445,Z3837⟩,⟨⟨Z749,(R (R Z5500 u91 91) u124 124),Z749,Z749⟩,⟨Z1762,Z7646,Z1762,Z1762⟩,(R u53 Z2755 53),(R (R (R Z4036 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4743 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,Z6820,Z1076,Z1076⟩,(R (R Z2079 u102 102) u120 120),Z3325⟩,⟨⟨(R u65 Z415 65),(R (R Z4818 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1310,Z7044,Z1310,Z1310⟩,Z2252,Z3603⟩,⟨⟨Z638,(R Z4961 u91 91),Z638,Z638⟩,⟨(R (R Z1551 u78 78) u126 126),Z7340,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u121 (R u117 Z2550 117) 121),Z3879⟩,⟨⟨(R u112 (R u96 Z794 96) 112),(R (R Z5748 u120 120) u126 126),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1814,Z7788,Z1814,Z1814⟩,(R u53 Z2821 53),(R Z4116 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4338 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z6017,Z913,Z913⟩,(R u53 Z1879 53),(R u121 Z2941 121)⟩,⟨⟨(R Z253 u14 14),(R (R (R Z4767 u14 14) u78 78) u127 127),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1137,Z6908,Z1137,Z1137⟩,(R u46 Z2147 46),Z3413⟩,⟨⟨(R Z492 u78 78),(R (R Z4853 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1364,Z7185,Z1364,Z1364⟩,(R Z2345 u110 110),Z3710⟩,⟨⟨Z714,(R Z5034 u126 126),Z714,Z714⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7435,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u52 Z2668 52),(R (R Z3985 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4554,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z6501,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1984,(R u121 Z2982 121)⟩,⟨⟨Z330,(R (R Z4785 u14 14) u78 78),Z330,Z330⟩,⟨Z1180,Z6937,Z1180,Z1180⟩,Z2193,Z3472⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1450,Z7229,Z1450,Z1450⟩,Z2419,Z3799⟩,⟨⟨Z733,(R Z5185 u126 126),Z733,Z733⟩,⟨(R u65 Z1694 65),Z7522,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2737 117),(R (R Z4008 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4723 u124 124) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z6755,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2027,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),Z6979,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2233,Z3568⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,Z7295,Z1499,Z1499⟩,(R u112 Z2489 112),Z3854⟩,⟨⟨Z755,(R (R Z5686 u102 102) u127 127),Z755,Z755⟩,⟨Z1782,Z7655,Z1782,Z1782⟩,(R u53 Z2759 53),(R (R (R Z4040 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,Z6826,Z1090,Z1090⟩,(R u57 Z2095 57),Z3351⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,Z7070,Z1316,Z1316⟩,(R Z2268 u48 48),Z3633⟩,⟨⟨Z644,(R (R Z4998 u102 102) u120 120),Z644,Z644⟩,⟨Z1566,Z7367,Z1566,Z1566⟩,Z2585,Z3883⟩,⟨⟨(R u1 Z825 1),(R Z5795 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u4 Z1827 4),(R u117 Z2848 117),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4254 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z869,(R (R Z5834 u120 120) u127 127),Z869,Z869⟩,(R u4 Z1836 4),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1103,Z6884,Z1103,Z1103⟩,(R u121 Z2119 121),Z3359⟩,⟨⟨Z436,(R (R (R Z4840 u14 14) u78 78) u102 102),Z436,Z436⟩,⟨Z1337,Z7119,Z1337,Z1337⟩,(R u112 Z2279 112),Z3645⟩,⟨⟨(R Z649 u78 78),(R Z5008 u120 120),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1571,Z7408,Z1571,Z1571⟩,(R Z2610 u116 116),(R (R Z3973 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z6260,Z935,Z935⟩,(R u117 Z1914 117),(R u57 Z2947 57)⟩,⟨⟨Z281,(R (R Z4773 u14 14) u78 78),Z281,Z281⟩,⟨Z1154,Z6914,Z1154,Z1154⟩,Z2164,Z3424⟩,⟨⟨Z517,(R (R (R Z4858 u14 14) u78 78) u127 127),Z517,Z517⟩,⟨Z1403,Z7193,Z1403,Z1403⟩,(R u46 Z2356 46),Z3725⟩,⟨⟨Z719,(R Z5048 u124 124),Z719,Z719⟩,⟨(R u128 (R u96 Z1647 96) 128),Z7450,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u52 Z2683 52),(R (R (R Z3990 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4606 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u52 (R u4 Z989 4) 52),Z6653,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,Z2004,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z4791 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),Z6943,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2210,Z3501⟩,⟨⟨(R u4 Z561 4),(R (R Z4878 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,Z7242,Z1473,Z1473⟩,(R u112 Z2431 112),Z3823⟩,⟨⟨Z739,(R Z5371 u126 126),Z739,Z739⟩,⟨Z1734,Z7602,Z1734,Z1734⟩,(R u117 Z2745 117),(R (R Z4016 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4735 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),Z6781,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2033,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z6998,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2238,Z3589⟩,⟨⟨Z611,(R (R (R (R Z4900 u14 14) u78 78) u120 120) u127 127),Z611,Z611⟩,⟨Z1518,Z7301,Z1518,Z1518⟩,(R u112 (R Z2502 u110 110) 112),Z3866⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5713 u120 120),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1796,Z7675,Z1796,Z1796⟩,(R u117 Z2786 117),(R (R (R Z4046 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4274,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,(R (R Z5858 u120 120) u126 126),Z895,Z895⟩,(R u68 Z1851 68),(R u57 Z2929 57)⟩,⟨⟨(R u65 Z214 65),(R (R Z4758 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,Z6898,Z1125,Z1125⟩,(R u121 Z2126 121),Z3378⟩,⟨⟨Z464,(R (R (R (R Z4845 u14 14) u78 78) u102 102) u120 120),Z464,Z464⟩,⟨Z1343,Z7173,Z1343,Z1343⟩,(R u46 Z2299 46),Z3675⟩,⟨⟨Z707,(R Z5019 u126 126),Z707,Z707⟩,⟨(R u96 Z1582 96),Z7420,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2659,(R (R Z3977 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4406 u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z942,Z6316,Z942,Z942⟩,Z1937,(R u57 Z2951 57)⟩,⟨⟨Z306,(R (R Z4778 u14 14) u78 78),Z306,Z306⟩,⟨Z1169,Z6923,Z1169,Z1169⟩,Z2178,Z3430⟩,⟨⟨Z532,(R (R Z4863 u14 14) u78 78),Z532,Z532⟩,⟨(R Z1417 u32 32),Z7197,(R Z1417 u32 32),(R Z1417 u32 32)⟩,Z2412,Z3732⟩,⟨⟨Z723,(R Z5071 u126 126),Z723,Z723⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7465,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u53 Z2725 53),(R (R Z3994 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4638 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),Z6722,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2010,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1216 96),Z6962,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2220,Z3534⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4882 u14 14) u78 78) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,Z7254,Z1479,Z1479⟩,Z2438,Z3829⟩,⟨⟨Z744,(R Z5395 u126 126),Z744,Z744⟩,⟨Z1752,Z7643,Z1752,Z1752⟩,(R u117 Z2751 117),(R (R Z4027 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4740 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),Z6790,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2052 u48 48),Z3237⟩,⟨⟨Z387,(R (R Z4815 u14 14) u78 78),Z387,Z387⟩,⟨Z1302,Z7024,Z1302,Z1302⟩,Z2242,Z3595⟩,⟨⟨Z619,(R Z4919 u126 126),Z619,Z619⟩,⟨(R u96 Z1528 96),Z7334,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3875⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5724 u127 127),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1805,Z7738,Z1805,Z1805⟩,(R u53 Z2810 53),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4322 u91 91) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,(R (R (R Z5869 u120 120) u124 124) u126 126),Z903,Z903⟩,(R u68 Z1862 68),(R u121 Z2937 121)⟩,⟨⟨Z228,(R (R (R Z4764 u14 14) u78 78) u120 120),Z228,Z228⟩,⟨Z1129,Z6905,Z1129,Z1129⟩,Z2140,Z3390⟩,⟨⟨(R Z487 u78 78),(R (R Z4849 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1350,Z7179,Z1350,Z1350⟩,Z2334,Z3690⟩,⟨⟨Z711,(R Z5028 u127 127),Z711,Z711⟩,⟨(R u96 Z1635 96),Z7428,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R Z2663 u116 116),(R (R Z3982 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4538 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,Z6455,Z970,Z970⟩,Z1977,(R u57 Z2956 57)⟩,⟨⟨Z327,(R (R (R Z4782 u14 14) u78 78) u126 126),Z327,Z327⟩,⟨Z1177,Z6934,Z1177,Z1177⟩,(R Z2187 u110 110),Z3469⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4867 u14 14) u78 78) u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1432 96),Z7224,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2416,Z3756⟩,⟨⟨Z730,(R Z5163 u126 126),Z730,Z730⟩,⟨(R u1 Z1663 1),Z7503,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2732 53),(R (R (R Z4004 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4714 u120 120) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1018 u116 116),Z6748,(R Z1018 u116 116),(R Z1018 u116 116)⟩,Z2024,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z353 4),(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,Z6973,Z1235,Z1235⟩,Z2226,Z3548⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4892 u14 14) u78 78) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1496,Z7262,Z1496,Z1496⟩,(R u128 (R u112 Z2486 112) 128),Z3839⟩,⟨⟨Z752,(R (R (R Z5506 u91 91) u124 124) u126 126),Z752,Z752⟩,⟨Z1765,Z7647,Z1765,Z1765⟩,(R u53 Z2756 53),(R (R (R Z4037 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4745 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1078,Z6821,Z1078,Z1078⟩,Z2083,Z3331⟩,⟨⟨(R u65 Z418 65),(R (R Z4820 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1311,Z7050,Z1311,Z1311⟩,(R Z2264 u48 48),Z3613⟩,⟨⟨Z639,(R (R Z4963 u91 91) u124 124),Z639,Z639⟩,⟨Z1553,Z7350,Z1553,Z1553⟩,(R u121 (R u117 Z2551 117) 121),Z3880⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R (R Z5784 u120 120) u126 126),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1815,Z7803,Z1815,Z1815⟩,(R u53 Z2822 53),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4346 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z914,Z6185,Z914,Z914⟩,(R u53 Z1885 53),(R u121 Z2942 121)⟩,⟨⟨(R Z275 u78 78),(R (R Z4768 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1146,Z6909,Z1146,Z1146⟩,(R u46 Z2149 46),Z3417⟩,⟨⟨Z493,(R (R Z4854 u14 14) u78 78),Z493,Z493⟩,⟨Z1365,Z7189,Z1365,Z1365⟩,(R Z2346 u110 110),Z3716⟩,⟨⟨Z715,(R Z5035 u127 127),Z715,Z715⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7438,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u52 Z2671 52),(R (R Z3986 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z4566,Z88,Z88⟩,⟨(R u52 (R u4 Z980 4) 52),Z6521,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,Z1986,Z2999⟩,⟨⟨Z332,(R (R (R Z4787 u14 14) u78 78) u102 102),Z332,Z332⟩,⟨Z1181,Z6938,Z1181,Z1181⟩,Z2194,Z3475⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4873 u14 14) u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1455,Z7232,Z1455,Z1455⟩,Z2420,Z3800⟩,⟨⟨Z735,(R (R Z5188 u120 120) u126 126),Z735,Z735⟩,⟨(R u65 Z1700 65),Z7528,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2739 117),(R (R Z4010 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4730 u126 126) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z6761,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2028,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4805 u14 14) u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z6983,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2234,Z3575⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4896 u14 14) u78 78) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z7296,Z1500,Z1500⟩,(R u128 (R u112 Z2490 112) 128),Z3858⟩,⟨⟨Z756,(R Z5693 u102 102),Z756,Z756⟩,⟨Z1787,Z7657,Z1787,Z1787⟩,(R u53 Z2760 53),(R (R (R Z4041 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4749 u14 14) u78 78) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1093,Z6836,Z1093,Z1093⟩,(R u57 Z2099 57),Z3352⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4824 u14 14) u78 78) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,Z7079,Z1328,Z1328⟩,(R u112 Z2269 112),Z3635⟩,⟨⟨Z645,(R (R Z5000 u102 102) u126 126),Z645,Z645⟩,⟨Z1567,Z7389,Z1567,Z1567⟩,Z2605,Z3884⟩,⟨⟨(R u65 Z840 65),(R (R Z5812 u120 120) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u52 (R u4 Z1828 4) 52),(R u52 Z2878 52),Z4166⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20453 ok20453)
