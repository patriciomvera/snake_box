import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s44208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244315) (lf 8560181059691454447664) (lf 155653)) (node (lf 3020234789) (lf 1026922978548154426) (lf 3020234789) (lf 3020234789)) (node (lf 98530627489893313900199942) (lf 7896044228741662457902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 15235072038) (lf 1876069) (lf 1876069))) (node (node (lf 1384601) (lf 3391821) (lf 1384601) (lf 1384601)) (node (lf 1417261) (lf 1080981567239487574) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386380) (lf 8412679170193105797178) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9150666052578913616040) (lf 990879888347234316) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14026940557) (lf 3539315) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 963864884028997660) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579145) (lf 8855446074954330406990) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040714415) (lf 7674566191972782178324) (lf 16040714415) (lf 16040714415))) (node (node (lf 32437539397643) (lf 131950321729564) (lf 32437539397643) (lf 32437539397643)) (node (lf 11584834534455804051482) (lf 1035953265466703900) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762043033) (lf 9298276032309361573990) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 7674638256163890004000) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1335435) (lf 3162407) (lf 14765457464) (lf 1335435)) (node (lf 11342766243) (lf 927853678659469317) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 8855364992568851546158) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 12617277500) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3539285) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 1035947767908483077) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 8855464078357723643962) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 990899679556829196) (lf 1941675) (lf 1941675))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 417827) (lf 1080959575597105180) (lf 417827) (lf 417827)) (node (lf 679955) (lf 9298140915524447191126) (lf 679955) (lf 679955)) (node (lf 1085498367650955440) (lf 990888684977258516) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 33537319477275) (lf 1008900883457245228) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064438813) (lf 7600896322462261133356) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126020867820241098) (lf 120955675107340) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 25502392380) (lf 118757993938976) (lf 25502392380) (lf 25502392380)))) (node (node (node (lf 188423) (lf 3244337) (lf 1802302) (lf 188423)) (node (lf 7046766629) (lf 963883575726948357) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 8412724199592309817390) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 14496325720) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774698310208405636) (lf 3408225) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 1117015860944044037) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 8855401037858544992332) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 82472901722126) (lf 8389501029) (lf 8389501029))) (node (node (lf 1252047976952643590) (lf 138547525812229) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1387141674337452068) (lf 1008918473160097820) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 1761367) (lf 8412724223781565628506) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 108861583835156) (lf 2023635) (lf 2023635))) (node (node (lf 87971266216078) (lf 963865983540641799) (lf 87971266216078) (lf 87971266216078)) (node (lf 12685025441) (lf 9298077842039919706156) (lf 12685025441) (lf 12685025441)) (node (lf 6510305359) (lf 81370504740884) (lf 6510305359) (lf 6510305359)) (node (lf 3162371) (lf 103365099356196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598033) (lf 3506491) (lf 118761215164496) (lf 598033)) (node (lf 3154485291) (lf 1135020364721520718) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 8265060181606887161914) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 6936642381429482881036) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140973581) (lf 3457387) (lf 1140973581) (lf 1140973581)) (node (lf 131403384938639) (lf 1080990363332509798) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 9298239989218691383372) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 990900779202691086) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 117656670355484) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 1026938369496236060) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068054) (lf 9150612004428334268512) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 974951) (lf 114359276273686) (lf 974951) (lf 974951))) (node (node (lf 1319057) (lf 918836587625283642) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 9298140892434703007788) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 1022407286104293408) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326217) (lf 101166210285606) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3473693) (lf 118759067680816) (lf 548875)) (node (lf 125905692565667) (lf 1035930175722176519) (lf 125905692565667) (lf 125905692565667)) (node (lf 113812943986883) (lf 8855274920576303972398) (lf 113812943986883) (lf 113812943986883)) (node (lf 107598382910851810972958756) (lf 1022424879364341808) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1138699) (lf 3539277) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1117010364258517078) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 9298122885732774887482) (lf 121510062301387) (lf 121510062301387)) (node (lf 892971) (lf 990882087370522636) (lf 892971) (lf 892971))) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702673) (lf 1035922479140667420) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353737) (lf 9150611994532729618510) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 6125057704176870785044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10404369013426366930962) (lf 138547391594524) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916399648923) (lf 1080990361923141660) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008925627905540248) (lf 1022398488668962828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521933528) (lf 101165807632416) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597603) (lf 3309867) (lf 990899682778054716) (lf 1597603)) (node (lf 11745419427) (lf 981896877879017548) (lf 11745419427) (lf 11745419427)) (node (lf 7047028807) (lf 8265105211006091182126) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 811070) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3227993) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 1080983766262743130) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 9298194943326812946490) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 990910674673270796) (lf 1958059) (lf 1958059))) (node (node (lf 1946361877) (lf 3441023) (lf 1946361877) (lf 1946361877)) (node (lf 1532083) (lf 927843783054671900) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 9150593984532266614870) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 990893083023835156) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 1026915282100977708) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107757) (lf 8412553061706957799468) (lf 8389107757) (lf 8389107757)) (node (lf 1126020317460381850) (lf 16845471756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104664527037) (lf 6789194542823244169252) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1237127) (lf 3424565) (lf 990906280384790596) (lf 1237127)) (node (lf 11342766245) (lf 981897974504865797) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 9298167915131978907694) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642341) (lf 15570108515) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891648401540) (lf 3424613) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994319) (lf 1135030259721961477) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416656582) (lf 8412697194487219961932) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389500973) (lf 87970459942926) (lf 8389500973) (lf 8389500973))) (node (node (lf 14429659287) (lf 95660598853637) (lf 14429659287) (lf 14429659287)) (node (lf 12416606375) (lf 1117004865827602460) (lf 12416606375) (lf 12416606375)) (node (lf 48934106488855) (lf 9298167939321234718810) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 118757188632596) (lf 1859795) (lf 1859795))) (node (node (lf 10738647182) (lf 1008901982968873006) (lf 10738647182) (lf 10738647182)) (node (lf 12617973920) (lf 8043744281021662281772) (lf 12617973920) (lf 12617973920)) (node (lf 794703) (lf 16845537300) (lf 794703) (lf 794703)) (node (lf 3293443) (lf 8560172045895129923620) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1106053) (lf 3309887) (lf 127557845188696) (lf 1106053)) (node (lf 3959775243) (lf 1008923970718318597) (lf 3959775243) (lf 3959775243)) (node (lf 13893198019) (lf 9150503897146556252218) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803301) (lf 990873291277369356) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731789) (lf 3375473) (lf 2214731789) (lf 2214731789)) (node (lf 1071953480082866318) (lf 1135033558256893957) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 101553901350691461298454544) (lf 8486466157483194499150) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584210991) (lf 14765113358) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893333) (lf 119852807454727) (lf 10268893333) (lf 10268893333)) (node (lf 1515689) (lf 1135024762163740700) (lf 1515689) (lf 1515689)) (node (lf 1777753) (lf 9298194964217533874272) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 6936696432321592819738) (lf 16712130775) (lf 16712130775))) (node (node (lf 15100813457) (lf 963872580610506757) (lf 15100813457) (lf 15100813457)) (node (lf 6778626117) (lf 9298167914032467279916) (lf 6778626117) (lf 6778626117)) (node (lf 123709823844560) (lf 1022420480244023328) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162383) (lf 14765309990) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 7674692312553558081592) (lf 1138821)) (node (lf 1026913085091496068) (lf 1080966172666970119) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211393151171) (lf 7896125293534955274286) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644005) (lf 124809335144496) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5033271307) (lf 3244369) (lf 5033271307) (lf 5033271307)) (node (lf 90671650296583557193433100) (lf 1135024762768031830) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 9150566947541339553850) (lf 121510062301381) (lf 121510062301381)) (node (lf 811083) (lf 7674638245168773726220) (lf 811083) (lf 811083))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 837765192095219740) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 9150666037728258162766) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488242360368) (lf 7674584206371291693076) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627467) (lf 918828887084204037) (lf 12550627467) (lf 12550627467)) (node (lf 1126003273486450842) (lf 1135039055815114780) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1117015867454455960) (lf 1022407284762116108) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531562716496056) (lf 120957016981536) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 172037) (lf 3457325) (lf 990906279847919676) (lf 172037)) (node (lf 8486285992611741450374) (lf 1026932874152804428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 9150548926545760272430) (lf 5973352521) (lf 5973352521)) (node (lf 131407143297191) (lf 16845946950) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42333143965709) (lf 3391835) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 1135026961187028997) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 7896134317226884448332) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056363) (lf 127552744914956) (lf 2056363) (lf 2056363))) (node (node (lf 83572884127876) (lf 95666437472263) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550824083) (lf 1026922976333217820) (lf 12550824083) (lf 12550824083)) (node (lf 5973368853) (lf 9150611998930776129622) (lf 5973368853) (lf 5973368853)) (node (lf 1666396739890462770) (lf 7969840197942238478356) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10478020867438799962132) (lf 1116987273641295877) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16980091067) (lf 7600977387255553949740) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218701) (lf 124809334865934) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054703804) (lf 8560081973902582349860) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 204807) (lf 3211577) (lf 1044956072983199812) (lf 204807)) (node (lf 11879653541) (lf 1026933971449659397) (lf 11879653541) (lf 11879653541)) (node (lf 5167996995) (lf 9150620984139798331438) (lf 5167996995) (lf 5167996995)) (node (lf 66527500738601) (lf 6493893502061884063756) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9961593105863934074886) (lf 3359079) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 91277957880799342247591950) (lf 1035953267547095140) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071971074416623758) (lf 8412724216084984234060) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175177933) (lf 7674638246268285353998) (lf 16175177933) (lf 16175177933))) (node (node (lf 1761431) (lf 102258473926661) (lf 1761431) (lf 1761431)) (node (lf 12013854871) (lf 1008919572671741980) (lf 12013854871) (lf 12013854871)) (node (lf 119311441748167) (lf 8855473103149164445786) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980582645) (lf 90170020102166) (lf 16980582645) (lf 16980582645))) (node (node (lf 53328528777233) (lf 1035923578652311557) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 8855401020266358947884) (lf 1597507) (lf 1597507)) (node (lf 712783) (lf 1022435872735952918) (lf 712783) (lf 712783)) (node (lf 3514795) (lf 118758262374436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3227973) (lf 1646727) (lf 1646727)) (node (lf 12550774955) (lf 1026938369496236037) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 8265069188806141919290) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899561) (lf 6936669403027247153164) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436088337) (lf 3482023) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 1135039055815114757) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595533) (lf 8265123242996786741326) (lf 132505178595533) (lf 132505178595533)) (node (lf 909391) (lf 5903651739295679725588) (lf 909391) (lf 909391))) (node (node (lf 12416393365) (lf 123151744991239) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 1080983764853276700) (lf 16711622809) (lf 16711622809)) (node (lf 8120967257) (lf 8855473108646722584676) (lf 8120967257) (lf 8120967257)) (node (lf 2023639) (lf 7969840201240773361690) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 981886979388424197) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 9298185928430976794668) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709555343520) (lf 1022435873407041568) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326223) (lf 7231970450385677025328) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 107764488110136) (lf 1138823)) (node (lf 10846892702916925472774) (lf 1116994971229945914) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7896134315035445444742) (lf 7896134300734210031662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229092) (lf 1022435875017654328) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476770955) (lf 3391829) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 1008926172224684122) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 8855446063959214129210) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 990895281510252556) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 981880382318559260) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 8412697199984778100822) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587536) (lf 747678906165018644) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 120409073868939) (lf 963864887183458348) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548349) (lf 8043564137036567134252) (lf 1548349) (lf 1548349)) (node (lf 6107521051) (lf 1022425976460066828) (lf 6107521051) (lf 6107521051)) (node (lf 2056379) (lf 107762877497376) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1220741) (lf 3408175) (lf 1044956072446328892) (lf 1220741)) (node (lf 3825541159) (lf 1117004865827602437) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 8486484154289517969454) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 16846028880) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 1080987063388209157) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364581849158054887438) (lf 8043744298613848326220) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194661) (lf 7231790287708884205582) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237015) (lf 125353386082309) (lf 1237015) (lf 1237015)) (node (lf 4094107685) (lf 1135009369000722460) (lf 4094107685) (lf 4094107685)) (node (lf 186922882973716) (lf 9298194958719975735382) (lf 186922882973716) (lf 186922882973716)) (node (lf 2007251) (lf 120956211675156) (lf 2007251) (lf 2007251))) (node (node (lf 10805797015) (lf 918829990421299246) (lf 10805797015) (lf 10805797015)) (node (lf 4228341807) (lf 8412634126500250615852) (lf 4228341807) (lf 4228341807)) (node (lf 1135030266232520908) (lf 1022405086275698708) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 974959) (lf 8560118002699601379364) (lf 974959) (lf 974959)))) (node (node (node (lf 335877) (lf 3359035) (lf 1044956073117417542) (lf 335877)) (node (lf 15637815465) (lf 1080977169192976462) (lf 15637815465) (lf 15637815465)) (node (lf 5302214667) (lf 9298276001523035996206) (lf 5302214667) (lf 5302214667)) (node (lf 136904835916005) (lf 5682263784414951669772) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13892706443) (lf 3506535) (lf 13892706443) (lf 13892706443)) (node (lf 97318524477583) (lf 1117018060839911524) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 8855464088253328293964) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676909) (lf 103363622961166) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410071) (lf 112159112134684) (lf 3825410071) (lf 3825410071)) (node (lf 135252279705750) (lf 1117005965339246620) (lf 135252279705750) (lf 135252279705750)) (node (lf 118211661586583) (lf 9298239996915272777818) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 107762206408726) (lf 2023543) (lf 2023543))) (node (node (lf 1297089471455625232) (lf 1116988374025961518) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161584323) (lf 8412697176895033917484) (lf 14161584323) (lf 14161584323)) (node (lf 6510288929) (lf 1022413882771505178) (lf 6510288929) (lf 6510288929)) (node (lf 3211529) (lf 990888686185218086) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646725) (lf 3293511) (lf 1646725) (lf 1646725)) (node (lf 11745452171) (lf 1035945570965700694) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 9150512904345811009594) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 6493974566855176880140) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11879456911) (lf 3391859) (lf 11879456911) (lf 11879456911)) (node (lf 62125695672337) (lf 783720896249823260) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353743) (lf 9150566958536455831630) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 84672327663636) (lf 16175194319) (lf 16175194319))) (node (node (lf 14564139161) (lf 125353386082332) (lf 14564139161) (lf 14564139161)) (node (lf 34638710399027) (lf 1035951066443415580) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709622509769) (lf 9298240002412830916708) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693419988264484952) (lf 118757591285786) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 8338730055520019054755) (lf 1008908580038639674) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 9150666019036560490540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876195) (lf 15235022880) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 11811668016) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 108863462883376) (lf 548869)) (node (lf 6778363941) (lf 1026922978682372154) (lf 6778363941) (lf 6778363941)) (node (lf 98531217785703672605851654) (lf 8043618181331607306286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 1022418282294476848) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646745) (lf 3440973) (lf 1646745) (lf 1646745)) (node (lf 26941055131685) (lf 1080981565829988359) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124496039062568972) (lf 8486466146488078221370) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909421) (lf 87970325725196) (lf 909421) (lf 909421))) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 981879282806915100) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 9150593980134220103758) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317645164718) (lf 7969714097152671875092) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 50031738724379) (lf 136347495137285) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455803985946) (lf 1080989262411497500) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136904298930377) (lf 9298276037806919712880) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 990888685782564896) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597579) (lf 3211559) (lf 127555697705016) (lf 1597579)) (node (lf 11745435815) (lf 927853682350473292) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 9150512897748741242926) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 15235252284) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3359063) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059277) (lf 1035947769988956250) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 9298185936127558189114) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 107761535320076) (lf 1958115) (lf 1958115))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417811) (lf 1116988373152940060) (lf 417811) (lf 417811)) (node (lf 14698602707) (lf 8412724221582542372950) (lf 14698602707) (lf 14698602707)) (node (lf 1085497268139327664) (lf 96766955749396) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15944730714125) (lf 1026915279751708677) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 7896044227642150830124) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020867820241050) (lf 1044959917515800588) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 208915598770236) (lf 14765260832) (lf 208915598770236) (lf 208915598770236)))) (node (node (node (lf 319495) (lf 3309873) (lf 15570108478) (lf 319495)) (node (lf 3825606697) (lf 963883578881130574) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 8486511175887282241582) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 15235481688) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918813498284261508) (lf 3514795) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994347) (lf 1117015861816655968) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967695) (lf 9150548943038434689100) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693645) (lf 6493974567954688507918) (lf 7315693645) (lf 7315693645))) (node (node (lf 118207768879251) (lf 138547391594503) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387141674337452052) (lf 1026932871938015260) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 48934106587207) (lf 8486511200076538052698) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 990906277163565076) (lf 2023603) (lf 2023603))) (node (node (lf 87971266216078) (lf 963865986829303854) (lf 87971266216078) (lf 87971266216078)) (node (lf 12416589985) (lf 7896134299634698403884) (lf 12416589985) (lf 12416589985)) (node (lf 794715) (lf 972858890016981012) (lf 794715) (lf 794715)) (node (lf 3195139) (lf 11006361636) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335897) (lf 3522875) (lf 14765654096) (lf 335897)) (node (lf 3959791659) (lf 981902372551442437) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 8412634134196832010298) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404841) (lf 666609714825691148) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731791) (lf 3506539) (lf 2214731791) (lf 2214731791)) (node (lf 792729753094504590) (lf 1080990363466727526) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62128917192781) (lf 8043744299713359953998) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 108861181181966) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825475609) (lf 117656804573212) (lf 3825475609) (lf 3825475609)) (node (lf 8120639529) (lf 1035945568885194780) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 9298185957018279116896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974935) (lf 118757322850326) (lf 974935) (lf 974935))) (node (node (lf 15100813457) (lf 927843783054671877) (lf 15100813457) (lf 15100813457)) (node (lf 6778560579) (lf 8412724198492798189612) (lf 6778560579) (lf 6778560579)) (node (lf 123709890961569) (lf 1022408385615937568) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195149) (lf 103365233573926) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 14765391920) (lf 286739)) (node (lf 125905692598437) (lf 1035930177937129530) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 9150422825756193669166) (lf 118211393167559) (lf 118211393167559)) (node (lf 13134550210374361710628) (lf 1022425978875985968) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1006739467) (lf 3457359) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 1117010363385823239) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 8265123232001670463546) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 90169349013516) (lf 909411) (lf 909411))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 1080958476085461020) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353681) (lf 8855473096552094679118) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 6936714443421567451156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10404369013426366930954) (lf 783720902088310828) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 103916399583387) (lf 1117019159478976540) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454570648) (lf 1022399588180606988) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933496) (lf 7969840204539308245024) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 107764756545596) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 1008918475643289676) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 8412679163596036030510) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777095) (lf 15235317828) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42333143932939) (lf 3277145) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915728511117) (lf 1080983766396960858) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 9150666026733141884986) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 118756651761676) (lf 1859787) (lf 1859787))) (node (node (lf 1946361877) (lf 3473791) (lf 1946361877) (lf 1946361877)) (node (lf 1466531) (lf 963872580610506780) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 9298167937122211463254) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 101165002326036) (lf 811091) (lf 811091))) (node (node (lf 33537319477269) (lf 1035922479140667397) (lf 33537319477269) (lf 33537319477269)) (node (lf 8389107741) (lf 8486340038001930223660) (lf 8389107741) (lf 8389107741)) (node (lf 123709890977997) (lf 1022405085873045518) (lf 123709890977997) (lf 123709890977997)) (node (lf 139104664395965) (lf 6936768495413189017636) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1368199) (lf 3473717) (lf 8560226106682844512324) (lf 1368199)) (node (lf 11879653543) (lf 981897977390645326) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 8486529190285791756334) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227529) (lf 15571116136) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 3457381) (lf 1171471) (lf 1171471)) (node (lf 34637770743847) (lf 1135030260326170720) (lf 34637770743847) (lf 34637770743847)) (node (lf 936862535504150670) (lf 8486484170782192386124) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7315497005) (lf 90169483231246) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237139) (lf 95666437472284) (lf 1237139) (lf 1237139)) (node (lf 12416606359) (lf 1135019264605519900) (lf 12416606359) (lf 12416606359)) (node (lf 5839151175) (lf 8486529214475047567450) (lf 5839151175) (lf 5839151175)) (node (lf 1859763) (lf 14765162516) (lf 1859763) (lf 1859763))) (node (node (lf 10335993998) (lf 1008901980485435399) (lf 10335993998) (lf 10335993998)) (node (lf 12617908384) (lf 8265105209906579554348) (lf 12617908384) (lf 12617908384)) (node (lf 6107619407) (lf 1022405086409916438) (lf 6107619407) (lf 6107619407)) (node (lf 3326211) (lf 107763145932836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1187975) (lf 3350935) (lf 15571058792) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 1008923973201428566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 9298077849736501100602) (lf 14698537163) (lf 14698537163)) (node (lf 132506789388489) (lf 81373255860236) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473613) (lf 3408241) (lf 3288473613) (lf 3288473613)) (node (lf 1071953480082833550) (lf 1135033558861054054) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 101553901350691461164236816) (lf 8855401038958056620110) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 909415) (lf 127552879132686) (lf 909415) (lf 909415))) (node (node (lf 10805780631) (lf 119855827861532) (lf 10805780631) (lf 10805780631)) (node (lf 1515673) (lf 1008926169741606940) (lf 1515673) (lf 1515673)) (node (lf 6510288983) (lf 9150666047623862812768) (lf 6510288983) (lf 6510288983)) (node (lf 2040055) (lf 720660606935629850) (lf 2040055) (lf 2040055))) (node (node (lf 1335331) (lf 963872583764852794) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 8486529189186280128556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013430876934635680) (lf 1022424878290599968) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211535) (lf 7674674293757002055728) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 990895284463042616) (lf 1204357)) (node (lf 1026915284114751620) (lf 1080966174210916410) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486173379) (lf 8043699246124900122670) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474179749) (lf 11811971120) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812062219) (lf 3260753) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 1135024762163740679) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 9298140900131284402234) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 990888684440387596) (lf 811051) (lf 811051))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 918829986595848220) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 9298239990318203011150) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507191877809) (lf 990882087907393556) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111115) (lf 918828890909671468) (lf 14698111115) (lf 14698111115)) (node (lf 1126003273486385306) (lf 1135043453861691420) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1794139) (lf 1022408384273760268) (lf 1794139) (lf 1794139)) (node (lf 1121530463204868280) (lf 10737926176) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 303109) (lf 3506477) (lf 114361826410556) (lf 303109)) (node (lf 1384489) (lf 1035940071326973957) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 9298122879135705120814) (lf 7047094345) (lf 7047094345)) (node (lf 135805189808295) (lf 120960238510160) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42334217805837) (lf 3440987) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 1135026961791287386) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465167) (lf 8043708269816829296716) (lf 5436465167) (lf 5436465167)) (node (lf 1663147) (lf 6051198666989325418510) (lf 1663147) (lf 1663147))) (node (node (lf 83572884127876) (lf 113258757996549) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825623077) (lf 1035930175722176540) (lf 3825623077) (lf 3825623077)) (node (lf 5570600981) (lf 9298185951520720978006) (lf 5570600981) (lf 5570600981)) (node (lf 2023669) (lf 990895282047123476) (lf 2023669) (lf 2023669))) (node (node (lf 10478020867438799962124) (lf 1116987274514333740) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 139100906021037) (lf 7896125292435443646508) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232520908) (lf 15234875406) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054572732) (lf 96768029491236) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 335879) (lf 3227961) (lf 14765555780) (lf 335879)) (node (lf 12416524453) (lf 1026933973664432206) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 9298194936729743179822) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642313) (lf 639588117061419020) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745239183) (lf 3408231) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 1080989262411497477) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071970524325265550) (lf 8486511192379956658252) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175177901) (lf 990888684574605326) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 102263507337244) (lf 1253401) (lf 1253401)) (node (lf 16577257623) (lf 1026933971449659420) (lf 16577257623) (lf 16577257623)) (node (lf 119311441748119) (lf 9150621008329054142554) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114405) (lf 96767089967126) (lf 16712114405) (lf 16712114405))) (node (node (lf 1297054836503805968) (lf 1035923580733145134) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4765294659) (lf 9150548925446248644652) (lf 4765294659) (lf 4765294659)) (node (lf 1576312652178309198) (lf 124809334931478) (lf 1576312652178309198) (lf 1576312652178309198)) (node (lf 3547567) (lf 14765293604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3162439) (lf 1187973) (lf 1187973)) (node (lf 11611234443) (lf 1026938371710943318) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 8412643141396086767674) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 693631312589963276) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5436219409) (lf 3506545) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688745) (lf 1135039056419192944) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858316945) (lf 8412697195586731589710) (lf 114912858316945) (lf 114912858316945)) (node (lf 909359) (lf 6936669407425293664276) (lf 909359) (lf 909359))) (node (node (lf 14563877013) (lf 123154362794012) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 1117012562409111580) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 9150621013826612281444) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 990895282449776666) (lf 2039929) (lf 2039929))) (node (node (lf 11476967587) (lf 981886982274367546) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 8855473077860397006892) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013430876934635680) (lf 124809335013408) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162391) (lf 8560136023695180660784) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 108863999754296) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1135009369000722437) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 8043708253324154880046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8707908163813707907236) (lf 15235219512) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624254603) (lf 3424597) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 1008926172358901850) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 9150593969139103825978) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 103363488743436) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 1008901980485435420) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 712787) (lf 8486484176279750525014) (lf 712787) (lf 712787)) (node (lf 1085498367919587504) (lf 91269397528596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 981886983751221386) (lf 981879282806915077) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124077) (lf 8264925065921484406828) (lf 4094124077) (lf 4094124077)) (node (lf 1558295504352788506) (lf 1022431474018287628) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2072701) (lf 8560181050895361425440) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1351813) (lf 3457327) (lf 14765490236) (lf 1351813)) (node (lf 7046766631) (lf 1117004866700378188) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 8855419035764380090414) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 120960775381080) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136398098436) (lf 3162463) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486540) (lf 1080987064797626464) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300615) (lf 8265105227498765598796) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533805) (lf 990873291411587086) (lf 8389533805) (lf 8389533805))) (node (node (lf 1252013892092182534) (lf 131950455947269) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4094107669) (lf 927853678659469340) (lf 4094107669) (lf 4094107669)) (node (lf 1531272257321074708) (lf 9150666042126304673878) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2007219) (lf 9932619796) (lf 2007219) (lf 2007219))) (node (node (lf 10805797007) (lf 927837189676056622) (lf 10805797007) (lf 10805797007)) (node (lf 174826577149998) (lf 8486421102795223040044) (lf 174826577149998) (lf 174826577149998)) (node (lf 138553297944780) (lf 1022413882368851988) (lf 138553297944780) (lf 138553297944780)) (node (lf 974911) (lf 101166076067876) (lf 974911) (lf 974911)))) (node (node (node (lf 598021) (lf 3391803) (lf 14765572166) (lf 598021)) (node (lf 15637881001) (lf 1117005965339246597) (lf 15637881001) (lf 15637881001)) (node (lf 6107521091) (lf 7600977394952135344186) (lf 6107521091) (lf 6107521091)) (node (lf 128108608659657) (lf 5903624713299868942348) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13892968591) (lf 3359083) (lf 13892968591) (lf 13892968591)) (node (lf 131403519221927) (lf 1135032458745249797) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412361) (lf 9150611993433217990732) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484301) (lf 120955809021966) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893719) (lf 113254932381701) (lf 5972893719) (lf 5972893719)) (node (lf 1107986675349635222) (lf 1135020364117164060) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804116066455) (lf 9298276025712291807322) (lf 135804116066455) (lf 135804116066455)) (node (lf 991351) (lf 990900779739562006) (lf 991351) (lf 991351))) (node (node (lf 10625756950164750401552) (lf 1135002772535476270) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624729795) (lf 8486484153190006341676) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 1022420479841370138) (lf 6510223393) (lf 6510223393)) (node (lf 3227913) (lf 8560081975002093977638) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253521) (lf 3342663) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 1035945568885194759) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 9298086856935755857978) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 6936696424625011425292) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14026940559) (lf 3424627) (lf 14026940559) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 837764092583575580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085573265) (lf 9298140911126400680014) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194287) (lf 6789122476433113088020) (lf 16175194287) (lf 16175194287))) (node (node (lf 7969822190145161576596) (lf 126450682527749) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638710399003) (lf 1080987063388209180) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930391) (lf 9298276031209849946212) (lf 136904298930391) (lf 136904298930391)) (node (lf 1693419988264484920) (lf 14765211674) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1351717) (lf 1008908577555300359) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 9298239971626505338924) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892579) (lf 1022413883442593828) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 7305793455477668479024) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 990906279042613296) (lf 90119)) (node (lf 88255274378863047984037892) (lf 1035930175722176517) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 8264979110216524578862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134568226422340206660) (lf 846773493613166640) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1646761) (lf 3457357) (lf 1646761) (lf 1646761)) (node (lf 26941055131661) (lf 1080981567373705302) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531337228) (lf 8855401027962940342330) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893027) (lf 6936714439023520940044) (lf 893027) (lf 893027))) (node (node (lf 14027071633) (lf 3375481) (lf 14027071633) (lf 14027071633)) (node (lf 11879702697) (lf 1008900880973791260) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556881) (lf 9298167932724164952142) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 990879888884105236) (lf 1974385) (lf 1974385))) (node (node (lf 10404224881745549475850) (lf 136348368306204) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11584825526706189451290) (lf 1117018059967332380) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930329) (lf 1022395190134030348) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641107641) (lf 96767761055776) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335443) (lf 3260711) (lf 936852081955291196) (lf 1335443)) (node (lf 127005338443943) (lf 963882479369502796) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 9298086850338686091310) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 16845865020) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624369291) (lf 3424599) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511141) (lf 1035947767908483079) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 8855473085556978401338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 108861046964236) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 1135002771930857500) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 8486511197877514797142) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7674674278363839266836) (lf 974947) (lf 974947))) (node (node (lf 33537051025429) (lf 1026915281966759980) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 8043618180232095678508) (lf 68723570860061) (lf 68723570860061)) (node (lf 1126020867820175514) (lf 9396051980) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 208915598770236) (lf 127554087092256) (lf 208915598770236) (lf 208915598770236)))) (node (node (node (lf 581639) (lf 3326257) (lf 8560181070686570725444) (lf 581639)) (node (lf 7046832169) (lf 963883575726948359) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 8855446057362144362542) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243913) (lf 1859804) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 1117015860944044039) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 9298122895628379537484) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315693613) (lf 7674566188674247294990) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253527) (lf 94560953008133) (lf 1253527) (lf 1253527)) (node (lf 1387141673934684180) (lf 1035940071326973980) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 5973401671) (lf 8855446081551400173658) (lf 5973401671) (lf 5973401671)) (node (lf 2056403) (lf 114359142055956) (lf 2056403) (lf 2056403))) (node (node (lf 10738679958) (lf 981880385204600878) (lf 10738679958) (lf 10738679958)) (node (lf 103366442483872) (lf 8043708252224643252268) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510272591) (lf 9932922900) (lf 6510272591) (lf 6510272591)) (node (lf 3227907) (lf 7674728330355460833316) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598057) (lf 3162431) (lf 127557308317776) (lf 598057)) (node (lf 3959808043) (lf 981902375437156438) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 8486421110491804434490) (lf 14698520779) (lf 14698520779)) (node (lf 136904835915977) (lf 7231790286609372577804) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473615) (lf 3539307) (lf 3288473615) (lf 3288473615)) (node (lf 1071953480082866342) (lf 1117019159478976517) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62128917192777) (lf 8265105228598277226574) (lf 62128917192777) (lf 62128917192777)) (node (lf 925807) (lf 114358739402766) (lf 925807) (lf 925807))) (node (node (lf 5972959257) (lf 119852807454725) (lf 5972959257) (lf 5972959257)) (node (lf 8120639513) (lf 1080981565829988380) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270018969750) (lf 8855473106447699329120) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986798679) (lf 14765178902) (lf 7986798679) (lf 7986798679))) (node (node (lf 1843361) (lf 927843786745823290) (lf 1843361) (lf 1843361)) (node (lf 5167980613) (lf 8855446056262632734764) (lf 5167980613) (lf 5167980613)) (node (lf 123709890896033) (lf 1022413883174158368) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244301) (lf 120957419634726) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3522845) (lf 127555160834096) (lf 548883)) (node (lf 774711505958748292) (lf 1080966172666970117) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127007486189767) (lf 9297996778346138517550) (lf 127007486189767) (lf 127007486189767)) (node (lf 13134568224772871192612) (lf 1022431476434206768) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1812045835) (lf 3178833) (lf 1812045835) (lf 1812045835)) (node (lf 59926672416781) (lf 1117010364392734806) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793849541) (lf 8486484160886587736122) (lf 121509793849541) (lf 121509793849541)) (node (lf 909387) (lf 747674508118507532) (lf 909387) (lf 909387))) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849681) (lf 1116987273641295900) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609906966728) (lf 9150621001731984375886) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992432) (lf 7231862348601457147924) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627475) (lf 837764092583575557) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 1135033558256893980) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117012018962432152) (lf 1022401787203895308) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521802424) (lf 990895282852429856) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1089541) (lf 3391789) (lf 108864268189756) (lf 1089541)) (node (lf 15503515811) (lf 1008918475777507404) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 8486466139891008454702) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777063) (lf 1022435875957178438) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217674763) (lf 3342681) (lf 42334217674763) (lf 42334217674763)) (node (lf 130304812916909) (lf 1117012562409111557) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465227) (lf 9298239979323086733370) (lf 5436465227) (lf 5436465227)) (node (lf 1859755) (lf 1044956069225103372) (lf 1859755) (lf 1859755))) (node (node (lf 204821) (lf 3506559) (lf 204821) (lf 204821)) (node (lf 1466515) (lf 981886979388424220) (lf 1466515) (lf 1466515)) (node (lf 981902380672499858) (lf 8486529212276024311894) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811059) (lf 846758097967349780) (lf 811059) (lf 811059))) (node (node (lf 33537319477261) (lf 1035922481221517356) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570745373) (lf 8855274919476792344620) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218715) (lf 1022413881966198798) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 7231916400593078714404) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1630343) (lf 3506485) (lf 114362363281476) (lf 1630343)) (node (lf 12416524455) (lf 981897977524863054) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9298185929530488422446) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 5903597691702104670220) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9961448974183116652550) (lf 3506533) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 1135030260460388448) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 8855419052257054507084) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177957) (lf 990883187016384526) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429642899) (lf 95660598853639) (lf 14429642899) (lf 14429642899)) (node (lf 12416508055) (lf 963883575726948380) (lf 12416508055) (lf 12416508055)) (node (lf 5839052823) (lf 8855464095949909688410) (lf 5839052823) (lf 5839052823)) (node (lf 1728691) (lf 127553281785876) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 1026916379263352837) (lf 1318945) (lf 1318945)) (node (lf 12349472928) (lf 8412679162496524402732) (lf 12349472928) (lf 12349472928)) (node (lf 745559) (lf 1022413882503069718) (lf 745559) (lf 745559)) (node (lf 3416479) (lf 108862657576996) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3547567) (lf 1253511) (lf 1253511)) (node (lf 11745468587) (lf 1008923970718318599) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 7896134307331279798330) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388457) (lf 82472767504396) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957261) (lf 3441009) (lf 5435957261) (lf 5435957261)) (node (lf 1071952929991475342) (lf 1117024657909678192) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858317001) (lf 9150548944137946316878) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449927759) (lf 990874391325884436) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877015) (lf 123151744991237) (lf 14563877015) (lf 14563877015)) (node (lf 2039993) (lf 1026940568519524380) (lf 2039993) (lf 2039993)) (node (lf 8120901719) (lf 9298240000213807661152) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 87971265249306) (lf 16577781975) (lf 16577781975))) (node (node (lf 2617548835) (lf 963872580610506759) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 8855464070661142249516) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709823844512) (lf 1022425977802244128) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244303) (lf 8560118009296671146032) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 103366441533496) (lf 1335429)) (node (lf 1026915284316102788) (lf 1116994970222804997) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023044291) (lf 8265060175009817395246) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705543946405) (lf 15235153968) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9597722763) (lf 3342673) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 1135024762902249558) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960662733) (lf 8412724206189379584058) (lf 130306960662733) (lf 130306960662733)) (node (lf 614443) (lf 96766418878476) (lf 614443) (lf 614443))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 927837185984806940) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906933904) (lf 9298276019115222040654) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 8560027921910960783380) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698373275) (lf 918828891043889196) (lf 14698373275) (lf 14698373275)) (node (lf 9224218816401005428890) (lf 7527055302971760164908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107586635) (lf 1022420478901846028) (lf 6107586635) (lf 6107586635)) (node (lf 2072827) (lf 7305793446681575456800) (lf 2072827) (lf 2072827)))) (node (node (node (lf 565253) (lf 3522861) (lf 990910677894496316) (lf 565253)) (node (lf 2751782949) (lf 1080976068271767557) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 8265123225404600696878) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394310) (lf 1044959922079203408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 1026943869269082208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 8265069198701746569292) (lf 5302214727) (lf 5302214727)) (node (lf 9224444023323630321834) (lf 6124985643284297842702) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10000416900) (lf 117656804573189) (lf 10000416900) (lf 10000416900)) (node (lf 3825623061) (lf 1080966172666970140) (lf 3825623061) (lf 3825623061)) (node (lf 5973254165) (lf 8855473100950141190230) (lf 5973254165) (lf 5973254165)) (node (lf 2056437) (lf 8560136008302017871892) (lf 2056437) (lf 2056437))) (node (node (lf 10478020865789331144716) (lf 1135001673023848492) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091053) (lf 8043699245025388494892) (lf 16980091053) (lf 16980091053)) (node (lf 123160135155916) (lf 16845488142) (lf 123160135155916) (lf 123160135155916)) (node (lf 1139548160517701820) (lf 7231952429390097743908) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 139269) (lf 3277113) (lf 127556503011396) (lf 139269)) (node (lf 15637749925) (lf 1035941170838618117) (lf 15637749925) (lf 15637749925)) (node (lf 5302214723) (lf 9150666020136072118318) (lf 5302214723) (lf 5302214723)) (node (lf 66528037642281) (lf 990869992742436876) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892722831) (lf 3424615) (lf 13892722831) (lf 13892722831)) (node (lf 97318524510375) (lf 1080989263820882020) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 96766553096206) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910037) (lf 102263641554972) (lf 1677910037) (lf 1677910037)) (node (lf 101167016493206) (lf 1035941170838618140) (lf 101167016493206) (lf 101167016493206)) (node (lf 119311441649815) (lf 9298194960918998990938) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 990895282181341206) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756950164750401552) (lf 1080959577006932014) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13356277955) (lf 9298122878036193493036) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 15234940950) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 127554355527716) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3227975) (lf 1253509) (lf 1253509)) (node (lf 11745452195) (lf 1026938371845161046) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 8486430117691059191866) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803241) (lf 990876589812301836) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731956877) (lf 3539313) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688721) (lf 1135043453861691397) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085573321) (lf 8486484171881704013902) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 693635710636474388) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416458905) (lf 125351036682245) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 1135026961187029020) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 9298194966416557129828) (lf 8120901657) (lf 8120901657)) (node (lf 66528440164409) (lf 103364428267546) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12013838499) (lf 981886982408585274) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 9150620983040286703660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827491) (lf 1044959918857977888) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 103365904662576) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 114361557975096) (lf 1597575)) (node (lf 10847144904496058220550) (lf 1135009369605242938) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 8265069182209072152622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 972880880249536572) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403045515) (lf 3473749) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511147) (lf 1026940568519524357) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629901) (lf 9298167921729048674362) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 120955674804236) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1026916379263352860) (lf 1466419) (lf 1466419)) (node (lf 745555) (lf 8855419057754612645974) (lf 745555) (lf 745555)) (node (lf 8892402629997261095088) (lf 6936768486617095995412) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18143888236565) (lf 981879285692973100) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124061) (lf 8412499018511429255212) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 972854491970469900) (lf 121510733439131) (lf 121510733439131)) (node (lf 25502392428) (lf 108862389141536) (lf 25502392428) (lf 25502392428)))) (node (node (node (lf 1613957) (lf 3522863) (lf 127555966140476) (lf 1613957)) (node (lf 3288670245) (lf 1135019264605519877) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 9150566940944269787182) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 124809335472216) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 3244383) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 1080987063388209159) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300559) (lf 8412679180088710447180) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 81373390077966) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256777027746147745798) (lf 136348502523909) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825508373) (lf 963882476215304220) (lf 3825508373) (lf 3825508373)) (node (lf 186922480205844) (lf 9298239994716249522262) (lf 186922480205844) (lf 186922480205844)) (node (lf 2056439) (lf 990899680093700116) (lf 2056439) (lf 2056439))) (node (node (lf 10805764239) (lf 963865983540641797) (lf 10805764239) (lf 10805764239)) (node (lf 12685090993) (lf 8855355984270085161004) (lf 12685090993) (lf 12685090993)) (node (lf 138553499295948) (lf 846758100450377748) (lf 138553499295948) (lf 138553499295948)) (node (lf 909375) (lf 846766894060372004) (lf 909375) (lf 909375)))) (node (node (node (lf 204817) (lf 3440955) (lf 127556637229126) (lf 204817)) (node (lf 8560118009301034123428) (lf 1117005966212005966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107521035) (lf 7896125300132025040954) (lf 6107521035) (lf 6107521035)) (node (lf 128108608659625) (lf 6051198665889813790732) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7600842263877932630150) (lf 3391851) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 1135032459349426276) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434569) (lf 9298194953222417596492) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484269) (lf 9529966606) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797333) (lf 113258623778844) (lf 2214797333) (lf 2214797333)) (node (lf 135252279607446) (lf 981902372551442460) (lf 135252279607446) (lf 135252279607446)) (node (lf 1108004270019068102) (lf 8486529217773582450784) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147495) (lf 108861718052886) (lf 8121147495) (lf 8121147495))) (node (node (lf 1319065) (lf 918836583665713157) (lf 1319065) (lf 1319065)) (node (lf 14161600707) (lf 8855419034664868462636) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1022435873004388378) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 96768163708966) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384593) (lf 3244363) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 1035945571099918422) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386436) (lf 8043744288718243676218) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150634525732254580904) (lf 720652910354235404) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795094032) (lf 918828887084204060) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595473) (lf 8412724217184495861838) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 6936696429023057936404) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 126452763508764) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 1117015860944044060) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622509721) (lf 9150666050922397696102) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693419988264353848) (lf 127553684439066) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 55528357404707) (lf 1008908580172857402) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 9298276000423524368428) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 11006664740) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 8560172052492199690288) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155659) (lf 3440925) (lf 114361021104176) (lf 155659)) (node (lf 95119098552483) (lf 1035930177802911802) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768226848774) (lf 8486340039101441851438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134568226422340206628) (lf 882802290632196144) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 7379454317793767374980) (lf 3490125) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1117010363385823237) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082885) (lf 9150548933142830039098) (lf 114912724082885) (lf 114912724082885)) (node (lf 893003) (lf 7231862344203410636812) (lf 893003) (lf 893003))) (node (node (lf 14027202705) (lf 3408249) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849705) (lf 1026915279751708700) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178579089) (lf 8855464089352839921742) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 87970862596116) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10404368996933625331722) (lf 138546786828293) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 11584834533905444192282) (lf 1135032458745249820) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117015867454570696) (lf 666609717308719116) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136904835801273) (lf 7969822190140798730272) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597587) (lf 3309863) (lf 12616974396) (lf 1597587)) (node (lf 15503532199) (lf 981896874993221637) (lf 15503532199) (lf 15503532199)) (node (lf 5973286983) (lf 8043744282121173909550) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 118753900298302) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 1080983764853276677) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 9150620990736868098106) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 114358605185036) (lf 1958091) (lf 1958091))) (node (node (lf 1946329107) (lf 3408255) (lf 1946329107) (lf 1946329107)) (node (lf 3959840787) (lf 918836583665713180) (lf 3959840787) (lf 3959840787)) (node (lf 14430134419) (lf 8855446079352376918102) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 7969822183543728963604) (lf 974931) (lf 974931))) (node (node (lf 33537051025421) (lf 1026915279751708679) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094009373) (lf 8264979109117012951084) (lf 4094009373) (lf 4094009373)) (node (lf 9224362949183415074970) (lf 15234859020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139104664527069) (lf 91270471270436) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1171591) (lf 3375413) (lf 108864805060676) (lf 1171591)) (node (lf 7046897705) (lf 963883579015348302) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 9150593962542034059310) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243881) (lf 2056412) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 918828891447050372) (lf 3391845) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 1117015861950873696) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 8265123241897275113548) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501005) (lf 990879888481452046) (lf 8389501005) (lf 8389501005))) (node (node (lf 14429659287) (lf 94566925828124) (lf 14429659287) (lf 14429659287)) (node (lf 1387141674337337364) (lf 1080976068271767580) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 5973401623) (lf 9150593986731289870426) (lf 5973401623) (lf 5973401623)) (node (lf 2056371) (lf 990910675210141716) (lf 2056371) (lf 2056371))) (node (node (lf 10738679950) (lf 1008901980485435397) (lf 10738679950) (lf 10738679950)) (node (lf 12617973936) (lf 8412643133699505373228) (lf 12617973936) (lf 12617973936)) (node (lf 794711) (lf 15234924564) (lf 794711) (lf 794711)) (node (lf 3260675) (lf 990899681167441956) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605869320014184452) (lf 3244351) (lf 14765719640) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 981902375571374166) (lf 3959775267) (lf 3959775267)) (node (lf 13758980235) (lf 8855355991966666555450) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 7969660049559096819724) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957263) (lf 3285391) (lf 5435957263) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 1117019160351539302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 8412679181188222074958) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211023) (lf 118756785979406) (lf 7584211023) (lf 7584211023))) (node (node (lf 5973155865) (lf 119855693643804) (lf 5973155865) (lf 5973155865)) (node (lf 1405189058262794264) (lf 1117010363385823260) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1108003719927611542) (lf 9150621011627589025888) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130791) (lf 127553416003606) (lf 16712130791) (lf 16712130791))) (node (node (lf 15100813465) (lf 927843786880041018) (lf 15100813465) (lf 15100813465)) (node (lf 6778593349) (lf 9150593961442522431532) (lf 6778593349) (lf 6778593349)) (node (lf 123709622460577) (lf 1022418281220735008) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260685) (lf 11140579366) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 846777889176649784) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1080966174076698682) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 7600977388355065577518) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132901) (lf 1022435874480783408) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2885787659) (lf 3211601) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 1135024762163740677) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 8855419042361449857082) (lf 121509793849485) (lf 121509793849485)) (node (lf 909355) (lf 91268860657676) (lf 909355) (lf 909355))) (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (node (lf 11879686313) (lf 1135001672419213340) (lf 11879686313) (lf 11879686313)) (node (lf 8265082710607389065360) (lf 9298194954321929224270) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510795824) (lf 7305649324896429572116) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111123) (lf 837764097616855084) (lf 14698111123) (lf 14698111123)) (node (lf 1126003273486450858) (lf 1117024657037197340) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9150593986187843141784) (lf 1022405085738827788) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9187586568371679461560) (lf 103364830920736) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 106501) (lf 3440941) (lf 7969930291925018607676) (lf 106501)) (node (lf 15503581351) (lf 1026932871938015237) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 8855401021365870575662) (lf 7047028805) (lf 7047028805)) (node (lf 128108608413863) (lf 15235334214) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 1117012563281772634) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 9298276008120105762874) (lf 5436465223) (lf 5436465223)) (node (lf 2056395) (lf 14765096972) (lf 2056395) (lf 2056395))) (node (node (lf 237589) (lf 3539327) (lf 237589) (lf 237589)) (node (lf 12550824099) (lf 1008908577555300380) (lf 12550824099) (lf 12550824099)) (node (lf 5973368901) (lf 8855464093750886432854) (lf 5973368901) (lf 5973368901)) (node (lf 679987) (lf 7674692292762348781588) (lf 679987) (lf 679987))) (node (node (lf 33537050976269) (lf 1080958477495304236) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107373) (lf 9297996777246626889772) (lf 12685107373) (lf 12685107373)) (node (lf 139103053766861) (lf 1022431474152505358) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548161054703836) (lf 7674638258362913259556) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 139271) (lf 3522869) (lf 118760409858116) (lf 139271)) (node (lf 15637749927) (lf 1008919575154917454) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 8855473078959908634670) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738633) (lf 6124958620587021942796) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9961593089371192508422) (lf 3539301) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91277957943850287122169894) (lf 1035953265466703877) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416656526) (lf 9150566957436944203852) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980517101) (lf 91268994875406) (lf 16980517101) (lf 16980517101))) (node (node (lf 14429642899) (lf 95666571690012) (lf 14429642899) (lf 14429642899)) (node (lf 16577405079) (lf 981897974504865820) (lf 16577405079) (lf 16577405079)) (node (lf 103367511405016791359471638) (lf 9150612001129799385178) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9224480056518695862450) (lf 87970996813846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53328528777241) (lf 1026916381478387758) (lf 53328528777241) (lf 53328528777241)) (node (lf 103366442483872) (lf 8486466138791496826924) (lf 103366442483872) (lf 103366442483872)) (node (lf 745551) (lf 1022425977131155478) (lf 745551) (lf 745551)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384583) (lf 3195205) (lf 1384583) (lf 1384583)) (node (lf 11611234467) (lf 1008923973335646294) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 8043708259921224646714) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899593) (lf 5903651734897633214476) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288604689) (lf 3457393) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1117024658043895920) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 9298122896727891165262) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927727) (lf 82473304375316) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780629) (lf 123154228576284) (lf 10805780629) (lf 10805780629)) (node (lf 16711622825) (lf 1035947767908483100) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 9298276029010826690656) (lf 5973401625) (lf 5973401625)) (node (lf 2023655) (lf 96767358402586) (lf 2023655) (lf 2023655))) (node (node (lf 3422904355) (lf 963872583899070522) (lf 3422904355) (lf 3422904355)) (node (lf 125907840311491) (lf 9150611975841031946284) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709823778976) (lf 1022431475360464928) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260687) (lf 101166881374256) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597573) (lf 3326241) (lf 12348538936) (lf 1597573)) (node (lf 1368103) (lf 1116994971095728186) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 8855355985369596788782) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229124) (lf 16845766704) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403029131) (lf 3375445) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 1008926169741606917) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 8486511182484352008250) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355938164704931299370) (lf 7969840193544191967244) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 16174686377) (lf 963865983540641820) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609772716176) (lf 8265123247394833252438) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 90169885884436) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120409073868947) (lf 927836090164428844) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126002723126591642) (lf 7895990184446622285868) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6107586587) (lf 124803965501452) (lf 6107586587) (lf 6107586587)) (node (lf 2056411) (lf 8560172043696106668064) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1155205) (lf 3359023) (lf 118759872987196) (lf 1155205)) (node (lf 3288670247) (lf 1080976069681348684) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 8412697177994545545262) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 15235416144) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 1035951066443415557) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302181903) (lf 8412643151291691417676) (lf 5302181903) (lf 5302181903)) (node (lf 1941613) (lf 666610814337318926) (lf 1941613) (lf 1941613))) (node (node (lf 10201768068) (lf 117656670355463) (lf 10201768068) (lf 10201768068)) (node (lf 3422855189) (lf 1116994970222805020) (lf 3422855189) (lf 3422855189)) (node (lf 186922882973764) (lf 9150621006130030886998) (lf 186922882973764) (lf 186922882973764)) (node (lf 2007267) (lf 103364025614356) (lf 2007267) (lf 2007267))) (node (node (lf 10478020867438799912972) (lf 837765197128482862) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 138551150198956) (lf 8265060173910305767468) (lf 138551150198956) (lf 138551150198956)) (node (lf 138553499295962) (lf 1022401787740766228) (lf 138553499295962) (lf 138553499295962)) (node (lf 9335178535360133824700) (lf 7674674287159932289060) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 204805) (lf 3309881) (lf 114362497499206) (lf 204805)) (node (lf 12416589993) (lf 1035941172919189582) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 9298239972726016966702) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404901) (lf 78074720927756) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11745222795) (lf 3457383) (lf 11745222795) (lf 11745222795)) (node (lf 97318524510351) (lf 1117018059967332357) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 9150593979034708475980) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 101164599672846) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797335) (lf 112155286536197) (lf 2214797335) (lf 2214797335)) (node (lf 135252279705766) (lf 1080977167783411740) (lf 135252279705766) (lf 135252279705766)) (node (lf 135804250415255) (lf 9150666044325327929434) (lf 135804250415255) (lf 135804250415255)) (node (lf 138555110105316) (lf 103364159832086) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1297089471455658000) (lf 1116988373152940037) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13624713411) (lf 8265123224305089069100) (lf 13624713411) (lf 13624713411)) (node (lf 6510288977) (lf 1022405086678351898) (lf 6510288977) (lf 6510288977)) (node (lf 3178761) (lf 6789194543922755797030) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3260743) (lf 1384581) (lf 1384581)) (node (lf 12550791339) (lf 1035945568885194757) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 8855364999165921312826) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579048063176) (lf 84671790792716) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10805715087) (lf 3359091) (lf 10805715087) (lf 10805715087)) (node (lf 62125695672361) (lf 1135043454465704056) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595529) (lf 8855419053356566134862) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 990876590349172756) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563942553) (lf 125353251864604) (lf 14563942553) (lf 14563942553)) (node (lf 1531963) (lf 1026943867054456860) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584074776) (lf 9150666049822886068324) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 114359544709146) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476983971) (lf 1008908577555300357) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 9298194935630231552044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843875) (lf 10738229280) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 120958090723376) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 118759604551736) (lf 1204363)) (node (lf 10847144907794660253702) (lf 1135009369739460666) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489772093574) (lf 8412643134799017001006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074083391570215076) (lf 120958896332860) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476787339) (lf 3490133) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292621) (lf 1026940570734198874) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 8486529196882861523002) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 9395748876) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 483379) (lf 1035923578652311580) (lf 483379) (lf 483379)) (node (lf 680003) (lf 9150566962934502342742) (lf 680003) (lf 680003)) (node (lf 1085498367919390896) (lf 7674638249566820237332) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143888236557) (lf 981879285827190828) (lf 18143888236557) (lf 18143888236557)) (node (lf 8389107771) (lf 7527109346167288709164) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 1022435872064864268) (lf 121510733373595) (lf 121510733373595)) (node (lf 208915598770236) (lf 114359947362336) (lf 208915598770236) (lf 208915598770236)))) (node (node (node (lf 122887) (lf 3211569) (lf 14496235582) (lf 122887)) (node (lf 3825541157) (lf 1135019265209892940) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 9298140893534214635566) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243941) (lf 1044959922616074328) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 1080987064931844192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967751) (lf 8486466156383682871372) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 990874390923231246) (lf 7584194605) (lf 7584194605))) (node (node (lf 1252047977019793414) (lf 136348368306183) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4093943829) (lf 981896874993221660) (lf 4093943829) (lf 4093943829)) (node (lf 186922882859028) (lf 9298276023513268551766) (lf 186922882859028) (lf 186922882859028)) (node (lf 2023651) (lf 107762072190996) (lf 2023651) (lf 2023651))) (node (node (lf 10403111055) (lf 963865986695086126) (lf 10403111055) (lf 10403111055)) (node (lf 12685090977) (lf 9150503889449974857772) (lf 12685090977) (lf 12685090977)) (node (lf 6510305367) (lf 1022420479438716948) (lf 6510305367) (lf 6510305367)) (node (lf 210014640652350) (lf 7674692301558441803812) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 335889) (lf 3473723) (lf 990910679236673616) (lf 335889)) (node (lf 1400875) (lf 1135020364117164037) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 8043699252721969889338) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 6493920523659648335884) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 3441003) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 1080990361923141637) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192783) (lf 9150666036628746534988) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 107761669537806) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 113254932381703) (lf 3825410069) (lf 3825410069)) (node (lf 135251876954262) (lf 1008923970718318620) (lf 135251876954262) (lf 135251876954262)) (node (lf 972895731106496662) (lf 8855464099248444571744) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147479) (lf 990906277297782806) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813465) (lf 918836587491065914) (lf 15100813465) (lf 15100813465)) (node (lf 8338874188302428700867) (lf 9150566939844758159404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 15234973722) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293449) (lf 8560118003799113007142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646737) (lf 3375437) (lf 1646737) (lf 1646737)) (node (lf 6862972516324592599178) (lf 1080981565829988357) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12248998395249496195084) (lf 8265105217603160948794) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150666052579047833768) (lf 7674566187574735667212) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914660876304) (lf 927836086473162780) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556937) (lf 8486511193479468286030) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911023) (lf 720657308400746516) (lf 16040911023) (lf 16040911023))) (node (node (lf 32437539397651) (lf 131948911755269) (lf 32437539397651) (lf 32437539397651)) (node (lf 11584834534455804051498) (lf 1135030259721961500) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136903762043081) (lf 9298240003512342544486) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543862660726840) (lf 90170691190816) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6778298403) (lf 1026922976333217797) (lf 6778298403) (lf 6778298403)) (node (lf 56630687948871) (lf 7600896323561772761134) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 15235055652) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 107763951239216) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p44208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a8fdc17523a123e648c88f90e6147e60ea91dda3ba1fda0edc81303b547de0b19114a3eb042c09e51f38b8617342e78ce4a3e333c42e88d16a3df171c2e48ce2a21735242e68d2a8fc7442c3f151ed8a16021a8f5c105079947a6024804b06bd479e48588fb0e6147963f688a9920622a28f1c80f0fd324443f451e183aa477e45491dd9206204a8dfd1dd237e34828eec5cd0ba233ea8edc36d0f1947668d7885ea3af03e487651d592261f8a8e9c17723a3040c04351cf8092012c1ad51cd820a021a8e5c7e312261fd28e4c5c31a31471e44b85389037019c102881b0fb1471602382ec903b240c40e51c381f6021a8e0c179010d46fe2e78ceea37b0c6418b8086a3770c0c37d82e8a373148c1ee8418a36f09bc015514790c621b445c48a59216229246dc6970e16451c46d51b5820e021a8d9c18321c146c64368862a35f23c446b4923924621648d6c7bf0e520dfa8d5cae1122946a638682ef05c9469e1d887b29183246446051a584ee455a1ffc3ff0c49468e13b9078a3431b3c3d8519f89e213328cec461093d42a622180868f671e643d987b50e7642a28cdc8150fbb1f7403351999026214e481885290af22fc42b51978c5e19f28cac145010d1f563ea882aa3271bec38f48e191c21a5a8c8c6d308d645e28c7c5ad0f661ce42d051658f321d34197833122ca16a23e6c7cd122d463626c870ea3170ca489b51898f3209dc1c9518781b6133a457c925115d461620b8678a1071e64841518384fa06448ab50798762422a2c5c79920f1161e2c380830b150e5e3cc8396a30305440e2517f8ee2159a41bd11b106d44d63cc9134a2fb1dc40a8835ea2f71b1c8ba456582a2157e2b287410abd45e637c86b4a2ef11b4234802aa2eb1e7489991738ec21bac3df46298bee18a28b8c5fb0dfa105c3b6863aa1f7118487d516f8d8e1e928b6c24f049218628b5c5fb0bfe08c28b4c1e706d60f228b3c72b116f1f5446d86968fa31f4445b48b1923222c28b2c46f0055458e138908aa2c3119c231802aa2bf0ebc845515d8c7e189a8adc8d5125145662fe85ff0055455e3cc8329072d455648e888591e222128a9c5b10db61ed28a8c6bf09b2113c0598480a29f1c348a6c917123223aa8a5d07111d1452635f912f0e1a20dc8a3c92511d143ee36f90faa28b1b943df51438dae1ad28a0c5f90eaa1b5430c513f9f263cec0d48e9ea27b036c89dc27705d144e60f283cca26f1dc40a88358a26b065483a5133a236248a898c359107b1d342b347d38fa620f2894c329076244a246ac90b11a944be13082f1059d237646e8696a25b0ed486c512b8d2e22d447888e0a2531aa4352838ea24f1aec3ce51218d461a6489051258a461dc40a88566a247135438551218eaa186288fc5e303914476457911b924a245241dc8f1107544660888132a22f1dac1b6878ea22b0d9c03388550fbb239c3ee5113865a1d3c08e8358a2230f5420d510f809618b416d8230a21b00ec12481f10421030601b82ab0181442e48988108317148c2d141898316001c0c4510981d2074a883c117022a1d3a33cc76f0cf1441601c8171010d440e2fd86310d6944060f8820e9f3701341ed846108313e5e025826d04de08c27cacf951f36108c7cb4f95885210bc7ca50ff83ee09fa87ec4370872127a87dc79904e21ad287cc6fd21ef118435a50f5809609340434131822604c2879c11302e204c2878c26d0dbe43be23286b4a1db013421e8086a1d73e943848f9ea1d30ac487250e7a1ca030c36f82b6a1cb00dc060481b9226206a439c91110e5438e27f80868f471f5448a87a2a1c30e1486fc72f0b35437613882bd056e0e5404b80ff0185436e10183a70f9d43663ca86d50eaa1ec286bc37306ea021a86ac36d0791434e22380868d0b1a143d189150faa216447b837f0d261cc2342c6850d124346398837f219f23ec485885ca19b065485950cb822204d2848c79721211f3e1f480b30bea183446487cf219320bc44190870d2a120a85ec07b0b1142d644386970fa2238a83bc70109a541be0c7819300552b8e291879720ee16a4237841a95c3249442c45138b8635443cb85d515c62b8485a818f032642f4289906f0b3a171c69a877102a215842b3843b082200ac19585ff0e9e0d643c2836b0b21431e195836904420d5a862c223060a0baa861c1dd028a0722837c79720dd43060f08108a17f06fc1af50bd88d6144e2e48d0a8a1b143403f8512a17705440e550b9876241ea836d06d0b5142de208802aa16b1e5c2e485c71a1641dc69a50b38f3209c41d78392a10f1b2c84350b18dba0ed415d50818bea1b1484050af825e14e2856c32921571e641d887b121531a841c750a782a21582852c5f90c2d428e3fb89030fd942863b8874ea13f1e5c23285a6a13b1e5436d84650f6e1ce42d3509b874e080c0978f0aa13311043c450978ea242563ca87b2a1271e5c291909188d61682847c79720ed423636483a90f3d422e3cc8329071d4226493885b9232216a843c0b3052d421618f837ea1070ca413b838ea103080c306507f888619fa83ec63d0ef522363f48911111941ee3cc819520f30ca41c8507788d641d629185a891bb246446e507387aa10dc3a983f6a0e32494491506f8b8e16842918d34a0db14a4295802a8cf317ec37f822f0c7519de33b80850cf1) (q (ReplayFast.packedGroup 6 0x436e36590daa4df013493744bb809a12ea930c6d324c1496e2fe925aa42317ec908525789e2495a917c6d1245d48f6368923ca37301348dc51bb84da46ea8d0c7952341443e125910e818303fc060516d8bf245b288cc039223144460269110a27b1c0489e51538f2a454a83ac79720e9062e3cb818aa203092488050f3807243ca098c039026108c60258230883b013420e441b809a106a20cc04d0831107e026841e841f00ec10745a58f2e16922d1c7970b4516a63cb85a88b431e5c2d045a78f2e169a84ec5af2139031e01b80c6818700dc06141f98bfe07e21efc5fd07bd04d601c813481bb011c06e463b8bf618ea865c0392195031601b80c4819300dc0644133807204ca09bc039026d18662fc86188c3b17e430e46398bf618e231bc5fb0c6d18d62fd8634841b00ec106421580760852108c03b0421084e01d821287eb00f41fa43f3807a0fca1fcc03d07f10fde01e83f687f700f41fd438f8f320e3a1c8c79907210e4e3cc8392872b1e641ca461b8bf2186a30fc5f90c3d1ede3ca87b68f6b1e543da47b18f2a1ec23d7c7950f5d48263669208a44f1b4c913516b809645aa839c03d20e549f614582871d151f063e0800ea4f7028435a5279883a17f41ee874ea4ef1ab413e827b0e9e49d62928527005549ce7c790330bba40da938c6eb0c4d12ee25d926f87b6106a936c7370e7e1e22935c04700960b9a91bc5fb045e48da934c7530cd21e22933c6c504060a4a932c32922f9498e026855ea4c30c5490e4fe78ec21d8c69c4edd9dba0b1c7f3525fa4be17242e38ceea4bf34142e88d2a8c2f1d4c84c8616a4bb3dbc0cf8e949f231da42b087390f191e4e37986eb18a51e463c887330f253a7674e8f3903523e4292dc43b08820f7a8fec58323f939d60ce81a91ce949662c285f0a4af1be423084cea4a347a4012811904620d7a927c76b0cea0dbc3c552418b0617c2917c6f909e21c7a90ec6f909fa1c7a1b8c76b06e205141ac52198df219cc27b871890c7218c436922e9f2f41c4462406980d20c2c7cb922711f70db447d4f97861609dc194876b06da455c1ac891783720f3246bc2651181232e3b5921c91830ee49284069919601a492a88d7118123ee1db83c691af0db414083b724812306034803d241200dc01d80771182273c50089a5063e0c4c90c82b907721bcc90a863d1f2e4214568885f10ba17dc3b088f11216235c47d86250e62152c539876b06da05441ae48c18d8200dc01d8077249e262c18982b90ed60db490a86a91f2e0f3438f8357039a135439d878d0ad2179c4e485df8f3e177c4608916a49f01a492783b9006e00ec03b898f06260ae43b5836d242a3e5c1e6835d03ca05444fc85c713d5493e3608069006e00ec92786f306260ae412f8f09062648540349175140d495601b803b0732494c1cf83a9131d494e18982bea4a31bcc784485985de1c8a3eac7d510b1493e01e92091316263c4d290850d821e8a922c7390aa61e32034c06900ee005403c801700ea4912926c5f5118a211c30383410c7a0d843c5524b8d821e7a924c5fb246d491e1898271057149163b5836d065248741ac916b0462197c37b87190f2218d42aa858909f21062921c84b106323c44185241807200ec91fcfc11e6e0cf480a523d806e00f428184a8a4771be438d52398df213e4268508584ca421291bc65f0ece484291ac29d0d6948ce90a821705de0b3a918cf071d06068c7b6521f8df213e438f52158cbe446e37b871a9ed3080c7d94f098f3e248e88d8922911723c44454e7b9ce239ec0d18f689ce306740d48e708f471e8c42c48cb9e12197c575863d007a482456e92150df6489c4da830b04061bac3b086c50bea181c46288c91196249448588f110b22344417884b0c4e085c172825f04ee287418f839b2465485690f836d0ed6276c03b80691e12197c00a8231246218f401e920915ba17d41ab835d0e760c74194878d143a099490a89b50d8a0e6c30388c51192232c492890b11e22164417884b24670e1414b83450346262290ac03700764852918c03d24122b7401b803b0ed60db41ab835d0e761e3410189b5242b0c4c15c86a90e3e179c5658151242948be4979172a43f487c916c30b243548ae1a09229919623c44255227806e00ec181826d0571487e4ed921f007a482456e8f090c7a0db41e685f505de0c4c4da86c504c2181c464890b105e0a4c1cc83c8a44b0a4c911c8c9121620ba90fc03d24122b7410189b50626486a909c6a90e3d433e86787309e133c2401d92131bfd485e37c84f90e31484e01e9209243e2b7288ac12d22293c2690b921315d600f49048add007201a400b803b00f22624097921f1e1a3c241f4841b147e1be4910c4f10e31487e10189b50626486290ec36d06ad486e1b683cca43300dc01d871b0d520ae290bd21300d2005403b920d0461484e78787330dee18d438c921309f2105c56592158b8e2a42909cf0f0e661bdc31a873b00d2005c03c841906da1e442aa8358a4231bdc31b520f8af61e22906c6fb06161c6a787c36d0ed61e2a784c03900763c5478786231e1148262fc9208a4170db41948356a4131d4c3348616a40f23c446552058dd618923edc9030fb6019a40bc89503aa21ac40b52039192242c48d52018aaa07228efc1d923be15da8ffc8a70fe724443f951fd8b0a) (ReplayFast.packedGroup 6 0x4f1e04b80c29033208440c53c587aa41b432c83f6a787022c06780b7278347543f553bf865a00aa9c8d3910fd94ef60878187027a1fdc40051ada0e22b848d653bb8e961cfc1ad53b9a76e238442f892b23594ede392872d276b1efc844837ea767026408080c2a76311ac2d450b7a4ea4e342ae814d216d4ebe1288210a29f453c3ce53ada2ee4dba9d5c76b06ad4ea60ab9395021e1fb49d3c7f7027942a601e90a8a74b226448353a3917e1dea9d0c5c3184d4e7e2e385cd1a814e763be939b905224129ccd2030c094e5e07280e31f014e5604980cea72703c40738ec2a7231fdc09d538f8ede18ea9c6d2750ac14e2e3a68560a0db10dc836538984de1ad29c3c8bf12514e16153820ea39347246915383a14a4b048365381807a00dc251537f8f320ca4850537d82e604da9bdc3b1268e09c439d8394a6f302cc0db53778ad604bc28d8538a6eb03f4064537387c215a429f53718dfa08b431d536f8dfa1ad29b6c0f5019109ae13587c8a6d71eb435a536990920d0a9b3c12f06854d9626b8cc0a6c709043ee53618762162a9afc3ad25394d76361932aa6b7114c2415359825e14f29abc6f318894d564578804a6a715ac2b88d3aa6a349dc1c7534f845e0d7a9a6c6dd0f614d2e0fd83e10c3d4d2603d8132a68f1b749a2c3b50f614d0e37e876d082e18d29a0c2030c0d4cfe1cf9084a5eb0ebc97a533d86da1d443c6533b8eba479a99cc32b04614cde1d2924aa66b1a243cf533384da0ba2998c26d0d694cbe1018340a62b1b1c98a532d8d821b245f6532b87d21832994c3890e9d4c9e8bb86b4a64b1db43a7532389de4c8623092e58dfa4b9298fc09500554c763b3863aa6371bcc627531986020f2a98bc6c9075a0a4a98ac6c917794c4e3b68636a14f1bd4853531184fa0e4a987c63d0c6d4c361d587a0a61720a448a519ba336074a984c0850102164295dc69325754c1e1d5839d19592fee1d583a717f54c16209802aa60701ec28b53018db2187a97fc6870f394bf618f8384a5f7098c1c152f98e021ad297bc51b0a6d4bd6138838ea5e717e43a752f184c60e12977c89b117e479c29c83350ef94bb6360879ca5d7026487252e982ea021a902c46524094b9e27785ab0bdd4b9620b84c8a5c71bf439c8733082e18d43c1855ca5c30f641f952df90da224296ec63d25b715a43bc52d9a2661e7a96bc7510ece196436a90d923f618641da837325ab07d410652d3825e0eac29e879f25a3227c48f52cf87aa1062949c5b125254b362248634a5970eac3cf52c98daa1d543d752c787fe4b163bc92c39146241230bc66f0c2d4b0636b83f121494afe1cc879ea57b09dc17652bb8fa2237a94ac6d525294ae63a891fb08921e3295bc7cd120d4ad627d85f0a56707a486b52b18c821dea957c25b0cfd4ab642187d8a55708ec3ed52a982e204ca953c277071d4a96101924c85fb1f6442182fca5471904897c6c3225d4a8627785b10bdd4a7e88e879ea53b1b243cf529b848e08e447f5299827a4a5e3f987caa52b1d5485252938db61eba948c69f0f5d4a3e277846109914a361848305010d4a2e18f8386a5131814943c537250b227c46652838d8e1e72940c6db0b5e1eba928c26524a149c61d890d8a4a711ac2d685a0a4a30e943cf9247a3560e0a922c6db0f6148162d585a0a3f71d443c551f584b219ea8d9c311061e021a8c7c5710ef1452629185a0a25f0fa430250e784ca0e1a86ec2590cfd429e13088e089971a9c265506d87aa1072738c7c10f952b8e2b68778924b1e6486e4919865a4942489c45323652446178914892171e5c8364909806e439a30bc5f90c2d0ffe3b283fe92071e5c8c74901809a2b8a3e7c6cb0f9d23fe2fb927091fb1dc485348f78e824912478c1ab1ce123be02091f491cf17dc90248e58da6494a471c6d3248d234612b91fa918f1ba489746058bea1812312c5f70c490816019820487d700d41f540b9805e02e205ac02f016902de01780b6817700bc05d413d808204f20a0c041028104fe020813e8277010409d40cd807e0332067c03f019d034601f80d08437010c10d421d8086087210cc0430431087e021821e880701142014405808a1012200c0450801101e02284068c4f17dc313482d923220b2440c9191101226648c8898918724644634829924a20a2451c92511a1224e49288a28f8f239c3e3482591ce20923f3c8e70fcd1fbe47387ee90ef239c449487591ce21da3e2c9030f8921c648188708fef240c3fb486d920621d2427c86d109d20d64368834901b21b4406489f9186227a443c8c3110d202e461880a91c323c447048c991e223ba45fc90b1211212648588489137242c44d48ad92162322435c86b11592256435889490f721ac43d426b917e09aa434c8bf10d1210e45f8842904f22fc413481f917e207a3e1c9130f8521be489886e8fff244c3ff47c192221f0245dc91111752196488886490432444410473192021cc246fc8ff0e6121f647e8730905323dc398469791ca1a5a3f0c8e30d2d1f7e46f869688bf21f422f426b905209aa033c7e100cd1f663ef80668faf1f6403347cb8fae019a007c7cb001d1f1e3e3800e8f931f2400747c58f8a003a3e1c7c3001d49fe1f486c3090602a415e81fb0c19457637185f722b9181e2fa86068c1717d430546098bea1822306c5f50c19))) (q (ReplayFast.packedGroup 6 0x181a41fc12d16491ece07582fb016a475441f460ba8861de2096cdf70c162c443d9860b162204b43aa8b1d1bee454c58983e90d861cec3d385ad1632147422989250c1a2314457859b02fa0e42492c94b03f6080c4928af88c1737dca3587b50c161b741cd8af8a8d704b418f8755163a37dc8a98b1307d21b0c3a88b230eb617d43d385ad163214742298829118a181432494751641182e096831f0eaa2c746fb915316260fa43a88b230eb617d439c87b50dba1b3c57c8b2104c6080c324946b118a182a6fbc12d0eaa2c742fa875116461ce41cc87ab0f521d6c1da83b11bee2be458886c504c6080ca3588c51056181c149863d0c9219041778b2122362c7aa35cae110520e1428e817d0b462c62a2ec7bf0d1e0dfa298c849117e479c1a185310ef921663bd8287917e23b2096c28716464a4c589875b025a2c8436787af0f6216b41cc8b190a3a114ca35863d268e0ec46fb8af9162251d41319473163a42941f0945d0d962214418847d0526135442c54758c7a17d436183e90c8221f458f88850dee11f426a8718a8e707ec1018619163951c632b946f8dee1c62a35d293162604b459086cf0f5e16b458c946b163a252c4a785cf0b9a2c5458b84f9243e485c12c866b28da021c07c92b503c6480690084caa8db077c2be85f0a8d7114c28e86c307d251ac302412d850e2c8c3ad929316261af409690d90f62425458e86990d3e16b43248b1907d214742298605118a23344518887113e11f429b84d509b215b458a8b1709924b941fe88e7163d04b69498b130d7a0a1c5918399025a1b7436a8af9163a19241d88b1104c60c7c1018607119e20d4427829306820bbca33c36122712526101887d240e181a096c39925260a1c59187af0b5a2c644a4812d0c922c74852861903f60ed4a338af907c2190c58f8b1308a61474131946d113a14dc2b4856d162e1db40f2946f087e17c2a36c6bd110a20c423e870905255176425889d06821ddc29b4e49916e20aa096d45d050e4a4c58987af0b5a2c6428e89491c922c8c09683b116220c7c3ad887ca8cf0ec4588494d91c221f24a4c7af0b5a2c641438b23129225326fbc3b1063e2c424a6c90d0c7a14743ad85cf0b9a1dec58a8779162e0d842b4894d163e17dc43e831d226d253620b8564929318f49498b130f5e16b458c812d28b9075e9c387be825b1b9446484530d7a0ec4588826311c21b9435e85d5129a2524386870b05ee0be426a84e103ca17c46fb937d03ae3714409812d0fb551761da8af8850f4a4c589945d0b5a2c6414383e928e10a1e9498b1328ba16b458c82870d8651c2143c28728ba16b458c894b129e519c59085cd162e1da42bd878d0f1219cc2e78b1509f2487c46885f0a8cf4a4c589945d0b5a2c64a36946728e32c744a5894f0b9a2c5c3b4857b0f1a1e2433785cf162a435c95ac1e3256951be97083f307aa1572a33c6050c7a18fc58f87670f1215eca33546d88a61474a35c8cd110e227c23e853709aa15a4a34c1e50be10a1ea2e85ad16320a1c3b494678b9a2c5a143d29316261b5458e83e90dba2be4a2e87ad0d6e16b458c84530a3a426414382030c1a2334443889f08fa14dc26a85690be20f0c3c64287a0563ffc143828b0c1a518c24154658c0a11f4a31c887119942661fd84432131517694987af0d6e1b7436a8b13163a0fa457c82030c1a233444f876b28ba15a42bd92f7162d0cd619a8828a8c3095410a545d8f125174a2fc44307f551763c4878d04b608547e3545b8cb21e3aa2cc3610ad21e32479c88711e5515e37286bd09c61c2aa2ac26306fd514e1318af8a8a318f4177870ca89f1dbc3a754358dca1d6c32494350f7d513615b82bd0622030a8cec4ef2339512e1f084a6a87750ec49548c3918623aa9d1d3a3125151263248607288f510c3bd54458c921812a21c8c3120d510641a88f4a87f1b5c24f84a7214a0404338866f010d50f631f8604a877232438654398e821e3aa1bc39f0f3d50d68a5870a8a27144c6b254338a1a145c07d84d2a863145432f841ea85f046c08e942d8f061e043a74143804a007c0a1938ca857038c0e95429883a10647cd936ea84f1dbc195822d06ad5096230870127e9508e43d87f0a8431bfc172531d8d321a9c25144a98cf64c7434044a189521a7c250481781e2205c273541f82de04ca170c2e127e95076311821aa8371b6430c50f787ee0fcc36b90f6a8331fcc09d5417805e03b43e554158d421acc2525413804a00840cd85af076d50460ba80f72151503e0d480baa81b1e1c9f6940b8d9a19f2a04c5e10e3d134643d87fc8997132c268540783e61ad2a02d003096e3b52a01c1070a2d500603d858ea7ff125c28b53fd820214529fdc64320d14fe634c86a709494fde2b8856b17a54fd636f9330a7e705dc2c7481b8066191431f881aa7e3021403e8514a7df18fc1f553ed8f0e19fa8a7c6bb229d4fae21487da907b1dc40a8883d22f94fa63b786ff045e18da9f3c69f0d660ada9f2c48b09321ad21aec23f006601040ac87dc86ab0d743a18354a7c7058408593e18a9204f29efc4c101b90e2608f80970712066a9eed1af10f94f6e08f874ea7b31bf43b78636a7af07d410853d58bc216229e9c61104214f463e287e501714f3e2a08588869f0d3c1a5874ea79b0d443a753cb8c260fda9e4c49107e5) (q (ReplayFast.packedGroup 6 0xadaa07c0e9281d38fe2ec8e3eaa6b02748ac54d7a9ae2dda9d4c0e3275154ce3569532a68b1b7439b9344aa670af49d782baaa630554085813aaa5f1cfc3a581bd06bd4eee9dd81d2aa5b00ec01b82bcaa57023405a53af8bf217fc9d7552982e61642a93c0f301ca36baa92c73f0e96432c1ac4ddb81f602546dfc497018536de6df81ab034236da6dfcdbf033a376a6cdc0e901e2366aa8ed51d1b2a06a46df551d83565472a91d509056d548604a80dcaa3f1cdc3d8551d835a3622a8dc1792a3310ec2c855178ff204f2a8ac8e110be0e12a89d4e31c9550d635c9434a9c717e42fd94e2aa2306e41ac550f82de04daa7cc1130269538ea7194f92a1b190c3248b80aa1703843ee54198fc607529ddd419101d44662ff910d0422020488c93baaa1317e42ff94ccaa0f541c6ae86491ac9541e32086431abd541657088469bd7180c6f5550382ae04f2a80c0450082373aa7fc73f0e921582a7ece4b1c861ddc70d54fb889219f2a7cc5f90bf653de5c48641170553d606a84cea9e70e1434a859aa9a71cfc3a594d2a5131b0c1f49288a9e338ac29a8e42862b0c5438f54ef8bf217f41fb54ed9296253c04354eb9c8638dc2ee8df8a9d3124421f83f4a9cf093c1ab51cf8e7e1d2c8e754e58e7e1d2c1ac54e38bf217eca70cb85171e18fc5c554df82e204daa6ec22304b9536e21f81010926145aa6cc5f90bf601c4037867a90c70ee44319084a9af2de431f8b7aa7ff04049ff54cb8fb6532aa6ad2ad05f5534e0a7835aa9a3040428754cf8326063c8ac54cd84a608428f8d1f323e15326181871aa98f17e42fd94c58106020433d53cd820e14528cbc7550f6d3b7e372875b0f7d3b5e2e685c318fd36d663e85c71915156621e855880a301040288ec0927f1a6435082e8926f4434a6186158db242921a8c16d0aaa014e21d858c80a3010c767834d1dae01440228ee321963af41a88ee702da155421d858d0ea644340294351a1963af40228ee30a6a3b7c21b90cb1d7a011477183d506a11566127919686a70f541fb435180a2010c767834d1dae14d419e8edf1d9618541fb4053867a3b2a028c0431d9e01147718db500a205b42aa843b0b1a01241a98351069a1e2c317927880a3010c76780451dc601246da8db300a202141a98351044e014c93c405180863b3c028834d1dad01461b080511d92010c76780451dc636d46d9855900fe0414024835306a2444c029874f24f20f7429686310832156e23584ce8ab30144764816b1dce010c76780451dc601246da8db306a2531c0298559010e24dc2b6893e8ab301447648ee7008a3b8c21c8ee50bae0794a6240538ab2156c3a7405180863b3c0228ee31b6a36cc02885590ab64f32028cee70bb207340218ecf008a3b8c027805100a65314a64862f1dd60d3476b877706ce214ca65c81303b153260218ecf008a3b8c6da804906a60d4493c84390be1531e1a9834d0f19531677380431d9e01147718a6d0ada2b14319906d1dbe14d48658ebc8c6718bc3198788a98707c410654c181fe4392a5fc3290ede0d62a5ec61f04aa4292a5dc6df057952e60b98130a96f041408383caa96b03fc08384a2a9671c5438986b4a963012402381caa41f253c4a5920f162e173458c9165832a4594a5554af88ca16ac2d254ab832a52ac1cb51658e9a4592a55c6b304f609f4485548b8be2079c0f4947f0ce61c841e18790a8ff435c04386750f2151f61f49464a41f51fc58d920f1642522c58a947d09f21be44a586d108c2495c91792170992096407c946d21d951f6a3e947f1636483c590948b162a13e4a5581e50b7617baa3ed48b28f952b61298214a95704b4a3f8b1aa9531bdc32f8718a94f1cec1c754a58fde200aa51c76b06b11c8e8de87218e461a6439054a18da2140c38c43ff8bee0ffaa4fc79d223a166aa4ec79d256e1de2a4dc6250ef20ff42b4855c850f0a1c385549387fa135426452c78dce17dc32192c6a91f228c48a52f3923a232438551658b5211c48b2520fa926483c58c846b291e1d3497954998a461572a47c46b25e6252c4a7948d8a5214ac0ca839704f609f4015548984f6422a979c1950b51483ea3f8b1b025a2c9435d879d291251fc58d891d235e173458b92f30e82523c58f8761291a18f4321920f1645523e372947f163604b459285cd162e4bcc3a0894f1296149ca49891d11921aec20b93430c7a1c2c26a92e526e245da979c5cd162e5224979948f163d4bce28e85cd162e24748d7891b29121e642fb876123ce0c74a4686430c7e2c8c58e876925e5525e20b876d0ab95256116835aa927522c58a41db8fb6076aa48c63d0e15523e2fd937ea917252c4a785d10b9e2c5c58c9135032a1acc2389165072d5226a3f8b1b0e7252243ad876316462c5c2bd88fca9131ce4399947f163604b459286bb0f3a247448d91af117e522458c85cd0b9e2c5c58a948b291a2c7c971841716464b6c2ae548d91fe085c93254898e721ceca449487162d522e31e9343163e190c31f8b230ea62c72a44c5d128d62c52a43d135032a1acc1cb54858c921de2a3fc5c728fe2c5aa41c097072552060ca8390a8ff170c2e48b1928fb2c54291946aa8f708b401550f98bf643e2a3cc32928ef0db489b5475925222fc3bc547388ca41d28afc27122bd51ae0ca93b09bef11ac2644925a886) (ReplayFast.packedGroup 6 0x48ce9199248ace309b436986b4acdf19e49f4843d083159b6291920492071ed434f8902a1bf1bcc13283b911c2217c45a90df070d59ae17882611c920a5242cc8590e195136010826f28993a1605983a71d09520e063809929054e1e9c38edeacd30ea413082f1211a499cb33c83512414b6696c87bea3db14248f651aba86e46ac99f566583ca0f2aa2ac31f07365152b29c361078d58ee12c963aaadb17dcab653a782aa4e9aab8c1572ae1206e323881aa87f1d4ca1f53ad8bf64eb29a8c79926a150c62229430911f03b44474003808a000a93bc79924ed49e60269278ac731b5cb29562982ce58e2a9bc4312c5147e608791f8a89f45aca2748938ada224a6daced71b6950ae34d9536828701d40a153b782c650aa9c1c6d727051a2e34593b692231ba448851cd80924732afcc5af2bf1555e0739556aa9303acaa4555b81ce556aaa9c42f2aa54f860ad93e0aa7703e4a9d53c381c24f0aa08c25b2821507611d941ca81b1124a0653ed84b64fb29e2c44327894c661d79318a5631d74958566388821632b1ac43d2c6958ae12a962aa7a709549e940a788ce029aaaec4432ab955a62209568a88b1ae4a2255338d3654ca1ffc6ed07fd51c63669470a6e31dbc9b8538584a24e129cbc0e7272d4e4e0799392a5371d8494d53158d764c52996c6bb265923fe3b088fe91df055447748e78ec2239a905c76b24152c469078b10aaa30254aa8566182de04c2028c03f00a10d4e21b8352aa4303d4a90565f888253ba967c437259d12ee21c84baa22310dc888510180764402b2ec70101b60bb2b2dc8610fa2166ab2cd1b112421e82b2bc66b25815956ad18634aca7195ca388491214959468a38384ac9f19a4b26c7531e1d592e2248590ac931d042d351c184ae4702b23c2510419591622387172c87096434055d387e6574c1fb5641886203cc3e5563f82020322b1ec4450b1958ee8de867eac731ddc1b356378476180c0f68204aa7b1d4c30c527b81f20374a9e927aa8f7012ca3d56358c5e106ab19c4b301a158c637c871d2c5f1a7c267562d8af6157ab15c613042158a62eb84b309cd589e369871cac4b03fcaf6488d911a139ab11c6a90d66134aa18c07b0b0250c2b10c101092e4f1ab0fc6990d520adab0ec3d707e5586e3b48566ac3303ec06e50d384b2434ab0bc0a501461ad2b0ac4732b45584e08382590e2e0c6ab08c1050a2d583e1ea93c8ac1b03ec287560b8df2118436886b4a39b05ac8e65609889e11f2b03d14d0e1d58163a89292ac071ce43a0878c91ef157c3b488f70ab9580621c841aabff4e540879390a8031fa43f980cf000e04ea175c07f28010b8e17586a905c557f62fb86e3116d57ee32c93e8abf3119436d85a10e721eda8cbc6d5232d57de39d87b6abeb197c3c855e5abca127aaf9c91d240e1832af4c3292bd150f635c943cabe31cec1ac55ef81fa57b604b90e4a58f1d942b692c6a91b1d34a4655eb8e821ce48ed55e986da0d62af3c6bb286d029e05e8273014d579636f90e50941578e37b8634abc31d0439c8788ab0710ac1e984af2b05223eaba84af111d577e3ee88ab0aed5776265906d2b463e6c37e84ceabb70fccad183d7099157668ea95b2a7b71064ab0841c824304849ed55d581165752aebc115226d575607080b6aba71b5c30c559b87a6566aae8c4af2b35573e21787dcab9b07b410c53e5a7ca030aae5c03508561f72a0cd419016d572621d8086aaaf024caab55c78872130420c55c590f6019aae1c81503a936fe0808dbeab83178c0bb8590857f1124adc42b5856a1a8415f55bf811606a403091d507ca02daadec13d2b77134420253cb804e4f2aadcc1772a9d513e0128231065a513aadbd5032b6b47740ec55b3834655eaad8c44307ed56be21e841cab5b083430a8210ab5703f4ad4c49b0185569e0bc878708921632ad2c0fd0185568e1ea843707e55686249850eab3f11042c4559d81da11ec05b557b811a02da447c891111e21b48ea957b2b37109420051f982ae47e409e559984b6021aacbc159048e565609d83672b27215c3fd55918d3e134aac7c0e108f612cc9e1558d81160384067558b8cd21b3438d558983a646641b3558788761062ac2c09501ea030aac1c54d0801560612a90ecaaff428c9ca557d8856139aabdc009016d4fae02293eaaaf3004c00d8086aaef004400c8086aaeb109425784e6aae701ec03f8590aae301048cd556f87ae0fd2ab6c8f911a618a2ab5c007016d55a624d83f2aacf1da43b3841caacb096c33e556389f647f2ab0c6fd0c6d557e04c809b0d694e9e08593a6aabb184c1fa555b8966033a9e5c4432795556616680cca9870924a6155578962033aaaacb31073e2e1aaa9c3d30c46100a18ac6d30629554607a90e4aa9f00dc07e8086aa9b12f426186b491271d7c28d877d120a224c2a7554b8d9a485a16ec4c5098e1ad216bc2d705ba1ad2aa4c2890171551e014841304610a6604080830c5e19fa148c2910d120a62aa2c61122190876413821caa87020404283f7004e04caaa0c029004a0fdc0418132aa7f008c06e50bd80fe42f2001c8750fba000c20054cb81de532aa9ec09f05ae0372869c10721a554ee16c8231004203729e4c43f2791396604980cc91e323c472c81a11cc154e63aa8210aa6f1ab42fc85ff2a66030c03e80ff0422)))) (q (q (ReplayFast.packedGroup 6 0x60b6494945c8d171a4c34552b18c824ac496188feb05704bc7a5582983920714c13c09d01b95966b2c9084b04b322c2e78c70b04740dc81585351e6d608604580e1017159c637d9670b03f11042c8581d8ac2157c292841ab037008cad858198bee115cbaf57798292592a0ccc5610abe1d143a485270a4a0134bbc41978332065c8ac5817a0426056a6f8f4ab0273e8c7a581a91d5d60468428c48ad4313c4b505779aef21ad2c07c6d109e25c42c06c4f1301711842515809887e0feac03c2172f2d39be0d78e6ea89702a4a255805ad3a5d22c01c63d0c864fa46ae5801ac961124b9d539b8ebe4e6c57153318dba4d1499857ff88820fea85ad0b52c115ff63aa97fb8daa187abfcc5712fef5d3c32497f3240e1c9c4868778afeb00f401d861eafe70fa4943974eafe307ec1a2571d8a365c72bf7c1f105715fb628186d10b5611942525783af060862376c5f70dda115c47057eb829e149c09157e98ede0d5abf3c65727d14cee2fb933aafcb15b4bf1cae32fc35ee429b57df8f425f764278920afb71cfc1949157032247a40c69158afb31dc493b57d783f6186abead55f018d5f4e355874eafa30654a57570fae1e0e12be7c5ab2e715f360c1859aaf971bf431a57c98a365c8abe3d6812cdd5f1626a85eaa8a308aca2857c38c060faabe0c7532d4d50e639c9438af7f10cc3ed57bd8e02133abddc19522ad5ee631e83e121495ede27796e4af6b1d9c31a47438e761d0c3c757b38c7a5ec636b953caf5f113c47057ad895e1892bd5c1832e315ea63bc852f28895d5657088af0a3a060cbaa57a78c7a4fa2bd2c04b009a18eabd1c6b305715c0e3719702af4305f48c0579f8d8e114c240579d82fa4692bcdc2170c515e660f88230af2f1b8c321875d0c4d5e5636c861a8973113c25c5793a3c60752a0cc08d01d2067ca0c57918dae4292bc7d42516215e3601880350a795e2e448887107d55e26321875d0ef55e1e36b861aae4717dcb915785a20e04d2bc1c8270f915e060be977ead1b0cacb46577f88d61692bbec47b0e1d5dee44f884caef309e413a802aaeef1364b04577588d6461ab74c6bd2dd244bab9fc4652e7d04260698108aee71d74312577182a2070a8cac1c7038a034c8ca576fa8c64d6abb6c5372ed7227c46f5769917e1f7abb3c5f70dda2382bb2c1832e8a5d8e8a38382aec3148c3a7575f8dda22dabaec02907de5a9abadc31d2eb305f41c25757a9860cac8be57558b361a541c157338dce5ccaba9c69507095d46380846b0d695d3e1f49444ae9b025c0cd574b95c2225aba4c22f06ad5d1ead385eaae8b060cb79569da7d25a7433c54f3915e2b84a795743912255d2ba0c47b1e855cfe277973d8e021322571c75f15c55106a20870eae7702043405739a95e5a0483757378d7e080c32494490c0e1ca491557359e3a5b8c7305355ade64d540da486990d21feab99c4d90e155cc637386490d720fa426c972fa88a5cb6461870aae575944b7957298d22479ab93d50f29f25c9686581c4ae471d948f3530f90762324167870d042e4c3ab90c21706c20d5ab8fc5f70eba5aaab8ec56d0a715c6e22083f2ae33147422b859aa257114c89557178d3e1acc15e570188c25c02b8ac03b006e0ad2b89c44307e55c4623084a4add70fa4b75570f8e5a2382877c6d121dd5c3605986cb05295c2e2278482818b03fc062512ba2565bcab84cf331d3206a47c657078d962382b82c1af1f194636373918cae07190c386570189de133ab7fcd832dfb35e43208d7eadf719246c056f98bee20a2b7bc4d52deb232438756f38a3a5bc293fd207110a49faa24c6b928915bc6229859aaddf557c06156ed8766458ab75c6b90c925114b74c8c30e195b9e41488c4adcb11848c356e381fe0322b70c6992dbf1a9c24f43d787ae0fe2b6ec6db23395b6e374870cadb31d9c31b56d7ad4e5ac41f956d580ce225427356d38c32187421b83d50dae0fcab68c75f0ada1df2b67c04d082a00aab66c329226e4994b65c24d04614b362c6805325995b2610b917ca84308bca10534f8ede4d3ab63c2bb2b0a0b8ab62c51d0b355b0e15d958526655b0602496bf808e0722b5ed5a3214a10f4a5e5647899611040dd85eaa2431d5436a96b121ba591c89056bb8cfe1862b5cc3f3297b52f433f90a4ad6f16340b6817906a95ac6b53808508865ac2b5ad16d04615ace1188354ad63083430c56af8eba1b8c321862725861deab56c6bf05295aae28e88f8a0ff45b430c907f0c3d539e30c861f088641fc95794e6ad53036c0e356a78c3e52f410656a58da21be42309257099255441a984a2a30f1c048c356a384ee0e5ab50c4610da2495caa884a48d2f114c34b88e1236222d4489569f812e031ab4ec25b087a1a02b4dc3132d331b4c38f56979f860a3c74f5695845e1dbc9f483570c7a0d843bd54518dfe0b94a288636ad2718f4386569181aa132ab47c6fb06061b4c38d82b70c7a07ecb45568d84ea08a40fc568b8d82181ab44c4650b495a1e2d185a50a565a16238802aad0708b40fc56818a5211bc2d050e38a0a438ab3fc6f9099d59f63698271056d4e8e9d18edeacf7096c340543b8dca1ae476f8649287559e636185f5040609841d388b71056421a8d4c6ff27d208bc31e91a8acef1bec13683030da60b9488682b6aceb15ecb39c52311f9) (q (ReplayFast.packedGroup 6 0x146c2b691c79052471ac5ad87f226d629e32486b90eb624ac49498a7240e22fc30383330ef562ce89b815130fd62c68cb98731abd62be6a28d410eaa4682c56cedf063e629ac55c87709cd62a61cd8650b14f19242fa875b125624a490388bf2f52479ac52c0db0e02628e8c386b305d1628631e864327d2350ac4dc6c3265644bc0fd863d2c3e1c6ac4bc75b0bea19244a458918bee1bac4a64651863e098c3ad85f50d8a080c43e8731240e20c442791b12682499c14b834106fe194432780eb06ca0ee417e58738d9e1ed2c0acae111895f1e13c82ecaa77249c42d94549ddb150489b815129be0efc1de8eed1e0a3c840ab813f01de56d2868c6570e35433e37a844f116d3ce671390d0959b07341e64acb86260f2a22cc8b32de5045e22c8acd1596045c79c916519393ce608b845916fe04bc79c8acd15961dcc1bb83b9073a54ec62485871a5615b492f870101b611acbba9077218610e409b928d1e624ccc1db411788b22dfc097875b0ee635242db8775193a1e641949815226e161c695856d1e8e53e48658137026a46941ac83550102045c399944e8eeb1474097831f03060e743ba859b0d2a1a448678384aebf036c0e44f3988b22b34565975f193a0ca45bf812f295616dc79c981529f2432c09b8135234a52fc1aa8081004a08c2bafc4590eb61dcc1bb831f2ebe2dfc1ce982f0a3a54ec6a4575f88b20c7c3ad87730b0e34ac28d856d305e389c1cd91e717d224a43df91730de661cc6b44e3ba3ba04fa411c6a90575117e3e2845e88b338ecc4b84591046146c2b697c72f7609c4baf9890af8f0ca44b789732955208e1948a6f14d652aa22cce3b08b2146c2b688232f8e2cbcbaf930caf8f0ee4be3928330ee61ec5a08b0516360e7ca1b924b0d762ddc5bd85f930615f1e2b6851b1236226c45f8ae30c7a14e40978b1b063e4fa4be48b78a8bb1b3485248238ee611642b6989731351166c4b875b1c7631fc5af83a50f42246c48a891f117e2b84405945d077230a4097831f3132116441184730b7a5f1cc1fd4f91e9560f636982b8904732ec23285a902fa06c40da838501d209a413181d90fc602e222cc8bf0a321d3499d983c88ab1bac2fb83b9235e0df4193832511c2116422a84b50f86622c473882304760862a2ec91515c241c43ad983f063a5172c4fc74d277e11bc2d457c7aefe5f1c692933b0a32168ac4ec91b113614e2c4dc587207d625e71d988d312d0fbe1f783deb13315d41b2877cb12f38ec3b9953ab12b0c0415c5685ad025a142d0553b8f2e4494b39815130b20134a8d843b06aa1d2c195832d0b22020403a90c303ba07140c993bf2d9e11bcb408411046216f4a9d82e131270edc1e258918f3a1e8436483ab16094b769a192dd292d623e28d856d215d62361949486aebf246c44d90aeaeab1b4c15d53518bee5d7a71dd75526a216dc71d85cd16be04bcb938f4ab04b19049a04e3b8ee6161c5b58d1722be1d6c28d856d17ae38ec9af9817a5de246a9a8d75506521dcc3b891e90b6e60942e7926502a244dc10b987f0e72457cc0b839926a226841d6896eb02f0d843ad87a1123a246c8d788bf0efa1dec2b4863d0abe0ff4c45988d025e605ac46cb5126862de2c45c6eb0c516226a7c8f32b04b0ca45b5812f2f37605489b5755af3636d4c1291f10b9a29bc5358b5f074a060c3d08915115e5d54ba296c5077232ec2268c29230e1c0406d84f309da621e86190c5010d60963b985871a2e15b4c2048c18746098c36488c0af371dc40a898890a3a621cc128b2f0eb64c34097891d123646bc44d85390ad2157c2b083fd082e1d3464b917d0dd65e6ac43d8890a3a05443ad85cf310e05f40c181cb16a2036c1cf831f16360ee4c1758898b6e322c5b5839f063e4c34097891b10920d0c1b09137065a04d47a552ff91621f3497f96c4b10f0e7c18f87a1122a22bc57097532d89621618083c4b107420ca448230a48f491c3d05881863e5f22c3fc5612a36159ac3ec6491ab91dd618f88b311721f4444d8849236214e41a183850eea1a4c46f587b874a1e82c3cc465229161de1d1929cacb30e7cb2c5875863e4c2ca1b5873989261c6136830128415aee35c88e0ad630834b5896bab0df040cc36c24b063561aeb5e9124a77f0cac9df526b8dba1e5c13686fb06064cc493582b72cee4d1436e87970eaa08243a7832d30d15a3e136968eb0d31acc23784712a5a00aac33c7550c316196b1f96e30e3d618e0ca818ab07b60f469258618d9e1ebac2fc43f09913e2e2b3843b24dd3a5e2b68e969ee32e9c6308b2f01663a5c06480c72d3e4dd403d801f1ee23e2c099819d1e616176378844f2771616ead196a6b0b3148c3b88151226e4494a8d8560a2af031cb4f827d22ad615e86d8d40b0ab1bdcc2a4f979dbe3e5cba758558cae5954852585381b60b8a9d2d3a50a71517ea2f83fb087e1c62c28cf4b20ce14d4829584f832a5a8ac26cf7b033a3d2ac25c5af0f6d612637c84f10e39611e23281950b5e1692c22c0db24ad610e37987beb08316dc833583f8eb6246c48a88bf20e245cc3df8d250de660f6b4a8c28b07741c476f58398ede4842c1bc6e50d764b62c1ac6e5229d60ce3aa975cb0631e5c37d90f0aadb1bac0a8875b0ee244dc1aa831d0e9a085cab683fd0acd60b642e982cb05f1a2c39891e72362) (ReplayFast.packedGroup 6 0x5f8a890ccf12502045a785d0d9022d350638298bc99e3045c5b58cf11a823c2c645907926c2457c1d8827b29f22f5c109909a9e170e1c6788d410c922dac38281170ee63c2c36e83b5025e0e7418f875b276a30d4867d871060209b433b82b71e6a4434a6f90cb06a93ce61dc8ede9e170e1c6788d410c921ae45b58bd7074204bc18f8d5f84064d046a1d229068933c65b58a991536045c3b9875519e2322c83c936122be0ca41d897d929f22f5c68b8587025e0e9c2b68f3099e30e1c3ad81170daa1d542fc8b6b15322a6c38287950ee6357c1da87b7073a0c7c2da93b5186a61c4180826d284a350c15b82bb19e2082405e849b258e4294a5e8d17089210f43b8815124ea158a6afc1171abe3bb62da92c89abf2dac5eb83a1070e1d6c18f93b5186a04bc08b86d50eaa2a6454d87050ee65d746af83491a2e161c55cc56d1c8262da1a4cab91d2e4efc1de834901ae0b8a74bc15115720d54195916d045e5ac26afc38731422dac0978bd70eb6045c54c8a9b0e0a1dcc6af98b91a2d357e36a87550f6e5d742fc87950ee25e1479a8ab9065a0cac9df91612d4e09e424d86130d6a398478586ff22420a2478e4ab982a21dc48be934f2986539a2b9d2c315c50e1e08b85731abe0e1c55c86dd22be0ed464c8b2f30e60c4c2d78c61025e0fa4c4d88cd113e14f429f851b0ad259cc63f4ab9870e045c55c8abd217235965d390db18c12af685c8b2e9573045c536c5af08ca4a04398c7390b410e1e3ad811714da1b741da838716f604bc1ce831f31761dc43d8873b0e624ed462247318c021dccc0283010796359433b950f0c823cd21c3c117076a1b743ad8313234261cc39987390b5e49ac1c3839d0eb6045c36e83b5062661cc2d791a10e661ce493583870c0217d43b9812f063e62dc74b831f0e610e1e2fa8b4116360c7c361989b077209944628ae11052433c1c3851b16a205f48478b5e94db045c5368abd15722dec5f283a1025e62a486d8ea90a3233540be84650b5e169a733c6db309529b63ad85f5022e1b3c53698730f5e0e6439c873b1cce04bc18f8f39316e3bb45e54f39825e3aa40be85a29d530c7c1318203070a54141a24e678bea25b44b88b053152098c36282030a362d7c8498b510de245242268465116e2d04462932a94db399c3ad86010bea1dcc097831f316e3aa45368bca9d531d6c2fa812f063e62dc08b85af0c021dcc86d8e9794da32ea733c6010ee625b44b88b053152146c5368b5e9abf15cc300811716d604bc6af8c8b20f24d848af83b104f653e45eb8e1d8426368610183a71e15357e5b581171a8a1b3c0978573073a357c5eb83b51a8a15cc08b86cf16d604bc1ce8d5f17ae0c7c3ad86010bea468439d98b71a2e59dc89b8c3529be0ee47964d5f863e098c3628203068a212c90388310c0e6094933863d1a860bbc88d47318626626c467884f2ca60d0a2b9c1170ee638741cc83b1076a1d6ca03857319322dec6af8be50eaa1b54131812f063e368466a98bd1a4e146c2b687309b43098c36a875508ca16bc8a48d271d2e21741c285d102fa5dfc68045738eb6045c1da83b107321b3c2b98c95165e2e9c3aa812f2502318436580b319fa31fc28d856d0a72227444287310d2a09842408c051b3b13546aec30b232533f65d38b2f022e1d549408c61016604bc2fc87950ee2148c3a7832d065604d4b6b8023018e39aa2b9c1170d9e1d6c1da83990ee633f42d787ab0ae62ddc5f18cd1016604bc18f8a6d0b0e348c2b698b70bee3674c628d5c94db59cc892815130b210eca8d832b2b8216441aa83cd038a0724040807b0ab20c2c0c980dd268608c22b9c1170d9e1d6c3b98da11d52161c2b9856d025e0c7cc5b8dc3026a009c01296d694d356140e34731816614e444e88a1113e20c4406890f210e5c340db81fb05de073430c83cd0c7a0d843bf45738ee6161c08b86cf0eb632ec5368a69179604bc18f826301665ee4614830b0df65f9c38f98651a4a13542fb85731cce537ca8783cc8ae702cc09786cb0ae615d479c88890e6214bc2424f398166203441a81b7210e5c3410094ca9d53045c36785f90f2a62c26d0c1170d9e5fd43ad87950ee62d0458286cb04c60c7cc61858716be146c2b689730bf23ce41dc8b1b0df65f9c5bc97233122217422683850d6a05f413c8275121533f608b86cf0eb64b243d78b7717c61ce4131812f063e632422686a708d611941eb986519fa334437880b30d9639a47508da10fbe4df48f3852f1d51632618f8b77025e098c3ad87730b4e05f4a7c8385236245242c38d230a3615b46e18730a80f045c70e83b507620e643ca8c8b1a8a350436785f90eaa4b242da97b9186a0c2c37d871f0922122430f94072d4d631e3af98b6b18b1bdcc3258c38bf262c63b885230e9e0cacb5398afab46449274bc56d0a36226c45f8e970a755ee618f875b276b0ee4379826527693a5ebdc8ae29c3b045c70e98af316216bc74b98c1a172325274bc1170ee617e43aa91a119322dec66a915f317e520c5f28d270b0e02cc1d38e96b17f148c9bf4e1d822e1d6c3b998af316216bcc5f8d5f16ee468439d812f073a0c7cc2c85871c3a348ac5fc75b022e1dcc3aa86d523422dec097839d063e62ecc5ed673224a0544ad196bd2a3642943178354b1771dcc69398b98b0e38762b68e1d316f))) (q (ReplayFast.packedGroup 6 0x1fcca8158cf882e159a910c6f90da24882c66c6cf24194a460f285ee8b4b168c2d28739252162ee37998bab1973cdc78381a1035a3be49e38e6ab16316acc5858c9855205e42f658c58d3e1a9c38d58c3ab0a0b9ac60c76d0dfe18dac5ec6d11ab90aa62f6963d0bdd0a6e14d82a90d6962ee3788c24b1730c04b3258b7862e47b4a36d46d0be215e48de58b3881e18d2c58c5030bdd62b61859664aedb17d41f4976cb153210417d57c58ef21c2c2b497c48a9f0ff42a74c7b8ba231eac50c64311cd626e1d3989784c20bc4b8650cf917e17d486747d584ca0e8405982f106fe1f54b5658858e024cc2867d0cf23cd4c962fd9324b0b72b848424d65965e359464a58598e621eba1a1c12f073a0d0abf1c01b2fc56156369871ab0970aecb4d871b088e5342c22c7a306fd434637b90d0b0670fa430558058dba1ed2c01c63d0c715cbe324972eafcb5b3c31d57e380da04ca882c25722095f6603d831aaf971b2c89557a98bea4c2c976575788220f7ab93c2891d5d4da69b4891aaa7754ec76f53258a464c92b87c64112931b144a45707825e3aa268bc51d0a36345ab72c3b507955a96367875530a9594e29185a92ca6062aa28c27528a159deac282b8aca711942de50d18d9a4342a22c4470a1d501e37c871ea19f1924bd4460b8c92182ca224e27a9f204d419883909c3b098c3db4cfd88ca16bc8a447b7889e5c1a1c3c51b0ada389c8f343498bea5b9c8974117870e0d242c98117280e594c83c936122be0ec4350827d04f633f439987b70b6a17345378a6b1c3a47240c6975d005533f6b29811720f209ec13e86a107620ca48af9361280e433c1a483870b2647a40c685cd14d638745e5802b239260cc67e5653a80e0e1c1a48ed6a80f433c08b87730ee2501c83c912926c2457c19483b1254e1a8413e827b29f247a40a89265031a44dcb6694c306d6541401e89a1265604bc6d08ab4aa0b49d4b6785632c9618d2a03c1170ee21d6c1c390cf069214742c98773025e173c63881512736501c64c86e52a0a22d445991af113614e42b4855f07fa105c64b956d8c861892a82c349022e0e1c2c987710b9e31c40a887732736501c64c90cf025e14743ca9505076a2e9cb29817d29f25bcc63086db1b8e04840cd9617013a1bf40e48c97077e55b2b29c1cb038a036ca8783c1180a58e61788f22aa0b0d2408b83870ee64e6c867812f2a0a05f4b79924518c154163b9939b02a20714a879505268e2e9aa82c3a71e6d501e3ca86cf268e1ebc3d885b5245e495c44483c1077a03642fc81c52226066a9cdc1510ee21ce439d98b4a6571d5430f97572d4d45b644f8538a19f0d241c38117165e433c2e68b5ea19f0ca483c827b04fa25cc4b787730ee249d4c594349870e19441a44f0b8d8a1f821a4c34916be17341c34349870e0d24328c75b0ee90d2618f897112da0e1c28e811706922ddc7858399076a2c1436298970ca13c2e18f83870a3a1d6c2fa8829118a5aac4758593022e173c5a88f0b16f61b94c5686b90c925d3c1dc870b16822c6c26a96e49e1725c44b6870530e662a42da8b051d2f0c4c9174349822e1dc43aa86d5063e1d6c4b9896f0ee605447858399076a2c1413190cf276a2c6c1a48e970a4a61fa867c1170eaa0c7c1c3851d0b264b242da963916f24cec42e837f0b9e0ee45a898451635222627896a4901b0e8413186bf2e1d0e1e08b8387101a22248678e1d0c921ae42fa851b0ada2b8c678890d120e481c44c8607066e14e270ec60116be31fc83c936122be0ec4097827b29f238745e550cf870e203486786490bea45b2867c80d0bea0e1c324888926561d6c35c86010e0a045c3b9831f025e0e749da8d5f18522f2c36e83b5219d4cae5af916d863e33c628d939a91130e1c40686490c0233c43b9916d025e22228b6ccf122da6234597516da2da04bc678880d070e1d6c3248773314e3b7c1dc8b1b2ce644940a8856907fa546c1aa8779045e24345bc91af11cd4b1e8448edea2db33c4406860122d949ae2fd86771c9545b61c386490ee62222890c6b905e24d04798d22324cd203608b8773101a457c1da912116ee32548b685871a4615b43af812f073a0c7c79893b529be543cc428c40a2db20348af9121192a2ddc67883870ee604bc1ce831f0eb64ed4620980311114486406912d022d3dc63b797ca9a83146cbf24abd812e569255cc31f068920366788117101a630467881170ee62ae42c38abd1a820ec463f856d025e5c9c7a44d419572045c8cb85af19fa42e45d34cfd825e1dcc2c38117074e33f42b68f711e6253e49b04cfd98fe32ec9b080b3290653e47304abd957a045a55cc1170eaa1b542fc98bf19f9203667883870ee620345bb8be3074204bc18f875b276a3104c0188890b0e348c28d856d15c6241c72088f891131dc42919673224a0544c3f937d06aa15647a6480d99e20e1c08b87730eaa1b543ad912122da35042c3880d179604bc18f8ab8901b3c2c08b87730f2a0e1c67887550daa0e643ad912122da35042c38263025e0c7cbdc8ab9197630a40598889101a20d442781b72e1a0d0c0e6919385de0d841e64889997617e4444915119ca11ac380975101b609d4c2d84d2a2db045c3aa928119e144861c3875b022e1b543aa8cf10e0a1dcc18f9121317a161c5af851b0ada39044148897120a) (q (ReplayFast.packedGroup 6 0x664641822118c92cce23599148443088464f8c970b5a1694a7c982b1665329e3a6874123ae079415442219952088464b8c9f8332171c6414c8d8a9a416a110c19919060884632c5cd19190886599822118ca4a0c48d889b0d8e0664641851b194e327c1f492d2994f0664641851b025e5c7429c8ca70ad2636e3a998b786da1dac3c651d7828a0dac1ac4c7581b6461c83b84f5083908860cc8c8303ca4b9c2e88c748333066464685cf044106668eb8c97316e0664b3958b78316063c59981353055628e09783e91e7d5fc69be855caefb18f49a051d78b9208825d5c3b52341282e1ef843f2865281e13a9750844331d40a88a071416088441e917d08220cb419591d6844305443b88a0714162eac1268221226e1d3419685670822475e01580d9039607248378c8d03ca5fc25d5ca0b140e28240a8916b04620084012832b23ae44942af8c8d2efa2eac2bc97f18b86325abbec151004a0084b1dc19b0389475e3b8815106b2282c503840b1756072406a836b010d2eae3b8815106b205d404381e301ee072c0cd87970a4659cc3a787850b2128260a887710e02036c85d81c914122eac1148223194a4e342b285610146102c3a682e911a20d62652c177010e10ec603c44509952eae41e917d2cba104413c93be9413036c38081050206628a0ccc57d140e17840cc8a0918ca1b44b368c8d0b9e31d423086f9242e487c92b84c904b2475a504c1990bc215ec65385790afa15a45038a0b17563234bbe91bd31b228225d5c5ad2ef90666652857b194e5fc463286bd0bc215e42b481990b5a3234599875b0a3a60cc2e78c9f18ea58ec3aa95db07c24d1c38085371756301c44e883131355fc665285b119521aec0cc577d8eb6281c5058ca90d8e4a0c48d88bf0ef218f43918198ac77178c2bc857d140e282cb1d8ca90d8e0664c5b86cd0df25022b1dc6d50eaa4a54a5e963b31b128262e78c74897704bcbf84199994a32a40cc81e50976329c2bd85f109aa1e7448e88c90e1e1a46177921a89770794652875b02a246040e4817d013a1e7448d8915115e12ec646851d2d8a1a44977856911fa2816293819a89771e7448d88bf3132247c405889b123a23242ea819914122814b36967318ca2ccc2b483ab025e1de429f81b1036a195432994cb2ef906660cc86e5194906660cc86f3180d06663788c75097632340cc97748977653c2c984bb2c630084012819a897758c43788c7501b61b845038a0b0ee205440e4994d0816066426786b308da0ba48e9938c83331bc463a8a0b140e036cb188151039265342058771329e1b8427c84fd0976325c043995102ee0ba438a8198ac63653c3788c750dc20c1cb1884f9192e654411198dab2a7036c235906f082241daca8c6f118ea036c5038a0b04ea588c208906f0b863232ca7c6f118ea036c85d5631860e036c26796310d66093cc6d594d8abe132c222817709fa021aca5c4172d7965262919252819b022c066594785565892ca2c74f024216740cd59438ea21ebaca0c7850aa61d3ac9fd0091e4614d47ff593d9f323e8429a8f06b2770bbc14850c981661b2c864516da2da2132c9cc0c72d3e09f41ca5349803e4d2297cc27725f15a2eb45920325d959de37d826d060659dac61c6fb04da0c0cc6182bab26f232442f5677acee0b9ac92c6d1324964d622988e0b2674504c98d4c30c6d60963629824a4d717e493557c3885e5f0ab82c1a92e095d7636b975caea31e5cba850ef8f2e43bab3fc4f92cfd54de0739536ac67039cb195629848e58a20a1c06d02854ede0d093b6a64b1e5c992588b8ec2622ac06c6d130194cc63ca9330afb71ab4bed568386565a0a9a0c6c5268150460239410a7db11249f6533d8ed64cf2c97d0ed010e011c26558e38602638ac96c07d0d0148ae3629341040648aac95c6d10e3564a6c1480f90391646e361991ab24f1db437b93430e361c6431a8319081e143aa29c26528a552860be8ea8894b140c25284a127f2118cad894a0b24b140c38f48b3916622e48f391b10d260e12c91c4f1099164860419910afc315c447c97e0b23f226c45f8d40b23b1b54bfa591b87d2644ac8cc6570c35510e32092a32886463ac8bc52308d6424ca4b85e125c9645606d9076a16b113c85a591389ae5822c88c07b0a210a1e3718643050d643e37384df0e15643642e8384850f0a1c8c7590ba8da1c82bebc63d2fad642626a85f0afc320a448388972fc2463ac83c26506fd463635e918cb19f1db4c6743f587aa0fd2a64c6d30df6532283ed07d268564162de977eb207137c387590189c61af438758ff8dca1c2ac7ec0e923352f0635e8bc08f6f1bc43db50f18f2e17ec37f90f0b1f71b1c3608b42a64f1be49934c4d85e23132bd7c6c72f5d63e62fa86c331e963de10b82e2b1eb1bcc13288e0b1e74d2c84358f184c61afc47058ef81de466ac42c795310963b627c85eeadbf1634368850308921104b6f94a0b1d713e42f883cf243e1c8434f92e5281b096ca0658e984da5b0a9d9c6d32765639e1cd839d1615639618998d8a7670c4c15a961f2765638e13682b6a7670adc9d9969a920716b448158db8e02636a999c0db06021c0499958e183ca5aa2c6fc30b2271637613686fb06060b92c5ec5033179636e06d82e6b1b31b3c90f58d78ad2525ac6ac4e32869634e0c196f0b1a3) (ReplayFast.packedGroup 6 0x340c2358701230e036cc8a96a9218a072c21c91cc91b32df449691731ace612c43094ab19360e74a2a990717ce61c462343ff8d761e7a1f7d4ab30f6326a173c861123e52ac64d83ef1a8e0b9c6b083ff1ade0c7c1cf933510c252ac64d99d107091f861d186c9123e1e7a1ffd4ab193643641cc83b5063e2df45f3818325e10b9e84e830b0df623343f0869f0d663574906844707fe35bc9308be7300a0ed49a390b109120adcaa294d1097a0b9a1ffd09d123e233436083ff11b22f9a1ffc7e1089a4274185891f2956326c1ff83a30de243bc681922f19ad1f8684e891f119a52ac64d87e119ae3c2c5f392611ade0e8c8775261aefa6332877c6c30f3d3c2e3f08cd70d86427437d891f119a4cc46b788d9a57e5a3a3f0c3ef1a8e427418586fb123e52ac64d922f1a06115c37883ff17ce4cc46b7933716f90ffe2fa82631e150fbe84e88cd29922f9c3f08cd70da2483431e83ef268235821f7d09d0fc2335c368920d0c7a11949308d0306161bec46c8ac7158617e486890ef1ace09d41ff8d290a46239c1fe83ef332d1f8684e92611a061bc4a558c9b29922f9c131830b0d96113ccee87e11ac217dc8688d66a4c352ac64d94c917ce4274185891f245e335c36596770d9e49846b75677a13a0c2c9178cd729922f9c43088cd241a59dc13a827908d652ac64d8263158e2b0c18f839b070a05f448556778c7a5d442fc912f1ac1532684e86fb0da609b4a64969b088e674cba88e970bf617e433e8255049e59dace9d09d0df65a6ca6484470c7a09b418588d9123e2b1c5618d0333a660c487885fd0bfe359c1ff99971a51674e66b94d1216235bcbb08b7ca13b311c43094ab19360ee484e8d473096674c873584ba9560c7c64d509da956326c1dc8861213a51545f3526187461e7a84ed4ab19360c7c18986d32956326c1dc86f304ca2184873990702fa0e6484e8d670bee1d8493085a90d661a9c23584653095498628c88dea13b0c4c3698ac715861bdc868871b1ac21984331909d1a5217446819261010e05140ee81c4a13b0e64a558c9b211e340ccee8cd7213a661c6b759dd8bea1b0c22787e0b3b7351c8928d28b3b352acc3b8c9ab3af672c6a359d5af562df2ce9d4ab193667460c18b7cb39f0954107432f865e09ec1cb579baabe0302b55d6ab124d4d7e1d3935f025e246c424834685a30bc416854ab865252aaa82c46f07bd52aea828ac7158652ac5be812f0b6e673cbcd8d28b39f17346a35505958e2b0c1d89489234644a42c58329290206440c699cf065205443b896cd23ae5412ce7cd470b9a34a2c9bc12f068961163ac87612d4a359abb0c6c72595244604b802a91eb1e5cbb0483985ca4a340a4836b06a91f4e35487611ace1d8c6948759158e2b0c3e98c470cf208bc13a8279082a5b3c9df814f06bd1f4e3b08d670ec634a435f86e504c61d6439283b905e2611410b88c7122220e43e9863d11ba23d49a1870f095a340ac22c6bf0c6e18f4a2a99370e1960161da98048d071cbc3478683308967360e2809d0391672e3b786fd2f4a08bc06d9775269e0b8c0a290d2b39313cca7a592388c2648a327c3e70c9e1812ce3c5690bd1671621e841a8ddf1bbc31259c3a25e481c4868571231e1c9c94459c183e609faa4dc75d293566fe3688503093f11942d5849eb37b147494459a1b34244bacddc91b250566e638c871b020e143acdbcfff0c063ecacdac07f1f3652d2cd9c7390e6615f40a38560b3630bc48a759af8dfa105cc6781bf09a566b62ba812b0a7d66aeb399125087624029c3c75b270d66a663d8c88a247448c8c359a7b22e5bcacd2c56d25a14b7645f92dca5a30fa494192d125ed4e1e9c39484b3475d3ccd0d2032505153e09c854eb33f1ce439990cb026615f42b0599d877250eaccdc29701d60a4a0e8c1d1036166660f283c8b32f11948379074b3271cec39c9992b32b1cecb4a573b8cee112437e973b2599664e89b83610efa23f62b488fcb32302cc757598f8ae2045acc6cc672cda32125ffc6f10de62ffab3fc46b2cfd65ee22798f8a36f4fa461940a3b2f665c49d8856721de2224051818f082246dacc5c76316cd662639d873306ad661e1d28b7cb30b03fc9e345a782fa169acc1c417319e4b949b8814f22ed131635984c505d9660617782e8b2ff19f4390597d8e721ccc2b3597b88d64ec40df967f24ae65c2cbcce9711115dbe1f4976f26b94b7eacd92df2ae965de27185bd20c565d61fe863f11cd65ce2b58d3eb2e316f484859698d720fa4cb49282b2df15a4b39596d86a64152cb5c5f5074663c448e924aa09718fc8255969a2aa5ddacb3c63f225d659689792030f3d658e2b59008af5b5eb438553058dfa08b426784c901b24c12cb0c2c522b95c8648d88bf123a46bc3ae873b0e66189cb90877aa5bb1ce496e595f887a0954340595d92361e72bbcc4650b515bce9a194972ef2633a88ed6f3223a4a0aba4c73b0e665d22cadd34f06a219e2491c6f304ca0ee41d2892330f5656602280433115655e01880350a7d65562088566b2a346bc31252b7a56e4a0aca7c46b09f2461a962c75d258a23faca6c75d0d76190ca4e57558d765e5ca47879cab33190c31f8d7a9953020c040867b0f21327e2bd933c992f1324641c43b08393196189975485fb0bf412182450ef5088622395988333))))) (q (q (q (ReplayFast.packedGroup 6 0x65465593bf02fa183c3e98c5504ea08a4b2e917d125f34442e88d3a8fa70c7c873463bacde672c9f4460f95da2bbca6791b1125e45cc6be876f045a183c31d917d06be34ec3e985d130863444ba88c548c771acc13a914918aa34ec3b198428c1f08b43b786990d4218ec31b96830c1e657a13dcc5504f6282c1dc8caa941706546ab8a0b23162df62e68d3a94172bbc576836906d6173c2e68d111a76035426380870aca15e41c6c5c3013109ee62a81bf02fa2bb41dc8cab032a0ca48af8d5717f209ec83c8d83211a245445785cf0b9a344469d80d50ee244dc8be91d721ea102c2b385650a3211142cd844d099109ee1c58277071a09ec359809d15de2bb4a408d571416173469d9275335e5b32505cd57125b173c68847d38ec6054469d473188c25ef21f7c5290826282a173c6bd0dd20bc4a20970c81330fbc6b7892d1a8e0b9c94083ef1ade24b46a382e70b5e2df409794ab193602645f383a10e721d5484f94a11ac10b9e04c8be719ae1b2c5be80b32956326c1d087310772311c1f78d6f05ce221c405812f21b606d40db8d6102fa073436a96a91a06113c8a884811b3a35aa04cd4ab19361cc41dc8c4707de35bc36e83b504da4ccc1808d0305761f4c66b96c301321bec26c8d6a8fa724b46a383ef2bf235ba398c92d1a8e0fbc6b787d30e62399c1cc94ab19360c7c5628cfd1a511cc64968d470fa611941f78d6f0b5e1cc26b3d9ab264a41d4238989e8fa752ac64d831f16fa0e7484e837f236224bc3e98d6b19ae0fbc6b7892d1a8e45cc5628d671a521dbc29199a72d4a340c6b086c330b942761f78d6f213a52ac64d8265188e0ed485850c5a2e6456c47f50b1a13a1f4c6b583030df60fbc6b7933116fa52ac64d839d063e1b3cc6193e703f644340979845068a2124c16509d96fa52ac64d8be70742098c1f78d6f0fa635ac3678cd728aa217c8d88831125e421c8b981fb0406359c6b08f0b8cae619a3e9ccd70d7a1b945be94ab19361f4c5f3909d073a3c2a84ec92d1a8e0fbc6b783b50dba4d14a558c9b04be099462383012ea20aec68184d901313c2e5be892d1a8e0fbc6b782e7113e52ac64d985d2772340c2269885188e0c7c09793b5158a1c9c3b08d290a72359c29198d68fa71af43728b7d2956326c13183a1016646b4c2e882b1a065ab484382f1188e52ac64d83ef1ade24b46a39455040646c46b0892f0bf21b548a287d32ea13c2621c841c958f1e5cbe985a8958b146c3b1982e925b52ac64d892d073a2df2496c2e70fa252ac64d892d04ca098c6238be726666754681492da956326c18f8b7d0a3a52ac64d82e70fa2060c1c2859b10ba24b4b944ac388224efa560c51d23cd24b62e78d030b9a34a45638ac30ec2359c20b93710dfa5bcc93a846d88da036426948d9873a060c97e47a385e24632342c5f52d75169e3d18384890b1cac392872d0d09026617388870fa252ac64d8ac7015200dc2398b7d2e8a11fc6a383e107d21e5c6b085f9090a16f43aa86d521b2187c46c82b109020324063844f00fe008400f80991a064c9c9d694bc890b0b9c44380a916fa11fc1f48d610fa252ac64d97451a8e11cc2d391971ade1b1c24284810202113c9e3977f1a05169e173888701522df423f83e91ac20f843e894ab19365d146a3880b08e60e6446c8481089a113c68189010db20ac430f812f0e72169c0da4901ad3e5dfa46cc6b70d8e1b2c6b78be70eaa0ac430f448596fa04bca558c9b073a2364061807b026e3cba23fc4850d0e11fa46ccb7d2956326c00f8135073a04bc79744bb8bf617e433e43ef96fa0fbc3638cd70d8235843648be70bf212ec6b588d9188e60c46a385cf2666340a46cd4ab1246326a1f7d4ab1936661c1f74839a506480c9ae43ef897635aca558c9b07de0ee462388d91ace1e94a558c9b0772311c37d830b123a24548d78ae11072097c17482e501b6085c681988b0b9e17441fe99da90731bac2fb94ab19360ee462386fb158e2b0c4708839089a340c8c380db09ee13f4c4348d9b0e25f9c9f48be71ac218f4925891d240e4d021f7c3ef0de2340c3758d670de6311ca558c9b0d062b0c9f491851a521d8cc1785cd063a675a1f7d4ab19363c241328263188e2f9c1f7891520e245ccc388d66897712ec5f394ab19360e8c13186e50d763c241dc8c472956326c1d182630dca1aec5638ac333b2247448a920711922b8446c8d6727d219e4117863d087a1c34177831f26820b8c1c28d6101a605f432e808703ba465246cd1af2956326c13186e5158e2b0c2fb98f1089a20e46819187322a13041fe84392186622c94698f690731d84a558c9b158a2b042e784551a8e0e140be883889771aeca558c9b2bce0e7c48e88d7235e311c136830130e2359c9998d030b9e17446a38d29224a0544b3983fd222210ec473988b083618f410b802922fa18fc17283550e76358434c83692b5a187a1f7c3ef16f90b9e25d8d6f05ce35ac48f94ab2bce326a25dcb7d2956326c1ce88d90772311cc2588611202351c41c84bb02fa0ed41c2826317cd2406a558c9b11b20ee46238ac7158617346948a090b9e340a25dcb7d2956326c1ce88d90772311cc25884d10c220e40be838504be098c5f386dd060212ec15b4839958e2b0c4968d292ce6449483a843b120208bcc60862b0d6620e2496cac30ba2) (q (ReplayFast.packedGroup 6 0x13402380491eb63d7c2588ebe95df10ec22284c895db461c784991495771be46fb4a37ad0241bcb434a118cbe5ed2497c3ab07fd22f61d5930d2fba0d1241bc03b2b01207640e85c70b9a351240ecd270b86347230cc3b112050fde3ae9442868f0ec4953426b8db20824a2641ff816607be0978e6a83d701240268566815716ac27784a080c7018c0ca94b122ca02acc468a8081570654a5891650a82171c0558abb27625f4439c874d146e26041cb86a104e25fd44d790db15a902ae54085d114b1018e5078a1307ee32b40318c990b8e17246428c770a4611ac8478193335e2cd40cc93070f4224748d7912507fa1044c4593bf2d91018e1fb8cad0c3216ac6338b35260e04bcbb0891b1136212445f80630156321483a869f08de59cc2b485790af614e429f83f3090a1c9c39783e9068a3284beb87788157018c1fb8cad0c3216ac6338b352ec2246c424889b123a46bc09793070d8e174428d971d18ee4b4c29c8cab27620f841f485690a8a1ce43a08ca103d618743c781fb06c20d1a031c3f7195a18642d58c67166a5d8448f880b1236226c48e91af025e4c1c3638a11141a05f40da80b3175a02ac65086d900c6321428d971d25a614e465583e10a8a1d4c85281eb8c7a1964473819880c718642d58c67166a04bc1fb9307195a5d8448f880b02fa06d40598bad141a28440558ca10db216742cf81eb00c502ae0979761123e202c0da80ab016206c448d889b123a481c36383e932ca4d74969853f048210d40ff851f0a4209aa0f5c0b3175a064c0c79761123a1b1c5098a0f04be09b41378c0920de1bcc0f583e108f20f7c47096cf0bee06620f5d7611236226c097996f0a7d018e2a086190b56319c59a812f07ee4c1c6569761123e202c0be81b5015602c40d88a0f1426533c2cf891b1136247490386c7142228343cb86b503de41bc0f5806319420fa4cb2935d25a614fc120851f0a4210d4135c1651ce107be30c859f0f2e283c50994cf0d6a16ac6338b35025e0fdc9838cad2ec2247c405817d036a02cc5d680ab0152167448d8849113624743638a11141a0f4440e8c77089e07bc3b6841529324dcc1ef41ef83321c0cbb382c1312a07ec1a281ef064609aa40ec4112249018e30086190b56319c59a812f07ee4c1c6569761123e202c0da80b3175a02c405481b1123621242ea859303d6082415c83012d061c0c25585d3117a22ec40e880f03b2018c0b18205068d186630c8c770ba232140c58b3529f260aa30cd68107ee32b45098a0f21225dfc28c906f166a4c1ca7c812f1e660edc0f2861919421b0496983e107d2319c36f919c8c33424439c82090db2186430f844325ce4b821fbc8370b5a5a044978c850ba231dcbbf8b3529f204bc9648ca115da0fe41a983f709de591a576d6dd18ce2b0e1f48f3c925f20dc2d696810a8259b40c59149331a2cd449799b30eaa04c465083d70c7524be5098a0f0b5a062c83791490d56148c3cb892d8ee20cac3a748379932171c2e48c850a4631dc8478193141e284ca678797106e1d443b4874f1586449241bcc850a4631dc235908f335e06643b08cfd18ce1214a218ca10eaa1b54c3547e181860324369955e8fa712cc9e1460f809a5722242c60f195612146ab8aef15da4592341c3b1294e399a307cb8f0fc21a0c2428d5704f61724688846b211e24b40be892710b620dc3078bf9310a1f4c62a483784f61724688868315de2bb441b492d890a355c341852315de2bb4235908f335e35f48b988378772282462a47e184f6360c2428d570d06148c3cb85d515de2bb45c7965312463154a6785c91a2211ac848997132a65dd43808275092a1ad2341cd3b0b8e09ea307c3a125f512162e1827a85a740a47998535206909ee04c8b8f0c1e355c13d8cab03060b4c5fc868319be114c3f08d83074a1b1c2428c55266624b2242c3b9090a437a3f0c60f1aae114c13d8cab076a4364c5c8d7718aa17d436190de8d070b4c5fc86831b061ef61da91528d070b4c5fc860f1aae09ec6558183074a1a0c1dc8c552f6e24b2341c60f1aae09ec65585cf1a224ccc62a8265248d0b4e3078d5704f632ac0c188371b061b242e78d1105a6337cbdb8c5507724942169c7e10fa20e8416998d30f7a1a0a41bc83719be098c1d0860f1aae060c18f972a906f0e843078d57030616c496497071aed0b4e13183a131a61b2c395869684f72e3c3078d5704f607948c08b7c84f7457c5fc827b125e360a13dd15f17f2183c6ab83ad16fa2f9c62a915f17f209840f286f324ca054410b81c9019609ec94e883705a52f9e3078d5715de2bb42e685cf1a762824688492f876243648a98d7721b6337a307caef15da45943078b8f0b5a360c655892f12463152497c60f0b5a360c2d58cdf0d8e2e3c65583a50f3e246c42481e5063e0d0c1b083c9079a0c041db460f8c1e59b465392048c23311c154460f925e2bbc576968120de533c307909322922f9c35386b30a461e5c19587712ce644943a7843b24de1d5c11696830c2218da5f3c60f22921a7c66f892f031e2e3c96487af1aee0f5cccf863b87d204bc79e460f97ce42443a6846b125e0654655968115da183c1dc8c550c7631d2307c60f125d311e3a0874d23ad2f9e0f28be6925f062cbbf892e97cf17b4505c5ef05521114c88460fad022bb4577819320de) (ReplayFast.packedGroup 6 0x33768c59265049a620c1948c5521e625743b891e9290e05442a0915f077e530c39091ed0b6e41ac8058f4b1eca3e8c7e98435047a03bc018815511de010494b4bf785a20ca4932918b049a620c4ae83610ee247a45fb91d7077a1d843bd863d0efa1c848f6998e97ef0b44194926523160934c41947912ba085c3b891e902a224348d788ff1a8e18f40bc89e7077a1c824f3c44523da16421f8c44523850b4619492652316093462a817d31060e2ca3c895d2fb60d843b891e9290e05443cc82d113ce36046aa915f23ae0ef41df875b17ee0fc448389051162173c6878a092c16314c3c98cdd04c2114cb7886cb22cd279e168832924ca462c1268c5531060e2c1cc947912ba5f6c1b0877123d2521c0a8879922be475c1de83bf0f42246c45f8d6f1aa62e2c2e78d0d2c165a7c4f34d6f8eb60fc60e4877d0ef615a431e855f0e4203ec21c808685a3462c932824d31060ca462a90f306c205441688d7f1712457c1de83bf17e607249af812f2aa239ac1448f2285a335bc8c59265049a620c1948c5521e60e64a3c895d06c2085c3b891e9290e05448af91d7077a0efca6182d11ad62fdc0a881c92aa22e346aa85cf0b86343c6b48a0901aa314c04389e705e215e41f8993e9ad71d6c1ff891b117e1df43bd85690c7a15842af87392da50b4637281511b022fd41ff891d1ad620ec50481c918a2032c13082d09adf462c932824d065231548799479221a35bc6b88d731716457c6538bf49ae31d6c8c59265049a620c1948c5521e606441cc895d06c21dc48f4815122be0ef46b883ff123622fc3be877b0ad219249c6855f17d608a41a98c4b05e264fa6b8cbf72e6e35d26b7d265221a462c126832918aa43cc5c48d7122be329c5f94d6b9a1a173c6a94d619efe3a0c1448f849aaf045c04c4d47b1160ff42af4d3b9f46176c8314d119f46419c2ee9062994f04bc1018f1698ab5a8c197823092df1a64b17495d92ce420c1cc815106524d3c8c5836124ca085ca438cdf12ba2acc551876112de1e8448e891b235e22fcc4583fd0abe58b42b4877d155d25be194948712ce2574841918b1532172452583bd2279257666f8967194e05f462a898912ba170c4b7495da23a173c4ac97b712b9340e6d38dc7035237e262ac96721060ebc62a49e78b76279c7574c5582a20ca44b3934f2106005c03c918b06c2499410b836d077a0efc89e841b1a0634a46888c55136534461018d109a5300e401b803b1e2e3a2c0d48f7e9a23173c5294d03807600f403c8d03255e65f430e4d038d9a65f4bfa4cdfa346259e01c8015007649948c5824d06c20ca4a43823122be0db44b389c5129627644c58cdf13b60ec48568755025e36844e74cdf8eb642342e7891b137622fc83e4cab83ca60a24b3d18b06da457c00a9265049a08c41b08329290e259c4ce894713661d6c65589b507561e8448d85cf117e41f44cb4caba2be462c1b689b30eb6251c1949487133a42b439c88fd025e14749d2999292cf462c1b6915f002a49941268231007a0ca4a43815104c232ac1cc908b0d420ea466f90ad265665f420b83a712ce26144ae89770de61d6c22b85f50d8a5da4cc94cdf874e2622655ccab23160db48af801524ca0934118803d02a215041d890790d424cac856997d0ab2105c0398039006e00b4008803b007a03740288ed91e6e3d5c7e0902b1d3640f4070815511de090466bc42f252d32ae379826123160db48af92650652521c0a88cab002a09341188073007600f43ab997d0c5e186c36b86cd0b760c6c6814cab802a49948c5824d046201cc194948702a2335c65583bd1a0616dc66f85ba9a0700dc01d8fd32e4e402a66fd323305132ae932918b049a0db400a8231194e05f403980790652521c0a8908b0d421acc65597f52cf6337c2db85bb0a064e0266fc039006e00f4b8484a71c3e26244b3895931f644aa66bc3bf03ca16dc81d4caba68660a2653d18b065232360a88391077e071262ac9a5256226b2604d98f0ef92fe69b4879e96fb4efc8504a1983c20422509c6c70c864bcc9414a038ce619d404349e79f4606a40cf8f4b02623dea4f0c7330e7207aa035c06b17f227f4026804713c215ec4f789f50ba2279a4fac751099617844fa49e180da01c44f0858c93eb1ebc34c959093c32864026804913c2279c2e78c0913e927863ad806b17f227f402680470ad2132c91c8c550bc2284c4f092c93066280a035cbf913fa0134023806b18aa279c5be966d0b9e27d25bec047009a2fe44fe806b18aa279c4f78b7d0b9627d25bec9ef00d62fe44fe85ab194e011c0268bf913fa01ac62a89e7191a2df2653c047009a2fe44fe806b18aa279c65385d113dd329e5fc89fd0bce0124023806b009a31544f381c302fa287c2818a130d7659b44fa851d08ae527a62ac4ef099501ae50f89e100d62fe44fe8047009a279c26585e70bc2012462a89f50b9a3ba47b28fa32752447262ac04d0092424c4f78c8d1ec901ae62a8a1313c201ac03884ab0a221364026804719373b9425b905698ab2784023804d17f227f491c89e7003a012403885690b9e27d42e889ef0af665f42918a1907e6159c3ad92830eda247448d8199240e22fc9518779140618f4a2e4bf9809a01242e189f517f23026291917e97f317545f3c07100da16225c7c6f9009a011c230919e96fb))) (q (ReplayFast.packedGroup 6 0x3e6d980e91c06038c6c2916b1b26366c8fa8da32942366431186ad0e9617ec6c6800f1b2a0e540cc837b1b2d013e3018d90801f003c01c8e2f1b6603a470180e31b0a45ac6c98d9b23ea368ca508d990c4609ec1078d910c061ab43a585f90bf6365c1cb819901ae0ee4625400f81d236cc6c68e0301c636148b58d931b3647d46d194a11b32188c023827b0bf217eca4c820f1b22180c0078ad102964562007cdb301d2380c0718d8522d6364c6c881ed04f6366c8fa8da31b1204340ce94a11b32188c1e9804f00c200d4044800f0f8e21ec4019553080a172c0c354999b1a36240ce916b1b2647d46d186ad0e9636541ca94991b2e17ec1bd81990c460364a4f8d98a93345ac6c991f51b46011c2fd8d9706f6254c0cc91590c4605347848d98a883017403094409b67038ca4c8db2a9431304a4f5499a9321cfca078e030e9645ac1af549f8bf617f4b005499812a011c01b9159039a052c0e251f5888e47d2a20d441027951e61e98400a8831fe443a84009c0703bc70a4dfb848a091c1208dfb1c05503621487dc9bf754246fd51f9833e47e29f3c7d723aa4bee0cf957a9c5f012497d4e1982c63862715d16b2a5d0e3e8b5873f0e960d7a13dce2b288250341c7965f0e7e1a8c35587490bf20d4c2ae84c91c5e38dc72184af04f50e3eb2f85e927ce0e3a6cecd9d1c9551762ff85fd008e0254a2e54419c56597ca20545d80561d243a581bd0376048aa20ce2b27ce5034a20438f8d361a8c38c926d1c960e3ca26d36901315036a068e2aa8831a8c34d9440a8871ae4b9751f1895617248f84e019c0229f2a20c71924da544a8fac5f90bf61c5c8fa52978a3614f2937d4fd090a47be7258d9d1c6d09ee2a285d704f537468f791f0871f38dc2eb8e4284f738ac937965f19ca4a5c356874b19de09ec1d28399071e31b26e7cdd10a8a151c6e74dd19c5a15346e8427b8d4617e434d85fb19ce33a467786c10f3e247490386050c7a18fc320871924da09eaa07c04902322442a06c43f29dd4f9e2fc85fd2b614f069e080b4a75b52940c35029887640a22b1c73f0e9201240268562a63f011c98f53a9888a16229d2c44f0c7a519283ec3bf20f94e0624b85bca6d317e42fd9506a5f704448ac48558d364da2412c15925f60d9c4128854a6ff125cb1f53698e6e1eba9afc0810261044e02381129e1317ec2fe8f08a66f663c2bb53358e7e1d2ca8849118bfe17f401b8910a2d7092c16c916aa663241c3bc53258d86519297ec2b12aa14bee11c8218a5e3190431f8484a57f1c348a683fea38b1cfc39b878b0f1a05cc5014d7f8e7e17e42fd87371afe1e2a8e1d1c300961a8c35691c523871d2c8e14113807217fc2fe809d022600aa957c80f03a54a5e2fc85fd0e6e4a4c1fc5265a4ca37b2937c5f90bfa53a2932cde30c4637d2700ce011c95498636095f325d9380670086231c5d470e8cf96a2a347392c71586031bfd37ae6f58df4a33f06340c891589b7736ec707519d906a0a5a8c5d341302a51528bfc0ff2aee43928b3c4492275456e12d8c8ca277096425d5121a3aa503a87ac6a30d361c7a877c6c132c942c6a788dc69bc3363c6f282891bc14286127823091630c2c458509d86160f3283ec73f0e6e1e32814c5fb0bfa155420e4f5f8e7e1d2c18b830b22d60d5a7adc73f0e9644dc8eb858e9bd737ac6f04f338d36547a75fc7650c4d12a612a8837089212a275ec7371e1d382618f839f068136ee6dd85351c1139c66ff8e150512369a70dcdff1c360cf46e34e678bf217ec70fc07f00fa19ea6d0c5fb0bfa67126cec7091c29360e31f96e8841f17e42ff82a504a2083a6bcc6a30d5a35e4a724d81ae4621726bfc78d089247d26bec1192a6935e60de82e89aef1cfc2fc85fb0e6e19dc127878d1ae3112433d4d6faae6351e222851499c309848904cdd8cc262ca646c4470975315635086a90e352fde074815d0352074a458c6fb22750b468c1832923160b44646440b877e4602168c2d1031a102a2b2cf3b1e460b2475e440b92ba5f6c932822d0ee20ca48f4927526fe0544b67997c85a349948c5824d31060ec419492652316093462a819131060e644ae8361042e1dc48f4815105a21d845fb840b25625abc2b288b10efa1dec2b4863d0ac21ce493a81f10f4235e4b69855e91630544932821723160d84168840b0aca5abc9588bf70652093462a819102fa620c1cc947912ba1dc48f49487121a241c8d788b131160ff42b387390a3249d40f887a11ab235e4b7894e70dae33822b2c761123a246c8d788bf0efa15a46a3440ba8f22fdc24282d1065249948c5824d18aa0644c41839912ba1dc48f4948702a2457c8eb83bf19ba072406a8087081615941f88579295634262db8d3a99bb530c6b88761042e05443b883ff123a46bcc4588ff22ba0ff431e85670e72149493a8229305201fcae9861d1a9e173c6844bf785a22fdc66e918b24ca0934c41832918aa43cc1cc947912ba085c3b891e9290e05448af91d7077a0efca618d6f13ce1c8431e940d2c9623fc90f88d30f9a1e846b8cd150b9e356a6b7c5411e9240242b08fd11ec63e84018815511de08f407787390a4a01043fc8d6f0fba41a4210842f2ba6413a66ec3290ee2475c8c59265049a620c4ae877102a215a42b083bd077e149466e8d6f8abe072487680d52c69) (q (ReplayFast.packedGroup 6 0x10e4260953f08353636017803f2a15361612583548bd3055c9dd4559a3ba074a252d09302a259cc06d911e814712945978d851652363459585c3165a424c2ac85bd1b0a2ca42528b2f0b862cb46c68b2b0e72423c2f48b3501461cec3999257037e62d22f4c0a3166e17a40cc86430dca12945978d8d1656361459485c3165a424c2ac8b390d7665343ce85d725e517a66c68b2b1b0a2ca42528b2f0e72170c596846b335e423a051cd8d1656361459480a325c60662051cd8516521d4c59887511672028c59a85e90dca4bb448e91af240e1b0439b87350ec245d431f915d2682453c57d82c52f1d028e3a887531b1a2cac6c28b29094a2cbc4aa89530e721cdc39986f90b86028c5964d8d894a171c5974d85894a172459748a5ace62cb23d3c33d1e69153e9a18198894b1ce42528b370ea21d4c59c8b310a9e2cd43d38b2932d2173c593920516591e9e2528b370ea22ce42a78b350ea62cc439c87330bd2481459685cd25da2cac48e857b264646bc0cc99750ab917a659383e910726684941863d0c7e246c0cc889b26862cac3b1851b252e0cdcbd4454f894a2cdc3a98b310ea22ce4360895512a61ce4399854f165615ec2ae948b0872135428184f90a16435c5938b290f220fa49d2454f894a2cdc4aa89530ba22ca427c81e50be2490492c87830e4512963ad895512a6153c59584a516621d5459c85e916521f1c59a86bb0f4e1e740cc92dd12351f1e0f286cd09f251b490f47a78e7223f4ca645e9894a2cc43aa8b390a9e2cac3ad85cf165a59b45939283123622fccc944a58a9e2cac3b986010eae15642f49805166a2bec25286c50d4e1be437d86f722922ca40968199165a0984c1298191189153e3b987390a9e1d5c2e885cd1652494c596454f8ada146c3ad873b0e721ccc3aa8b390b9a2cb49028b272506246c45288bf25de5b4457185f70ba20d8431e819916523dc42a783588bd31ae4324980515f64d04456920711da24343ad86e5290a1c2c2e5c56909aa17a2252c75516621564c028afb0d8a080c36785f50e6e1cd4252871f0e36487cc92850b0c7a51845948b2728be1f8489786f1089e0fa44628e871f5a0a1445b44a58eaa2cc42ac980515f61b1410186cf0f6a0e6439b873505de5e6c18584a5025a2c9c130922526b915663e385590ea22cdc2e5998f0eaa2cc439990690c8219240cc8b350dee484431a910d06a63f44301904e8b971d5459885b1164e0fa42d68b2d0f4e1d4459b87390e6615643e38d850b9665b42ae4d859662192459a921719bb173c59447c78ab21e9c3a88b370eaa2cc42b48cdd0bc21f1c3208649033251bc59a4cdd8ab21e9c3a88b370eaa2cc43998b2f0b0e3614320864903322cd49a186f719ba2ca4cdc85c10b5e2cb22acc751166e1d5459887390e6618f42e585590ad211243e38b2f2c9602040b699c30cfa159c59384170b5e2ca46c5c5cf165915663a887550c7a172c59b8b310e721ccc2ae855909aa361408b85ad0b622cb459384531b131b0ca3e4d858b86670c59685af164d172e3a88b370eaa172c59845598c7a1d545988751166e15642e5cb2b0a3615b49448b270b6216bc59785bf165915663aa87510ab210f43d38b3712aa254c39c87330b9615846c2867d0d0218aca4b871f1652172408b85f102d647426c2c25b3311312e39d83568b9718f43aa8b310ea215a42e580812c961f1e2d685b1165a66f459345cb8ea20d443aa8559087a1e9c33e86810c561c7c18c843d12aa254c39d873323820d6a10ec5bd2ef216da091c4451eb5013ea728123009e1ab434d83bf0786548a027c04f043a58fc24b955102460f0c70880e51b610e3e01b945c843b5394091804f071e08741e195271b5a039c706438faa12048c02780df0d5a007c1df83c31211048e00781231bde039c0798dab071e3792091c04f0246003cb108df28247013c091821d0381048e091800f009e007c6df8df28247003c02787490e9637bc0738dab043a048ca6f94e4843b00dc2ff85fd263d013e6d380eb0f8e312c02794ff1e1208747058dcd01d6383c2a4827b07a603846d6873f0e921d2c39b8d850226376408785cb28813616075827b07c236ea10ed4e51b4e0384007821d22d60f0c6d5421da9ca013c8fa8c4b29fe3c24007805d00c2017c13d8d85078637c46f192651bda0f4c2a484052b7a21e4005821c9b0b539400783c31b95013e6d380eb01da003c6f7804f1c19312e6d380ed1c6e36146d380eb01c236b4a508c4b02ee11143e3873f0e92159c2c44d85809e312e0078df88f8f369c0078c4b0f8e179c2f08df298971cfc3a485611b4e003c6258d851b1636346c48dcb0bca374a6c6cdf10bca38f26c5c27b07c21aac34d84a70bca37e26c4c0eb01c2003c13d85f90bf636246d58de51bda47d48b5854924ca32fc1f48d2c9b1317947224d859b4e1f1e07580e101da003c3e34c4b9b4e03ac07080ed001e3c243e3cdef1b5e38ac70645cb958e47c2107c1772751013e1e194e4801f018413d80e901c6380c6d98d9b1b0a47d48b58da31b2652846cc83d30c46003c6c5804f1b1a043c107840509a2540a107d4a10a9a3662027c27b294236641e981131b121534add88ee801f03a46d98e031b3647d46d180e31b0a45ac6c994a11b32188c02780471afa003a027c27b0bf217ec01d804f15a1) (ReplayFast.packedGroup 6 0x106c2b34a438af61dc44ae8151002e00ec01e8797224a106c2fd93e9045e4d3c31e83550e760c741b09871148645242d683b7315a0f2cb4e82ef05ae1adc1db8a6b14a629641d3812f17f228fa535c997136a26bc378914e94b300e452980b3074e04bcb9a4a538076254c4c0898513120e6c6b54a43a7d21a7c359861f28420c2c340497d9b46021c39a895d2aee55e406d90bb12fa12940cd497d8e6a036c85d82d51b46021c4ae95772af2294c5218a59322a0ff44be9149033525f606d90bb02a2072401e9209244e05f48c2870112ba16d42de87972ce6148c3678751061663341b687b105d20b8c6bc942d0732097c10b831d12fa2a8c53580b313be5c1c5184a6b931e29ac4d64aa3807200dc0f7497d92fa254c535d88b23b20e1252cc46b0335290e06d87010a2e156c0cd42d58e6a1dc46d1808712ba054401b803d2aee55e416a80db301a5edc8c290bb148619ec529836d06b21cec52bc7710f15294e2c896730335290e01d803d0dae373216ac73502a2368c0438017007600f416a86d72fea186c39d997d2c6a45f216ad5792aee368c043873505aa28a42b4877102a2005c521966d0af61a049f4841b0ace20f43a68217226e0d8452c85cf14a6295c9588a5c94b32a7c5548aa3155e18fc9624a439452054400b8591149e106c5214a4fa7d208bc3c3835494871dc40a885670e9a51da449c5c30b9e293a16aca290ee225740a88017007a1bec36888931486164491b841b0ace20f439c87450e9a1d2489b8787325601a438c82d50f5e1224a594a43a47a178cb1d4a298ee205442b0981d0e9a4d3a449d125337e59cc20d92370b211cd66d18087006e00f4449873514862964514980d1457378c01b803d301a171c2e88a4b337e293a514c5c70b9a17445158a29329e288a52ccda3010e224c39a8a43002e296451885cd0ba228a45118b3301b610749f4822f0c7a5974171825f04da09dc177899314ca277a52ccda3010e224c39a8a43002e29acb378de30cf62ad46dd85d114ae18fc52c4dbb806e00f42e385d11496293c52b8a5908ca16ac37584a70db61b7c53089972d16453c1448eac956b17445294a6b9b46021c00b80db08c25edc576858927d208bc31e86812cba0b8c12f826d04ee0bbc99e8a7914d6171c55a4a798b8e2682535c20314ca5a2c50e4a43802e28945398a4327d208bcb37863d2cba036c12f826d04ee0b8c4cc89eb05de29969a0839b1e61290e6c18a8114e6005c20e8a790dd619ec31f8a4308c22bb2521cd83150200dc01e8de3148629942e4846514d616acbe884a713d61b6c36f8a91133265ac25a90589b0700dc01e980d1bc6290c53285c9337e29aa39ac8931b46021c01d803d1b5a360c5128a910dae5fd430d87530c7a1634544873514f219fc37592272e4242344cc47359b5a2a4436b97f50ea62a2439a85f9002e08bcb37974901b65edca1282e3331e26641de83a9206d360e6d180871b5a224c00b85c70b9a17446c186ff045e59bcafd965d01b616346ab86a104ee5c0417197f513be28fc51d9749073e15b41de90369b07005c01d803d1b0636ec3a9861f0d3e1b5c5768a229b7700ec01e8d570cfe374c30d86d71445360e01e86cd24125fd46ab87391ba6292c9028a229127368c043801708e6360c6d68dd91b76036c235977516662bb41fe93e9045e57ec32b863d2cba0b8c28b825f0d4209b417797f503ca5d240e48361027237b46f7889315ed37be9418893123a26144d9883107565c326f6ca91306a2a026ddcdad002e00ec01e966f1bda290c5488a790de236ec54092270d9a48244cc97f50c3637bc5444dbb9b5a2a4436386f1007600f426c9283142624746dd8a889bdb005cb378dad0ba2295c6f68a609bdf18f4b90908c9bdb4a0c48d97c9063a613c18f89e49bb337646f18a650ba2292a6f1c5cd1bc537666d680db1bda299454885c314d6374c9f4822f0cae18f41718dd9150137b606d8dad0b8e173454c8ab31ba64fa411786570c7a0b8c5548dd985de60d26e9c0db002e00ec01e841d15da48e434f8dcdafea186c3a9867e9b07368c04380171b9a10746ec8dd30e02036cc8a962305d211341778ded0b8e173454c8a9f154648e43758d83155137b626584d514ca29cc53c85c307d21b0ca328a6b0c7e48e45404dd39bb2368c0438dd314ca378e2e78a429bb3368c0438dcd002e10745998dd3148629cc53c844f07d21b0c6ec92271332378c9a888c52101378e12f82632f7627aa6ecca7914e6290c239803d0a2219ec54084d92095374e6d180871b9a005c20e803d0ba2146c52b8a5307d2374c52c867b0c7e41142a292889ba7174452983e9244e265c01d803d04063f2a6e6c473002e1dbc9f486ff0cf208bcb3784c501b659748c382e304be09dc38b94032c8a638446581e506da05f439d831d0e9a43543c683990ad217842d08dcd14ca5cac4f54dcd8b9a1d8c28d976d153d372e95b8ae29b771d4c46494910c3936cecc7994c815700dc01e80aa9b630fa48404daf8d7645d26d6c755323936ae02580490e9a1d041af4da38096011c02482e306aa0f0c0e44d9b8e02588c1764d9987a6019c43d93cf0801365e07c986c9b2703ec6c94d95849e10f4317867a87eb10dc1fa4d91831a0cc4b5146318982364406e863108ce027c35a4d93887213042884d9181f6)))) (q (q (ReplayFast.packedGroup 6 0x453a009c2fd08ee1d5c00b803b007a26dc4c586df0026273c7068aa30c36276431e875b2bce246c45f89f8802711dc17e801713161b7c4db87570d761b9401b803b007a579c48e88c9002663fc38684d505de5e8c2514013802e1d5c32489d90ed618fc4e9863d136e579c48a8ae11236226c48e88c908ee0bf44c586df0d761b9401b8013002200ec01e807900ea0bbc38784d5263a128c31a971708ca3e6c1e0819b230101d618f839f0dbe005c03a8073006e00ec03b80790572097ca768385025e060c0be88bd138a180ca399297137d0bf623b87570d761b9400b802d050226e449889b70746098cc3b891d1236481c41888c9109222fc18f89bb05ee0be451889cf05fa080c9a0864b068244541a24a31802e11dc00a803b007a1b5c70697c10c36276431e875b13f3664c57189be9377005c01d803d0e1a499c31e9787139d26e623b87570d761b9401d803d11820bc48469669123a280446486d72d26186a47ec037007609c41d794ba88ef1d5c47e89b90e0a005c039803900ee11dc8af8993063638bcb1c44778eae23f44dc9283123a232441886bb0dca1c1400b8073007a01dc4dd915f0636251c13082f107521c3c14a847708f6381c47049bb8eae26e4941891d106204bcc4d875711fa4a0c48d889b13761c144ae915f002e01cc03b831b134226640f2971d243626ca4e4d667313526e600b89b911fa27248af8ef31316378c4e749c991fa0ca400b89b92506276448d889b0f3601d40398039006e01dc03c915f131653b4059812f1cd25c742dd9487137d23f64dd87570e0a005c03a8073002a01dc03c88fd137227244db92831236245444d8849115e0c7c0f289f913b253b409783432e8a5c741b089c5137e148c0a88cab06aa669c11849f9802e01d40398039007a01dc03c836d079a0c6c55194ed3146273a47ec7570d76258451889bb0eae1aec3728039006e27e4941891d1192079447e89eb0a3628ec90d895305de04bc969870f08f639aa51dd2831236226c50b988f12a523f60f29283123622fc8c0817d223a27ccb3a88fd0eb6285a518c7570d7628ea4ddc7570d76005c4dd8a31137228ee4b089de94631d5c03980790e0a175428b879b002e01d403b8a310b7a28eca764a318eae26ec03980790e0a175428b879b146216f44a98a3b825e368a518c75714571aec4b04a25924e28463e691269377005c2e389bb12ba26fa4ddc7570b8e1aec37282d1144a4a0c271891d11921c3c8af82f1133125861cf88d692b31bdc508483984e254b23abc79b007200ec01e8e870eae482403486d1107228c47308ca712b120e63ab879b00d21b4c01e920900720db44b089a510720fa479f833d203125863ab803d2412378c6f74757802e26ec4b0875b0ec61d844ec8a8915ce1d5c51d9283122a2b847568a1722be26cc6f18ad914471b3474247578bf6005c4ec879b006e00f4368980d1d0a29743ab85cf155e62fc77e49bb806e00f4493885b0f9a4a0c511980d1375288e00b89b91d5a42344ef915f132526ee49387cd006e00ec01e86d10f420e6492a908b11ca1acc2518503211a355c2e4899692c325844dd8f31077201d401c8037007a01e4511980d1476277c8af895d132638bc2c68a25211a146c2b6891b1b864bba511cf27144627944ae8a2b1b053c9e00b80730ba217246ab81e5305205446c18a249377005c01b803d137260344dd85cf0b923c9c4e24f31802e00dc01e98430f7e26e4378980d1375258600b803912c2610c4a58ded825e3cea4b0cf3107724a0c48d88bf08e61e6c00b803912c216ec6f689673056254a6f6c075007200f403c858d30a1258600b807500e6004403c88fd0b1a25842e885c71aae07942f884f901ba27940ca81c692c327ac4b0915f1bda266247ec01700ea01cc00a807700f2259c0a885232ce6285c47e85910efa32acc8b83612d653cc69418915115e246c424889b002e01d4039801500ee01e44ec894b025e5c744df896702a226dcba2831f138a0d0cb3983610b220d54655991704613c9ecdf8d569dfb285c49189849d0f3a1c48a8ae1002e27547568a0f00c62aa44b385cd15013bce00b8015007600f403b920b04621d4c32c861c9d5b0ee499f4e87802e275484689af22be283c49189809d0b00ec01e99189cc31b4436989929c7b0db43c84e2f825e25626f1c3e91bc538ae3a9861c9c2305441aa4e0f936a36b44d24e0d807600f436b861e9c171b943864a9195220b4450e4e038d9e650a6f9c277284137be4bb8ded807200dc0ff4aa3807600f45514de3a11a480c8404dd9876246226e9c2172491193e01e8add24122bca17ec64f117e098c3ad831f0406499cc4c90cf33360bf2539c95d14e53736059812f1cd136ee1f482031f8d368e01c8037007a39a4ba08f3c802f01d4039807700f2005a6cdc041253135e613b822f2cb92a66366861e894f2a642534d6b8bea479a5fcc2031d092ad61d381831d512a8e3a993009533118428a4a6b9cc23bf40cf8ef294b3058c7934a4b81b6366a521ca011b5a2872514c75d0c86463a4bec08b01c24f04066489381b61c0417482e30d6608bc5764735927e357216ac5f5116e20ac93340179b46021c00b95772af21cd40a882d512fa28a45218591149e106c8928893153217245254a4382a228a44ae81e503920714521819a94a7) (q (ReplayFast.packedGroup 6 0x263a0f7c077002201e40348dad0ee61a04055801303de290c146c3b92a7507be01d864904063ec2034c1ef00d2004400b8073007601dc146831b1f650a36009828d15ee07bc0088af301561bcc01b803b007a11e44718edf15ba24ac36c88c90c3618f438687110d7a13548af8a3f143a128c3ab9716851b01a401c803b051a0cdc78b428d815601cc008801700ee0a3418d847900262bcc5518add0d7207bc379876b22be287413286b1210a4ee48d6876110be23a4575930f0e1e1bf42568a6088f3004c3d34337867600561b68014851b07bc034803b1f6507be034801300222bcc05586f305de0bc44da971507320ebc4c48a1d0772099418f91ad108e64da034c01300222bcc055803900d20bbc17889b52e2a0ebc4c48a1d077237b2034c013015607bc4da806904ca0a32034c01300222bcc03481ef136a2a8c56e86b9007200f419b847911d2382c3018f3f067e0cf481583bd203111e605586f300260db48af8a1d077246b419c8014866f004c0088af300d207bc4da8aa315ba1ae405586f3007200ec01e8f232e2a66dc19f83af0e1a287447483b9235907be034801300222bcc05586f3002e01cc01b803d00ee0a0413086bf04060c6c56e8fff1d2a384c3a981ef1c1a23ac51f847911b901a60098039006e2bdc4728f231d2a01a44da828f1fea0cf419b8fee80d3004c57b97150eae01a2472c01300222bcc055801700e601dc18d88e511c62b72472c0730022005c03b831b0eb6004c57980ab007600f436c861b0c7a457c50e83b90d620ce49d148e3802650ec3d3c3b9051b457c50e41ef807600f4bfa861d0d6e5a4a034c3af143900460098039006e01a4008828d13121e9c14481ee8f4f0a34009864f13110a3600880690156004c01b802d051a0a2474d83b10406290c1dc8e9e851b01a4008802d0156098401b803b1d160a34299c03b1f820ec46d680ab0de6193c4bb89530a660ee418f91ad0d621d443ac924c8c9f00ec01c812f1e2d14ce05589532f722612016c037007649f2008c06900220e6c1d3895300d200441d38399015600dc01d802d002a162cb4b8533067e3ecc74583c31efe0574884880f0fe654c47a8834d1f4e0b340df8eca8a6700e401b803b1e2e0a3c735402d807200ec19c833b1e2d005601c803b1f760cfc795401181561c140098017002a00ec01e8077002200b43278add15ee1b34511875b0c3e08c4399873b0d6228741ab8337152252042e68ab2866f00e44c4812f077a3c8a016c0130022250c055806904c200e401b802d0076080c933882f115a42049a0842f066e3ecc78b8e8b077a0f047dd8d291efe057c12398fc866f00ec7e0401180d200e401d803d1b5a004417e8e211f823cdc8158203059f2b6419e83370eb614d4299939c802302ac379806904c236b400983b10022290c1dc9455063e217c9da883b0eb61d841678ad91ba62b42008c0ab0de601a413083b1006e00ec01e86c500221e9c10182d51d1611e47e54011802e00540088069050202ac37982610d9e0ec413f87950d8a00dc01d803d04060b547d98dff089a52cc25147a78156098437989df24ce0ee48d6882a80d300dc01d806911ca004c471898f00d21e9c8d0873b290226742e68cdf1331238e05588e311fa26cc18f875b276a0e744a348fd80d200dc01d88e48f4f00dc01d87a691c701a4009803700760bf43d3c8e513690bf636787510f6101a600982fd136a1b4c3d3806915ed1e9e009803700761d5c4718a1c8eaf1d6c1cc80ab0d630c7c9da42fd876a0bf21a0c59f03350bf6367839901561bcc1d8898f0772099418f9085276a217c3ad8761107626cc91989ac8157004c00b89db0156275436782fd1296005c1d386b113150bf600b803906820bf479b4341802e004c4ed87571316005c1a04757802e004c1da89da8d63005c1cc839d2a5a09c44db4477876a5c52055c0170026276c6d689cf0d721b943828039006e00ec03b807908ee262c1da82b505de18c44ec868101561d6c32488590c970ce43d346318ea24d1a23bc0170026276c1a0cdad139e00e401d8ca7129502ae00b801313b636b44e786b90e0a17d401c803b007a01dc03c89d90d021d6c32494490c0e3c547e488c50a660cd2009c01708ee004c47e80ab1316423448d88bf068228c44e74341807200ec1018f17002e0bf6097894a8157004c23b87570dca02ac178914f0c7a59a417e8341153e17345394341807600f4bc342fd81561d5c35d86e505e211dc0099127123a232438784d5006e00f423284a30d425eea055c477002623f417e899d068226642e88a790156265a1a0c95d00250bf623b801311fa005c2e689671331004e3ab86bb05fa004c1a08961131d0d0600984770eae1aec4b0834108ca11844f985cf13c90d063ab84770dca192c1cc83ff123a23241a086bb0026258450086df002e01cc01b803b007a128c26a870b0e1e18f4324863f05de285c0cc82b90ed617ec35886a912a618dc31a812f0c6224c416492d90e4e1ca49698603117924c601c803b007a3acc3018eb88c971b7c35d8037007600f415a971705de128c26a9607224d0d0623b8e0d0ea6004c17e87570d7625844c78a1708ee38343ab875b0d76004c4b086e506820e641ff8953123604bc44d88bf2e3a664c4f54341807a1b5c01d861b0c7a00dc15a807585de) (ReplayFast.packedGroup 6 0xbc0188ed30d121a1c77e8199030606d440288af15c2438277eced31dfa26ac75c8ae90d8a49c45674efd9d722ba4017803126f605f47794ed3805e00c47698ef3836a201c44d8edb8a3a5e32769c17d0306066475c8ae9005e00cc01883b1072242cc1c9831d1356097c766c34524860a5a75cceb913561b244bd83ad005e00cc3cf891d10620a5c13089d104c6066448f880b00625e740da47c7913621243e3978c9d7325ec8af8199006600c4759c31f1179365e36f879708ca16ac9c48d969d53457c0cc4e87805e00d4b8547c78e5e0d12306c033006a1832008c0110f8d3a1600891c487e300441f84d7d802235f2730c0112385397e008919e93cf00444f34a038022280a307c0110c1d2df60088b7c9acf00446b34a37802228da717c011332d38ae008990a9c430044cc14e0f8022654a706c01126091c8e0088722994b00446524e07802264ba702c011264d37de00897e49bdf00449df4de3802241ba6e9c0112d09370e008989e9b5b0044be74da380225b3a6cbc0112e71360e00891649abf00448ca4d298022438a66fc01123d92bde00891cc95e70044a3d4aeb80224702573c0112ac52b76008948c95b300448694ad5802251fa568c011299d2ace008943e955f004485b4aa980224e32551c01124e92a7e008928c952300449594a89802249da540c011236529e600891fc94e700448e948d180222342532c01123792986008917694bb00448b04a4380224562485c011121528fe00890ec8057004401540878022021a51dc01121ad28c62118d9894473a6c1448fc0941300445044a1d83be496250cc011088a46d250bc1590275283e3b49940936f1ba44db4073886201ca23cc16308f117a608785e8904b08e44124a018d8a357a4fcc79925f127ce1318a6493d70ef47af49e586122862496c5ff1259277e23099c8898b1c0426249db8d865dba4ecc39b1d512756211947893a70b646cb4235846a5732292c5252ead033607080cc939f0cb4bf549c5860a088c17149bf86260ebcb3e49bb8daa4caa4dcc26d2d8d26de35f966a850f1d7414349b58ec262424d9d4ef21ed0d0e18f8342935f1a7cc3449ad8eb64e8a4d2c5852861268635e9776933b0044224825923a52666aad85db2f250f661ec95b0932f11ec3e8400982aa042c2a680092a2d01ce2eb807293270e94923437f8f9a216c18f94370d120dfa4c7c41512ed262e02680490a46586a4c4d205295e1194b3692cf237210e421d90fd094217ac36f95ee930b41b4c064981a3c24cda4bbc011277e45f24b3c6632235257604a95a4844300441104953805e4f9a004c7ef10ea033c0048400929710ac01a80f102c61f5a4a3c02f01c21f2a4a1c47307a20fca1b7c36f275521a609d8869077524c603f807d0cfd248600887410f12580c12d92e891fb0d5499c835891cb036c38092bc91c71d6c3b08d52907352bcac247d181d24bea3d3c031005e396a0cbc011032e23d23abc3672b2604fa388c2c9058e3f92340ced31d9a0b1476d464f8d7e098417882928c973cdc0d48e9a8a67008c013819a88f3067c884447781f64f7a05ec6df04e602f415c433780664d8a01ec19f00790b560ad813c859f138c26c8c70856b1d9c0cc41ef90c246c43e889210b361a1c3d240ab8dba0ad415d81f3042101e60088087238209643c540778022041c86991c10f1501ce0b08547266e47fc4774069a53e5b1201ec02f01d255c201dc6b3094500e63248ce0806f04bc2b88f46805b1b3c38f40178d8a0b5200ac6f909f237da009c63d1c55004603480150c62004c1da86dd2a5a09c450b8011073a2612008c0ab00d200543188013076a1b74a968271142e0ee46d68ad90022121435c86a904be5c5417786f30d6242143ac876110be4c3c5734015802601a400880ab0de600dc00b89af13661ae43a88015005a0ec44c783b904ca1ac48d693b90ec61d84474844d133226b47878c9f0c7a2684c7f85c909aa4b944cb402d8ea200f43d8902b0db60fa44c94015805a004c00b89b306720052016c0170c9e251a00bc0ab0022005c034803704c21b14101802d0a65005e0398011002e01dc18d8013007200ec03c89b31f663c8c19e836d1fdd01e6055801100d200dc039801700ee0c6c01d8f68806f01cc00b8077063636b401c803700762b544d282f11f663c8c74a8479067a3fd47f783bf12ee06a47c2401380d2004c1d880790dba20e203cc1ef00d2004c1d88077002201e46d687730d021d6c05586f3002e01cc01d831b066e11dc4d282cf1f560e9c4bb42cf802601a405586f30eb601dc00880791b5a1dcc34083b103de01cc00b831b066e11dc4d28039007a11e478e8e05059e3fc223cc039006e0a3c19f8e5e88ef00ec35c86491f62216419c8ff2866f0cdc03441ef80d2004c0f78337a6c2004400b8967032a2a042e68aa883df01a41778477002602ac00b82f126c2259c0ca89990b9a2672009c077002201e40348dad0ee61a043ad80ab002600e401d833703de0bbc17884771c1e263c32483b90d624e8c19c833b1e290cde3ad80110156283c358839d130107be0348dad0eb602ac00981ef076a0cdc52186b1073a25da19bc077002201e40348dad0ee61a043ad80ab0de600e435c86490e1a216447688ad0c96181a0f7c0110156004c00b807300ee0c6c0f78e0f333a))) (q (q (ReplayFast.packedGroup 6 0x266c4f88aa70d7e098c14b853b105d077e0ef85f70f8e24cc4b289f1093e298c18f8759126b4ddc28d976a926700bc01980350062147429e853b114220bc42785c1068a0c7c4f1898d327648ba0efc9f712da077c54b47c78ed2127c3e389f703be25b224fc033006a00c44cd89f1063e0d14425884d240e227c840853f093e2a723e3c035006600c428e853d114217044278345063e278cb27997880b7016ca31802f006a3aa2346d2032495182e7ea8fcd0c463e9a304c43f0a2114ee01980310f8d127e2b492688907246c3cf43758d8e3a1c8aa879e83bf00bc01881831de5016e35c860880b3077c0f1808680ab127c2e5860b0906015456d868d151e0164b26863d0ce2174452f894114f215a4573805b00eb239c1fe969080b700d401888d3113214fa02cc5cb0c16015424f848331b62b6a02bc1e5256a015c2f84055893e120c01a827b005e00c41ba853b0ea624cc49a805500b219c402d893b154e1e5c1b6876b0f1a079490d858514f2444c07f81331cd5016e2e5863d03ca1bac03a921a80b3127c241964d0a75015e27a8a3a80ab127c24183750a7624cc34689350ea617542e68a7f03ca3c3c02a805700b6016401980350c7a25144bd8003102a07647cc86131efd25ee0198035208e184c7e649458d76172c375876100aa015c02d803507fa41b43128f9911a623540ec888111da20544bd98ab31fd24f631e8624926724f4510894512661e224a2c6c7006a15a42bd8a4125ee226c0f2891b0f3e0e6486a493d806224f452485ab03ca17b49be8f4a927b1b5c49987530b9a29042bd876903ca1e3430b85f10a0a28ea49cc7cd250524d6334954a8a7724e429d87898ed60db43c6873b0f22079490d91d715b217c229dc36d127200cc01a80310ad216142c1857b14e2146c29d889d03ca486c41883c9153e2a045328399139a268c3278ad286eb127c24183750ba2173c538967515390dd624f85d10d1a0dd42c18585126a1d4c255802f00620db4787867114f207a41e68a9f325203fc8658e6a8d0f18f478743758d1a24d43b587530f1a1e241b983750cde021c54886868d1b15ec3b4875323b51a1e01a827b005e00c42f881011cd636a488392a8893f120c2e58ad7093e2a1c49e860b15ea1a1c44d891b250628e4b368aad0b9e449c52d801109091a1e54385d500ae016c76d8aad2cda28e4363928332ae24742bb8885114e3a1c45d85d2893f127c2e88a5a893f127c2e68aac893f172c3058af509062b5c3438a3909de1b5c2a0849f20da5cfcbe889d71306248c50a4687928a226ccdd44838b961a1c361860d119a227c4a286c30c1a233444f8887118a228c2ea802f006a120c23f8e870d1a015402b805b00b200d401899570a7a15dc39388ab10ee000c274863f0c4925ee017803526b5251601a8031252d1f3e10b88ca8d0f172c30586870f9e28f44a28a8f0af60db40a88f90928b25142e68ab0928b59b454781e525ce174452f490f8f0e0f3a419c36d078d1f3e019803524c11a260198031073e2ae2343c5cb0c162bd4360860d115a246c92585cb0c162bd4360860d115a246c34389b122be28541d289828d0f182c8468af48c1700bc01980350c161a1c56b8689147216c48a9980507320ec44d89081142a1b14467826323391a26305868715ae1a2455685ad300a26c486d89828d131a1c3e78ad68d0f1d549649293268e16b451c88331559182e0198035006218c430586870d12243c4b2899b153a43641cc83b1219227c44248ab8921f182c34386890c621d44419c453005e00d476d889d112e221445784830d6e1b2c3d8894507625d144c64689ac0a00cc0188a27145e43641cc83b113ba0c7c34446878c62581434386c30d8a2642343c60b0c6200bc01986871066276c4cd48338d0e182c017803321b6276c4b247cf805e00cc4ed46878c1618c4b028957144e264434382fd146a18249428eda8d0f00c41d88ab513b9182e31896050ea200c42d692c91c06650c84a86b707320ec43e7860b13ba28bc3438a348f9f00cc01889a3131a0c7c6a1860c8c17182c018897f12a225d4343c63f063e2802305c6eb0bee00cc3058263210e20bc41588ad15c222dc227860d14a20c7cbac977e8c1300cc01a863f0c11182e86d89fe8b9700cc75c8ae90d0e2a844bd8833156e16b42e58ae50ea2581451990952592650c1cc8acf0dba1f3c4d545cb921e2b7c372875b0d0e2a8475c8ae910662adc2d6803525922b3c30585cb2885243e3438aa11d722ba44198ab70b5a00cc01a80310d9e1ebc96490531e963f4caa195412a7120ce487868715423ae4574883319fa28ca487c5c714ed20ce3438aa110662b942e48a550eb611cc2ea8eb915d200d401780331da6227444f9207110a243c9ae847f231e2b3c26a84e30c7a1d5436a90a515be568c55d48339d722ba4017803513a22024419839905fa2b7c271847f110622b41cc8eb915d200cc9ae90d9159d274675c8ae9005e00cc01a9207110a11fc26a84e309ae2b7c52a86cf0df21c64334935d159d20ce4bd8eb915d200bc0198035006206dc0da817d0c6226ac864889b13a2421c419888708fe177429f49d19d722ba41318261033237644e84ed3806a00c4cc7853e9d53138c23f46878d0e25ea344c51d2f1a5dec1a246878d0e1a241d389aa8d131a1c1ce8ea88d0f) (ReplayFast.packedGroup 6 0x47ea54bc5c912ea18c43a885c71962170c65989bba24a0db47878a972b4626ea562c78d26e6187a55dc65932652ade3188bb70c622adc55cc5c917612ade2e391731766170c5dd841717692ad68f98dd0956305b447e4aadaaee55e40cd4aa7810a02042c44aa184c61b2c34b4a8987d2233444f853e904b07b441249758d9e25d43a8933d0ed60db4787924f154223f40248a88954311241b68d5d245a041457b817706aa012c5014a5f825e2ad252dc183158264324d4c6f90ab5269e1ce86b09347268c52d8bf10ea21dac4d38ba913520db499e8f0f151225fc95c839914be2f6454b8bcd0ec61ac45ce8a9d028a2a7c89c8588953b0d54527824f0cf52a5e89281511b2a0d5252fca5f0b862f8a52fc9a314b62fc464f8a5e95131dac1b692b90ea23c3c99e8975249e298c916921b11fa0c640a2807894c707740f08a0294b7269c3cd83b713460db43b58a5b14c61cec465835922022a22531cf0f1345296e4d1836d14c62fac583863d28c22a241aa821711fe296c4694a8993460db458389a717520e94865923e94c71e6c4d189a7175226a453183b9173a0db411793e906aa199433383b7028a2a7c04381e10789298e58389a71752268c1b68a6312462e72531cb07134e2ea41d2879b045e4fa41aa9461076e432c7de900f067a3cb24d1c9a71752298c5f88bef15122f8c0f289a29513269c5d48a6317e22fbc5448a9694c7298c5f74a978b8e2f32548cf4b26fa419a531ca63160e2a445ec812f307e1692548c9a717521d6c3ba8b0694c71d6c4d38ba9160e298c2d6877517b1298e3ad89a717522c1c5318bed073a1ac45ce98cd0c7a1d6c4d38ba9160e0e743588b9d17c626a4097918f0b92241c5e388992e3a28245e64a6397c6170c5ec85af1772138c35e85c9050e171c5e38beb082e2f3252dc7cd2619269e4d482d1179a173452d49a38eb6268c4d3839f0d621e845ce891d1236232445f989915222fb499686e514c61dec8a798ff0ef20d8c07982fb08624ab2548c75b1352637c1b0836906d61decb688cdf0c7a38ac5e64a898eb626a418f839f276a2e7450485c9178d29de1dc965880af1da42bd80570f1929c627c85f0870709941dc838294c718f432193e917d5297e2e68bcc94b7360c5ec4a558b5a4252528c63f2681150e3af88d5117e4cec31285430ef129260d58e82947b0ec42da987286630cc40c6839092ff25fc1e34a399192227251ac51d08a60fa49ae8a33119a175c443847c94670fa4943935c945f09841734a27a5e25cb4a1e4a21adea24aa50dc31f158928560419302941b3d8423d8e6c93ff39ac23d8f4493e32bb43598a61045259724f1c31f1ad514f629e921a932308bc4c849dd8dd61b9498d49db811a069c0c249d781d2067c2f442a182020a84aaf93e493a300bc07587dc939b07648ee8a1692af056c2bb91ff05a90dfe1cf837e882f148c20b474f8bf21d4c3a7494585a225124a8c3290ea22a2483c49458f761d8c3b08b63128a53e46f649458ec61d84194875b12a2255c4a249b18652255e3a890aa928b457c9058329234a0cbc1cb82310d42530c127824b2a7a251462a895705a230b45e796691a7126ae36c953c933705ccacf499381c25e4c06649918dfa4e3c20980db05da09e413a8def0056052c9a7498d8ece19643a9878a930f10e4260960c93072eb49a08ca092ff1d448fd878d133a0f224bac2fd0d9e25d24bdcb0d28aa2cda4bac7670cbe48541de91fa92db225c423812f0686516429c495785a234d24a8c2d11a6d25161688d2c92830ec48a9493baec65c6249ac183132524ce37c86cf0e31228606a81e10391224e0a8877106da1d4c89b88fd06aa1d3412782492da6159a426c2492f311f1e8eb90c301b237ba348d9cd1bdd1a3627e94f48d13428cac6460d844e198cc1c453da3ae299229dc4470a2d11b63b786fd2f4a11b220bd34322e2093c11684170ede1bf4bd28e210aba633c0a7816d14c20fc4269446da2e2105c0a8822d08da2a8c2b344c58ede127e37e97a527d219e411791850826224c06d965d098a133c13c8ad91bde475a06bc1510cf208bc37f934f082a37bc06b97c6868b02cc442883131e611fa148c1e103ba021a0dbc2f12db5016e0639349019100ce2e58055036e016c1d78035005e00cc018836d0ed60ca490594c306b2432c7898e5d1e1a126c2de405b8b9606dc1cc805b05220d144a8849f259614ec48d449f8d821aec4ff964f14190d162e581b700b60a441cc97df0d110a461cc802f006600c4564898714360c7c14881b5100e21241a2429182fa0a440c18a8f28e62ac2148c31f0bee1d9449a405b8b9606dc148849f0b7a016a24fcac913ee127c4b6405b8b9606dc1488691076e0e643e3853d00b618343468af08f8f00ccb2687c705623f4a3e3c02f006600d474486131d411a461db839906261b4c348964f0a791a4601780350d86183446688ad110e246c23f8e8724961354a038a5e8a7b25d429e89fe8c1b1b0c306453d95b6127ebb097dd0d110a460198031147a255c75989dc836f0e641d881b70c6200cc01a829113ba25444c6853b21910a46019803500620c7c1a2884d113e14fc0efc569267906de31887512502077c24f802f006600d4018851d0a7a14ec4508807105e213c1a2831f12a226340db8291039a1a4224fc02f0066)) (q (ReplayFast.packedGroup 6 0x80c562935d146a2b844668b71070a221c0be991b211e2d5a1c0c8b50baa18b43b486310ea21e5436a92c90c2e25442da8523267a0db4787892d0b0219c4b6b801d070101ae45a862d03ea1da441983b1073225d43a8806b164e2cd44aa884f153a2cc2427c6cb0ed21d4410183e926ba28d413d88cf115a2cb447a884f11da0c74997836123f622e631e945680d704bc45a806b0c5a07d441983b112ea18c43a8933d1e1e4df4a3088b921b602cc65084e3137739acb1f8f449173329c631406b8ed220cc1d887510daa185c4a8933d06da3c3c2c0806b147122d6316876910660ec43188751116a327c6b289fd153922d664f89ba901b02cc35f826308a65d140c188b51172221441891b109025c34383880c937707d4316876910660e644ba86310ea226ec4b98af1153a2d0418f82630ed21d445bb909904062b141f48ae1127a0e141b0817d23f6423ca30850d159e3f12578cb410c621d442da8b6b259214745bb909904060fa45198fc70ad22bc24ddc62d03ea1da441983990ea226ec2da92c9096a615c6634b998d0e28024ddc62d12ea18c43a889ba953b1b5430b8951267a0db47878581147319c41c0462d8db620cc1d886310ea21e5499e836d1e1e054489b857f0b0253941aa832d0656012c1278a5d0702021c117862d0cb2078435a921b04fe606ca5a499f8ea24cf41b68f0f02a215fc2c083551142224e025824f010d1c9e54f83cc8b834df4a6f878c891b4d2cc9b4381810e07843b4815124362a7c47e41f58c6207d44d189750ea23c3c64f863d091a2c2c58285c316064a041c0912f1186515a246c7510c6225d441983b103ea268c64f933d0ad23c3c31e848d063e1da41cc85c1113a481c464912f07024a0425a8bdd17ae1ae444985c931fe1d845e284d526422f6a2e0c12f0ea218c44ba8833076207d44d18c9f267a15a4787863d091a0c7c3b483990b820e0494084b50a721c9c449c57f06da4ed45cc8151153917061f4853e891b2bec5d3812f091a14e429f851d07d22e949408b9e891b2274903912f173e4a042e18ba483eb1da441983b112ea18c43a885f90daa4b244cf8afb175a04bc0fa85ad250223d41c08ba706564cf478797c10ad218f41f0853f1472515a0fac63110660ec44cf92c9174a07d464f85b5091a2e9a0fac6310daa1da43a887952f82187c0f881f50e9e1da499e836d0aa60d6a246c491091a17045d0918725ca224a4cfd2c90daa1da430b88330c621d443ca831f17624a0499e836d1e1e15a42c0898d0ce22ed449697c107c2124424d899f16062c2428e85f70a6e225c3b08828933f0db43b48399096a267c04389e502a223f25dac74d0aa60d6225ac31f0a3a060ca79896c870312d41c04bb1a5921b5431887510f2a2ec4291892d315e5f025d8cc9f0b692ea6815980920652e761fa985f07f52e563b391fa960f146cbb5929680af25e42e785cd16a6015c5b04af5af0a537c09b876719512bc610a946106e61e42574c5cd17952b960dd83ca95bf13ec27a808695b717342e78b4c95af2d742e88b4e95a7138c26b8b56959f2dec5a084d916a12b262f18588906b0c7c41a493da65e48a484048338ea220cc78748518736268a147c28f0c06268a419c8330ea21ec434c90d912ea0964428867b0ece5e9449e4851906618c44ba8851157701fc042831a9573151c4ab4ab79ede3ddc3848f7c954306e42d44a9781b624fa4d8c3a115412656147897c92ff176c2ec906090a343644ba8751267a1dac1b68f0f257225fc0248a9c906b0e0425a89750ea23c3c77687510b6a1ebc35b8835199a336452f8b46906b18f43b5826307361dcc4ca820313e649349a08a0124560bdc17c8ae1119e057c1c2883506ce0a5caec8850932b33242e18cd0927b0db44bf42b58d7e080c9268a51056912d654b8631132a1d4499e8f0f08920ee45ca84b501b628248618588896b18c455c8bb6870318c44ba84b5124e216c49e9455177a265449592070ea21dac1b68f0f0c7a0e044d186b90c0e25fc3a88f0f267a11241b6863112ea515418f8399320e2e5454e90cb1e760cf480b438186da1dac25a892710b624f4a2a831f20e218c43a890d9259226341cc85b507022bf44b6851b02fa66ac5d9493d896a24a444d893d0e5e26c499e8569215e2c9a54bc631152d24f6318893d152f26c45cf493d896a24a4424889b1256481c3a8933d1e1e26c42b4863d2682318c36a90d9073224f4593495186da263249ec12f326e4d2c29f44b5896a2adc4ba8631127a0c7c1cd945515c2254466a86bf152e45cc6694a978ea21d9c37e92a5157633424a8c9750ea2254454b85c319992b1636292a495771d9c55d4a97a8aa2b841cd831f0d7e45148b985c30eb2332c952836d131a33224a8d45515c20e6c18f89750c621d444a886bf0b8e45148b987270eb24a9454b896d16892a5e20b86fd157632f24a8d45510ba212444d8b4707360c7c3a8812f068664dc9bb836103f6080c6608cd90ed21b54562493d896a24f44a889b10b8e31748b98a2d882e06624a8c93d1362170c62f493d8ea242b463044b5952e32d451685d119761da425a895118c112d654b8cb5156e174465d876912ea335437386bf0ea20c7c1cd826328aa217c42e8ae1235e21249528cd10bf22d042e78cc711ea4b5c66983430ec25d9c1b084b5127a) (ReplayFast.packedGroup 6 0x45440be8c0331c231ba19ac5cd00d5077e035851b00ae04bc44d81df0a7101ae03582cfac0a2bd2035c63110660ec41a4806b1746015c0978537073225d462e90db016632042fc86d525920cd412f826118020b3c63e85b526aa05f4c70836f8b9e31b2167cc5d0b5a5d4428682cf1e8a016c7534335869201ac41983b100ae18c45d18c5d21b6320496486d5016604bc29b839912ea1d441b78c7d0b5a31fc271833486df0d2441983b106da01ac02b86311746436c640898d033214dc35f812f0a3a114c3e789b486931d4402b836d06de1dac1a4878c86df1d44419839900d614dc02b8af525260dbc25a831f06da0dcc86d87d50ed61e3495c88090b5a4b2453a88df1855202653388df184d0dce3a88833073201ac29b805715ea4a4c1b784b5025e25d43ca8cb90b5a1ebc964869b0d3e280465e89d9174205f4b248372896b098c18f84b5101a17343ac8767197e17dc52d436f8ea22bd4949831f00ae04bc0358833073225d4318836f176612345e4851d096a5d144cf8759257512363a892930f2a16b4b4087af25920fe434d89a314022b0a1b7caf5063e015c097836d10660e6431887510a361d8c1b789a30daa4b244c685ad0b9a2f6c2fb8829160e211c246436f80ae0c7c3b1851b0bea20a43a8876b12d90d269be889e866b0d144dd8809026e4df49bc8a1512fd015e02b8af4856b0bbc1e640578a6e01ac41983b1073225d431887510f2a015c57d8b2b066a06642fb82b5063a4cf43b58f0f0b0618f493c85d116520d2433d88cf04460dba1a4c833076225541b6867114f217044fa42b58ec6146c3a88829118a173415a8b2d119a2cc219ac8330762015c0358b2b0ec6146c3a89293164e18c457d853706da1e542fd8767131a1e34bc2837316625ffc2fa820313060fa47868fb5066a231202bc751252614dc1b6806b0c620c7c02b8b0115fa146c3b1897916121d9c4c691fb134618f41a449798ec6146c2fb8829118a173458185ad2592659c4d140578ea24a4c03589790b5a015c59e8b418b9a2cfa02bc06b06da14dc3a8831f0d7e098c4bc85ad00ae2d7428e8453136a2d8c3b3898d0f1a47ec5dd8b6080af0db418f89790b5a146c02b85cd12d62dbcb91885d28aa4cf41dc85831681015e419836d0a6e1d4435f89790b5a1d8c28d83990ece26345ca805716d92eee2b4863d25112e66101926724464d724bcd2c904c614dc35f831f0ea24a4c035883307321b944bc8b61167a17d4101935d118a2b8445b8385089e114c0be8b4d2efe2d724bcc5370dca4b2435f831f0ea24a4c41983990a361d8c99e876b1e1e16145ca8b4312f22e642fb8b810cce29e40f485d116a62ed656f85ee9733098c8f3887d10ba1edcc9a838516a65e045b64b95863e2e625a0c8df02592bd699e836d0ed64ae4035858902da05dc4ba8081217a18c490d835506360b648614a01a6fa2bd24c1d34114a218f45ca819891bf161454f91388fab0ee43ea48cd8b5a4b2229bc8cd06da01ac4ba86310ea20c7c4c1853711be2f444d1876b0ec6146c4c6896d2df22fca46fc8cd0ea225d44c18537025e01ac41983990c624cf43b5937d096a227c6978d1d25924a042d68cc1217a02cc0648e6a913f04bc18f851b0ec62ed44b645379306233418f836d00d625d4318875116ca2e0c99e8f0f0a361d8c36a898d0ad218f45c485f710fa237c8d7889f11fe14dc10b83e127560cacbe04983919a0c7c0358833073225d431887510bea260c5858b650ed61b14952851b1681260e466831f00d620cc1cc89750c621d44787863d025e17d45008bd10a361d8c43e88df240e227c8979377177a58145f248cd86da01ac41983b112ea18c43a88b35190a2eb4787863d17762634650898321b62334633889f2c0a4ddc64c4bbba67a15a44ba8833076201ac64287630a362cd409781990bee471c3e7c31d0ea23c3c31e933d0ad214e444e91af0f9e23fa5dcc5ad0b492e662fa8b98976f3bd47b581a91ce52ed66e288289763318c5cf8ba1825e080c7894b9990524a925a0c76310512bc651a8ae995d22f5a562cb5f153b17345b54a399852173461a42e784c2138c1734a358b86171c5e449fd8bba3dda4cfc1832ca2634a467cb11166a2bec6708b30916b5a4470348878346067c77f417b83ba05ea41ac0f9010d1a1ece6819a8c5b3e2480f85dd2039185e30994608b8303dc07c83cc87030124025835483eb52c40e581c501ee021a035c8b50baa18b40fa876910660e644ba875100d60e0484c861706e6170441a84e30d0e1434443820307d23f12443c8b50c5a1d44419839903ea01ac1c086170ed20dcc2e088350d0e213e2e48b528d0f1da484c831f04c6213c847817d070a217c464868728ad213e2ea85b51b76170c5b648358b821da41c083730c2e01ac18f81f504c622d42ea862d10660e644ba87511686080c5628ae1070a05f4427908f1069213e2ea850d1676137c7e745c18ed20e041b981f50c2e22d431686310ea204bc2e080b309c6213c3c6937d1375213e05994df13750dce318821528c20dcc8fd45c18ea21da431688b503ea17041c085c9194e267c65b461790660e6445a862d12ea01ac18f81f50ea20e0430b812f109e2e6466c484f8ea220cc1cc806b116a18b44ba81f50702185c86d899f0b92341a30bc31f04c61da45a38b830d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b0a4bcd23112f23c1477c4eef9cda06a47774c618d761af45a54bd997b231820d6c1ad035639aa7b5c5e10a193da60ae81571ddd3d7e2178429208d3cae0ae81631e553d6e382850d0b653d467bd8f4b03463aba7a3c7050a1a3a2279eceb11f4a06a47a64f359dee06a47784f3181c603a472b4f2d9e5a0f22797c1a91d293cb6ca383cc9d4f3e7c75381a91e893a267d18eaf20c63a247a54f278e124132792c33d1fa53c863848eea9e3f06740d58f749e3b1b7c15186b49e2b1f8c3e846238c464032789c5b71dd92f660778bd89e23068c0d28e9a9e1b1b7c15d4f05835239da77fcf671ea61c247b046239fba188c8014c678dbe09bc15c4bef98ce2fba412c6811fa640847f488251ec916ce2d98eec9dfb4f0c7574efb81fe01e277bce951d621c247534ef580e201b42c74ef395a639848324ef19e463d343848f449ddb418c805870920d53b8e54083b69db70aacb714ed3b09a3e8a768c4450a2d3ace02b85bc91e323c47d147118cce021a340c7110d023acc7fb4ec59e4606747b74ec3a1d63e1275dc2d906a93ae623584610b6526ce250941508c211044d983d5099100ee350803a9d6b0cac0fb93aa9d273a4c7c14e559caa3aea749ce9303523c824fad489066227d2759c2cd1fb13aa6a6192d506ad3a861378a369d2309bc4854e8983522b4a73ac4412c3939a60428e689cdf01fc03d858c9cd302042c64d2f884a10cc80044a7894e1282669c2ad2469260e6698d2f1f5209047f648f19cea3bdc0cf8e68834f23c44c181a71cde3bc22efcd7518c61aec2ef4e878db252f241ac25910693a065bf839f165d39fe5c9839f166d39ee58984e316351c463888680857b1a6c35682bc9cf333441aa4e73853e0abc35a48238d32208a732ce731cca3c1247cc8f9266139ceb8481ad035639a2732d7051d0139863828e6095a71c145678ad309be2cea730d50d29c1397621d841e9cab06a472a4e5b84c65452728c1f3042539361aa94c31c75249635c8925290938ee1c094dd010d133653084cc9c571814c2d88c49c4305748cd4dd99c423764797833d1f7d38866ec833b06723c42701c7e52ba937b678f8feb067a3eba5e0c6bb0d7e2f02626cc4d134537ae35d92f307fd35d6acc96fb1ae937860b195889bb33edc792833f202119fe94a84490cfd36a60188035005e3992653cca71b51193638286770c99374653084c88c9b34bc3268fed19a734bc6694ca781de329a6d4cca701e603ac73f44a7888a129a6b9cdeb1bc2268a6b5c0f10082055cae595c29acb153408794408cff19fc33b82552ff5319e0778c6697df2fbc6334d4382ae38ec0e94bef81e62fba697c245047a090c49b8fb899b333647fe84232001336621784291ff5334e49b8cd294b7043cacb4937846624dc52d4cd3847e091c7d84cd18096092c0434a598a222962631cc630131193632a864d0c8e35ca41ac0471069265e7b78e95132e3ffa664c04b010d32f665e90650852415a65ec433084a417265bc0e101da3b4265aced527863a52654ced52aae400a653cca701d203c47484ca79cf203b47c04ca194c241da630cc611d86038473c4c9f808e03d40434c67a72e4e4c7684c638c8661f2630c0e901c639425fac4490b1d2fce35d92be894f129c28b4bf1a732492a5f7c0e51d892fb6249955c886f013421b808697d705740e94be38c9218fc5fa4bd981ca03ac7264bcd819e1fa49574bc7808a50325dec2c505923ad25ddc1010a2d2ec636c8ba18ea642925cfd20d061624fa5cac04100621f2c3f985890a8223ba583c43b0aaa05b42c7473d8e8e1cf41ac4af582ee567a561c7f32a6129ae2b383690c1d297602080f32531135e258955728462752153c0ed0f961f6c3f487e52b1a135c05b41118222507a062c2a70189296e52d8a5d048a08dc7ef4a5d94b63f5c11d8fec94b708e412382431fb5288e7f082371fdd28560b6860e9403091cbdf49f98a924f84268840693eb4c4401549f380c62072478c983035a23c24ecc3b53171267e33c966f259e00a4b53498d863e0e6c4f991932455069e0d281a71cb5260e73d8a6a92f3067c0ce8e6a801312dc0044975884a12bc004496d9daa12c48014955896612bc7714901847e090c7d948dfa4fa288a467c5c316b9227e21f8516910706fc54f82e290e3160c46f4847833654140154807900e4dc2419c6432935202673089f8900f103411680870c6e096c1ab47d582ea041411047cf9f162aa21f8c04707e1100e1e9886d10e24fbc201463183e60832309c10f0862663c4ab4537848e00c40af93ea8a2305840b281671df50b7614e82ad05b912d6080843f2b4112360838717088e14421b9c1f1221e012c221861322020a6c52e956e8693042ca81433582ee1622167c3e91345077e04097d880d70c7c097916d326d015e318897510660ec41b6853700ae0d24035851b059e077c57a833511061e543a885ad0f5e1a6c9648a0106e62ec4a308f0e86e704bc2d692c92d020fe43ca87510f5e1a6c5008f3d091a45441f48dcd120231ca19ac7950ea216b43d7869b2592280409788ad11360cd424685391b9a15a49ba963f0be50cd65cf898318c5077e167806b069220cc1d886310b8e077c2da92c91ac9077e29b82cf0692015c097883307620e643188335174a317c05981df100e20bc44181b53136) (q (ReplayFast.packedGroup 6 0xcc9be8ef111de1fcc40787f90062055c0778d851dfe01046fb9065093a56140e4449d893612745d090552b96090c11e90231faa0ac4a564df7848a1c245e387dd20ae10bc793849b2b4536160ab8ef71e0a44220e9c1d31afb203c40887f323aa55ac09e4d6f8066351e02b8bf1aca616da5f7cec30a822adc0cf8eff02ae043c2ac813c94b3043ca814a1389be2d6a507cf152211218e64e88631ad126660bc83cc931337bc1ac495381c607524a3c0f11331245e707908e90ab057452c46c18d822fc241bc0e923f10d0605283408d1b1be434647e382ae04fa0dbc6bf036d1f4e2d589888e8b00fc4a3472986d2361204fc09f1f7d1a963678f0a8d031be4c91420b8ce2082a2d9c0471af91496234852488ab1ca422a4077888a01da26ec26d3129119e0748952871f1b8c50943538eda37da1a5c34b141d0aceaaf8fcc807b58d42b34033806605e401e803306a6011c2bf8a3b01f60aca1a9c033077e3f92159c7871dd9081e0e496c1023200aa0e1c1511ec900f6b258591088a3bb2019d37d08ce081c0c58033007a351c01e8033040e15047698fa31e963dec77685b31e560434b2581d302da203cc688f64807b070c01e8705088a2eec245891727f90a8e022919a838700cc233803d040e062c38281c31a8e1c14103803d006613740e1c44527fa16440bb81c28067119c01e820703161c142bf85810ed21a9407e8033037a02541c78c9f2aa256141a982b305461a047898fc92dc2224c17295208d033e04260954d0e8a159a019c6a5007a119c103818b01fa16042bf877300663c4c449868120c63d2c810900b1ef63ba47be815f048639643f6885306cd00ce352803d040e16042bf87730e0a536c5dd8f81093212aca5881cb2a9e1554119962309ca43e401987e31e9640848058ee920b61f4c82946a5807a1a9442a857f0b02327c41b8eec90ab081c35284dd9da62fbc7d18f29101e1fa402890631e9640848058f2b10aa00c412184dd23351a962bf803d0e0a2eec24593fd0d4a245e26195511c8e391478e48559ef64e5477447e3808a00fc77047d382be0394518446790aa1e5401e80572ae60f340bb8591076a111422092eb21ca4dd4b7084670db61ad20e1cfc503851a9610397708b6703bc078900484bb025407a8c9f2a42554487482e104b9139635286af09a500f69be803c88f362743d2403d88f200f46b784a79a76355a01ec03d094e035402384791366081c0c5857f0b02021c02b88370b65129e23c803d095615042658555122d00f623c82070316129c3e9803d1eb6592c0bb8f46807b1284220859102ee05b46ab8fa320c640848058eaf1ef63d94272824300791f4e23c82070fa61f8a41bc2551e491f4e2c0857f0fa611e410384a1079a06f41a981f48fa711e410387e308f2081c23990631dd23abc7a887d2894f11e438292c900ae129a3f1d0631ea22b4a253d8011dd911e61038705088a11e4a5883cd02ee04142c880871da21da43f181bd01b213041a98567094e1ce43a68aa30d421e2c449825503f11f8e10384790e0a0f340828ed108e612ac7a88efc86a71da441b878b0ce20f641a944798e0a3fec7f9850d08e62f647bd8fa31e96408475795b30fc611e27fed2e12b46159a7fdc4451fef041428a4ff18882576a103c20703760f32412d8131fc1081e4129879040e2af41e64207904a424c38298790a1a063ca5c82070e0a14347448d6f82ee592c7764207a2921acc34f98630a4615fc2c0898b3286374c1db82b9040e43040434825a9722094ab98d6f012e43a47924d6f904a55cc6b78ff102ee1644038808519493fc64128d6f03923f160a38555180e16421a9c3530acd35be38288251f8a4b24c008d6f1dd93f16a5c85411f8a12ac1e681b9122d3f1641287051ade0f346a3c1772c963c4a412cff1104a486c0dc84ab2972150448bceaf1e963ba47b2868911dd20de3b4873920e6159a412c91700ae351c2c0857f0ee652e490d81e11e26224c41288371f8932d6a028cb49a8f1c148f58d469fe703ec6a349838d561a8c2674937926e260a7f8c389226d3fb63cc93289e532fac0e981631e5100060009502819b03344774feb8c8a1f6a7f4c8ef0fe6203c5f540cd8fea1fe48ea87ef30420bc40664fe582a207227f0cfe10b92170c5a74fe196a2173c5b54f27a0aa3c9c7ff4fdfa85207dc9ed4fdb81de3f624d9d71127f21a744d94fd984863782746c2c71d193f5e76493c31d0534be69788169fa7401c7e7c4af20053c967a58f2520413f3678e90e49f931184af24fc786aa224c7874efd9dfa3ba27e2d0631e963ba482d900b1eca03944ba4607ae5a181a7dfc2df21fd3ef656d8ad69f7317445ae4fb7a73e47227dacfb10b9e17346764fb199f2174468f4fafa28a452c7054c978bfa17ec35586a3192d3eb634c86a105c93eae6f797e89f4f2dfc35d8fa6958b2b14467c5c7119d26ae3b186b08417082c4d54fa98d721afc4d14fa796362dfc4b08b2e921300840fb8908872742cc97583929f373e8c757819f1ef53e2e22494bd0ced3b1622490dc9cbb39744aa4c9b9d8a3e124aac95519353e0e1ce8c9c9f0311142f393fc9ec332f477290571ec2401c07280089efb039c0798ed49eef4f1c0e14c67840e319a5f1cbe313453cd607580ed200d32de0758cb68c97192c7c74f059e6a) (ReplayFast.packedGroup 6 0x2f8a027c033000e1cfc05e91ef088a4df438293ff1b3a09ec2fc85fb0e6e0e642b4834b032e392c6d38dfb085e013c2ef80671bf1013e6ea80411b8e013c13d80351ed206a48cd41978e0a47bc22293ff04f600d435186ab205216cca1984d308e63fec70a8e4b1b4e37e46e38051085e057415140bd8e0a00cc003965f0e6e1a6c2fd8f8b298e112473388930bf21a8c25494d927da1cfc3a58057080a16f42db8197076e02f4a698a42880b00cc003965f0e0a1cdc34d85fb1a8e3e2a201c33d1f650bde76e82c505923b3a003c2f7000e05dcb2584030f061e1c22481b903c23f1a201c00705ee05dc6b7964a86972fc40194349844e0d5219bc69d0d5e128a005cffd00150bde003921b1332592a005c7ab0f5a0ed4005861e84bb148c2da421b8126251a0e9c0fb1da104ae7978f22819b16a42388dc2801b3c1c7c4833d1efd002e96a88f4800f001c0058033088a16440bc95c10799002e0068007006655cc0958ef7019a01242a9855702da432c583981f0b223bc404285b50b7a4a5400581b9037a2a846528ab70d4e068c31a8ef280173bc477b802f1d86329c782815d0016355a095d3c703a616d2066c0331dfe01042a08ef70b7a1eac06695c1077e02142108441076a24dc94a821526fa3bc40aa88ef0ff21fcc4e894171bd9033677b8eff0a823b0c6538bef29723bc41a4803b8fe6203c5fb400b8bb6401c0059064801b054477f803b0066001cab980cd1d86570421d937d01ca0ed400640e5aaa257b40e5400d8a823bfc77888ef0ff205540188421077e126c02085b7001a51cc399876d03764b043268f611efa1f72066c033008215040ab937d1de200c447787f90fe6203c72c80ef1bee41942ed81d88077001c0198ef71dfe11cc2a080e52b8210ec220803b263a0334a5c81bb1de232dc4aa88ef1ec209743fc87090fde563476a40cd80662adca398f130f2a1eb49be86b51de2118406640e59dee3bfc2a08ec3194e2fbc0ab94b91de23c1405dcd7d17ed00362b385230b6d001e01987050afe1da42c08007001a4ffc0828ffb2c220efc24880570f1614942db89e11c5e423c6c1808718ce504a006c0331d6600cc003800d0aa602ea066c1a31fc102ee02b81b90439003600680070ed2159c39c8067877e1e2a006ceff0066001c006937d1de216042bf8541009a0554020803100ce401c8068ed509663df421988ef0ff21fbc3ee958d0466553c77b406782aa0104239803100ce039406688ef1dee1fe46fb849d20c9019e7908ee4801b015c0dd94730b6d001e2c087690afe00cc3828541000e154c2aa800d1d860bdc9be87051d864ffc239849101762f647ca87a71d063c1c7d28f851f3a3e647648245096e019c201812b1c0502ee76183f104661c147f984ab1f2a1e9c7418f071f4a3e147ce8f9901d6100c10d87e502be04ac7c480bb04a6358217bced10a1a03ec27285bd0ea20d3c8fd4067808a1f5c033886f10f60cda151c1a917ee63bc40882f72241086e0228a30801b1c14019800d000e15543b4821b1da2143407d84e5069647ec2de425d9d62417482a8eeb13aa022ca1180ce84371c142bf8033001a4ffc9be84911b5211cc00385550b02086c7918e9520063ffc66c815d035203a40228cb51fe60fc425582331b31086e9be84911b5215542c0821b1d623d3482e905502ba06a4022842331de08cc17982f707e225f4775421b81de12449be8da908e615542a08f5f048a097410d82a3008a1f2c3eb887310de0cdc1f5cea303523cfa19bc3d327de1012151cf4103523a9212ec55302ba3cac6e4825c8437091407782a30aaa154c3b98e31043609763c2834e843703bc7ec901a801b001c2aa80330ed24df42c0857f0a8200342da85bd0f2e0d2c8fd41d38186026c83a400b997a002a006ccbd1de205740188473001a126c2478f2703a6401c7e9900d200603c42ed84032e85074e23980ef03a6419482e85db095e4b7a0e9c473197a09143848e3920ae01146cc83d30f961f5c255895510e621bc12e8c9f080a5f0c129824d0c15003665e8ef102ba00c477b8ca71e0a003400590071fa6176c697400da0ca41742ed888e8017091438482a320ad001e019937d0afe1c142a080071d863d3c9ff8ee109221e9c0208e831e0e3e947c28f9902aa23bc12280eb19ad001e6c280330e0a3b8424a8491174215fc9ff937d0b021504723800702ae01047918e95201a3ffc47780e9085e1fe419b8b951f6608ec8868fdc800f12542488ba10afe4df42c0854101de055c239870527fe001c7588f4d0352074a003c0ef02ae010438293ff092236a423982451d823ba47358f3f085e1f643eb87cb104e475443787f3027a001c005800d017255241f5828105e23c5c31f910104363c6a774c157008223bc0d487f92b9e3a8a770ced101f60722760c0ef02ae1c149ff847309223b040e98e6a9d830914077815711de2e543f9842f101e44247514e47a6fa3da47368f5301d24df43828f671dde091472388152211391e01787ef178e3d74723850d130e12acac68ec09c8f1f9c0178473092202dc7ac80052b9d36169be8ef100623bfc0ab80410a8223bc3fc87f31b0a391c72cd007201a03c421987cb066e08ec7d98fdd0562530a723cd851dfe15049be8ef111de1fcc4078157194e3c140ea8e0f8bb6401a6c2ceff0a82))) (q (ReplayFast.packedGroup 6 0xc5c30789591461296e0cb805703c205dca588a031d11065e0cb84490669065e2c38af509fa065c6c1881d02ee296c1e08ab70376132c21d8588956f3a0402b821d1dd9296e0cb8be70b15065e2c38af514b60f04c528e810732015c27e81e11cb24ec46da8ac5103a2adc0c18a39032e352252dcaf509fa07841e38a5b037606e43948ca494b72bd474080570ee613f40f08aa7043a32940de8cbd14b539660dd8aa719492bd62c38e5915ea2f9e0dc8c4a95eb161c19a843b15ea39645f38e8c9d4717446384d019a4e17446804ea180ae3a22746cab503723a040c781931bee211a72cce590b0e3a26740821d0b462ad2740c7390e821e2a73ccdc32945296e81c8f732026296c7aa4e678f0611247e34e5f872e0eda72cc0570b0d395e3cb869f0d4e1194b774e558ae233b2729c3811311275e7d089d71ef1393e11c82431fb9391e0f993d29c730c4cc2a4299887a0a64449478fa0e64f143c74e318ae265ca631c08300f614524bfc97f1c6127f64fe8f6c92ff25fc6314e3192fe3e82335c66d0cd6021a717c43f25c1385621f961c9c0702340498e569bf7585c35a8eb5005537de19594a29bdb110c4494dd5858a08dca6a453b820e1c5c29d4cd98ab64ec426586fd0a5256bca1c4c638bae3e7a4ebcf6313ae3aaa62bcc5719b2318a6e4d08d221536761b695f49b0b151421385769afb2d7c2e88b509adf015c6ab4d2fa3c64e52633c86318cd33661d58c5699af335c1d683a5174d335e5f483a1193932f67408f83196f0eac7404cb5874a065a633c3c906da355a631c3a91609315e5f483a716fd312e3b595e897df3e9c5bd4be5863e169a2b5c56b16cd2f8e7db820314692f66a6186312cb9118e27b8462979b0ee48734bbd96720e6c5874bad89e613b451d41ab9f4606ac7a54ba1b1ce2cd25cac7332be12c1ec7383a717592b0e9f489f0957f1aec35f8b0e95574c1c5c8839f16692a8608093c694a701fcc964a4386561dac3a74a318ed623f2048c22f06a9023e048808f11c1289e6f7949493c31b8c51349d181c62f324d9c5710ad630c24cccac3101d262e21f843907bd25f638b83ce92ab0dac1b48086928f50ac04b9532911f17d418f96e721011f5e3cb846b1d421f5a283d0350bb23e32280c5070a02021a431cfa30bb2419a412c2450fb91f8e3cb91908fb331641dc8cae8faf1b4c8bc47a78d3e1a9c38f4709a89a49aa357c6ad0e96397c1cb409baaa2031cb1f809b099d1a7672a8ec68d231a4416282c91c9d1a467468e52858f2ef478c82c71d6d193637b855732fd170636485c08c6f32743608c948c171124222871c8bbf1b2418f85c184c6169a2d9c6f909a5155e22484450e41154e0a8822306a912a61b483cc894f35b45f28c9911823112091c6ab15a241d203cc05700f2048c2c0857f1316129c771407985a2015c2548079024616042bf85b714ca006400d89730336030409983c111e113f6023804d09951396116802a8953015c03c80071ada001c03c8d4516f632640c18abf024616042bf8a9f150231145f283b90d924942253d863032a2fc203cc2d100f10c360c1893a80f301e409185810afe0ef4183c38114c902ee183830d010d01e602b812300f2262c05d4079824616042bf80070732170c6ac8c8f0f4224545708aab153e2a0461d83b900f11276348835888c713f404344058da261221a5c68d0d3e487219bc4110d010b764318c488547298c90d41238b0215fc90d83bf03c2054489b873b1f8d02f63c383cc814305f42d340798b8651545ee406783f654f2005ccad0772315a003c00700161c141de83c11afe019c2fc85fb0e0a37e49358e370bb6318a033c7051afe048a019c6b910b1002e0338033000e0f0402b84a700ce015c3828007076a02f43ca87ad00f2274c16b80a10b6a002c2cf98c133550286033805700f2001c3d687950e0a0ed405e82d70142274c023846312ed002e2da80070e0a019c02b83b5017a0c14224964b1d8a590c0b6876d0015070e31b8a52832f1aec46b4067800e0f041de803300ce16f42a08fa32042418c69d80f102c6076440787f30fc6070a033c06708c2001c1e080330e0a4804b60918701b203044d985b70f2e44d405d80bd05ba449205ecabb03be164205dc57f0b023b8a033c007078200cc0338edb017605cc8658131038902ee2de8e8880f3001c1e08fe480cf001c1de83c100ce170403c81bf1d7660a203ccbf128e607147f090cb1da5019e01980670882001c1e081c7328e4c7425083370b6e1194669807880cf001c1e081c9000e01240b68a8100ce594c03cc195076d019e00383c1038e651c86585b71049013e35d960707fd00ce3828007088a4f34a0183c1009e00cc02b859101021e5423080788067013c0038033328e1c1422283c1280611cc2a080670102054c0b980bd30263d947a58eaf1f4603a405d40bd8e0a500c9e684610b6e1e5c03cc1070392130c06d8cd30635019e0038445009e0ef40838e78809f001c0b68445020e16440b68cd10092155c1de8c4b00f100ce019800707820712019d0cb000e05b40248a1904a200cc1de8f2480671c140038445279a0f04a018461092a00cc3ca83b500ae16440ef82d7038d00ce3828007088a4f3484785b6800f001c02793450e0a02f48f7844500664ffc2fc85fb0bfe015c1098e4b1ce2) (q (ReplayFast.packedGroup 6 0x31241dc9843124e216c65e981087cf1bdc3b786612c4e10e4af142dd85ba355a1f1c30b01b662944e290c308c50b7616e8075032e0d061b6922d0702298c3c842dd86822fd42fb82dc868301d40cb8d9d1aad0b764918c290ec60c7c0bf407580ea355a169c3ff123a246c8d788bf043908f61dc92c70705087632188e70a8a1de203ac36d00e905fe28d930b30f501d665e807502fe08746938d6d1932144c18f97c912364c3210ec381032e08746958c9d1ad23a2418f85f7047a445c3a187531196358c10b851b0c7e4f7447f423d8ba2341499980db076e430c4e2823d0cde0b4a11ece1f0cf628fc22384ca843b087431e86bb07fe247448d91af1192382cc7f82ef09aa6294733823d1a4a339425788e6847b174411e42d3953e021c0f083ca843b1b947448381032e445c3a194390ea6232ca51837107fe443410b82230452052c48e91af043a021c1698ab5030228dc6f185bd0682262c1f6844b07fa18a469285d119fd0b4e06d8ac30812328211ed88119fd08760f0830901a60f2c49f83b709ba4ccc05f8ab503fb16f451b407582fe065c16e87651d12307403a91170e861d4c46583ff042e247448d91af17ce07f428d8c7e83fb1aec5fa88d722ba310203ac3810ed618f40fe866f0ce223f40a28087043a31fc0cc83ff1bd6174448e84d518e246bc03a421d9d121aec46b8c291886449c2fb9875123a152cca841fd9d121aec1ff92d9123a246c8d788c91c1607f464a8c0532c206620fece8911ae30a46208c4311ce152c4f14181843a168a0bfc36d07020b4c0bf809127d219e40a286650cce28fc0f08d5e82ff05fc6938d2b18fe32d4614417f997a065c1b68ea1070208f41f3863d0cca199c253878f156231244e58c411736271c89384ab0dfa2e9ccd085f50d825a2c2e68c1d123a0f8c0fe8c05030205fc22f98f087cf08f4169819706da0e043a19439076e232c1b8821d18ce089c2d181e1156a021c2068f70847b065c1b68ea1188a1a7431e88a113f627dc64e8c95180a18dc60e86bb33425a2c28d83e7025e37ac8a7823d08f20bd42e8856e914326ac75a469d85a6065c1b683810e8650e446594a306e2087411682272196052c2d18ab51ee2298420684131c1a021c54081012b8e2bdc34e42d386da0b4c9f4866511050b4e1698e7d1a550b4e4508cd702fa065c1b68ea10702340437e82d30c7a199433384a7174f335c7d4878f180a31246208b9b3342098c2d38c15063a277c1b880868f1f1ba43c78c9d33622e9a3c7cfa90f1e2fa43b183b905e23eba3c7cfa919ae235a169c767032e3dc4752878f076e53e42db82d29a032ac46808cd71d39228665e876706da065c75083811d4612ac6228eb30c7a55847b88ea5045a089c20684131142322c4d58c34988b32644d58c449d673acc6028eb59892310428d86bb0bea1d8cc3a4eb38dd226ac4fd89f7193a325431b86bb21de146c1f38deb025e5a2c8a78479047a0bd42b7c56f2da93a96ab08f71045a104c6f14ea39562340474ec17d1d393a863b3875328b53a76733925f04ca1aec5f24883870202441178145110522862c9987107021bf43e380871502078445080d513be046410385b90266025c34e4197832e161a524c1af14913a4e6db8de89d1b3cdc7c7819d1ee93a263b187611a4939f663f89231851398e097847899ab49747c24c1d8dca4d5a603c3ff2ec233525dbc3a507fd2ac65588c2895eb055c0ec4ab18ba23072443cbb7110e39f40ce8e628f0316bcb4447038e921cfc57a4691b08642241c14259954e096232fc12b1f0906ae0d5903a85f7277c0434259a17a16243078c06832f065cb60869105f61e04224878704b21c0c185865f15622992381c2fb0f0e1a443c080570e06065c0b681c500f60f2412c96c11d125d7c18d83af055a0a7447e87c7188e1cf487c99710a653a260cb81c514720722733cea318fd37ee317954719051c0e17d84490b110bee3818691032e5b041b6876b05f637ec18b8a19156d37ee0cb870306da1dac17d93a90d22065c73381c71bf642cc4e9920a9bf71c0c0cb8e67038e036406d8691038a052c1b6876b05f604cc1e4805701823a046fd8bee9ccf1c0c0cb836d0ed60bec7338e8918950beeb60808105f5399e3b5836d0e06065c7338533093a3a2685e8aa7037e183c2654e678e060db4bba90bd154e399a381c36d0e0537ee10e88f08e073a8434881972d82015c381831307920edc6c18ab48e071c0c55a4a39813a28e2381c691032e5b0402b87971b06063c0c98ad11472430c9be83c91e5a3a0477183b7087611041568301108e2fbc01494270e0637ec2cf9812947303e40df8ebb01b91a461b686908d3b2b1451c8e9d1d260b2434e4e5982da1622348c19707991276b60849c85f705b4baf8e58858f0bec16381a90d21399e30784cb1ee206fc5184e5982da1f1c47e84131ee1381e220879708ca5794ca2859d24b637ba3b2cd270a26326462287650d612f9e5f38c7f192a066431f8ebe97cf2fd418f8be697eb248c6214be78bee1d848f34197832e161a57ac74b15a22b1a0cbc36d032d083e5cf889330a5065e107819692b3089cab0419782ee07840cb8959156e2fd422486751c0d2ade37c84fd14b62bbc391495992b2161a52dc69f0d4e1c624acc19703c205dc52d81bb0372399c0bb8721173e) (ReplayFast.packedGroup 6 0x164c37283e500aa15d202ec6bb0c86174c1ff40558ec217dc1d286bb11ae0ffc48e8915110a46bc464907132b245cc2e986430c8e191402a84550ae6146428f8521240a330c8a8918d2f5e23cc134826700ba1f14c5445d3923a23248d787612f5915d635d83a519da29145208643176e2fcc2e9994d2eaa247445d8575046e2324b2098fe87cb0e9435d88d719d234dc53e8c2d07fe247448d88851192212445f83e5197e48146d6874d0e8208a4b46835703f60d8470443e58eb6172c53d86bb089e13644d09151231a63fc24083e50caa02c4c4c94d48ecb346c2e78ce88ae74c2c5db454b8eca152c2e88d128a971d9463d801306ea1d9431c86e50ba2345468785730bee190c3b1854b0a8a23e2176c22905ca28e417648f9863e23e22b9c6430ec615cc31248838b9a324a3b2c3750f3e220c4d58764938f174467b49ab938e0e942e685d10ec633e41698cf491071e7c1ba888300c617440cc876318f20eac1694883910612142e887631a1617dc28d987b0ada605a441c5d10d761d8c441888d8bee146cc3a4883874a264468647d38b9a323a3cfc63900251d962e885cd19ed18e60f290d524365b043c485850b063b8a1bac0130eca0dd48df86390e8734742e78cea8c7318e434ec36f18f918e63a186bb074a235c1ed86e527d208bc31e869d0b9e18e468f469d8d760e9446b83db27d218f411786e519da18e63ad8bf30f3e0bbc48d81e530e23eb445f888d332a267a1edcc190b9e309a1bac3751a7a32243a18d3f0eb61dbc54a8cef03ca0f6c66286bd09b2269c8db8c330c7a61c4c7f869d17a90dd61ba8c85150a1d0c242892330f61d6c617891b27d219e4b3788bf0c7a10f401196950ef6370c1b0888286eb1d0c1ba8c87224e24548388edf123622fc424891d11921dbc3ad89ef18da1b9435d81e50c7231742d58dad0fa65f1411698028c73232444286e50d761364cb489a122a24634c7f8c8107c22e8c31e98712f2a30040fd83ab058664dc39697ae86eb1d0c3b781e52d820dd41edd2050b5636b43e9874d188e431c11683571a525d1c31c4375874a1aec46b8bb7122a2b8448d88bf123a232444281e52d8226ac1ed84d9134246341ba98ff07ca091431e93e9138230c4479875b31310f6e3b786e51822330c33c966f235251443ad969500460f6c12f975b121526ae5db891b117e247446492070d760e9446b86e519da3064658875b2e9e6654c3891a91356339a3b2c765002527262e88c6e91e71aec22784d9231a454424080b129a91d964798c7b11e61d0c2e887631a2a04bc1ce831f0eca59bc9f49871004e18f41db81351b7a33c24e3c5d10b9a31ba479c74311e526ae350899e91e723cc1d585d118ee264463c48f38ec607941d285cd11e6269c450966f30e2009c29983b7026a3a324c8c6bb127f146c097856d08f123ce0f296c111e6264424285d1074a1d8c49f851b025e15b433c987108f21f4c98a49918ede0794b6083a50d761b941ff88d7123a246c2e888c911362644b3793e90cf261c4a28802308de18f432d87d3121663fc063888309aa27944aa4991b11e308a479c3a511e612142e88d07063e17d44c5c12f318d24fe4d38c2091e71dbc3b186bb0dca0ffc46b891d1236174446488f32cde4fa433c969d28a2008c237843d1106242a479cc1f0a36278a450c5d118352236b3793e930e25a7404880230a66294c1db90cb21ca069a3c7c3c91dc60f323b2d3b518491d0e3b381e506da435490d8381076e0c441878a790f1a1e4439d866506ae475c6684731b01a41b43404691aeaa0b14b8145c18dfa5b62009cd6f0025065e1dc86908027004c562853d0b82004c39881970e862b149d8990509e222243408d570e721b44a54866927051d0e0098d7c832f004c2e08973032e2fbc6be8ac503022ccc4c88d570a5256bcaf045c180262d7c2e08195153917060be801316fe2cbc65b831f0e621704582473180262dfc5978cb70e861cc458d474393562d7a398d3331af91b061f092d28c6f1b4c13890cd21660c4c1d7863705751a7647991508cf74544442891d07fd19ce05781d88cdf0ec41c8873b234119862db980e8c532ad42db96a0802718a400946378b722af46334629832e0b746ab45a381ce22349ca435fad960d7a009cd6f002515be1d38ce088c719249a040759b562b72009c07508c6349c69586bb1aae0eac2b78bcb0a7a2ad42db8d1725a60f840098c291b2218a489e813519765b8c6e6401387fe247446488312cd2193c0db8d2303f6004a2b7c4631a560eac0978075219a16dc85983af3111118e03a837713e601d4231853d0b4601d4231853d0b6e15bc88586bb0b9a0ca454d8bd7186a2ad46ab851b25a659a4230837107c22acc9cf46298d761b9455a8af11b92118489e891d230e0bbcb7b45a380ea460c2d18ab50b9a036c89e8a9b21861cc42768a9e8b4716e457480c70b9a6644663456f98ae2ba42e68d491a8a30d466389c9180d14f60ca84dda962360a253d0370a8e3d5a231d15f00e9117eac2897880eb35bc03a444b8df22eac9a283b51c724ecc72387e2881326444f843ed8616357433c822f130e0b8a1a0c31f11650b763b5836d0f1a1e441c0873b0ce6298c29e407585ba31fc03a81971aae173464585d118e2593caf5997932e10b7603a819705ba34ac6ab83410ec6)))) (q (q (ReplayFast.packedGroup 6 0x32b427c94712d36328c86d8bae8f3f322463586bd03ca18e4657812f0ada5c74548889d10ba16ea396d8cb1492192a005c0550016004c312c4c50e591846757903b035e3d2a193c76b09ea13ec27c84c508d62ccc63a804d2d0228ec2f0878d0f221cec3a98d952755002e3cf817f0c4a004c0f2801300aa1e7c00586112121002e00980550f3e0c9c27a84fb2d8225541e684f907921f2486e817f0bc2223400583b90fb230cc629856d27f5223627a84fb2d8225541e684f907921f2486e84ef1db63e4c74f903f202e410c0b280e903b24664b1447c988d61e5c2fd86fd0f910c9e193817f0f3e1892443c1c52196221a3b2d701251e277c29843278026079402a801302fe1e7c19385f089fb35d4b7f445f8eca1322193c8bb111a13f410288bb064e071c9be845e864f39bc9e394b9227e0ee43ec8c33064e314a45dc46b09fa1bf43b792cd0ab613240a2817901b2104c51387c4916706e4a51488d8bc65dfcb4081bb1906132a440c6fd0ece5e943338059103f10343328f708f8b378c48546678ece199c4ac469d81b65b040e3869d039114c620689550a6118963128c330b9a30fa312c5730c491d0e3b189a68c4b34fc2e68d5a87af0f5c5ce417f80aa05fc10e801287cb13e40f285f109fa28745018ab685971a04cbc925728e255444c2421d89f207942f883e5060e39a410e8681244210ec6fd96b6843b0c1c27c81e50be239a4c7684fd0df216ec7f880150876014cb5b881f2a8e10720bfc17f043a018c312421d82fe004c31c86bb002601540f287c52d82066439682cb0f3a1d8435d891d122a08748d788c920e2321c600979708eb5c0c162914485970664372820507560b2c6438c010c8636bc3a18bf285971d841698c0b18d20ffc48e91af122a1b9435d8daf0a3604bc96984790a8a622c16282cb009e11d4afe47c587561f1242ec8c90a511f16009805503ca5b0435d83ff123a246c464889b0a521f1463e851d025e4b4c23c83e10ad2207c15485f109de16ea40fc76f06d61f1c62390c30a6211a41ef47c58b9a623c64845298dfa1dbcb60846b0a523a9431e98ff09aa13242ad8765881a14c406a89548c4b1f4c642421d8ec2247448d91af117e173410e8c9082ff0154009879f02fe1cb431283250f8a1212312c72d03ca0e9435d88d7224e189448e88c90eca30b4321994d31fe201e2b499088ecb1cb4893891b1136623c312472d83ca5b0406d87010e5a27148618adf0ab518961d286bb11ae30c43b18764893f1b8c32197970c4a085c1fe8a4a82ff004c02a879f0ede127c37e85fb074a07940bf832507fe1aec48d88d7109230c43ad83430eea0d8461383cd07921e5c23587c999a60eda3e2c923064e313a3b2c6bb111a31423a1c2c52ea91cb60f296c131c25d7c34ec533023227c2295c76318720b4c61e4529838a05149d885290a5505fe3b7849f03ca5b041d285cd02fe1214491851b0ada04bc34e8c3b040a305a34ec6c708f105fe2e687630ede127c1d286bb0dca0ffc46b891b113605fcc478c3c82ff11ac1d286bb0ede5b0418f854b08261f1c295817d02fd14ae37e876f2d824ec40e3874d0a56036406a88070055152e37e8f71099218f426a8dea8a63035406c876f082610343e38fab044e021a192c923185d05fe1d2817f0d26169a02ac05500260f94298801300aa0c948df45318026015419285310a961a742e6836e8d3b272463e459b8e561c9439688b30b35152e2a585cf0b9a306413283b91269152e192854b0ba215d66138d1f0ae71d6c4d3454b99f2338c60d875f134d14c60098055060f079416e836d243616142c1830686fb1734659432587ca0c94cd48639317614c4034854b19de30cc6628d39077217dc1ce831f210a217c42e8e1d10920df45ea454b8c7217440348d15064e343a192c3e5064914c60f298b088ab0ae41db4325864a079431c96c1316201a40cc85f7075611546368c0118ba2ffc22786c7250645d448e91af2f5e429c1658ba311fe0c4c31e913909521c84297c36b19bd115622a85d10d8e24fc63c44558ba2316a192c32507cb1bec0f298ad0616637cb6081e509520dac1db8cdf2d350c961928639124630c43ad8c190de226f44e083a503ca62c460886c722de4b6448e891b109201a461685f708aa38745cb837d862644e41b0936686eb1d6cc214325924618e40f298b10ba20e946118325181d0c9e2fb807b863e262a034c1e500d201ec0a2982880d31bdc3b797a50c1a01a2192c6c7127d01a69668cdf0be101562a58375002601548df8fe71a722a5469e8cef0c7201a435b86bf0d7a1ae45ea8cc51a6648146d682090e721d34137907f03f101a66448d3f152a01a4102cdad004248143a487410e7252bc2d581e5188e431c69485eb1cde381c2c640698c8617dc3788cc5089e1364c7f88ed11d623a445f888111ba41c43bc89a122e614bc1be933a80ab152c1ba80130c72015434e87650e861d8437585f7074a1aec46b805d19da29145208ce30c86060c28e806917e65d542b9845d08b608dc19283272f05017637585cf00ba347a02ac055190a31b40cc8c870dca1aec32185d3224d015602a8ceb1a6a121418f987b123a46bc90386f10ec2246c2fb8a8314fe0e9499d85190a3e14849028cc12f5e3874951826904ce1f2440f812f0a6222f494d820480ab) (q (ReplayFast.packedGroup 6 0x39bc03480dd1cb915ce5e4908d123a232402e8d1d2cd206dc68c863d2c9914be29e81e50de2130c986891d0ba22f2465c826101665ebc8c180c71b49130e1d790b307960f240c890f30622030c39644bd86da21c43c4412786ee460c8d280c702fa3a0c74f81b5077604a4093886510d2203c73681d9037e3cc2256c0130016457c29e8bc519c62934846891b1136623c097851b19f214e42b48788854b5a3411482a5217e0b8a1fcc63d036d0f6e1ff891520e2246c45f891d235e1aec239837719da29145208bc30dca3b7c3ad851d25a604bc23c9899085a0ca410083db07765a544338ce910da190c4ea88e684030ffc48e883105e20874327804f015e0804b6a43adadaa0f84cd6405d80ba0eac1d38be080bb0eb46908ce3179234741ff805d0d761b9c48e8d1b119212b41fc83da895b0ffc48e88c910621b9c35d82610c9e06dc178966903f618f43878d19095a1b5c470861b0e561b021d6c9c70ba20eb21fcc27723510eb667d899119f10df61d38bd483ff33bc1d68bc280d734845e483ad00d5069e3d2891d1062173c1ed8cb1312e2f0a035cd2119c62f2465c867b1a39002e009800b00aa01ac0d3837d03fe2e8c62e83f90d9e1be4c3298d905de13e405986cb03ca1894c7685f1180216b49be86f304c204bc1d38c7d2e1a361c2298e4887f332143728ba306fa317405980570c4a321c60082f1097a11d463e96eb0192114c6408da521b20e644db437d83ca4a820ffc01300aa1894009800b00aa01ac0d381e525420fe427c86cf0df263b42f898650b5a4df426181ff06f90fe60f292a100ae069c23a83f90fa6032402b837d098602cc3b18da50b9a3244601989b0a3615b4977882e8987173462f437d8b9a2e920d3c1e500ae4d1c1da92a10e661cec3aa8903266607948f4916907920f2c09b8a8106d20c4c27a85f108765cec2658f7101b256140d38919033501ae02a800b00d6004a186c2632e1a20ac4578ae1122501ee22989b10742166a035c06b03ca4a8403d84f90d9e1be46ae969b00ae19442e68bd31862330c1d086cb0c7101ee035807b00ae1944242407b80d6015c23a81e5254201ec2e686e500ae164c186877517a615cc661407b876a060c297839d1ee901ae25e837d00ae11d40f292a10986032403d84f90d9e35742f8806b26fa0ee489f407b80ae3474666848517ba02cc6d2807a8987015c23a81e525424ccc1da806b0a5e0ee45348886897b16b4bbf81e500ae4a842f6832715424f1c73785ea86fb0df402b83f91a3e1d6c4d38625184d0df602b847503ca4a841be98050bda0324193437d8e0a16941be81e52542015c23a80c90f2a63844bc937d219604d409b94df038e17c4012801f03be130c26084bd04fe0f3c6e7936a86fb1d8c1fc805708ea0794950817d2c6214cc29783990f5a1eacb6b81970c4a30f4609837d186d169602b847503ca4a849a383b50e6614bc0f28a69034e04d409b97e3004e1f1a297d4f9278e1cb223ace6f25690fe62d6846b2efe29b4c2c94f90d321b7404d81e530250dbe262869c864f604ca5c8f9a80ab01540058013064e0dbc009800b00aa1734193c47518fa16b4b408a6d0b4a4b241fc8c5d031e0c9c64044758ba231bc2d696810b4a29b496483f9031e316c6398327826a18ea10ec6bf05e2098414a405580160154009417f8c92249202ac05502fe087402b84750be61bc44ec832703061474bd5852f073a0d02297c75b061a62f4242432783ca3474533832688eb01540bf821d0b9a174467b8a4d0d9e6334c6f8d5d04b614ba193c6cf0616637c254852f1ab9087602a80570b5a079410e98c931bd05fe02a832700ae11d40f289d90ba2173c3728d1f179204bc131868b259205fc68c468b97921afc2d88cb9089e13640599151137621fc02d8da5116d11d6193805708ea17ce676865119c515ce1d0880c88eb04bc2e68cf900f615b46e2937d1c810df62b69832861b1c943ad8d1f198626c45e9405580aa0df418684750b9e01ae02b81e5187a30ec613875b00d616c494985030e661cec2f991d72dbd01ae18f839d0a3615b4609807b00d65db42fb81fb186e1a9461c447580ae308c3288c1a861b0df4345960522a60e641dc826508ea0c342b98fb088eb1a5c0c1865108e91a5e3a18ce28d170df40f2839d07721a2c34b85d10f3e05f40e39521110d1e7e1dc8265070624ec42f88611972202ccbd8d19025e1d540da934701662f2234bc3b904ca1a5c09790852e965c7234bcce32eca32c2345c0571f690df602b85ad03ca087415498610e661cec8eb4055864e0154345837d2c0a19442e68c308d1716c41dc904080ab0c9c02b805506fa173c2e68c1886fb22846134055873a0ee413286e500aa1af4c2e837c8c73060c229859b21bd015602a8183047a11d61dc82650b9a24ec676405580aa32e21bec68b06fa1af434b8a1b19c50df602a8cb0864f1c1410ec5ad03ca015c2f68a6d1415081613283b9277105fe324898c80ab17441be400b82fe002c64480550026081406d821d195a59fc441421d9912220c262819919122ccc1fe821d195e190c57192c311cd08761939774840b05fc005801300aa08746448a1f0c7217341028c92843b0874606879f033231ac6448763195a1af431c8caf0ada190c9628ae3121a2414464907108e91e7e63586fd0f3e) (ReplayFast.packedGroup 6 0x2aec27683cb037a329466c43218ed649e42c49117112613ccb4842fb86da0e0437e881f0cce277c148831b0795081e2ea8207320909663b582588547100c7f74259870223f414881450f1d090635c860684571be41898e390546089e023804d0b65087639c81e1066a2482053c0d9014d081e1b6876b032617542de99712d021d346238e53116606fc12c850684031b7c23587970dfa43e4bd2827304de1f120d9c6df0326063c23587970dfa43e41378a371bc616742098847092213220c6c5cd178504a603483b10015031e06380c92c7e3b6cc328023004201fc03e87210dee5b5c33e4127824e173c2e68cea824f33dc2e88d1c81bb004c034800b03ca015c1d889412dda389ca4184750e59026e37c955124ae026a057c56908f101a602e800b00260804009805d001614f406e8069015e34f42e68d58815f004c02e800b00d203748af853d024e04a40578793036504a6034812706520794b60876f23ae06340948207043a173469e421da2be3ea437281e52d820ca43b791d7031a18f410e875b044e243490388c90e1a1734626846317a9087662c8bfd0ade35ea103c1e52d82197432d8adf116a014c2f840af8f263f9c25585cd15262a3c69f8c3306fa2f5469c86bf04c20bc42fb86431c16216447688eb06c60d9446a88bf105a23744738779043a116c2138401015e57120d9cd211ab2356c61f8d5517c2190c1d381b7036623b439785428253457c29e8d211ab2356c61f8be10ec604a2100cd79040d07fe2c685f083670bc437486bf0ebe216438688ed11d65c8c41683330c9d04a619481e52d821dbc11391d7121a063446483f8824f457c29e81e52d8212f43c4921b0252482c2c1824b13a608c457384cb0052107206ec01300160174034853d22be09040ff848517f61d6c3d0891b117e089c103812701ba06ca0ffc01300160174120806903fe0eac1ff891b117e0bec1008207024d08068af83ab07fe246c45f81e52d821314115820085f7457c1d5853d1a3e1d6c113820701ba309a0ffc01300160174034824122be14f40ff85cd07560bec103c1e52d82081a120d15f23060ca4034853d03ca5b0412042fb81ba14aa034c53d03ca13e403498ed059616ea103cd9101b644f438089f1060a430c2348adf099d07fe02e800b0026081c0ff42958026017414a83e506320d2a14ac013001614f402e81e52d820ca48c1915f048312f43c483712436482c55d937d2982274c66898130482132c4b795dd336a16ea120c5e1064d08de26289c307b504a637e87672f4a207c19483710cce0bec37e87672f4a0ca444083710cce16ec5da412793ba0ddc1d5930d0b9a247448d8915119222fc838915f128a1efc09383bb185e26f461689c11862219435d9755329a190cbc49703046e37ac1b29640824f4c3448f880b123622fc48e83ab024e121469a8a7f15062f442fb86c904c2238422e845b0b2a166499d8323064204bcc4c87c1036a06c44078672824f4c3448e88c90d76049c34886bb261a246c44d891d119220c41d584ab0b962f3c53d82f12cd2626c0db864f043a1c3c6968cbf0c7a195432981fb01da1b5c1d6861a824f1aec986891f1016245469b8bd304c257f42cc812881bb277447180dd1236226c48e88c9024e090414a988f1a390a5632182d3036e2f22120c0dd123a232441884851a3e2f7c35d826105e259a4c4d82950e1e353c66780a909aa1b5cc0583e10a364b4a093c0dd1236226c48e88c9106212ac2e58d511aa62a945ed86bb04c20bc4b34989b052a4c5c0db81270e1e352c05480ed0482194c27786d7075a602a0d9cc3b0a56309a094c3ab0a3a04bc9698479036206d40b2842d01d2477a058c92f123e202c48e91af0dca06cc0d880b10252103416282f311fe19143e5440da29e013c3228647282d08ae3ad822684030eac2558c31150e2a2c5e986e5125e0bc48a7804f123a18f42198831313608040a9818c840f0794b608d9101b62394b54822b0322081c2098ca083ff004c35d805d001607fc3af879d123622fc113c1e52d821bf4194876f23ae063431e877b06c20d5c1ac8227045a18bc0a58adf1ba106363b791831ee255841ed840d044e06340a581f487b71dbc7b89561082613920ffc5cd0a7a0794b6086fd187a24bc48e883122be2f7cc4d8765199d069e37386432f59049e1ff8bf3123a190c4188ccb17b6625c61c405d824e01742c991be80d30794034412780ba173c009805d034e12b400585cd03fe14bc2568bc3211a247c405801303ca002c16091a502fa0f6c67598bd196202cc09343db8b260f6c88e8cb08a5f0ca425e804b119512b6005801303ca4c620d3c05d0016004c2e685cf034d0a0ebb0908d1765069e0f28c1907561bcc0d38ceb00d22f0c36482831962140c2f885690a3a398a141d08d123a221413086c908a602ccb3c99352f3e339c2fb84d528e233a20d3c3ab1832164c35d892f123a20c4464915f1786069c1ed96690c9e06dc673806b83f65eca034c3af15950176005805d0a7a46fa02ec00b002612b403486f10a7a07948af85d11792309c84682771b22247402e98bd06161becc6f88b119720b9495495510166530c32f8da51d160a0cbd7405d8a7a01a48af85d1184e299c03584bd00b9037684683ff17b901a629782c10a7a07948af85d1230615cc28183070be2))) (q (q (ReplayFast.packedGroup 6 0x245445f8ae104021d6c8c74201990e3ab461840af8d5e43ea050d33301ba175405780a1039f171c0e740a1a1660ebc4a380a0815f03742ea846b320a089c56885bd0fad028637c879904e243ec31b83af18ca0bac3f0406b80d6118403380dd015e0284c4285c722be073e2e181b38aea31f2050c0af00ce03748af93330b8e02840d940af80d602bc035806701ba43342e39333014e073c1928c84839f4ccc2ea85870dca449c35d891d1192073c1d288d7186226ccca6812f185a3d24a878528839f321c6d983ab03321dbc10041978b0e6102057c3b52bf101ae03380dd00d602bc99985c7032e06ce242875b0161065e0cb839d03661d6c4d393a08367347c6618c310d7a18e20cbc5d51b6902be2ea80af0dba0ecc2da95f725e902be2ea85b9075e42cc26181dd157a04c4308406b80ce037403585c708d662142ea81b3032e1d6c05780b1990a269c61740af876a1d6c2ea858708d662149a286dd0f2e02c41ce89a71822270c4d984e30d7a40bc14380af185902c69a286dd0baa06cc235879718ba27bc27186bd050e02c40cc419788d662149a286dd0baa06cc3cb8485190e330c5468c31073a138c4d383b9076a1d8469b80af204901ae06e85d50366019cc82817d031e064c9998371039e1d6c0358c851556065c617406b80d633146088a2b18b901ae37284e300d60e7411e8c33071e37ac616863d046d01ae37289ef19120eac1c7806b1bd5073e2428c871a7e28ac61841b3840e0654c8240b18dfa02bc22f84ce815f11ac37e86b504e609bc1f787c480d718f41ed819880cf0374058806700d602bc3688b8f00ae0edc917922124320c645318a3b079102be05785d50f321b445c786f908c2015c357922f0d6a0c6413e90e50cc102be36884f1171e11843cb89a90d02222406c85f90ea6595cbae86690f8a559c7ef406b81623a5c033c0dd0baa01ac40e805706e202c403580dd015e0b1c2e186e508c22f246908067224e247490384c51a36294468c8aed0ea65d72033cbc91a42309c893966905e2247468c914f10621b5c31e80670c9d02be06e85d5103a015c06e93330143170c6908c270d7625848af8c7c80d702c41b880af00ae14f41db806b152a322405080db0e022cccbba80b9938a430c4ef8439010d028602b8c3305f63f9c4d3406b80ae14f41db82c701ba4c3448e8831119201ac06d870116665dd44ef804d087213545d680a1190a2f4418f86c904c6169c4e2817d0522357a050c6e5009e37ac177863d30a60f14a6181dd1c7501ae29e80570baa0bd435d806b063e25845cb826301420c82035cba3180259a40db864f00d63202057c05706e202c406e9333219a029c1d59333219a0a04986891b122a247c4248ae11016082c37286bb017230044e089c3063e04bc1a1993706c202bc9d8817d0366169c0d881d1185a099c0e7881b0bb637aa057c519015e580a05cc6bb0dca4334140846108e617544b089e913da27bc097876b06da080405c822b02fa16a410e960308923a02053c6df0f2e11846198a951912269c7f381b321f2029c748420188c206642a58413040108ae1b6812f0d76235c372930d1236226c48e88c9219a0a0423084730a52066405c817d0b521d2411540b98bee1aec986891f101624740d881d1036a073c2ed808f0172013c6f587e505e63faa115c6df0f2e11842d480a7038e39e428c890b219614e413785d90bae553478040b181ba02c41b8805704b208ac02dc5c30baa16e45e48cb901663abcb4f937500b63b4a12cc0570df21b4c99983131c724864ac592150cea0c8c1b6825886470ebc4df9489042108ae02b85c704560ccc163c3ab06f90a0e1d3839d07562eba115c46b045502c602b80b101ba17542dc828306e220741919333076e0b1c1d585c3179232e427180b306c90c8e1639127122a2b842e18c271d5a31f2141c0b101ba17541bb915f06e227cc06e8283058f170c69042838dca0a0c48e88c9058e44f4177990106450b1e14182c70647170c65c42c7923a20c42e18bc93136309a058c0b100ae0b0e06e85d5320a05f40ca83b70586171c16382f597a230bc69e88c119090b1e5e082c717aa0df466282e718650b1e1d58283123a20c4163831f11ae169c1318b96858f2e8c62e989718010b0e599977508720c8a058c0570161081e138819528d60ecc3a68394816303742ea9905032a4ccc1b880b11912331469e8c33152a0e7437283b9134e09943ac8fe7235a3a9447488b8816303742ea9905032a0dc499983ab261a2454570820b0162081a105cc2f1d5a3212058d30d122a2b8448e88c9110a0eac9998193031e05f435d80b1063e3ab42d38c110d2a138ca2b847d0c7a0f8411b8bb1185a18fc61540b18d761b94986891d119246bc1d593330326063c0ca817d050212ac62e8c0113d227b44f79457320218f412282f506da0f6c0cc85f722f618fc32282c3058a3204470988b0ea61b64105941b08a2100488b8a3104120ac443c887326fa06fcb5a8843058e02c21b8c5c701b90d9674c963f20610cce02b853d076e026c19982cb89e20b2a199c6f900ae11ac2ea9905066613dc57789a9037649ca199c5d508d6089c199434b94ca0f1a199c057320a16f4cb894f9043a3992191d61128060f2a190c2fb06da0e0423587970b521ce43a68c471196528c190807f010a) (ReplayFast.packedGroup 6 0x44dc195832d045628e20d6c1ad1d0606bc7834333a02a3b647ab8e9b1e6e038404588ef0ff21fbc19e95591f82530c7f1432584720bea0d0c1a11df10c8e02b80b2858f0b1c1e681e500160f1c191876900f20b9c47b878d037241cc6a3985086470f340f2800b03c2077405943219e963dec0d2903a85f705646cd42c780160f340ee82c683fb159c3b481fd303e128a17acf3b1d3e06bc81342eb8af63e42173c0791f210b2e8018ed51ffe135c7b742c7abae04ca161c6a124250a8e1518f2283ef07dcbf742a18c5e428214cc7770ead0a5e3b480dc84fb1ddcacb41238246281c48b4271a0ea048c72b42698ee223f2133c04d07aa378a12cc1590ead08f6a8d9124846f1aac72b422b80562a8ccaa42278abe013455440b382a202ca10ec7330e721582107d05f1e8614d482440018082203c40987f300021f6a105c43314b9073e07d81ce840f14cc0a8877109390536b6081510ee20532100c2990c5e24c20d9c8550a2206ca0a6d9cd029907f622295c083a31dc40a141cf898202e2059c771226e050c3a680b2836b0b4400541b39f0e057c0b18f02829b58c4554814d0335065e2c0857f010d06363328710828705449c59136826b07c44844129a89e25da06ec137026a4df40a140c7886215da05cc4390a2902ce2b380b1a612183a035c1790b11016e10186c5052d015628d8d8080731f7401bc7f9142d002e02d80370016004c094915300720154b7686cf0f621cecc9c81e50796389c18c872c801700e4035805b006e02c4536800a81630654337400b801600e402d803700ae17542c386cf0b923954636812f073a2a447a490370f56432ca8794f9076a031c4eb40a18b0e028201bc0370026079402d803900aa0ec41e58e2712825bb48ab80570e5a02be0838e6f0be1029ecc79060806f00dc01c806b8baa2ad201bc06b006e002c02d805700721724676406b807214f402a40378ee617542c3800b00b600e40358ceb1caa00dc83084e3032e32c201bc5d518c6143409b85af006d01ae3b985d50b0e002c02d80a7032e01aa053c7730baa161c02d8039032e1dcc2ea85870a1a02862b8906080d7137c9b2405d8dee1b3c32b94710eaa66e421f90a48017171c2e8805b0252436400991530016186401c96ed03ca520c713805d031a0e9c325405d978a32cc86d8cf280b700e402e805b00d61724677406b80720174050805b00d6029c2e4805d261a245457083ab18da33b418f85c31d5a1d6c6718c19015e1b44676930d123622fc424889b075639543bc812f326e18f429f81fb07c2180c30d8ce6815f33b42ea8ceb0b0e395481b994d076e43c467440a780ba1724636805d261a24545708ead183233b42e18ce30eb6246c45f80a70c7a39543bc40a7863e33b402e930d12364fa4674933b0a3233b42ea85870b7a02bc0c040a1807201742ea925f00b6028401c805d0b920174986891515c2247490385d518da3ab460c80b10166029c67540b398da0c7c02e930d122a33a43b085f7105214641d585c319c62904522891f1016247446486bb016611cc23285a902fa04bc290851f17ca06d40e8826304d2099c9e840b399d21e5c52385d51962515c31f8ce7148607f2058d87127d257ec5e1863d2682339a02dc03900b5029e18582dd2436155c19a40a1807201ae02e85d50a7a2ad2033c2f1009d016e2e3805c807301ac033837100b600e405082cb01ba175451e85c30d9e299c05381b2814300e406e85d508d6081c113853d0136161c0e780a10eb615c475580b318ba269c1f18c10814317542c38cc3016604bc7558e6b0bb2543c741403981ba02840588a3501720e9c36d846124e20ec440494891c4e084c10085c31a3a346401c8c268403426c69840b18142037405882010b861d6c68e81b31972131468d864328ae23b446a849e816328d493883b122ae522410985d50b863edc5fc8cb88143037429e820b14da0e9c29e85d501422cccbba84392c22500cbaf9853069a0f32050c20b041e1d6c2ea85870162087460889b30166436c61585f9014108764d382e718b9083e2428c8719861afc097831f04c602cc2718a2f21b63b346188d3103f62ccc36a87552b46187a105c5d50b0e2f4c5e88ba30eb6065c4d38bb3172e1af427184c5050e2f3a0cbc7810b5e02bea7c803680b7065c06e8371015e01ac02d85d50c51016e02d80dc832f0374033806b06e202bc02d8197017311842e18a670366036c38099150172461a0cbc0dd06e2019c03580af00b628d410082c708c2175440e85c30dca1afc69087a5123a481c2318d190dae202461382f1009e175c0cb42018b86347a057c06700d60dc406e80af0402081e04d846b0d1a089c34092570a621cc2100c1cf0a7a0edc16385d5320a05f410080b3198a177c62e4201813616f474c41cf88d6089c29e8bd317461d6c4d383e3172d02be035853d076e019c1b882c701ba17541618587206e4d4c71893f70bae1b9481d804f20660bbc17884971366237ca619852814f036cc66830b30a63574223824f243a083c148836b07990286050969f1d55028623587970b521ce43a097851d563de47a49375033a3e82035c06b0da61be40508795268a0c4c5d583b5005a1d5471c8e9727660a8412a80aa814301ac37c806701ba0c4c99980a1171e101431e80af039e171c053930d1236)) (q (ReplayFast.packedGroup 6 0x49e356874b017e3b6cca382ab0b62397a05fd4690bc60f34a3483a10d461cfc2f1801b0e921ab42fd85ff0bfa02fcaa8898305d25b2c0e3940f2bda01fc0e18e6e817f51a41d091ef017e24440bc86a30d36502439f86ab0d5a17ec1b4891905d2561464f85ab0af22bbc09340bf8e961cdc3a494690e7e2b1c9a28179074247bc351869b28121aac2dd8369017e183c04384c90af2049a1d0c01b0d4617e434d85fb0e3e19da15ec01b0bf217ec33b951280ef0efc1e080768443542487982b91cbd01de00d86a30bf21a6c2fd871f0cee49ba00dc077239e01dc036801b057a0efca848133080901de15e83ef074205dc11083b30e7e1cdc03b83c684430af41f781050442111451d4221857a05d41f78105044249b21f7c3a1057a1cfc39b83ef07f226743c543f987420fbc39f86a30e961a6c39b878b0e3e35dc46543ef857a0f0c1fc43b38e7e1cdc1f783b30f150fbe1f784491c8a01e415e817715910fbe83e82bc87670efc15ec36d239e39141f7836d1afe1a6c13d83e10d564ebc15e94b51d0a386a15ec2bd0e6e0ecc34d87b10b790af61f7873f0e6e0db43c583a1089235fc2c28a64851f0af413d85f91c46392c6d3828f1bfd10167118dc7067e37fa1fcc00b0f0e43d48f7950904f60f842fc91a317050fbe75e83b3121e0e821f5d50907110f960ae81da876739141d080790e7e1cdc1d9817329be52e41f583a10d561d242f08c970b520f9203cc57b00f10fae2c484490f150ece39f873706da0fac1d9921a87d70db439f87370f160e841f586a30bf21a6c2fd93af04aa1c7c6b843eb86da386a1f2c00b1f790e26356869b057209ec1f085f90711003e0078de501d6363a12ec25d04f50eae1d58e191be10eee13d83e121610ece8fa878a875b4e049a2937e8757059c0b28de6874f175403443a18e7e1cdc8ed43959d2636dc6eb81a51b710c361d0830c8713468c73889a286fb0aac9bf435f8d461a6c1af871a86e301c403784ba835337e46e3819d0352377cca38da686cb1a8c34d871b079a0d7e8ad871e86b70c5c2804343892216f2199ce4f14450c9e081831a835f54746c78de9035e36e217fc35f06b109ce1aa94bf046106b64fe8f788033008400c801f04e638120d0ce8d035a068478342f5892e5342163c72128161c7a12ec423085a38b2106d141252a083401483f2840f1c7c39082018dee19f20fbc58718cd075e2fd879708d64dba0cdc77106b506462da87b4828737c46ee819f1b3d02ce1098e1a807b18c48a1821480170ccc005803d01660efc09494df0c21002e01e81e103ca02cc1df81750016050c0a88771016261fc922825c828700f40f280b300160bd41b2413593ea06440154129807a03f4059800b077e07941e181510ee20b44c3f874d0a46149c6d5917d2e9a04d40e58095154504263ad81d70ef9025eac28f76807b042404b8327007a025c05981f70015042600580b3012e00f41b8879502f2050c2bc85e10b5a16c4100815105a20da48c099cd155a5b041e585332c62066c55181090f5604a2100d5851fc9050e04b937d001602cc01e805702860ec40a88771038a673411e8a0530fd050e00580b3012e00f40a181f786e20f2c1da95511fc900f6199800b0166025c1b8834306fa00f42f7817906d20fc201ec37d008e002c04b80b306e20d0c2bc838902a20b444aa81c5339a0f2c06a83b705fe00f42dd912504021c1400580b3012e0dc41a1837d008e0e240a881c5339a15e44aa80d505a20f2c1db82ff007a16ec89282010bc2034c1b494df0ee23ff42ea8da9194e197c89f8ea703ee0b1a100d3ed0402263a0fbc42b05021b4cb4c82070c9a18ac01483d10c025b2c0fb8a0d13fe11ec02081551baa3a3a0fbc42b2f1613aa01ec2d10ee20544b3686df0a6607dc01e897685ff002c059809706e20e2416883cb076e0a041a1857902a21dc42f094df0baa3c1465385410cbe3cf4753824508660bfc42088450fee225427584731ffa0b1c50688ef13fd0e2604b800b01660dc41a1837d008e15e407a895486fb3f94005437182f2095c0a8877105a207140e499cd01f2183c8928a050acd0d0e0058151012e0d0c19383430392011c059809702f2002caa880f52b0a0254c3c81c515ca0e2497a963115461dc45354343812e02cc00582f5847a16da04bc00b012e0d0c04e8226812f0bd40058371012e089e0a8877105a259cc1134371a302002a1b2d6730b6d0d0e1a1800a844f58c4113434385a25dc4b39814c85eb0bd44bc433386da02ca0fbc74d154607dc8be40aba1b202aa191c13504610bd6a6f80b2843b1ed43d895c104390b1e1f58f98840f1c8438f843d0dee106a0fec771131106d607895ca832f58840a140b3858e002c05981e5032e06d4a7c9999328e0ec4c0985ad040d06d6b9289791da603fc2d88edb31963a340d6cf1f034a3db20cbc0b303ca0b1c00599992d8207442bc857d05a23b8a0a1c1ad0c9502ce0da834303c20774005832306860d940dd81b92a1e0b1c1e081e103ba002c05982f50c2216dc2de85230b3e050c18786df03a2183c0fe414380161504141833281670d94163834303c207740059625061e1dc41c08143032e02ca1b2c3432a1e0b1c1e081e103ba002c191836481630874058997c86cb2fc419043438016054400582c723025b04ce681c90ee2) (ReplayFast.packedGroup 6 0x17c42dd87890f3a07fc48e891b122a2324838814916ca12146c1851b0ada2cd47209874829307fc26a86e531fe4514387863d05de360c0a48b3d16ce2cac1c783b904f505261e68361117e1744254836b15be5b445ac40198016164c2f8835709de141427f8adb02920532007c00f003100f6007803c88d3003c7394463801e1f8a159c00f0565117e0078fec88bb003cb77445b801e5f521b9c00f06e511560078d968537003c14d434f801e0d3a228c00f0fc110f60078b7c883b003c47a440d801e3812204c00f30611016007961687f3003cb3843ef801e49ea1f5c00f2c150eee007955e8767003caa642d7801e0b5a090c00f02410b8600782e0875b003c9fa43ab801e50ba1d2c00f28590e8600786b4872b1aecc7f43578b2616ea0a4c32912aa1dc41e6835706b2052466841a78eba069a0a6c14d23010e263728bf287031aec3638b4686e32dc41b2c5cd16c901ee0c1807a86bf008c014846f12150d6e899928285d711a420442bb85762dca174d77d0e410b9e1d4839f15f50af61cf8b2a826b522409a42bb8b9a2d9a155cb2d0b9a2caa14ac5d505290a9e371956c851f136425c427b96c64fa458b425d8bee190c47c404b8ede4fa42e896d106c209741dc8b1508d655847b884130096052c24e425d801e1dbc3cb8b29014611acab091130095088620a8af284272cdc1dc8b22840b4534b9941ff8eb6662a0fec6e50de22d5a0f5c2af2dc5070e1c081fc835f0bac17341a9873e2f920b8c6f30409050e0ab89cc8253067c9e14127890e3852059c0351b31025e01f82a680ef07ac3e7407182ca2602025c04b1c1901b67d689b880c71d5433f401b884e27e2007ce4500361cfc3a4800f00e2018c03685e303d64fca031c00f00c601da036c00f0ac6006c1b8804d009601242fd806c80ef006c1b8804d0096012439f87490bf217ec0f58ef51b9e2a345378a7514fa190471f926480c7006c0078371009a012c024873f0e9217ec0f580630bc201b66e78e0080c7003c3a4873f03d601b4038801b03fd003e03b8063001e006c2fc869b0bf61cdc0938097035202cc0b783c30e061abc3d894fd1c4616e404c812906b649aca7184fd0b860e9464841298d36006c13d83e10d461aac38c8129094502ce0d48097024e003c00d81af02e2050c05941af8d461a6c38c81ae835301dc1e08077077a025c093800f003602cea7e82ab0131025e0938077001e006c39f86a30d561d2439b91f5227610f42ae84c90e062ad203bc69b0e6e02cc3d880970352049c05993450bf217fc03b937f038506a6059934503524dfc04b85f905d106a6007801b0d361a8c04b871d024e53aca268e4a824f018c007801b0e7e1d242c3952908765fc204bc0630e7e006c2fd85f90cee003c351869b0e3e3234040809701ba044e0058ac4812f018c3558749012d018e059869b0e6e1ec403183c1035102ce00787370e0616da031c0b31e66018a05fd1a10ced018e05986ad0d36018c15d81270809018e059800f02e202fc34d86a30e3a006c2fc85fb23de044c24285131c96388c9b496fd0c820e942e180631a9902fe0b883a0816717e42ff80bf268a084c11083eb0165088605f9345003617e42fd85ff0cee673c1af8e1a84274d1400d86a30d364dfc1d0871d025304a415e40bf8352084c05f811307d6371c6d381a3266a377a05fc21300360e8464682550d5e02fa109c00f00361a8c2fc869b0bf61cdc0b883a10e3a47bc24285131c964da42e187030c8235320d4c00f042608840d4825d275e0a3a0d4c213001e09744f581a8855737e42ec8e428443003c109822104ba1a8c34d82ab2c4a4dfc1ca87190036538c6fa8e350bb6355a155c00f042605c418981ae84bb006c8b391f529d6355a110c213001e1a8c34d82ab26fe55444c182210e32003c10982ab26fe55444c181a90443006c39f874922ce3684a75855d0025084e110800f04260eb468181128443006c2fd85f906ca19da109c6a30d361c7c0d7c01b0e1238dc2ed8df882d3041c0b44171801e0eb20b4c44515d5049e2fc85ff0425044e00d86a30d361c6ca8940bf8d5a1a6c22a400f817e003c0838127022614248828a6502d253920a1d509051d044e05f869b0e6e050c3d88127001e47d42f0817129fa178400d90cb022653fc2d584ef1f6905c605f869b0e6e050c3d88127001e17840b882571a52044a0a1c127001e0ef4a92400f803602fc34d86a3024e003c38d85090976020409b4097826216a2007c5e5003617e42fd8677012e003c1f583ce801f17942f08097001e006c2fd85f90cee1cfc2ea827b006a0f842ff8737035e4d14a6f90cb075653f4a7c80dd042624dc7848d7304ba54046e781db2bbe050a0d7c5e5012e06bc110801b0bf617e433b82e98bfe070a110c6ad0bf21a6c88c82b882271a8c3558749219616eca7f85a91e12044c09884d3324106be356874b0d36088204bc101092e432c04b4127817e17841dd40bfa8d24df405f86a328d2178c00d869b024e459c38c82e9035e544a174c01b22ce178c351869b0e3206a600d81a92a25049e05f86a328d2178c34d9409024d070e1098388824f340c15e40bfa8d24df42fc85ff017e4e1470d94690d46049c05f80ff0bc61aac12b8aeb0af22bbc39f85fb03862444b1283011231070e39f87490e961cdc56383951f79))))) (q (q (q (ReplayFast.packedGroup 6 0x3d424d85b11ffe050c7f781790c1e014c11982951ad5135e0c284d382720722267c1851f0a03c40ab85d52b6a23ba25dc975099e55d21ddc807030b17541dd900709763dbc087900b0bc640242a3815b08620b544ab87f50ff21fcc8ea87ff0fde543c791993f030a3a54ad5849b012a568c6544185821e401c0208f35011a068ca0b952b030a0e6c1b18ff5077e3fba267ced508e65612261d5a31ffd12f6b308f228977402cb308f2309763ffc1dd90070bc640242a3843103763b547be800911de400c3fc95a310ee11cca9b44bb87c25984c9f85e3201512e68658f52895b03c4071900707e23b52234c34d037e3fe47ee8ed505c60b3402542f5885e4032080ce170202124c228400f9b7e4dfc9ff82f50da6003a1ddc5e5201502ee37d8cdf01761c7a18ac50b0629025e36884610df248bc1dd8469298100fe045803f01d200bc04b81da85cf16dc688428385060b9a24ec0190bd9121e364929d2cce0a4a241c04924c511e6363831f073e2b042414475876261ca237c39b0d610fb6168801287b705446b3967333561cec527995a86973dc402683da86832f64a61825130a50aae005818084bb1d6cc1b422d803217aa10ec00b167908363068d5d07da14040ee836b213907be1cd97b8830349c48d385ad03022d842e68b6c8303457c4a0936102fa41e412f91a70b5a0ec4841804b0de617d40c08b3d16025f2c5ae4181876241e4841804b0de6469c2d6825f26c205f44a0915f00ae2d0428d85f50d8644ac5b98b030ada12b20a6c75d04b905262fa864911b5012e00a8b1b0096170c58c404b802a2c6c0a68b15009605220a6c0150b922c6a025c04b16220e7c59280571646053459080151636424c20b85af163e2c4c73d86bd050d053600a8b1b0292012c1cc801516224494b39815108760e7c59280570d9e087411e83c88097005458d894f00962c842e48b1508d61a342e38b170ee24494b398151211e10ec208819312aa394a0a4c5c7162d04b62bf80790b020d2a025c04b1146005458d85c7162e148c892815107fa04b4591805706da37dc0c091371c22047c0c982171b46622c58f412d802a2c6c2e38b1711461724c508b15082e2c7a025c9150f422c944628905009629b4589404b80ae2c8c3ad80151636463c31e84730b922c540258b2112661b3c22586f909ee1c6c57c83171b62083458e404b802a2c6c2e48b151452171c58f846d162d005641f8015162e052458c966d16261b1c0968b1f16220794b3a8b23009605447f29673224a66acce684770ad205f40d4994d293a514c590863d06261c820a4c015162e2c4418f814c825b005458b894f03ca054489281c5339a10546f1822d12ed012e00a8b170eb659d45914015825a253c2e68b1900962c8c00a85d11629012e0f290d50f12486c15585850b062a0200ac5cd163215b43b9883f002a2c8435d876303ca1504907894f25ce2c4c9418dcb123a246c48a994d0c7a232445f9071163e45140a4804a802b173458c81e5025a483c4a785d1162a59fc27c80150df20354538843b2d3625541db83c8829b079441f8593241e2c440a8814d0af6071428e8b23073e05f43ad83412d8a07bcba9417f96062db4101817e86fb46a45c042d38eba0b4a173c2e717790dbe2bc857d14c903062248a5b15dd02f61858d5d045e3eb2027d0d5073202f400c85830b0a486c54082ef0f3615ec14a836d0e4e15a42ea82ab0b7611cc3c7920b2306483c4e980c10de60dc435d8389009e18f42198f0f0ea60dbc2e7851d1fae205c0ae847886df2c0cb348b6c8557360c1db40bd803217842c1858514ca02f43914135877263d4392914480cf1ba40334019801600642d6813505560dbc538814d15ad0dbe5388b4f05a23ee2155c135003216b40058b710556015c5b9875b165a05345ae851b0ada40fc72083b9025a23e412e863d05774fa45b742ab8b5a16c459f8b7105a22d7428d805716e615b4bf9927116d904d600580190b5a04d415d82aa86cb637c1be8d5c857729c40a68fbc855704d400580190b6216b423a814d093a05341b28453029a1af415582bb08de173c2e68b61169a43641b7839902e204b21efc4c5133d0cc631e86430a9d04d600c85b1090e0ca43679271076244a483c83cb21560cc48b4813528be1acc18b83190e72337c1ef8a3f0e3112b61018a32890f121c00c449d8b9a2cf2243d6ed06520ec41e583c9254e095c18d81070be111f635e86cb161511d602b801888df114c1f4864932124c921bec50b0a1225520cbc197034109ee18096e481bb0274b0c4019803203740058b7504f62d6cb3985d116d109ee00585f101ba00645ba85ab04f62e4c27d84f50baa360c59c967312aa2da41e483cd0ada0df47d08eab207e407c1dc8163164a264c06d8ee684f713e45c884fb09ea09ea1d3d83b11d109ee63086e5169613543b58a3b0f1a1e443a9863d170e1c2c461912e81bb17c406e84f90a12142c13d43578ba22d6213dc955213a44e4c14814514c9037600c85f109aa175413d8357092216ac1d3800b16e225a44b28b730d761b94893875b123a246c46488bf0e1e63fc12286430ca62dbc3b680dd327a6264a6543a789fe141426a800b16e21aec893891d119263fc31e8a3b0f210d5e13d96730b7509ee00c85f10baa09ec2d584ef00d22b5a13dc3a70702) (q (ReplayFast.packedGroup 6 0x556c8f293368003038c0b1810f2a0600043fc93b706ba3fd41588fb2807301bc76a805100c208d4119807d010a014c70b80491ea6056408780391d2a030c0118131200e3df409b84190a8204f43fc95cb098504de8038f7d046a01247a981591daa12acaff41319776534425f8450807308d40248f5302b201f402980610466021401780e10072401c28784ab2b4656347ff87ed01aa0bd43ed403981c200bc11a80491ea6056403082330072031e21584c280df018411a82330102014cac289871d2a401c0178f3500de3e140248f53008205640878a170ff61fe442b95cb0fba0d9c7ff84310ee6607c804406f80c2014c4c39007046a08cc040807d00de176cac2817d24ba058c02989871d2a3cd40179007283207544b8847b1026076c5008fff09c240341fa866b16f502ceb078f232b7e3ffa030c085200602cc09b8f6f02623e1411a80491ea6043c09d87f90fde018474a900b00a6385c4ae800f1daa555c8034061826e3dbc0178235200604c47c280491ea6043c09d87f910ea0564059807d010a014c10c80611e6a143c255854d080227541e880c684330114119807d010a014c5e387dd201a109c211842520123ffc80397ff0cda145a09dc049142e3d4a098c1372006011411a823302c604c474a925d005e03a409d9007084a466a09dc08500de01f40408233046a400c059813702623a5492e80e9005e011402985170432403412a866b1f6604ec213842320125ffc7ff413b81d200bc0b181db0bb2402419e813a843308d40b18045046610a48cd4131a016086409b807d00de02140298e17001e09c480380130bba04c210cc0b300a616d209bc4370166400c040807d00a64f1c74a81371f0a08642138423085240247ff900d303e19c4bff41379d2a3d4c02980e9026e3d4c0058d42886f01241e9c23506c22b347c2421f89263ffa059c0b3201504de2a0854902632a9c80440b3a006011411a823301663a5401781311f0a01247a98159026e401c79a84250fba08643fc8f6f021e285a09bc23502623e140248f5302b202cc74a802f20060d84040808500a612447ff842307a608647b7810f043e1534a2084ab1fee10dc09b993e886f02040428aa70b2265f433a8a56843f108c022823300a61f743fc93e1027a40242a08aa6843308d40248f5302b208cc0dd8ed501c21d1425b9400826302cc74a802f08e6400c0228235046602040b180e90432401c2488fff0846119c7b781311e4604ac710421981d200bc8018045084a3f3c2ed96d4816711cc8018045046a08cc24b849b200e3ffc2158035086e3e140b180f1043202cc3e58fb3095625b44108255049254847ee86230582087a21bd00307a608d40248f5302b23f3c0598f7d037635947b74219a0060f4c01a842b008a08d4119808100fa02140b180f112961f2c43788212f8640344498fdd03da02cc255896d2a420b0410c40b3808a10ac01a82330f9621cc040808500a6566cb6a80b332c5086611982188203014c25a94db0df204021b1cf85025643cc66a423586d23fba09dd37d1e4503560248f5301aa043c08584bd1edd03560248f530102021408288931fba09547d981ed005e0564020813b0ff61fd44138235067a0b04791966102663dbc00f808d1ff21f0c16683d31daa11dc801404980a601240b5811101aa401c08281b90596021c1b1900b08072a9c6a3859086c70b2c8058053327e12442878e2f276216d2165c445087e64fa0d2c2552019068e03c833482bf01e42c840d582223c8c0d183bf1fde057c0dc8f6f006205ac02481e1037a014476a8f7d09664e543f68a01201a035404390a9147e112416590030a8a40220d1c1b91ede3fd47fc837b02223c8c0d2858b02223c8c0dc8f6f021a014c0a88ed70345078e0718d2f12a5068e0de8ed51efa024c2598185a75a033a0b0d0cb1e4504e6223889280a7014c80540d584aa100a063c3f31ffd014e0298f53018e40242f185e12196401c79180d5193606fc09c8ed481ab058406390090bc63e140298f5321963c8c0ae85e1200e03c42ea81d5101e2054439887701aa15e42aa9003095e566cae8957512863ffa0b0c54101ab014c7a980c72012178c2f0900721963c8c09c8ed5037e326c2ea8f8501e205740ea881123aa058440a887702da03547de41618bc2401c2f18f8500a63d4c024835f107216acb8d899681ab3e1480380f10956036406a8161132e486cb314161ab0a56a4239957d1ffd04e67c281391ede002c0298f5308d20f3209cc15d033a086a063c0531ea601242b480190bca031c2a290032196014c7a981b91ede401c218816b0ad23c8c018816102723a5407e81bd00a23b547be84b3272a1fb43ed8233086e64fa09cc03100a63d4c0dc8f6f200e05ac79a81a303c606f40288ed509664e54ac787ed1ffe1f6c1198436818f014c7a980490ad200640dc8f6f00a63d4c02485690032179480384310baa06f40288ed51efa12cc04985a3019e1fb43f888a9112a13a435e86e502723c8c01881610fb6031c3ad865506c6216209cc4b900a704e40c2900b00a6401c2f096bf0031014e26b8053030a402cbf1801889af4df402944cf8c1e400a1ddd4b91edd014e0c28f8501e2055c2ea8f2300a604ac14ac99903a9014e79183bb20120614805810b1f0a03c42ea84cf0a82153480184d72b0a) (ReplayFast.packedGroup 6 0x235446e88ed089a448a029d98f0ad501261b7857d0af21c8cc6285e12291010e3ca86cf081900e63b891a9045e19e437f945104f210541a98def029e4d3a01bd57300f242f2017c0432555007e30786348003014c70b801f1f0a00e476a806f1ea601040ab8001201200dc74a802f01d2012480380611ede027480585d90a8e020c4c381cf08ee125424484910df63ffc1d0842d05be01c499b836311560ccc3ee408380024024037801f1f0a1764029855f0025018601c8ed50092401c00f8f85006e3a54074808b23aa0004804806f1ea6055c029810f033e1f442398987200615649f040498002402400f8f8500de01247a940378002402400f8f8500c2401c2ee803680c300e40598ed4806f014c03080391daa561404187fd10d61fe40009009003e3e140378f5302ae0104029900b006e1764032933681171fd4041c0012012007c7c2806f1ea6055c2a3813e8003020c00f8f851c1e007c7c2806f1ea600e476a800107e205cc0bc8f231fde54c43f9880f067a0cec5fb8fb31fea4bf474a408380723b540008083200e0fc40b981791e463fbc01c8ed5003e3e1404580e91d2a02ce04a8dbf2015022e0378f530216007c0a18f848107007c7c2806f1ea6055c01c8ed5000203c40418f230216050c7f78179011623bc3fc87f310ee203c0ea812b01ea12ec267408b80a60182041c3bb02e6007c7c2806f1ea6055c02980831d2a20dca0c854108f6266c7ff408380de3d4c01c8ed5003e3e1400080f5193e183c22090031ffe1534ac184d114b101be0b0801f1f0a049403780f101d2401c74a8101327e007c7c2800102da12b2037c06f00723b540df8f6f003e3e140ce8bea80df007c7c2815d024a00e476a81bf1ede014c40988a900de4024c9f85d9331e402c6c290032b4611cc24d94191d2901be01c8ed5003e3e14000805302da0fc480385db022e026400980790795017e4cc8bea8073020c2a0801f1f0a00e47b7806f29723c8c02f80e301163fa47a9408b82a2020e029801300723dbc037801f1f0a402ca5c8f2300be176c80396211d2a1724045815d13a101ce24885b480df007c7c2900902ca017c02985d912a6204c4548073086201ba039c01f1f0a017c80481650bb2254c40988a91022475440787e900723dbc80580e300a6384c80396211d2a022c05b80b51326563436582610dea42d4216806fa66e01862a0801280bf00e47b7805f1ea6007c7c2900b00a6432c0959621200e176c0a8801280bf007c06584d28093014c023c1570bba10c40098541007f04fc8ff93368073007c0be80cb038d007e0248f530002007c804817700723dbc087803f1daa011c07b83f10c1e021c8039003088215347ff958310f61ff40a0403f8072012406581ca807312f40dd8ed50072401c2598f7d003e40240248f530002055408589752006013421d95b91d2a4e44ac640399ff206ec76a801f201205dc0248f5300020414222860f1992021c8018fdd05c61534166883d1385007e0248f530a8e014c00f8f6f021e0b543fa87ff007e401c01c8ff903960efc7fa900b06f6276c6ed8e94807300e47f7403f8a8e175c309403980923d4c2a3801f03ba3dbc08782d50ffa21ac0ad800100a6078401f81f50bae09f480384472019007e0248f530a8e15a40dd8ed5003e017c0328039010605bc0ba8f231fde0ccc4778009048e24043fc9003201a07c43f782a10c5e0b040e8841f0956034200fc0491ea6151c00f8fef02ea00e6b308038807f15a400993370906108404340399ff206ec76a80491ea6151c2b4800100a63c8c0399007020a0b2c0438cc909063f7417182cd1385007e0248f5300a6663c12c4001846608d41b0801f2012059c00083d300923d4c2a382a305320692000c00126be3dba00fc081010a014c2c880011ede08d4a5c8f23003e3d4c0858233007d007e03080530aaa2a9a000c001046a014c00f80391f0a01247a98159021e01bc0098541027a1ff443580b32012184c99b9007085a087a059c0391f0a012400f817d016501be01c8f850092007c000817d00de4024059c23506c2072c1e392fd26fa0a8a037c5d72016125c803403f8ee63d4c0ac95948073007c0008039092e402a01cd00700723b5411a81630016086a01cc235039a007c000806106c201f470b95510dbe00fc01c9521098e0acc1e7403f891e402a01cc0db00c208d41b080851c2e0eb417086ff1c22107a01bc4970936401c0da8ffe803f0004239817d046a3a5400f8f8519aa058c507401f803e3a54046800108e6018411a805300923d4c0878a170fea47543ff800b016e061c79a859309823f8200fce95000208d41198ed5003e3e140248f5302b2043c01c8d8d006d00e60248f5302b2038401c9007096657fa01cc0391ffe1244805403981aa0bd200fced500a23a54000847302fa018411a823300fa0214029816324ba04a4a0c84670956136c80380b90da2259c20f94731fc100060be8061046a08cc03e808500a6385c03780511daa00e47c2816301c60004287813109563a5466a958d005e078c3f687eb0bb21f6c805900926fa02ca000cf8501c6058c0be8233010201f40429007018e00fc0618001003e12ac9ca87ed0fb600c40998f22807f3e1474a8cd5007d00068038f8502c6024c02980c90186008c20c854100023d4c2aa900912fe))) (q (ReplayFast.packedGroup 6 0xae42f383b712f900ae29180490afa15e407b857b31b216b45dc986125926014b4085a10e661ceca7d946108361acc052824f0ace07e408c802a80eb018c2be857901ee15ec5c58b370bee1bac05b8b4900ea0344c6c85ad12062ee45ac92c9300a0e640be844f063e2e1458686c31cb5034603a80490c7a15ec05b8b490afa15e407b8b9301a21134227914916b2178cc758011073243bc5c240d18af602dc5a48b930d8e01d4024863d0bee2cdc2be85791cfe45bc877891d170a63d4366866d0176012a03ac57b0ec202dc5a485f7166e15f42bc80f716e601d423c8b9280eb636403a40b78af615f42bc80f72cda48bc5b980758b9e2d62031c57b00c612145c58b3700ea59b45b9851d016e15ec5c984850d7617dc59b876130e902de5c585f70b624b24c028761170a3984586831f129101d62bd8063166e12145c58b4900ea15ec2b4831f17161d8437185f7016e2dccca485ad16b24b2422784d9170a39846c440b78a3a114cbb6887d31e22e148968b0c80eb15ec5a4857b172617dc59b8e7f22de2474445876108f22dcc5c984850dc636bc109819f03ca3f9489280b716b1018e2be85790af615a40318b89166a1d743b88075172203441c0949d22ea1e7431e92f10772246c5c1804b117e04c40f281511fca1df4cc98ffd01a60d847438e4c81a359b45b885cf16ae5edc53b801480eb018c59a8b890eba17dc03a966d0b622dc496498050a3a2e0c585831f2e1d01d60318b3517121d742bc857b168e01d496483fb0cee2e0c32083e920a101d62fb85e30b5a2dc48c0817d063e2b0422c40638af215ec2b4807501a203fc5c687950ee21d6c0908b4530662e0436a875500c6436496496b92d7a4d1c97083990bc600a42b386b12d620d3c0258305079904863ad857b0ad259b42d88b6f259214745c08e610bea23e207fc75d0dc6190c2b48779121a46bc313821731420ff441e40d18ad2028c59c81990eba190c9a3929315f62c9c3bc86bf3066243459891af1192018cb9981b71cea2ca4025870101a101d62b48075329a0662065d66d165901d635d807501962dbc2e7879d16aa24540cf8ae11d5a0052065c6e50d7659b45a2928312c22474025888b094a07940a881c9224a2d5405bc0cb07fa0a3a03ac569329900de0908082803f312c905836d0ed60ca48af8799003e00dc03a83cd04960acc3c896032c2604fc38b874f045e531203ac10502d604e471e84450bce068a01bc01f24160db48af9083078e584c1258172803f00dc0f08c4b006e007c0dc91a4803f457c905836d189601d401b816b30de0f1c00f8085049e38f403c81e50b11007e625803702d6482c1b6876b065222cc1cb832f0d5208c40c6801f1c7901d66258037065206e41cb839107820b0a01bc0371e1e1d4c1b683c91c7a01e490583cd04960bbc1cc915f00ae01d409583090bde013c005804b161e2e1c5b4826117322d2c2d585cd16e901d61b683c9006e38f403c80570a7a34240094037857e482c1b683cd04960f2462583290f3202dc03c8449074a0eac0988075006e196411880290a5900de1b683c9079a0afc05b844902621e64005804b06520e94905824b22be45fc04381bf0c7a0bbc1cc94c300ae00dc1ec80ff009e12841c48b83161636ec5a340ff961e2e1c6708b90816f0db41e6920b22be0afc0df89d31896432c125876b00ae0ca43cc96030be21d3c6ca80b71bda0c6c8d282db04520464af6827d01fe3444250820f00162b3a07fc1950b6d02de3cc876b06520db4b01874f24160f3415f81bf22be274c31e8c4b0792432c1cc94c300ae1dcc06f80ff06120b342f881b306ee0b7c2de85b708e6164c16581ad0c5a25e470181891002200c42987e706ce02dc11f8e8a859725e416542df9a2223c416542cd8be20b440ca82e700250b2e0258b77160a33845bd41bf863206fa15fc76b0652475a159c16d03c505ce71e836d088a04a41e440398072012a026c6792d2a104c0b94049809a012201cc04d00710ac6026849c81af013406b422d809a08b205dc04d01750a9e02683da854701341b2420d809a0832096c04d02590a8602682ea853301341b7404f809a013a00cc04d0031033602680cc852301341af4169809a05a213fc04d0fa909f602684cc82470134091418d809a0632115c04d045509c6026829080b3013402c425f809a0f8a12cc04d0cd508d60268500843f01344aa421b809a3bea10cc04d15bd07d602684548023013400841f1809a25da0f1c04d1431073e02695b8839701344ce41c7809a279a0dfc04d140506d6026843c834b013451b419f809a28220cbc04d0e45061e0268ca482e701346f7416f809a26ba0b3c04d1bc505860268dd282b701346d64159809a337a0a7c04d15d5050e026954e8283013415f413f809a2b6209dc04d15a904de0268aae826701345514131809a2a7a095c04d14f104a60268a728203013446840f7809a2992015c04d0055021e026808681ab013451d40d18dc6190c15394930e15031e0cb81aa809b002c02640b994423b7a026c04d2d8207944b985c30b8e25ac8928962816b000417182f7009502ce364808b91ae012a021c6e73205008e3ad94751dbd007600e8023004e00a413f804281071a1c0e2407183f6121a037c49f11aa23b406d80612e06097ccc040618bee1b8c321849f11a6) (q (ReplayFast.packedGroup 6 0x23241b6913905de0c241828e0b025601d631e8e3c80c301d40218b5f031e2cac3ad81e503122da413d8b0104c61afc4c68b610eaa1b5494983df043a2d8c03080dc8313010c5af8b2b0eb61b9415e95e71bd6246c26a88bf25b608b203ac18d00ea457c580407580ea2da43ad86e50752423448e891b235e22fc0c78bf31bd61de43bd82ef09aa15a41b0822d234a37cc0dc8b63300e0d5203ac07503022d7a06ecb4d0de2068c5b280dd09b2012c03a8b5f03f206b203ac075031107e62d692c916c207c63248203048106b62e78b5c83472d340d1804b0d9e0a8c0d641bf898a012a0dbcb4d0d9e63941da8e970367112c0c840dd96ca063425582c100ae06040ff8b2b01ba0ee4c218e2916ba0c7cb5541a3834606b62e48b5e834712ac1608fbd01bb079402b85ad17720aa42f780dd2185063e31e864327d22d8a0c6cb5f0087063449387cd1256010c0258075031d010e0c6892b11921b940218b2b03465bb458082f1320208740d2d84701f5068e5b48a250319010e0c689270f9a010c0c7d12716d1010e1dc818d1256232441d805716ce063c58086bf05e2231c0db80432e06085c31e8b4d27b22d8a0c7c05716ce063449588c9110a027410e86bd28ae635431e864316c22d8c94a83e13226568c7b88b4c831b063c8a281ff031a015c5b4418d8baa2b1429e8b2b031a28ac025418f831a012c2ea818e832f14f4562418d831a175456285c90f762d343808b332eea036c23584c508722bb45b183dd2666430c4e28b01010e1afc279806f16ce015ccb8418da2e617245b184c5169906264868197009606340c441979256175402b8b671dbe063e56283b90a7a2caa0c6c4c502ff17245a64075831a2d8c0bf88c9235e1b942ea945711ce08741fe807516021afc0c7870b169a1354230973c831b23240c693e9117208720c7c6bf321e05fe321817e831b1b6c3ca86ff119e11942d783a104ea06920c4cb6300ae28a45b3417f80ae2d9a0b9c5e5003105be181826d307905ae0f2921b1c7a0c44187812a824322bc5709753024104d628e935882431474be64119b1a6451c46c40ff8a3a098c18f965b070903ee938805701fe355c2e1805701fe355c07d800b16e503fe0f291a70032002c008818081f702ec3ad857106524bd4005817e8177002c05d89410762015c6ab80d121b265e47f040d18b862dc2065c011017b079400c40bb85a20ec484586a10556064205bc23d2ce5029609680790afe16043c380d5296e065a04ec7bd00eb11cc02483b5001657e47f0404980921ef403a83b52bf2044a029c0531aad01d602b939b268d012636e8057076a457c02490d900b21d6c0058b2716262d0c1dc98a7308501660058b4880931c0418098e8807338e4223969a80570b0c13f8c54802b00542f085e71e9638847d140158baa3bb47a285e307ca3e7a008c2d10af215f42bd801100b211b400a81e502a23f942f780fb195500562bd801108da00542bc857d00b2178c2d68795230205447f2992907960274b1885330f5604cc0da4015807200ac2bd801108da15a4c38801500922e445c98b3916b61d6c13283b9228a4e1c4938b8710b64df4358928b073205f44e780632cda148c2d4826b02dd018e2e78b74809300e40089871002a00ac2bd8049090a2cdc10986bb23550126015801108da07f401c9871002a15a43ad804903ca46040a899cd02fa14cc0e1836102121df41dc890725fe2cb2024c01103ca46040a89125339a063c20a822103e100e6008802b0afa15e42bd8059002a00e45c88b9316720a3458740398af615e42be801100b200540158039166a230458540398af600442368039009215e42be8059002a2afc14188d70b9e032c5934059826219e4cad94210aa2105439d874704f206d2024caff165223040314039805615ec008846d0ad211f4024805925062474464807516ae2bfc59486e5118200e203ac44f25062454838891b117e2474464802b08fa11cc008857b00ea121459b9733026a18f49f4804a80eb00442bc85690eb652743be863d06c21db40a899931ffa0d24754861c80b300ac2bd801108da2e445c98b39161e2d6c06b80150f460ee41d3404980922e445c997f7170d0126024805900c7035c025405991820ee45858b0d270e268a024cb37166a668c598402b8022183401580150afa15e407b80110dee64940438159062a00b40248b2715fa23045a540498afa15e407b801121a21bdc043831502b200b4390863d005600540248b39170e2c3c1dc918a8093012446099a116610126cd089a2805715f4008802b02b202f2015c6f70cc6089498940118afa15e42bd806301ee004437d802b02b20b1a015c6fb04460da47d683cd0bce1c7a008c0630afa15e407b8011032e179c254815880230044031857d0af203dc89c401180560044205402b80c615f42bc80f7078e0f2c12d805880230794031857d0af203dc1e6802b2c62428429980630af215ecab28011083620f2015c07500c615f42bc80f70ad20124291863d00561b3433680590176056400a87a70b5205f41e58399079a0d8489283fd0eb61dfc4868907235e216c3778383033100ae031802b0a4659b4024857d0af203dc2bd94fb2aca01f412a80a50bc2178c16187a70b524f1cc1e9892814b148cb3680490afa15e407b818b0b424f1c34f86b30f4e) (ReplayFast.packedGroup 6 0x4f2c1b940eb846602cc12982550492000480a903d1fc610bc192820b01d640cc24b8e9a829312c4096c1bb1db104a61a68fe2824b109c216902d07aa40aa05ec5e5207502e605385e702ee057a059c2510251029e22285e70669029622293d4811f11040e5962b0c2e095401481f3039e3c34aae408b801601b61f68b2f031a01b45bd86bb1ade32f404580a50d261a3c0478b05031a0fb46b78cbd165e01b45bd86bb07fe247448d9871235e22fc5bc876130ea004c28c933302a2063c3b888330ace174c04c91110c7a2ec4a6b40a5811e2c140c683ed1ade32f4597806d16f61aec0d483ff02fa2474c38801316f266ac0c786ed16d5023e1f68b2f04c60c7c0c68d6f197a61dc48a8ae1070a05f4059801301ae067ccd58fe080db004c168808f009601b40fc8012811f023c04c8013014a0b72047cb2f077205bc0c6406d9aae004c1b6812d2ce5018e107801500c201b404780630b9e2dcc053804b01720e5431e86430575029e047801500c2018c05380b9927223aa053c5cf0d7a1e8c581915f12c22cb203ac63d0c860622036c061002a023c031808f0ee6005422786e7041e1af42e7996900ea4a0c5b6863d123a2214464960909021c3c1f0806d050a5d9c4a88b6e811f018400a86e7041e1af438280a700ea4a0c2e8891d11921c3c122808f0a7a0132047c0a9089e221424084730a1a16f4719986311c2023c2e48b2f050a09943d940a780c200542e88b69014e02a60f280a180220ac203ac6bd040a4a0a036cb7316da2ec4581406180c2015c00a806d036e173c4818b7280db018400a820f017201b42d690d90b9e5cc45b6406da32e42543da98050d3e1a8403380a32e622144054406781f645240c04061841e11cc38280670f560184286906280c3019c3d4875507321e5400a844f0dce083c35e847300da0ec41da80a302e2012c0f297311346098c18f807500c21aa472888c91c3a116c8c68da5051237f2036c0670eaa015c00a844f0dce0e641d883b500d9019e02b801500ce028405c85ad0b9e2dca05cc79b002a029e2e4818c8143015c10784730e0a02e428680a1000e029a05cc067017a019c2d680111f7902863cd80a10319019e1cc8057002a113c373820f07620ed403387af25921a8403680a915f607c459840a9889e1af40b8804b03ca113c35e807504c65cc44d140758dce052418f806111925d9c1be406190be0e14bd0806080db2cdc5868b8504c60c7c342801710960bbca33932e80cf11cc382850d041e418a00ac01516b6089400a8b5b041e1af423986e5024a2ca405c8aff0dba019c02583b91dbe50d44958b53110a23243aa870f0e160bbc31e8643076a42945aa83e10ede11fc05488232ca9019e05c8aff002a2d6c10786bd08e601d4c7f88ed11aa0ed4180987100ce01b205cc12516521b9410786bd04c602e40258075031663fc5a788e908a657f45aa80d71f7902e61dc82f10171062e3ad820f0d7a01d4c7f88ed117e2b8c3bc996f1699049600a8b5b0a7a03ea033c2172f2e2d5200ac01516b2083c35e806716520494025807531fe23ac3e695e6824b1af44b040758c7a190c9f48b5480cf00545ac875b22be2bfc194801516b2083c941838f12360ea45aa88bf00ce5a540254015841e062c00a857b250624744648075072900565a6818b0dca257c4ad820f0d7a08441ca870f0c7a09141778e3d0ad24a0c28d92d112362d4c44d92f70a720f8421781251762005417c8afe84232844475418b8f3611cc2de8b510d7a171c7f08b4d03165a04291819502ce168459486b30d4e2584025836d05d9083e2398ad309b208441078b4d00221354a34421189b22d6c108822580ae2d62108c4d916b608442398ad309aa088e7de8221802251a2108c4d908e62b4c3ad85ad09aa4b245a999c73065083e941891520e213641078b590b9a2d3c3b1847315a6135435e914503ca14f41168b290ad20ee4025994d293a5e9c5aa420f89b211cc56984d500ae2d6c0f2804f0bdd07e60cf8fe0836f02640d6c5c916b1068e5168b2c831f067c5a840618ba212ac03082772f763ef20c6cd6f16fd06269f48b8c82571b8c42c400381e212bc00140dd821e2ae2026cb2b00c22d9402681a301ba2c0409581ff063e0e6c9da817f84be012a095c057009903760308b65009a068c25581b6809b01845b2804d01ba04ac1838e9702fe2d7a095c0dd00c22d940268b6916562d9c095804b077205be1ba837f124d04ae20498bd158903765808b2b16d20e8c059806116ca0134c5e8b5f0b9204aa026cb6900c22d94595821d01ba2d842fa818d009605bc580830b11f60c2c13183a3253a24743db8b4d123622fc5b381ff03121bac5b1942104f201320b7c06116ca08740c6804b01ba63748dd822304525614108816e831b01845b28b2b0772230458086d3062606345b3921522f62d8a0c6cb2b07720d6c1ba40dd80c22d9406e86f30dd6012cbf38b6281bb1b1c0308b651656037431e86690cae07fc5b1818d12c2012a0c6c6c70bee062458098dd042e50dca47862683130e8c94e891d1c3a04ae12f8b4c81bb1b344b0920d009501860218b5f1656018402583b901ba2da4095839900ae454c5b390d9043a3e5c5b0412b8d62015c0ff40dd80c2012c59586bb057a235a030c04316be01845b38b2b00ae2da435d95e7123a)))) (q (q (ReplayFast.packedGroup 6 0x57a01ec4d5001e40dc01d902d084e052427384e900c606ec265403b801e40dc00a8f37005e40ecc1180031eae568c239849b1d3600ec01e8f75007e1f94aea812c807f000c7ab8015274e3cda01ec10b2b66472c16a403b801e063a01ad03d048a0f0c7fa402f801e000c253400f80063d5c00a8f3702aa003c2ea802f1f1e031414a803500ca003c0178f8f018a17540018f57002a3cdc0aa80c70c96068481981d9101e20543f487f310ee23bc2a0803b2b0a661476c8001096658cc17984e8807717548a98068806b003c0178f8f018a17540018f57002a3cdc0aa8031008200ec0639033006a1f6c4098af48077003c0178f8f018a17540018f57002a3cdc0aa80310082076c01a80e3206500d6007802f1f1e03142ea80031eae005479b8155084a10ac816902b07aa0a5401780150c9655a40d5402f821a003e00780031eae005479b802f088210ec8169531205640cc0018f570ff221d4ac1402f801e40cc0018f57002a3cdc0858155005e05dc19a85910a8204f43fc803500063d5c00a8f3702aa00c402081010f0e000481e80f30866209201ac0031eae005479b81550062010480a923f0166000407982430fba572c219902b011e40f2017c02f1eea003c8198f8f01e2000c7ab80151e6e042c0aa80350c9605c400985412b6d00d600790331f1e03c401a402f9f1e005479b819d001e40cc07880030bd23d5a007d03b088a00bc0078f8f02ee04142018086801f00bc7ba8445001e000c7ab80ef0bd1003e7ba80151e6e38940078320805f00ec017902b068640ea017c03b005e16f481d402f805e150401e8445020a05dc04380031eae005479b810b02aa00c481d80eb06d248fa01ec02f0a82000c7ab80151e6e042c0aa813d0fe6203c7c7803d17ee3a6a01ed621207500ee017854100063d5c00a8f370216055401d8751212e0bf492296211ed6074c74d84ab1db21a2409e403b805e43642228015000616449848179247e44349eb819a805f161c005802f0ea20bf492290bd1da100d60018f57002a017c79b402f814e40ecb108e9b005e40b4b07902b2c423a6c7c780e9088a005471280a50b0e2a9c0358773202a00d481e89a51fb63ae425f8001247e0a6c01e853a806b405400a8f3700063d5c020842f048e05ba017cf8f00063d5c00a8f370216153401d9502804f40dc0018f57021e129c259957f05a90056a878f8f002a17649be9036802b4df41588003094e40dc7ab8f8f02ae004c2af903b002a40ccb07902b085a00fa00ac0031eae011c81b4005888a3962001c151002a3e3c00185db0bb240cc81d903702da0292001c151002a3e3c001903702da002c00290bd154e162450a8421088a1124816903301e2045a002c003206e002c0b6815101ea00547c7803508760d443b9876b000a569c9e2878302524054815903302c63f6c21588171fea11ec10d8e9a800b000c81b80151f1e031401a83510876002c0b6903d0126432c79b803102ba0754407881110261fa48ea8027008a0f54815842f2076076c01785e1000a01447f190332b3a0d3474d923f0492327a022c15101ea561c641834b011203640678ed8804f1dac21d81511c4a009c08d811d27b61d3c070910d247d00d60019037205a0504819902d084a011400a8f8f018a002c0b6815102221634b318449205640f401a809303b6058c0ae901529be3cda049c2470476024a088c0151f1e0314005816d02a21dcc2c1876b022e569c3c1901502c63f6c0ea8ff5101e20d410d87e902223a6a08bc0151f1e432c79b815d03aa045c4094141802a3e3c0628003206e002c094903d085205040ae90cb1e6d04a60b681512c7a1dcc00a81291f1d05060019037001600547c781d5102605b40a8963d0ee600547c781170253569c09f90151fb6000208bd03d21963cdc0188537005e024a062c0f1018a40ca001c0150ad20ac400a8f8f02ca15a40a880f5022e355c8659823207604a481684270a8a361445388ab10e621dc203840107a24f24001903282534b3c8369073278a18cc2e0411181ea563476c400381e2000c27484e70c8e11ccb89903c81df03a40c48e9a81c7178481d40c581de03a407181111fea3a6c76c84ef018903d60948015028203d481d4141802a04a481985f1095e40b486a8350825305442e480128223389407780e901c63fd474d8ed92b0a5484245849905ad024e0949014802b054400a400f801e3c4200ac1b9012640dc0de8111207600540a09033020a049ec118127087e124444f850f2b4616ca0a0c5d70025005681d85e50baa3dd481b8ed9206610c407384b3272a168c3f88473112a13a400580153046568c2654093812604362f1903a8127054404940e18f0a0d3a049c14b037206f4049941f1e6d024e04980fd01c22a9c0c340e181fa2ad411b85a9154e161c39c81411e1d024e7ba810d1db2024c2c58e9b1e220384036804d0b8a16fc0c2415fa02a08fc0af8fc0831f40ec0c6c01900d9062e86c85bc81eb178400c40c5a6da0a0404a80f51c4a031414f82af1f820ecca90848d05820c0c16c903d0c12364c7f1902b205a07b4b1b88192839062671280f101de038c8198ff51db25614aa886df09160a7c1d982d72a4105c62ed903b2c4240ca0b7cf8f202a058c01881db0baa161c3b991f682bf405471282390486091c7f18ff5207a) (q (ReplayFast.packedGroup 6 0x2c03a828b1d3e39dc1bd800f166d024e0058073006607740018ae50b16002401081e503c2021c058934c810f003c73f407f806601cc001800b0012000401081e101ca01fc043927d21b252b203fc009010e00545864075801e2c32039c03300c9014e2e48b5680670efc01081af03ca07740e895190125009e1718b9f02721cd2010c00b03ca054400981130a7a00d200ad0d9002a008436787b10e661ce439d8027001200cc029834d22f9014e3b9987e8067537c12b87730b0e014c7a4833f1fa20c4c10a4027804261cc00a800f003216b401f82992b4e24cc7de4021802a0bbc86c877306c2009c01086f30dd61b94064804a804300cc8a990d90eb61dcc0108b470d860fa4062863d014a240c5b885cf0b9a2d5c9a18b648067454c86c875b0ee62e0c5a186e50d7a018c42c863d014a4d0c5b085cd12062db2013c01505de43643ad836100da009c5c186e51812170c4868b6d119257e4c808b42804f1d6c01386e50041009e004806d0eb6663c60485c3121a241c5b89207113257e45a383e926ba0cfc29f40218c9200ca00ac3cb001f1dcc00781e500da000c1df90d9002a1b3ca8780730042094c01582148043002410f85710aae3f4419f8f48802b1dcc00781e5000601b41df800106d200540108039004e237c2e185c7160602dc021402780da002407e9375004e57e492280a30736170c58140398f2a1b74055809d2c3e03f422e4021877e436410a94cd0156027401095a4802b07941b4800f000601b41df90d9002a0854a6680ab004203f406185c32bf22dc200ac1e5001e01b41df800906c200e459a80150dba638c02585710de60ee408440398b16065405d400f86d209c400781e50166457c0ba836900da01fc01c8a3f0b86025c8928b74807307943ad80b322be003c59c83bf0012000c1b4802b15561b941b0950f00722e1c36c80b900ea012c1dc998f021102e659c806d20860ee42e185c9012e012c5ba812316b500e63249449067e3d32007c0b322be0efc004800306d200ac555950f001d00ae1df800102ea00ac36980b9056e050c01c83e70df21bec426804b2a420bda007c75b03ca02cc8af83bf00120e7c051800306c2078410f80c7019a10fc30a800f2aa903361cf80a300da3bc419f94492aaa4b04cbb8b26818f01b422485c3114a025a059c0b3010f000c000836907320a0c063908b0b16021c84186310376012c2b282c9067e3b2a064d69d1711011e0239186818f00241b4915f2116021c3188f3b067e3f0a062d4470c0902fe39c87410c3a1854c9840bd9cd60cf474540b9877e208cc2a827f2d3502ce1df8008814f178c02740a59cc253dc2424087a1e64aa408a839080d31b442514041815201b402b836d02a251dc03483552ce6449414b8df7014a010403c8167082a1044118884d27e237640438a131721021e05480572ca6064c29e852300161e5c05380a306da054489281c3125a099c29296811652021c2de40a780160e7c3d0891515c23ab402580a586da59cc2a9858100f215fc13881310789025e01a806c812b0ed400440938ee244c2047c5c300d9023604b980e811302a40364087acda02162e4806c810301b44bf8863046a16e203bc1e703d2000c12c872080e701fc03e81050206081a035d63f2dc60324c32872100fe01f4100401b876e006a034c065005201a403582dd0aae09c2035c029243501a6014808500fa020433a813b0e4202e490d406586da00f202fca8926b901460c18120808f067c15040458d0603ea020c74d019900fe2f08172807b0f1c00183c880770cac1524031826601da017c70513c100a61b680030792007c1898057076d000e005803b0782000c1e18729172a0d5401e802921b2015c3d8924523424d34018910d03d6274c5d082c1012200bc7308fd51dd62654758403da912420c139402980761ca413883c306aa0794036803d005208c43b783590e9a171c026840f0acd00a60148021038600d201ec3c100060c04141403b83ca002c036803b078206e42c5403b82a200d62e3804c80630f049a391a1064d00be86c80be804f57bc1c9401b8506002200acb071741003e324875b25da5a2c48d88bf06721dea004c009000603bc7c740038012000c76c80e72066037c00780152076179409340038012037c00780150006025481d95a93045000e004800f00063d5c00a8f3702aa3a6c0769033094e02f40dd8f751e22023481d93bd3046164c03940098012003c81b801b0bae40ca00dc0090baa13540079037002a3cdcc118535207612440c58ba8801300bc018803b0036009c01f8891001e40dc0018f57002a3cdc08598232076255ccc780190bca40cc00480351db100260079037002a3cdc0018f57001254dcb0a902c806b504401a40318036009c007903700063d5c00a8f370216055401880410f961fcc16a403b8036009c0018f57002a3cdc0858031202a0bec007801502be608a013c00f206e0054218842d086a0494819902b207a031c13f923f2aba2fb424886108037003c81b80031eae005479b803b205a006c3fb93e28037005479b80031eae05544098891003607547c7401ba076006c81985e500d9006e00d803d1ee9006e0079037007640b42138015005e608c0018f571e6e042c0aa80310082009c25780dd1db213a416a801b0ff2190c3ee903d2822) (ReplayFast.packedGroup 6 0x24ac90385c908e62d4c57f935d03f64eca016c02b00430ec400a401d802e1d54015801d004201b402f80528043008400b8755003a2e0c1f486c30bea1cec39c92530b5a07f45ab9805089e2c2c84088c5116e098c13080a3068e012a010c0170eaa00745c186c30bea00ac3ad80fb16e200e405184530a3a0ed436e831f10fa49fcc7a826d0095007600b87550e721ccc015879500c2016c036925301f6028c00e8f3900964ccc38098e1005a00bcb188405002204da00ec02b002e018439c875500b601b492980fb01460c7c49398a716da5c7c2e68b8108da2d8200bc01724e2005c01088cd002e11cc036801d0bee00dc030805300ba17245aa401d80da008400b86d508e6015c02a828100b2014423586d50f2a1be41d08097211e048c0c9801d33822a64b89914080b300ac0368021002e1b54239875b00ae018402991a10b920e6459486b1063e012cbf098cd1aba146ca22804d2ae659ca02ac06d0042005c36a847300ae0154382806100a3171c028804c80ab01b401b80531756172457f403780da008400b86d508e6015c2e3804d0a46423c0918193006e0146ca59124806f1e545d5801d0369008601087950226003c3b88151006e00ca010c0170daa11cc015875b21b24d1c964839900aa11f402c804b00a200845b88701098a01bc5b74051802e014496440598baa5ee459a8b2d15f60bc42e68001009a000c008818c80ab00fc2ea807728e235740c6804b0022013402c831f07721734842805516dd01662e68b2c802f00ac02c807500fe02149a380870d9e61848d0803f07323574025801716da173c5a940178de61b0c00b8b4f15fe2ca42298072802f1b0c379844f002e173c58140178bea09843ef8017115a0bbc174408780c211cc5ab85cf0041021603f80591fc101fe03a8059005601fc03680850d9e2eac427806d0b922bfc59483f703de2d54106804a810b0184029407f80ea016403085ad0f5e618434f8b57229201ee2e8804c80eb01641d880fb23422954030808516ad009e255830b01b60d0490e80271d163b2c0a981dd015a27446b0407384c60c7c2fa875b1cb6165c4a64015802a00f202fcb8307ee670c289863d2686171c5b2405988e600ac02b80591aae016c02f85b530c20342033c02b331e015c6ab84731616268c36786f928be0fa41fb904f1612649c2c3405f8a7a164c02b80591aae00ac02d998f0eb6019c02586f300e61ac41dc83990212468419c833b00be2e0a039c02b331e015c6ab847316622cd41f483f70d9e1be4a2f904f0346161a033c4c504be0294ce18b8280b7138c35e85c70b865fe41438b6116da105c5c04059a68e00bc3d887af07320ec402c80cb005901662d685d500b22cc457d8b2d040614740f28a330ad2063202cc03f0b5a00bc015875b00b22e0c6ae86b10095016636183e90072485c6ae863d00960ee4715403980722c2a017c02b0eb61a7c367802f17062c2c1f480390b5a494c0338519111e2cd201cc0fb16e201cc59a402f8d3200ac239802d329203ec1eb802f16622bec32483e904064154a308fca805f1adc18f802f13462db413184530a3a11b44da8b80805f1b9432496e9314e0bbc79c8a97009500b60158181009a1d6c28d856d30662cc4428814d0d6206fc5c0401980062aec0ef858d003100ae005802b005a015c8a98099005e00e2016c02f0056069402b8399076a002c016817d00b201b494985b103ca1ccc39d91d723020aa202cc00b005e015c01cc5c316e500ce0079180805b2dcc1c68b37161a1b6c94985b10eaa00b422680fe805f00ac0d280570db657e494085af08ca0e641da87390eaa427c0be800b005b028c5868b8504c60c7c1c2885f240e20c4840944b00b500ae0158057005a164c07d800b166d00b6015802d0016015c01590b9166d00b602b80fb192100ae0058033005a0ddc02b8b49161a2dcc1da980521b216b45c280990d860fa4015844b090a138c2e3802f009a105c5c5403380ae002c0168b730066098c1408377063e0e6c01c8b851b620fa45cc88c5127a0bbc570836112f60e14109817d054e44e402685c7013100e602b839b001600b45b9803304c60ddc96485ad013200ac23592c90b5a02643aa86d50d960a043ca803912f6217c41888c900b207ec14980752d4e42940f9863d0742515c37c848480eb0bbc14095a30c2e2ccc02582f12476121202cd1412ffa18f4ad1844328ae2ccc1f9801d090900e623587550daa084c1a08123322a0f7c83697fc8067015c02c402d80ae164c01992c90b6a00e402c92c921b20e641bb802d00a3079400c80110b9a0132016c2630eaa1b5402b88d900f60c3442f86e105de0d1426a8707005a121201cc03321b2015c1da800b161900ce019803900ea060c28e859300ae0c7c0978051100a225c0d881350a7207342b4807f059e2efa03fc3b50dba601400c819080eb015c04a8b0c8073015c01c8b49170a01ce2fa83e908a61b0c131851d1b62223c46287b9116d00e6131851d00ae297c08c8cda80670e6c1cc859306ee015c1ce8b0d0dba60142e68191007e0884026402b80ae06b2010cb3f00c62dc2007c033007a01cc019800903ca000c0f0800f00fe002c03680b5049a00ac168808721b21b74055910d31c60c8c01c846d00a5003e03980330012000c000802103c22b942c5809301ca))) (q (q (ReplayFast.packedGroup 6 0x9e58185cd1601005600a804c80470c6437c8003045a03040a7803c802b1d8c00a801d00460db4013802d063a0e7c9da804b060244e4017402d804e008c3b580150b8e01b40f2816b009e475c90d813f0bdd009e0118015003a0c7c3b1806507324ed402593330059008e0178763003a008c02583b90de61efc493885b002a1ac499f839900c2009c0198052804700bc00a801d006a4cccc388023007e17445ab403f80fe0d5a011c0530046017a01ac6d3054500be2e3806c805b174402a401d806a00bc036802d003a016401f80a7252100fe01680a3316d0076017806d005a13e459a86e500b213bc593838109ea13ec26a9283123a232438782ef03ca0072016c02f00da016459b802d006a011426a84f9007e13d459a86e5004e37ac31e86490662190c598804d0332173437e8b2d21224b8405f4045805e01b40f28035005a2c9c02c8b37014608b4008804d25061734cd28dcb12362cb4598863d323e11acbba86990d9a1b64264804b166a2becb698261004e0bc40384035805e01b40428b2880670c4cb32402d966e00cc017806d004e00b2019c059166e00bc03680a300662ca4277803507fe246c0f2875b117e08b42b480110ef25214026863d0c862cc42e697912582066436b8b2d2bba075c9ec8057013d00d6017806d005b00b459a402f806a00bc02285c3165a148c3cb85d501461be4847909300921b4419b84050369011603185d500b22cd402286bb0b922cdc594998f06625272031c7630ec201340cc85c908da2ca2022c5c300822cb2017c5c9165100b60168b2d19ba0c1c59b875b00b2140c37c9221245e18f4b4d800315f608b4364802e805b59b402697ed0ba22ca437c81f50135009e03a8027005a0e7c0518199008a2c9c03192833346246c598889b117e1b646a0846d0099011603a802d073e009c0cc80451652015e3ad86bb00ae01b4cc785c7293a0cc402640578dfa4c8c02685cd03ea2cb2022c02d073e00ce2e4806d00f659b46c5402d80b20c7c013805700ea61c40258f39124e216c5e6817d0066016403a802700ae0c7cc38804b1e7224a41dc875b00b622fc28d96d1070e479c19d937d1b81009e3108023073e1aec03a83991b5e009cb57802d058a0bbc025826d2d5e5e2410b890d05ca46bc4648701034e2ca2011c0570046016402282d100b5011601180590a7a173402e402386ee190c022806d0b8e01342e4805502a2003c0cf8033339a012c11383b90ad2008a022c08100ce1ae4022831f00e61adc04383990c860ddc372808900963ce41dc8929135a43142a18361042e38440264089b1c64ccc104805502b6173c02e408786ee1d6c04080670d62012c9998055010b1744054804c8103190c1bb86e503ca020447689292e061c2c79c82ef09aa012cc52822d00aa004403d40818c861d6c37288d5117e5e5cbb98779042e0ff441e8545009901fe1bb86bb00fe0e7c46b804b01022d5406d8701033e430c4e2804d0b8e17340368b6f0432156a040c5d10b920224026407f8d76657403f839f04b901fe45f978906c22354bcb82170c860ddc372835502a201342a1837905a501f60058b66803709941dc86f32359005600a801a80ef00540404075802a0a0a039c01518c101be00a8bf080d700545554067802a2afa030c0151cfd017e00a8b9280bb00545ba405b802a2da202cc0151671015e00a8b8c80ab00545ad4053802a2e42028c015076d012600a85bc808b00545c34039802a16ea01bc5ed03c617ba017c569293900b63ae8643025500ae3a6832b023e0582010c7710839007606a83cc802f16dc00ac00b002a069400e804b00561d6c00b83990d6200540178021011e2cb200bc015005e1b6c00e804b0056454c3d880a303de01b4016801701a2170c2e48b0300922d3a017ca6d002900b600a8a6d002a1e54016808d005e3f82016c02b002a16c403681a5003a012c379875b331e170c59683b90d6204241cc802786c200f200ac01d0096005c015875b002a2bf4016846f164d00561da8014803b00740368017006e17242e38027167500de01b8277008900de00e806d0b8e013467e81f8803b005c00e85b10b5a2cfc2e78b3b0b9a009e0cf821c803b005c00e8021234e2c9a010c1a501464a4a00ed805259200ac00e801703ca00845a38b831616639cbdb8a6d0d8a07f45ab8b7108ae01ca010c021117e00ac964875b00ae17bc2f684450ad200442c68779319205b40488e6080431b94c0292c91f52015c47685ef0bda1354008870f31920ad200ec6cf0545005e00b801d004200e42d68475014661cc1cc80270d9e1d54c2c844d006e0ee4842885f31f22d4c2e880a916c100e60138021003a00e4c39803f044500e600b802700421eac01740378546012a017cfbd03ca00442f64027804200743678017243e13e400180150f5617ba00ac0150055008600e86cf08e600bc01083b50365008600b803701460084017802b003a1b3c3aa847300ae01ac01c820303de009c0254039804200bc015806d003a1c1400b875500ce18f4ce14037802e00bc39c946b01f500860158017006e00840514037802e1d54017802b00da007423985c316da112c4d181ef02fd00be00e86cf0056005c3aa847300ae00b4051802f009663346ae8447288a01f4106867c805f01b43ad86f303de1ac41dc83990f7e) (ReplayFast.packedGroup 5 0x1601196648007002c00a800300a2004c0a88771038a67341138011000a001c00e800f001a08ac041826f005d003e0a881c5339a089c03c8011002e003a00ec01d001e1dc40a8819f01ae034c01d8021006200b4012821f0e79000e005801300060f2a004ca710011008e0118008805f118c004402d8c160022015c70503bd00a63828aba804b0fe4004401b80360022010c6fb001100763698008801f003c7f2401b804644e200cc00b0a7a0052004c01d0b8e00241688020801301ac00e85d50012001400c80210a46003c005801d0baa01043b8815130fe0f3200cc00b16ca006400e87a1122a009400d85c9005230ec0cf8cf68053170c00e402585a200742e18c8e803b022c00581e5003a028400a401d8a7a0b441b840198016014a00bd573304d000e0018301210601d40044003800600f400c80a1003a01bc00b8193008208f4113401d8096006482082d10772007200cc03d04ae005400c80230006420c8b1801f063602bc0fb4019a0f6008c00b908322c6007c00c4023800600a40118d570056012469d80290006008c002802b0092355c0128862805700ac0a8800306160c64189802d2d4260a2016c02b00460c2c0148317002e01bc291819302a200b2015c023000a002c0148003002a07dc83d80168047002c00180a1002a1e6429e8033005600d4c768023007207141c583ea805700cc017800b0006028400a853d06260c5c0b6918301ee5304220844914b601a401c802a806b000c1858319305100ce017830b062e000c27c82b3325100be0058003014200543cc830b062e08b453887150e2605641f7836b028a05eca7c81c0805b1dc4c3f82690ace1054729402b82da00da012c00302d20f22010c00b16c9004e0078014801b0cb4012877108da0bfa002c035004200140148586800b00d40018005038a651c0e480f9004200cc00983bd001600fc69d84451da23fcc016813f08c200ac2c78e810b4209443b997b129720944119800d005e378407480bc806b000c00281c50042011400940058042004c0018035000a01160228862800b001469d8045801600fe00b8195002900b60168c6280670ebc0194035806a008426e8112806b0084019c00b002900be5f18fba80270084009402d81b6077a010c3bd03a2008403c8d56804300b400580208057041c18d82b32ebd00860018863000e008401580d0805b008400b402b877a00ac1858317000664a4236826880570c5c014800b011600840018147002e01dc0e38d3a8043054429183bd004216a41488471038500860a885230f2e0ef41aa8b950ee2092c010845f0ace00ac028859f06020ab414e910304d1)) (q (ReplayFast.packedGroup 3 0x60098015032e00340008013002a457c01340018002004c00d8361000a0e6400881e503fe1b2400687a5123622fc0038b5d16e61744004877c800f000400980050732079436480110f4a246c45f801b06c207fc2e785cd00fa2d34003877c80132d3c003c56900110006000806d0026171c021400180260054008915f001e0004014802b03ca005a000c00f002600548af8019000e0002007c019002600540f2913d2ebe0ac418282b3001d006600980150a7a3ef200bc58d05610006025801300020bc4013401385a2000a008c01f0005003e00a853d1b22011c7de400d8a7a000a003c007032a000a003d08f0031) (ReplayFast.packedGroup 0 0x5800300020014006805d0152173402d400580da000416885c700b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44208 : (runProg 6 (evenMask 217) (s44208,get4 s44208 0) p44208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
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
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h26 h42 h46 h47 h63 h64 h78 h79 h91 h96 h106 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s44208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,Z7671,(R u1 Z5 1)⟩,⟨(R u26 Z875 26),Z4398,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1787,Z5226,Z1787,Z1787⟩,⟨Z2560,(R (R Z6446 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z171 68),Z3672,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1076,Z4606,Z1076,Z1076⟩,⟨(R Z1948 u46 46),Z5553,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2718,(R Z6789 u46 46),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z373 68),Z3841,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1210 96),(R Z4759 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2068,Z5734,Z2068,Z2068⟩,⟨(R u117 Z2848 117),Z7076,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z607,(R Z4034 u78 78),Z607,Z607⟩,⟨(R Z1470 u61 61),(R Z4889 u78 78),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2278,Z5866,Z2278,Z2278⟩,⟨Z3086,Z7428,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u91 Z945 91),Z4469,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1818,Z5264,Z1818,Z1818⟩,⟨Z2613,(R (R Z6565 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3715,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1108,Z4629,Z1108,Z1108⟩,⟨Z1972,Z5573,Z1972,Z1972⟩,⟨(R u117 Z2741 117),(R Z6859 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4780 u78 78),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5794,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R Z2910 u128 128),(R Z7114 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z655,Z4162,Z655,Z655⟩,⟨Z1508,Z5104,Z1508,Z1508⟩,⟨(R Z2342 u111 111),(R Z6013 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R Z7482 u64 64) u128 128),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3547,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),Z4517,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z5292,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,(R (R Z6685 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R Z275 u78 78),Z3759,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1129,Z4661,Z1129,Z1129⟩,⟨Z2010,Z5676,Z2010,Z2010⟩,⟨(R u53 Z2758 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3966,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z4842 u78 78),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2189,Z5817,Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4219,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u96 Z1646 96),Z5136,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u47 Z2403 47),(R Z6133 u95 95),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3317,(R (R Z7530 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3595,(R (R Z7836 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z4546,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),Z5525,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2698,Z6738,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z335 4),Z3806,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1174,Z4694,Z1174,Z1174⟩,⟨Z2042,Z5703,Z2042,Z2042⟩,⟨Z2806,(R Z7018 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),(R Z4014 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,(R Z4870 u78 78),Z1394,Z1394⟩,⟨(R Z2238 u111 111),Z5840,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 (R u57 Z3010 57) 63),(R (R Z7282 u64 64) u128 128),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4376,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1712,Z5170,Z1712,Z1712⟩,⟨Z2491,Z6294,Z2491,Z2491⟩,⟨Z3359,(R (R Z7587 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3455,(R (R Z7681 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z897,Z4403,Z897,Z897⟩,⟨Z1792,Z5231,Z1792,Z1792⟩,⟨Z2583,Z6462,Z2583,Z2583⟩⟩,⟨⟨Z175,Z3679,Z175,Z175⟩,⟨Z1088,Z4610,Z1088,Z1088⟩,⟨Z1952,Z5557,Z1952,Z1952⟩,⟨(R u53 Z2725 53),(R Z6802 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z384,Z3860,Z384,Z384⟩,⟨(R u96 Z1216 96),(R Z4763 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2073,Z5740,Z2073,Z2073⟩,⟨Z2878,Z7082,Z2878,Z2878⟩⟩,⟨⟨(R Z622 u15 15),(R Z4042 u78 78),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1479,(R Z4894 u78 78),Z1479,Z1479⟩,⟨(R Z2290 u106 106),Z5958,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3099 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,(R Z7744 u46 46),(R u65 Z33 65)⟩,⟨(R u91 Z954 91),Z4482,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),Z5278,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z228,Z3727,Z228,Z228⟩,⟨Z1115,Z4634,Z1115,Z1115⟩,⟨Z1976,Z5579,Z1976,Z1976⟩,⟨(R u117 Z2745 117),(R Z6874 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u26 Z452 26),Z3883,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4815 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),Z5799,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z7124 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z663,Z4168,Z663,Z663⟩,⟨(R u26 Z1518 26),Z5109,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2347 u111 111),(R (R Z6028 u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3202,Z7501,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3566,(R Z7804 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z4521,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z5296,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2677,(R (R Z6709 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R Z280 u78 78),Z3778,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1137,Z4665,Z1137,Z1137⟩,⟨(R Z2024 u111 111),Z5681,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2762 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z3981 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1369 91),(R Z4846 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2198,Z5821,Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4226,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5157,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u63 (R u47 Z2409 47) 63),(R (R Z6168 u64 64) u128 128),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3325,Z7544,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3611,(R (R Z7848 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u53 Z1043 53),Z4593,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1909 117),Z5529,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2703,(R Z6744 u46 46),Z2703,Z2703⟩⟩,⟨⟨(R u4 Z345 4),Z3826,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1179 u95 95),Z4701,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2055,Z5720,Z2055,Z2055⟩,⟨(R u53 Z2810 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4019 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4874 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2242,Z5845,Z2242,Z2242⟩,⟨(R u121 Z3028 121),Z7297,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4385,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u42 Z1729 42),Z5176,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6310,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3382,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,Z7691,(R u65 Z20 65)⟩,⟨(R Z914 u90 90),Z4407,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1802,Z5249,Z1802,Z1802⟩,⟨Z2601,(R Z6478 u46 46),Z2601,Z2601⟩⟩,⟨⟨(R u1 Z182 1),Z3691,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1097,Z4614,Z1097,Z1097⟩,⟨Z1961,Z5563,Z1961,Z1961⟩,⟨(R u53 Z2731 53),Z6823,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),(R Z4770 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2079,Z5747,Z2079,Z2079⟩,⟨(R Z2884 u64 64),Z7089,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4141,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1496 u95 95),(R Z4899 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2294 u106 106),Z5974,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3103 u128 128),(R (R Z7457 u46 46) u95 95),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,(R Z7755 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,Z4490,Z966,Z966⟩,⟨(R u4 Z1836 4),Z5282,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2658,(R (R Z6652 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨Z243,Z3735,Z243,Z243⟩,⟨Z1119,Z4641,Z1119,Z1119⟩,⟨Z1984,Z5654,Z1984,Z1984⟩,⟨(R u117 Z2750 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3907,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u121 Z1280 121),(R Z4820 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2140 42),Z5804,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7132,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z675 u46 46),Z4177,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1530 96),Z5127,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2388,(R Z6086 u46 46),Z2388,Z2388⟩,⟨(R Z3206 u128 128),Z7510,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3582,(R Z7813 u46 46),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),Z4529,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1877 53),Z5304,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2681,Z6719,Z2681,Z2681⟩⟩,⟨⟨(R Z306 u15 15),Z3784,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1152,Z4674,Z1152,Z1152⟩,⟨(R Z2028 u111 111),Z5687,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2782 117),Z6976,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z3993 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1381 91),(R Z4852 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2217,Z5828,Z2217,Z2217⟩,⟨(R u121 Z2973 121),(R (R Z7214 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z773,Z4233,Z773,Z773⟩,⟨Z1659,Z5161,Z1659,Z1659⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6214,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3337,(R (R Z7560 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3635,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),Z4597,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),Z5535,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2707,Z6769,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z352 4),Z3830,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,Z4713,Z1186,Z1186⟩,⟨Z2059,Z5725,Z2059,Z2059⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7053,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4023 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1430 91),(R Z4879 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u42 Z2254 42),Z5853,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7357,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4389,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,Z5181,Z1750,Z1750⟩,⟨(R (R Z2505 u111 111) u128 128),Z6330,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3390,Z7644,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R (R Z7711 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z938 u27 27),Z4412,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1813,Z5259,Z1813,Z1813⟩,⟨Z2608,Z6514,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z207 65),Z3708,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1102,Z4622,Z1102,Z1102⟩,⟨Z1966,Z5568,Z1966,Z1966⟩,⟨(R u117 Z2737 117),(R Z6844 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1228 96),(R Z4776 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2083,Z5790,Z2083,Z2083⟩,⟨(R Z2906 u128 128),(R Z7098 u95 95),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z645,Z4154,Z645,Z645⟩,⟨Z1500,Z5065,Z1500,Z1500⟩,⟨(R u47 Z2310 47),Z6002,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7467 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3538,(R Z7764 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z4501,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z5287,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2663,(R (R Z6672 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z251,Z3741,Z251,Z251⟩,⟨Z1125,Z4657,Z1125,Z1125⟩,⟨Z2000,Z5672,Z2000,Z2000⟩,⟨(R u53 Z2754 53),Z6893,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z493,Z3950,Z493,Z493⟩,⟨(R u26 Z1299 26),(R Z4824 u78 78),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z5809,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z2933 121),(R (R Z7141 u46 46) u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4206,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u63 Z1568 63),Z5132,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2398 u78 78),Z6110,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u63 (R u47 Z3228 47) 63),Z7520,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3589,(R Z7828 u46 46),(R u4 Z150 4)⟩,⟨(R u68 Z1015 68),Z4538,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1887 53),Z5310,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2694,Z6732,Z2694,Z2694⟩⟩,⟨⟨(R u79 Z322 79),Z3791,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1161,Z4682,Z1161,Z1161⟩,⟨Z2033,Z5694,Z2033,Z2033⟩,⟨(R u117 Z2786 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4002 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z4856 u78 78),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2230,Z5833,Z2230,Z2230⟩,⟨Z2999,(R (R Z7271 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4242,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1694 65),Z5166,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u47 Z2461 47),Z6246,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3352,(R Z7574 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3649,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),Z4602,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,Z5539,Z1931,Z1931⟩,⟨Z2714,Z6781,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z366 68),Z3835,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1198,(R Z4751 u78 78),Z1198,Z1198⟩,⟨Z2064,Z5729,Z2064,Z2064⟩,⟨(R u117 Z2835 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4028 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1448,(R Z4884 u78 78),Z1448,Z1448⟩,⟨Z2273,Z5858,Z2273,Z2273⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7391 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z859,Z4394,Z859,Z859⟩,⟨(R Z1763 u106 106),Z5187,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,(R (R Z7672 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u26 Z882 26),Z4400,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1788,Z5227,Z1788,Z1788⟩,⟨Z2576,Z6450,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z172 68),Z3674,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1077,Z4607,Z1077,Z1077⟩,⟨(R Z1949 u46 46),Z5554,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2721 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3854,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1212,(R Z4760 u78 78),Z1212,Z1212⟩,⟨Z2070,Z5735,Z2070,Z2070⟩,⟨(R Z2857 u127 127),Z7077,(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨Z609,(R Z4037 u78 78),Z609,Z609⟩,⟨(R Z1471 u61 61),(R Z4890 u78 78),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2285,Z5869,Z2285,Z2285⟩,⟨Z3092,(R Z7430 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R (R Z7732 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u91 Z948 91),Z4470,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),Z5265,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,(R (R Z6566 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3716,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1110,Z4630,Z1110,Z1110⟩,⟨Z1973,Z5575,Z1973,Z1973⟩,⟨(R u117 Z2742 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z436,Z3880,Z436,Z436⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4781 u78 78),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2121 121),Z5796,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2911 u128 128),(R (R Z7117 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z657,Z4165,Z657,Z657⟩,⟨Z1509,Z5106,Z1509,Z1509⟩,⟨(R Z2344 u111 111),Z6022,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R (R Z3183 u46 46) u58 58) u61 61),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R (R Z3183 u46 46) u58 58) u61 61),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3550,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z4518,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z5293,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,(R (R Z6686 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z276 u78 78),Z3763,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1131,Z4662,Z1131,Z1131⟩,⟨Z2013,Z5677,Z2013,Z2013⟩,⟨(R u53 Z2759 53),Z6934,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z523,Z3967,Z523,Z523⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z4843 u78 78),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2191,Z5818,Z2191,Z2191⟩,⟨(R u121 Z2938 121),(R Z7159 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4220,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u96 Z1649 96),Z5139,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6149,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3319,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3596,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z4589,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z5526,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2699,(R Z6739 u95 95),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z339 4),Z3808,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1176 u95 95),Z4696,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2044,Z5717,Z2044,Z2044⟩,⟨(R u53 Z2807 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4016 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u26 Z1409 26),(R Z4871 u78 78),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2239,Z5841,Z2239,Z2239⟩,⟨(R u63 (R u57 Z3011 57) 63),(R (R Z7286 u64 64) u128 128),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4377,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u42 Z1720 42),Z5172,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2493,Z6298,Z2493,Z2493⟩,⟨Z3373,(R (R Z7596 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z903,Z4404,Z903,Z903⟩,⟨Z1796,Z5232,Z1796,Z1796⟩,⟨(R Z2584 u58 58),Z6466,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z176 1),Z3684,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,Z4611,Z1090,Z1090⟩,⟨Z1954,Z5559,Z1954,Z1954⟩,⟨(R u53 Z2726 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1217 96),(R Z4764 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2076,Z5743,Z2076,Z2076⟩,⟨(R Z2880 u64 64),Z7085,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z623 u15 15),Z4122,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1481,(R Z4895 u78 78),Z1481,Z1481⟩,⟨(R Z2291 u106 106),Z5962,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3100 u128 128),Z7448,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,(R (R Z7747 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z956,Z4486,Z956,Z956⟩,⟨(R u4 Z1831 4),Z5279,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2645,(R (R Z6626 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z237,Z3729,Z237,Z237⟩,⟨Z1116,Z4636,Z1116,Z1116⟩,⟨Z1977,Z5581,Z1977,Z1977⟩,⟨(R u117 Z2747 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u42 Z453 42),Z3884,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4817 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),Z5800,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z664,Z4169,Z664,Z664⟩,⟨(R u26 Z1519 26),Z5110,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2376,Z6042,Z2376,Z2376⟩,⟨Z3203,Z7502,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3568,Z7806,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z4522,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,Z5298,Z1865,Z1865⟩,⟨Z2678,(R (R Z6710 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z281,Z3780,Z281,Z281⟩,⟨Z1140,Z4666,Z1140,Z1140⟩,⟨(R Z2025 u111 111),Z5682,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2763 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z3982 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1370 91),(R Z4847 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u47 Z2200 47),Z5823,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u121 Z2943 121),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4227,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5158,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u47 Z2412 47),Z6174,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3327,(R (R Z7545 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1044,Z4594,Z1044,Z1044⟩,⟨(R u117 Z1911 117),Z5530,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2704,(R (R Z6747 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z346 4),Z3827,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1180 u95 95),Z4702,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2056,Z5721,Z2056,Z2056⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z7036 u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4020 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4876 u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u42 Z2243 42),Z5847,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7298 u95 95),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z811,Z4386,Z811,Z811⟩,⟨Z1735,Z5178,Z1735,Z1735⟩,⟨(R Z2502 u111 111),Z6318,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3384,Z7637,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R Z7693 u46 46),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),Z4408,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1803,Z5250,Z1803,Z1803⟩,⟨Z2602,(R (R Z6489 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z186 1),Z3692,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1098,Z4615,Z1098,Z1098⟩,⟨Z1963,Z5564,Z1963,Z1963⟩,⟨(R u53 Z2732 53),(R Z6825 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1223 96),(R Z4772 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2080,Z5748,Z2080,Z2080⟩,⟨Z2895,(R Z7091 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z640 79),Z4142,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1497 u95 95),(R Z4901 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2295,Z5978,Z2295,Z2295⟩,⟨(R Z3104 u128 128),(R (R (R Z7460 u64 64) u95 95) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3533,(R (R Z7758 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z4493,Z970,Z970⟩,⟨(R u4 Z1837 4),Z5283,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2659,(R Z6657 u46 46),Z2659,Z2659⟩⟩,⟨⟨Z248,Z3737,Z248,Z248⟩,⟨Z1122,Z4642,Z1122,Z1122⟩,⟨(R u47 Z1986 47),Z5655,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2751 117),Z6887,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3930,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u26 Z1290 26),(R Z4821 u78 78),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u42 Z2145 42),Z5805,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2930 121),(R Z7133 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4178,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1535,Z5129,Z1535,Z1535⟩,⟨(R Z2395 u106 106),(R (R Z6098 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3207 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3583,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),Z4530,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z5305,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2683,(R Z6722 u95 95),Z2683,Z2683⟩⟩,⟨⟨(R u79 Z315 79),Z3786,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1155,Z4677,Z1155,Z1155⟩,⟨(R Z2029 u111 111),Z5688,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2783 117),(R Z6978 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z546,(R Z3994 u78 78),Z546,Z546⟩,⟨(R u91 Z1387 91),(R Z4853 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2219,Z5829,Z2219,Z2219⟩,⟨(R u121 Z2974 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4234,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u1 Z1663 1),Z5162,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u47 (R Z2423 u15 15) 47),(R Z6218 u46 46),(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,⟨Z3339,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3642,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),Z4598,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨Z2709,(R Z6770 u95 95),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z353 4),Z3831,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1189,Z4714,Z1189,Z1189⟩,⟨Z2060,Z5726,Z2060,Z2060⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7058,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4024 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1438 96),(R Z4880 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u42 Z2256 42),Z5854,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3052,(R Z7358 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z843 65),Z4390,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),Z5183,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2506 u128 128),(R Z6334 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3422,Z7650,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R (R Z7717 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z940,Z4413,Z940,Z940⟩,⟨Z1814,Z5260,Z1814,Z1814⟩,⟨Z2609,(R (R Z6530 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z208 65),Z3710,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1103,Z4624,Z1103,Z1103⟩,⟨Z1968,Z5569,Z1968,Z1968⟩,⟨(R u117 Z2738 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1231,(R Z4777 u78 78),Z1231,Z1231⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5791,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2907 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4157,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u26 Z1505 26),Z5066,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6006,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3158,Z7472,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3540,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z4502,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z5288,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,(R Z6673 u46 46),Z2665,Z2665⟩⟩,⟨⟨Z254,Z3750,Z254,Z254⟩,⟨Z1126,Z4658,Z1126,Z1126⟩,⟨Z2004,Z5673,Z2004,Z2004⟩,⟨(R u53 Z2755 53),(R Z6897 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3958,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u26 Z1300 26),(R Z4838 u78 78),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R u42 Z2160 42) u58 58),Z5811,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z2934 121),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4210,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5133,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6122,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u63 (R u47 Z3230 47) 63),(R (R Z7521 u64 64) u128 128),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3591,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z151 4)⟩,⟨(R u68 Z1016 68),Z4541,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1888 53),Z5521,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2695,Z6733,Z2695,Z2695⟩⟩,⟨⟨(R u79 Z327 79),Z3801,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1162,Z4685,Z1162,Z1162⟩,⟨Z2035,Z5695,Z2035,Z2035⟩,⟨(R u117 Z2787 117),(R (R Z7005 u46 46) u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4005 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1391 91),(R Z4857 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2235,Z5835,Z2235,Z2235⟩,⟨(R u63 (R u57 Z3000 57) 63),(R Z7274 u46 46),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R Z784 u32 32),Z4246,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1698 65),Z5167,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u47 Z2463 47),Z6254,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3353,Z7576,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3651,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z4603,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z5540,Z1937,Z1937⟩,⟨Z2715,Z6783,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z367 68),Z3837,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),(R Z4754 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2065,Z5730,Z2065,Z2065⟩,⟨(R u117 Z2836 117),Z7071,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z595,(R Z4029 u78 78),Z595,Z595⟩,⟨Z1450,(R Z4885 u78 78),Z1450,Z1450⟩,⟨Z2274,Z5860,Z2274,Z2274⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z864,Z4395,Z864,Z864⟩,⟨(R Z1764 u106 106),Z5188,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6354,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,Z7660,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R Z7674 u46 46),(R u1 Z8 1)⟩,⟨Z887,Z4401,Z887,Z887⟩,⟨Z1789,Z5228,Z1789,Z1789⟩,⟨(R Z2581 u58 58),Z6453,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u68 Z173 68),Z3675,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1079,Z4608,Z1079,Z1079⟩,⟨(R Z1950 u46 46),Z5555,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2722 53),Z6796,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3858,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1213 96),(R Z4761 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2071,Z5736,Z2071,Z2071⟩,⟨Z2859,(R Z7078 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R Z620 u15 15),(R Z4038 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1472 u61 61),(R Z4891 u78 78),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2287,Z5954,Z2287,Z2287⟩,⟨Z3094,(R (R Z7433 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R Z7735 u95 95),(R u65 Z31 65)⟩,⟨Z950,Z4478,Z950,Z950⟩,⟨(R u4 Z1825 4),Z5266,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,(R (R Z6568 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z219 65),Z3719,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1113,Z4631,Z1113,Z1113⟩,⟨Z1974,Z5577,Z1974,Z1974⟩,⟨(R u117 Z2743 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,⟨(R u57 Z1253 57),(R Z4782 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),Z5797,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z7122,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z658,Z4166,Z658,Z658⟩,⟨Z1510,Z5107,Z1510,Z1510⟩,⟨(R Z2345 u111 111),(R (R Z6025 u64 64) u128 128),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R Z7488 u64 64) u128 128),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3551,Z7801,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),Z4519,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),Z5294,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2672,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z277,Z3775,Z277,Z277⟩,⟨Z1134,Z4663,Z1134,Z1134⟩,⟨Z2016,Z5678,Z2016,Z2016⟩,⟨(R u53 Z2760 53),Z6940,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z3977 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z4844 u78 78),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R u47 Z2194 47),Z5819,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2940 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4222,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5140,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u47 Z2406 47),(R (R Z6165 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3321,Z7540,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3606,(R (R Z7842 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z4590,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z5527,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2700,Z6740,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z340 4),Z3809,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1177 u95 95),Z4697,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2047,Z5718,Z2047,Z2047⟩,⟨(R u63 (R u53 Z2808 53) 63),(R (R Z7026 u64 64) u128 128),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4017 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u26 Z1410 26),(R Z4872 u78 78),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2240 u111 111),Z5843,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3013 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4378,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u42 Z1723 42),Z5174,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2495,Z6302,Z2495,Z2495⟩,⟨Z3375,(R (R Z7601 u46 46) u95 95),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3458,(R (R Z7687 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z911 u90 90),Z4405,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1797,Z5233,Z1797,Z1797⟩,⟨(R Z2585 u58 58),Z6470,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u1 Z180 1),Z3689,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1092,Z4612,Z1092,Z1092⟩,⟨Z1955,Z5561,Z1955,Z1955⟩,⟨(R u53 Z2728 53),(R Z6809 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3862,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1218,(R Z4765 u78 78),Z1218,Z1218⟩,⟨Z2077,Z5744,Z2077,Z2077⟩,⟨(R Z2881 u64 64),Z7087,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4133,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1490,(R Z4896 u78 78),Z1490,Z1490⟩,⟨(R Z2292 u106 106),Z5966,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3101 u128 128),(R Z7449 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R (R Z7753 u64 64) u128 128),Z35⟩,⟨(R u91 Z958 91),Z4488,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),Z5280,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2646,Z6634,Z2646,Z2646⟩⟩,⟨⟨Z238,Z3732,Z238,Z238⟩,⟨Z1117,Z4637,Z1117,Z1117⟩,⟨(R u47 Z1979 47),Z5582,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 Z2748 117),(R Z6879 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z3885,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4818 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2131 u106 106),Z5802,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2927 57),(R Z7128 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z666,Z4170,Z666,Z666⟩,⟨Z1520,Z5111,Z1520,Z1520⟩,⟨Z2377,Z6054,Z2377,Z2377⟩,⟨Z3204,Z7504,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3569,(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),Z4524,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5301,Z1871,Z1871⟩,⟨Z2679,Z6716,Z2679,Z2679⟩⟩,⟨⟨(R Z302 u15 15),Z3782,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1146,Z4668,Z1146,Z1146⟩,⟨Z2026,Z5683,Z2026,Z2026⟩,⟨(R u117 Z2780 117),(R Z6967 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z532 79),(R Z3983 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1375 91),(R Z4850 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u47 Z2207 47),Z5824,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2944 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,Z4229,Z758,Z758⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5159,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6186,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3331,(R (R Z7551 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3620,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),Z4595,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),Z5533,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2705,(R (R Z6763 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z347 4),Z3828,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1181 u95 95),Z4710,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2057,Z5722,Z2057,Z2057⟩,⟨(R u53 Z2818 53),(R Z7049 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4021 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z4877 u78 78),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u42 Z2245 42),Z5848,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3039 121),(R (R Z7306 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4387,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,Z5179,Z1739,Z1739⟩,⟨(R (R Z2503 u111 111) u128 128),Z6322,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3385,Z7641,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R (R Z7696 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z916 u90 90),Z4409,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1805,Z5251,Z1805,Z1805⟩,⟨Z2606,(R (R Z6490 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z202 65),Z3696,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1100,Z4616,Z1100,Z1100⟩,⟨Z1964,Z5566,Z1964,Z1964⟩,⟨(R u53 Z2735 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R Z4773 u78 78),Z1224,Z1224⟩,⟨Z2081,Z5750,Z2081,Z2081⟩,⟨Z2901,Z7093,Z2901,Z2901⟩⟩,⟨⟨(R u79 Z641 79),Z4144,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1498,Z5061,Z1498,Z1498⟩,⟨(R u47 Z2306 47),Z5990,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7461,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3534,(R Z7759 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z4497,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z5285,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2660,Z6666,Z2660,Z2660⟩⟩,⟨⟨Z249,Z3738,Z249,Z249⟩,⟨Z1123,Z4650,Z1123,Z1123⟩,⟨(R u47 Z1988 47),Z5656,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u117 Z2752 117),Z6888,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3938,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u26 Z1291 26),(R Z4822 u78 78),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u42 Z2151 42),Z5807,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2931 121),Z7135,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4182,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1541 96),Z5130,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z6100 u64 64) u128 128),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),Z7514,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3585,(R (R Z7817 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u68 Z1012 68),Z4533,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1883 53),Z5307,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2684,(R Z6727 u46 46),Z2684,Z2684⟩⟩,⟨⟨(R u79 Z316 79),Z3787,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1156,Z4678,Z1156,Z1156⟩,⟨Z2030,Z5689,Z2030,Z2030⟩,⟨(R u117 Z2784 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3996 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z4854 u78 78),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2224,Z5830,Z2224,Z2224⟩,⟨(R u121 Z2977 121),(R Z7253 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4238,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1689 65),Z5163,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R (R Z6230 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3341,(R (R Z7566 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3645,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),Z4600,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,Z5537,Z1925,Z1925⟩,⟨Z2710,(R Z6775 u46 46),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z361 68),Z3832,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1192,Z4721,Z1192,Z1192⟩,⟨Z2061,Z5727,Z2061,Z2061⟩,⟨(R u53 Z2822 53),(R Z7059 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4025 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1439 96),(R Z4881 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u42 Z2258 42),Z5855,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3062,(R (R Z7361 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u65 Z845 65),Z4392,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5184,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6342,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R (R Z7651 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R (R Z7722 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z941 u27 27),Z4414,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1815,Z5261,Z1815,Z1815⟩,⟨Z2610,Z6549,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z212 65),Z3712,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1104,Z4625,Z1104,Z1104⟩,⟨Z1970,Z5570,Z1970,Z1970⟩,⟨(R u117 Z2739 117),(R (R Z6852 u46 46) u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z4778 u78 78),Z1235,Z1235⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5792,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2908,Z7108,Z2908,Z2908⟩⟩,⟨⟨Z653,Z4158,Z653,Z653⟩,⟨(R u26 Z1506 26),Z5067,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2328,Z6009,Z2328,Z2328⟩,⟨(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R Z7473 u64 64) u128 128),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3543,(R (R Z7768 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4505,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z5289,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,(R Z6674 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z264,Z3753,Z264,Z264⟩,⟨Z1127,Z4659,Z1127,Z1127⟩,⟨Z2007,Z5674,Z2007,Z2007⟩,⟨(R u53 Z2756 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3962,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u26 Z1302 26),(R Z4840 u78 78),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z5812,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u121 Z2935 121),(R Z7148 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4217,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 Z1643 96),Z5134,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6129,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z7522 u95 95),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3593,(R (R Z7832 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1018,Z4542,Z1018,Z1018⟩,⟨(R u53 Z1891 53),Z5523,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2696,Z6734,Z2696,Z2696⟩⟩,⟨⟨Z330,Z3803,Z330,Z330⟩,⟨Z1165,Z4686,Z1165,Z1165⟩,⟨Z2036,Z5700,Z2036,Z2036⟩,⟨(R u117 Z2788 117),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4006 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4868 u78 78),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2236 u111 111),Z5838,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3001 57),(R (R Z7277 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4373,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u65 Z1700 65),Z5168,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6274,Z2472,Z2472⟩,⟨Z3355,(R (R Z7577 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3665,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z4604,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1945 u46 46),Z5551,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2716,(R Z6784 u95 95),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z371 68),Z3839,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1207 u32 32),(R Z4756 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2066,Z5732,Z2066,Z2066⟩,⟨(R u117 Z2844 117),Z7072,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z599,(R Z4030 u78 78),Z599,Z599⟩,⟨Z1458,(R Z4886 u78 78),Z1458,Z1458⟩,⟨Z2275,Z5863,Z2275,Z2275⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7397 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z871,Z4396,Z871,Z871⟩,⟨Z1765,Z5190,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6397 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,Z7665,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R (R Z7677 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z891,Z4402,Z891,Z891⟩,⟨Z1790,Z5230,Z1790,Z1790⟩,⟨(R Z2582 u58 58),Z6461,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u68 Z174 68),Z3677,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1087,Z4609,Z1087,Z1087⟩,⟨Z1951,Z5556,Z1951,Z1951⟩,⟨(R u53 Z2724 53),Z6798,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3859,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1215,(R Z4762 u78 78),Z1215,Z1215⟩,⟨Z2072,Z5739,Z2072,Z2072⟩,⟨Z2869,(R (R Z7081 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R Z621 u15 15),(R Z4041 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1473 u61 61),(R Z4892 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2289 u106 106),Z5957,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3098,Z7439,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u65 Z32 65)⟩,⟨(R u91 Z952 91),Z4481,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1827 4),Z5277,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,(R Z6581 u95 95),Z2635,Z2635⟩⟩,⟨⟨Z225,Z3725,Z225,Z225⟩,⟨Z1114,Z4633,Z1114,Z1114⟩,⟨Z1975,Z5578,Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u26 Z446 26),Z3882,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u57 Z1254 57),(R Z4814 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2125 121),Z5798,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),Z7123,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z660,Z4167,Z660,Z660⟩,⟨(R u26 Z1517 26),Z5108,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2346,(R (R Z6026 u64 64) u128 128),Z2346,Z2346⟩,⟨Z3201,(R (R Z7500 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,(R (R Z7802 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),Z4520,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z5295,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2673,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R Z279 u78 78),Z3776,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1135,Z4664,Z1135,Z1135⟩,⟨Z2022,Z5680,Z2022,Z2022⟩,⟨(R u53 Z2761 53),(R Z6942 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z526 79),(R Z3978 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z4845 u78 78),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R u47 Z2196 47),Z5820,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2941 121),(R Z7163 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4225,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5142,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u63 (R u47 Z2407 47) 63),(R (R Z6166 u64 64) u128 128),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3323,(R Z7542 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3609,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),Z4592,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1907 117),Z5528,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2701,Z6743,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z341 4),Z3823,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1178,Z4698,Z1178,Z1178⟩,⟨Z2052,Z5719,Z2052,Z2052⟩,⟨(R u53 Z2809 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4018 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4873 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2241 u111 111),Z5844,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3027 121),(R (R Z7292 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4380,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u42 Z1726 42),Z5175,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2498,Z6306,Z2498,Z2498⟩,⟨Z3376,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,(R Z7688 u95 95),(R u1 Z18 1)⟩,⟨Z913,Z4406,Z913,Z913⟩,⟨Z1799,Z5247,Z1799,Z1799⟩,⟨Z2599,Z6474,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z181 1),Z3690,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1093,Z4613,Z1093,Z1093⟩,⟨Z1959,Z5562,Z1959,Z1959⟩,⟨(R u53 Z2729 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3863,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1219 96),(R Z4766 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2078,Z5745,Z2078,Z2078⟩,⟨(R Z2883 u64 64),Z7088,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z638 79),Z4134,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1495 u95 95),(R Z4898 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2293,Z5970,Z2293,Z2293⟩,⟨Z3102,(R (R Z7452 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,Z7754,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z961 91),Z4489,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),Z5281,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2649,(R (R Z6650 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z242,Z3733,Z242,Z242⟩,⟨Z1118,Z4638,Z1118,Z1118⟩,⟨(R u47 Z1982 47),Z5584,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2749 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z3886,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨(R u121 Z1279 121),(R Z4819 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2138 42),Z5803,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2928 57),Z7131,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z669,Z4174,Z669,Z669⟩,⟨(R u96 Z1528 96),Z5113,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2382,Z6078,Z2382,Z2382⟩,⟨(R Z3205 u128 128),Z7506,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3570,(R (R Z7811 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),Z4526,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z5303,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2680,Z6718,Z2680,Z2680⟩⟩,⟨⟨(R Z303 u15 15),Z3783,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1151,Z4673,Z1151,Z1151⟩,⟨(R Z2027 u111 111),Z5684,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2781 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z3984 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1377 91),(R Z4851 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2213,Z5825,Z2213,Z2213⟩,⟨(R u121 Z2945 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z771,Z4230,Z771,Z771⟩,⟨(R (R u96 Z1658 96) u128 128),Z5160,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u63 (R u47 Z2415 47) 63),Z6206,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3333,(R (R Z7556 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3633,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),Z4596,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z5534,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2706,Z6764,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z351 4),Z3829,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1182,Z4712,Z1182,Z1182⟩,⟨Z2058,Z5723,Z2058,Z2058⟩,⟨(R u53 Z2819 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4022 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1429 91),(R Z4878 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u42 Z2246 42),Z5850,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7342 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z828 1),Z4388,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1744,Z5180,Z1744,Z1744⟩,⟨(R (R Z2504 u111 111) u128 128),Z6326,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3386,(R (R Z7642 u64 64) u128 128),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3475,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u65 Z23 65)⟩,⟨Z917,Z4410,Z917,Z917⟩,⟨Z1808,Z5254,Z1808,Z1808⟩,⟨Z2607,(R (R Z6492 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z206 65),Z3707,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1101,Z4621,Z1101,Z1101⟩,⟨Z1965,Z5567,Z1965,Z1965⟩,⟨(R (R u53 Z2736 53) u61 61),Z6843,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1226 96),(R Z4775 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2082,Z5789,Z2082,Z2082⟩,⟨Z2904,(R (R Z7094 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z644,Z4146,Z644,Z644⟩,⟨(R Z1499 u95 95),Z5064,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u47 Z2308 47),(R Z5994 u95 95),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7466,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3536,(R (R Z7762 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z4498,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z5286,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,(R (R Z6670 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z250,Z3739,Z250,Z250⟩,⟨Z1124,Z4653,Z1124,Z1124⟩,⟨(R u47 Z1995 47),Z5657,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2753,(R Z6892 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3939,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u26 Z1296 26),(R Z4823 u78 78),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z5808,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u121 Z2932 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4198,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5131,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6106,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3209,Z7516,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3586,(R (R Z7822 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u68 Z1013 68),Z4534,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),Z5308,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2693,(R (R Z6730 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u79 Z321 79),Z3789,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1158,Z4681,Z1158,Z1158⟩,⟨Z2032,Z5690,Z2032,Z2032⟩,⟨(R u117 Z2785 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4001 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z4855 u78 78),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2225,Z5832,Z2225,Z2225⟩,⟨(R (R Z2998 u90 90) u106 106),(R (R Z7256 u64 64) u128 128),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4241,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u65 Z1692 65),Z5165,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u47 Z2459 47),Z6234,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3351,Z7567,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3647,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),Z4601,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,Z5538,Z1928,Z1928⟩,⟨Z2713,(R (R Z6778 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z365 68),Z3833,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1195,Z4722,Z1195,Z1195⟩,⟨Z2062,Z5728,Z2062,Z2062⟩,⟨(R u117 Z2833 117),(R Z7064 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4026 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1447,(R Z4883 u78 78),Z1447,Z1447⟩,⟨Z2267,Z5857,Z2267,Z2267⟩,⟨Z3072,(R (R Z7387 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z849 65),Z4393,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),Z5185,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6345 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R (R Z7656 u46 46) u95 95),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z7726 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),Z4416,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1816,Z5262,Z1816,Z1816⟩,⟨Z2611,(R Z6553 u46 46),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z213 65),Z3713,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1105,Z4626,Z1105,Z1105⟩,⟨Z1971,Z5572,Z1971,Z1971⟩,⟨(R u117 Z2740 117),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4779 u78 78),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5793,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R Z2909 u128 128),Z7112,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z654,Z4160,Z654,Z654⟩,⟨(R u26 Z1507 26),Z5103,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2330,Z6010,Z2330,Z2330⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z7478 u64 64) u128 128),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3546,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z4506,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z5290,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2667,Z6682,Z2667,Z2667⟩⟩,⟨⟨Z270,Z3756,Z270,Z270⟩,⟨Z1128,Z4660,Z1128,Z1128⟩,⟨Z2009,Z5675,Z2009,Z2009⟩,⟨(R u53 Z2757 53),(R Z6913 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3963,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u26 Z1305 26),(R Z4841 u78 78),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z5814,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u121 Z2936 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4218,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1644 96),Z5135,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u47 Z2402 47),Z6130,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7525,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3594,(R Z7833 u46 46),(R u4 Z153 4)⟩,⟨Z1023,Z4545,Z1023,Z1023⟩,⟨Z1893,Z5524,Z1893,Z1893⟩,⟨Z2697,Z6736,Z2697,Z2697⟩⟩,⟨⟨Z334,Z3805,Z334,Z334⟩,⟨Z1167,Z4693,Z1167,Z1167⟩,⟨Z2038,Z5702,Z2038,Z2038⟩,⟨(R u117 Z2789 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4007 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z4869 u78 78),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2237 u111 111),Z5839,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3002 57),(R Z7279 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z791 79),Z4374,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1706,Z5169,Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6290 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3357,Z7586,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3671,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1070,Z4605,Z1070,Z1070⟩,⟨(R Z1946 u46 46),Z5552,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2717,Z6787,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z372 68),Z3840,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1208 u32 32),(R Z4757 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2067,Z5733,Z2067,Z2067⟩,⟨(R u117 Z2845 117),(R Z7073 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z605,(R Z4033 u78 78),Z605,Z605⟩,⟨(R Z1469 u61 61),(R Z4887 u78 78),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2276,Z5864,Z2276,Z2276⟩,⟨(R Z3076 u58 58),(R (R Z7410 u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u26 Z873 26),Z4397,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1782,Z5224,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,(R (R Z7666 u64 64) u128 128),Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44208 ok44208)
