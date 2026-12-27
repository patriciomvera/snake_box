import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s39315 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244303) (lf 7305604285601620901902) (lf 155653)) (node (lf 88858040197222780681601030) (lf 1116994971095728186) (lf 8560081973902582349860) (lf 88858040197222780681601030)) (node (lf 1794251) (lf 1008905279020384308) (lf 1794251) (lf 1794251)) (node (lf 9076870067985174806694) (lf 9372063008604333998182) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1253521) (lf 3211601) (lf 1044919782924828692) (lf 1253521)) (node (lf 130304007577741) (lf 1117015861950873696) (lf 936856480001851452) (lf 130304007577741)) (node (lf 14698602707) (lf 1116994970222805046) (lf 14698602707) (lf 14698602707)) (node (lf 7584194605) (lf 1022407285433204758) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812111379) (lf 3375485) (lf 7674566193072293806102) (lf 1812111379)) (node (lf 33538661834789) (lf 1026915279751790636) (lf 33538661834789) (lf 33538661834789)) (node (lf 136903762043081) (lf 8265123232001670463546) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007219) (lf 96763667513392) (lf 2007219) (lf 2007219))) (node (node (lf 2214813719) (lf 837768495663366196) (lf 828746997858500634) (lf 2214813719)) (node (lf 1040439) (lf 963865983540707374) (lf 1040439) (lf 1040439)) (node (lf 53332555800657) (lf 8855419057754612645974) (lf 53332555800657) (lf 53332555800657)) (node (lf 136905641107641) (lf 1044912086343385100) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1138823) (lf 3227941) (lf 8560027918612425900046) (lf 1138823)) (node (lf 3825541159) (lf 126452763508812) (lf 8117360117232259432486) (lf 3825541159)) (node (lf 14027415751) (lf 981883680853688372) (lf 14027415751) (lf 14027415751)) (node (lf 108807751488355205487591464) (lf 76972458213388) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403045515) (lf 3473755) (lf 990882084149297172) (lf 10403045515)) (node (lf 91277957880799342247591950) (lf 1080990363332509798) (lf 7969930296323065118788) (lf 91277957880799342247591950)) (node (lf 134155184259268) (lf 1080981565829988406) (lf 134155184259268) (lf 134155184259268)) (node (lf 8523751535) (lf 1022408385213284378) (lf 8523751535) (lf 8523751535))) (node (node (lf 5838675991) (lf 119855693643783) (lf 8191102048734865047574) (lf 5838675991)) (node (lf 1098979476296319140) (lf 1116987273641558060) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245001371) (lf 9371972912422530613306) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389566565) (lf 1022439173552586808) (lf 8389566565) (lf 8389566565))) (node (node (lf 188431) (lf 1116991672560844852) (lf 7674584212968361459744) (lf 188431)) (node (lf 11953832472922519257092) (lf 9150422825756193669166) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709890961569) (lf 9298239994716249522262) (lf 123709890961569) (lf 123709890961569)) (node (lf 14020088513050675347548) (lf 738667308729532428) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1155205) (lf 3522869) (lf 972855590743670798) (lf 1155205)) (node (lf 15637815465) (lf 1026938371845161046) (lf 8560118009296671146032) (lf 15637815465)) (node (lf 1071971074081079438) (lf 8486484157588052852788) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9150666052579048063144) (lf 1022408384407977998) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171471) (lf 3359079) (lf 936849882931986452) (lf 1171471)) (node (lf 62125695672361) (lf 1144050653720461432) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653084887) (lf 1144037459110920246) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129454063665) (lf 87967574491168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825475609) (lf 1080958477495304236) (lf 972859988790181910) (lf 3825475609)) (node (lf 11511308765289750265880) (lf 8855446056262632734764) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810651) (lf 1117010363385823308) (lf 1810651) (lf 1810651)) (node (lf 8121147447) (lf 1022431477776384068) (lf 8121147447) (lf 8121147447))) (node (node (lf 11208532131) (lf 125351036895237) (lf 7969822190140798730272) (lf 11208532131)) (node (lf 15503794375) (lf 9298122879135705120814) (lf 15503794375) (lf 15503794375)) (node (lf 1859747) (lf 9150621008329054142554) (lf 1859747) (lf 1859747)) (node (lf 2089209) (lf 882782497342455820) (lf 2089209) (lf 2089209)))) (node (node (node (lf 598023) (lf 3178821) (lf 693636807732150292) (lf 598023)) (node (lf 6862972516324592599178) (lf 1080983766262743130) (lf 990893079265771576) (lf 6862972516324592599178)) (node (lf 12396716473473078722576) (lf 9150620987438333214772) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941707) (lf 124806381305876) (lf 1941707) (lf 1941707))) (node (node (lf 3288604689) (lf 3441009) (lf 1044957166320730132) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 6862999537914772619308) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061472918) (lf 963872580610654266) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175145169) (lf 1022424878559035428) (lf 16175145169) (lf 16175145169))) (node (node (lf 12550627475) (lf 1008901982968873006) (lf 8191345243114743496726) (lf 12550627475)) (node (lf 137451504222362) (lf 9372062976718496792620) (lf 137451504222362) (lf 137451504222362)) (node (lf 123710025195735) (lf 1117018059967332428) (lf 123710025195735) (lf 123710025195735)) (node (lf 66527500640313) (lf 1130525567025397852) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125905692565667) (lf 139647037456438) (lf 7969930276531855818784) (lf 125905692565667)) (node (lf 7047094345) (lf 9298185929530488422446) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 9372026976508780085344) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293443) (lf 5903633721598635327502) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 8559982882616152113166) (lf 548871)) (node (lf 96218610196643) (lf 1144016568389681157) (lf 8560118002699601379364) (lf 96218610196643)) (node (lf 44535388921869) (lf 1135006070465806388) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642343) (lf 9372081028500401651824) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646745) (lf 3408215) (lf 828750296124751892) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1144037459580928096) (lf 1044943972181000252) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 119852807847990) (lf 14698569875) (lf 14698569875)) (node (lf 8389501005) (lf 82470016352278) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403111059) (lf 3473789) (lf 8560009908611962896406) (lf 10403111059)) (node (lf 33538930286613) (lf 1135001672419295276) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272217) (lf 9150566947541339553850) (lf 15101272217) (lf 15101272217)) (node (lf 2023603) (lf 1022424879364341808) (lf 2023603) (lf 2023603))) (node (node (lf 2214780943) (lf 963869285364187188) (lf 936833390257602586) (lf 2214780943)) (node (lf 1515681) (lf 1035923578652377134) (lf 1515681) (lf 1515681)) (node (lf 12986944728738600517712) (lf 8412724221582542372950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136904835801273) (lf 6789077436038792790028) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1204363) (lf 3211559) (lf 792711603769704462) (lf 1204363)) (node (lf 7046766629) (lf 131950455947340) (lf 7674674288259443916838) (lf 7046766629)) (node (lf 16040730823) (lf 1116991671688069172) (lf 16040730823) (lf 16040730823)) (node (lf 136905372803303) (lf 1022431474018287628) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3318163) (lf 936839987327189012) (lf 13624369291)) (node (lf 96218744414351) (lf 1135033558995271782) (lf 8560289157077627813956) (lf 96218744414351)) (node (lf 52232775721031) (lf 1008926169741606966) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735087) (lf 1022424877887946778) (lf 8523735087) (lf 8523735087))) (node (node (lf 83573018345606) (lf 837764097616855084) (lf 7674638250666331865110) (lf 83573018345606)) (node (lf 3825655847) (lf 8412679162496524402732) (lf 3825655847) (lf 3825655847)) (node (lf 9224362949183415074970) (lf 9371981919621785370682) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2040053) (lf 124807723647036) (lf 2040053) (lf 2040053))) (node (node (lf 1318945) (lf 1144013270325116980) (lf 6789149504627947126816) (lf 1318945)) (node (lf 15369543875) (lf 981880382318805038) (lf 15369543875) (lf 15369543875)) (node (lf 15101272273) (lf 9372081014206750490710) (lf 15101272273) (lf 15101272273)) (node (lf 114852565098911132447113276) (lf 6494001588452941152268) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 122887) (lf 3227961) (lf 8560172033800502018062) (lf 122887)) (node (lf 3154485291) (lf 1117010364258517078) (lf 972874282441343024) (lf 3154485291)) (node (lf 1712209) (lf 9371927873127721943092) (lf 1712209) (lf 1712209)) (node (lf 9150666052578913616040) (lf 124804099702798) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 96216999387275) (lf 3178857) (lf 114354578489364) (lf 96216999387275)) (node (lf 11216124826914795094032) (lf 6641611587432091074604) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415255) (lf 1135032458745249846) (lf 135804250415255) (lf 135804250415255)) (node (lf 13577312605488242360368) (lf 1022431475360464928) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12416393367) (lf 1135001673023848492) (lf 7674728322658879438870) (lf 12416393367)) (node (lf 16711622837) (lf 8486529189186280128556) (lf 16711622837) (lf 16711622837)) (node (lf 2072797) (lf 1026940568519524428) (lf 2072797) (lf 2072797)) (node (lf 7986798679) (lf 1044959921273897028) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013854883) (lf 126452897726518) (lf 936836688792485920) (lf 12013854883)) (node (lf 127008023044291) (lf 8855419035764380090414) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 9298239996915272777818) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 16980517089) (lf 999876089398919180) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 335897) (lf 3293509) (lf 828744798566531092) (lf 335897)) (node (lf 26941055082509) (lf 1135026961791287386) (lf 8117450199120411656248) (lf 26941055082509)) (node (lf 15101206673) (lf 9298239976024551850036) (lf 15101206673) (lf 15101206673)) (node (lf 1958091) (lf 124807723646996) (lf 1958091) (lf 1958091))) (node (node (lf 10805715087) (lf 3391859) (lf 7305604289999667413014) (lf 10805715087)) (node (lf 3557187619) (lf 8264952087519248678956) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769431) (lf 1035930175722324026) (lf 66526963769431) (lf 66526963769431)) (node (lf 8892402629997261095088) (lf 1022439172210409508) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698373275) (lf 1035923580867362862) (lf 720660606801412122) (lf 14698373275)) (node (lf 68723570860077) (lf 810743595539005486) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070935) (lf 1117019159478976588) (lf 14967070935) (lf 14967070935)) (node (lf 113643491687329514818043960) (lf 5903597691702104670220) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 125906229469349) (lf 963872583899070522) (lf 8117540257918819696672) (lf 125906229469349)) (node (lf 14564270279) (lf 9298194936729743179822) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 9150621013826612281444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178761) (lf 6789077437138304417806) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 720654009731645454) (lf 286739)) (node (lf 783718705347707014) (lf 117656670355532) (lf 990882084149493796) (lf 783718705347707014)) (node (lf 44535388872717) (lf 8043618184630142189620) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 124803965157388) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1006739467) (lf 3211609) (lf 936836688792256532) (lf 1006739467)) (node (lf 1433647) (lf 1035953267681312868) (lf 1044949469739221052) (lf 1433647)) (node (lf 14832836805) (lf 131948912148534) (lf 14832836805) (lf 14832836805)) (node (lf 16980517101) (lf 1130517865746268182) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161240211) (lf 3383707) (lf 8560027923010472411158) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 8043618180232095678508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 8486511182484352008250) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 1130525564072607792) (lf 1859795) (lf 1859795))) (node (node (lf 6375612431) (lf 1008905281503756340) (lf 7674737332057157451802) (lf 6375612431)) (node (lf 97322144410151951708749891) (lf 1144009971319881774) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321437) (lf 9298167937122211463254) (lf 15101321437) (lf 15101321437)) (node (lf 1007707) (lf 6493947545257412608012) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597587) (lf 3457325) (lf 8117360104038119899150) (lf 1597587)) (node (lf 11342766245) (lf 138547525812300) (lf 8191246172719034187814) (lf 11342766245)) (node (lf 14966939847) (lf 8265105214304626065460) (lf 14966939847) (lf 14966939847)) (node (lf 136904835915945) (lf 1044959917515800588) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652990688889487364) (lf 3490145) (lf 882802288551657492) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 1117024658043895920) (lf 8191327260602071187536) (lf 8781442908838841073806)) (node (lf 103367511432038939215151174) (lf 1117012562409111606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718439) (lf 1022435873004388378) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 981879285692973100) (lf 8560081966206000955414) (lf 1253401)) (node (lf 3691307031) (lf 9298122878036193493036) (lf 3691307031) (lf 3691307031)) (node (lf 68725987057755) (lf 9298276008120105762874) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549813) (lf 118753900298300) (lf 16980549813) (lf 16980549813))) (node (node (lf 1319065) (lf 8926101558) (lf 792721499374354464) (lf 1319065)) (node (lf 56630687899719) (lf 1116988373153185838) (lf 56630687899719) (lf 56630687899719)) (node (lf 8302034753247350751392) (lf 9298167939321234718810) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14093884496544902529118) (lf 7969786150348663422988) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1171591) (lf 3440955) (lf 8191291195521168441358) (lf 1171591)) (node (lf 11611234467) (lf 1144031962022789206) (lf 7674737344151785357360) (lf 11611234467)) (node (lf 53331750395921) (lf 9150593965840568942644) (lf 53331750395921) (lf 53331750395921)) (node (lf 909411) (lf 1022435872199081998) (lf 909411) (lf 909411))) (node (node (lf 1187857) (lf 3309929) (lf 127550328635412) (lf 1187857)) (node (lf 11879702697) (lf 7895990184446622285868) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068487) (lf 1135033558256894006) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194321) (lf 1022439171941974048) (lf 16175194321) (lf 16175194321))) (node (node (lf 14564139161) (lf 810743599364210734) (lf 8191246163922941165590) (lf 14564139161)) (node (lf 16711622809) (lf 9371972904725949218860) (lf 16711622809) (lf 16711622809)) (node (lf 6510338139) (lf 1144034160575987788) (lf 6510338139) (lf 6510338139)) (node (lf 16712130791) (lf 1022435876628267088) (lf 16712130791) (lf 16712130791))) (node (node (lf 55528894308389) (lf 131950455947318) (lf 1044923081459990560) (lf 55528894308389)) (node (lf 4899528773) (lf 8412724199592309817390) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644037) (lf 9372081016405773746266) (lf 134705812644037) (lf 134705812644037)) (node (lf 2040049) (lf 8191345237617185357836) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1187975) (lf 3227975) (lf 936831191234035732) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 1144034160575987719) (lf 7969930289725995352120) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 9372080995515052818484) (lf 6107619411) (lf 6107619411)) (node (lf 2056395) (lf 124809065988116) (lf 2056395) (lf 2056395))) (node (node (lf 11879456909) (lf 3375481) (lf 8559982887014198624278) (lf 11879456909)) (node (lf 12148170915) (lf 9150395803058917769260) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 1144016568389828666) (lf 66526963769369) (lf 66526963769369)) (node (lf 974931) (lf 91266109374502) (lf 974931) (lf 974931))) (node (node (lf 14832328845) (lf 1116988374160179246) (lf 8191075029336124031002) (lf 14832328845)) (node (lf 3959873583) (lf 8412526041208705155118) (lf 3959873583) (lf 3959873583)) (node (lf 1144037465621479638) (lf 1135039055815114828) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905775456473) (lf 639588116927201292) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8412526037914533249156) (lf 1008908580172857402) (lf 8560280130087163756576) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 9372026949020989390894) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 9298240002412830916708) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293449) (lf 7674521152677973508110) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 8117288046444081840142) (lf 1138821)) (node (lf 1035923583015338118) (lf 123154228576332) (lf 8191345250811324891172) (lf 1035923583015338118)) (node (lf 100344237589254090412032012) (lf 8855274923874838855732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 1022407284762116108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3342681) (lf 828752495148040212) (lf 9597722763)) (node (lf 3288719375) (lf 1117018060974129252) (lf 999920069864292412) (lf 3288719375)) (node (lf 1098999269854691524) (lf 981902372551442486) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980484269) (lf 1044959918186889238) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 3506559) (lf 7305658333195195957270) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 9150422824656682041388) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584816600607743361050) (lf 9371954898024021098554) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007157) (lf 1022424879901212728) (lf 2007157) (lf 2007157))) (node (node (lf 6375563287) (lf 1026919680147488820) (lf 6493992592248802672672) (lf 6375563287)) (node (lf 14161600707) (lf 8264979110216524578862) (lf 14161600707) (lf 14161600707)) (node (lf 15101321425) (lf 8855473100950141190230) (lf 15101321425) (lf 15101321425)) (node (lf 2056411) (lf 7231844329804901122060) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3244337) (lf 7674674275065304383502) (lf 106501)) (node (lf 11879653541) (lf 981902375571374166) (lf 828759092486406192) (lf 11879653541)) (node (lf 16040648847) (lf 9298122882434240004148) (lf 16040648847) (lf 16040648847)) (node (lf 136904835899561) (lf 1130488178395004942) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731940491) (lf 3424613) (lf 990888681219162132) (lf 9731940491)) (node (lf 1450033) (lf 1144046255204073479) (lf 8191345279398627213400) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 1035951066443415606) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114718383) (lf 1022407286104293408) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 1026915282100977708) (lf 8117396137233185439766) (lf 5972893719)) (node (lf 66524279136309) (lf 9150566939844758159404) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 1008923970718318668) (lf 15101305051) (lf 15101305051)) (node (lf 2023543) (lf 138003608223804) (lf 2023543) (lf 2023543))) (node (node (lf 1843361) (lf 119855827861558) (lf 8191147090228696973344) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 9150612001129799385178) (lf 811043) (lf 811043)) (node (lf 1148555360443678942) (lf 7231952416195958210572) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 57349) (lf 3309885) (lf 8560262105793049591822) (lf 57349)) (node (lf 12550791339) (lf 1026940570734198874) (lf 8191327243009885143088) (lf 12550791339)) (node (lf 12396716473473078755400) (lf 8855464075059188760628) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 109412288176133264657432618) (lf 124804636262420) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3457387) (lf 1044949469739221012) (lf 5435957263)) (node (lf 11879686289) (lf 9150368781461153497132) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 1144046255204073526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057856689) (lf 1022413883442593828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6107127827) (lf 963865986695086126) (lf 8560226081394077073430) (lf 6107127827)) (node (lf 94905178115550791936065562) (lf 9150666019036560490540) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451415) (lf 1135030259721961548) (lf 69825364451415) (lf 69825364451415)) (node (lf 16577781975) (lf 1044959922079203408) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274414891845003001860) (lf 138547391594550) (lf 7674737335355692335136) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 9371954891426951331886) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 9371972933313251541088) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162371) (lf 792711602964168718) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187973) (lf 3375437) (lf 720660604922314772) (lf 1187973)) (node (lf 97318390292621) (lf 1035951068523839584) (lf 8191327247407931654200) (lf 97318390292621)) (node (lf 1761491) (lf 1008908577555300406) (lf 1761491) (lf 1761491)) (node (lf 1941613) (lf 1022401787874983958) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 3473785) (lf 6789122477532624715798) (lf 14027202705)) (node (lf 837768498751226002) (lf 94563100704812) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272279) (lf 8855401027962940342330) (lf 15101272279) (lf 15101272279)) (node (lf 2023669) (lf 1022435873809694758) (lf 2023669) (lf 2023669))) (node (node (lf 14765260954) (lf 1144009971790233646) (lf 792718200839471130) (lf 14765260954)) (node (lf 8523309103) (lf 9297969756748374245422) (lf 8523309103) (lf 8523309103)) (node (lf 53332690051105) (lf 1144052852273938508) (lf 53332690051105) (lf 53332690051105)) (node (lf 16712114393) (lf 738667307118788620) (lf 16712114393) (lf 16712114393))) (node (node (lf 56628003282983) (lf 1035930175722176519) (lf 6789194542823244169252) (lf 56628003282983)) (node (lf 1663051) (lf 837768490630168628) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 9372081021903331885156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260685) (lf 8559964868217642598414) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 7674539167076483022862) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1116994971229945914) (lf 828752495416639524) (lf 88859811084653856798556166)) (node (lf 1663115) (lf 1026919677798301748) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 9372081023002843512934) (lf 1908841) (lf 1908841))) (node (node (lf 1384593) (lf 3244369) (lf 738678302235164692) (lf 1384593)) (node (lf 130303739076749) (lf 1135030259721961477) (lf 990899676335603772) (lf 130303739076749)) (node (lf 14430134467) (lf 1135009369000722486) (lf 14430134467) (lf 14430134467)) (node (lf 8389501029) (lf 1022408384944848918) (lf 8389501029) (lf 8389501029))) (node (node (lf 3422724115) (lf 3391869) (lf 7969714098252183502870) (lf 3422724115)) (node (lf 33538661834773) (lf 1035922479140749356) (lf 33538661834773) (lf 33538661834773)) (node (lf 136903762043033) (lf 8412697184591615311930) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056439) (lf 124806381404208) (lf 2056439) (lf 2056439))) (node (node (lf 2214813711) (lf 98964972601396) (lf 7674674281662374150170) (lf 2214813711)) (node (lf 1040431) (lf 981880382318624814) (lf 1040431) (lf 1040431)) (node (lf 53332555800609) (lf 9150566962934502342742) (lf 53332555800609) (lf 53332555800609)) (node (lf 16712016089) (lf 5903633720499123699724) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1204359) (lf 3260709) (lf 747675607495917582) (lf 1204359)) (node (lf 7046766631) (lf 126452897726540) (lf 8191147093527231856678) (lf 7046766631)) (node (lf 14966989003) (lf 1008905279020564532) (lf 14966989003) (lf 14966989003)) (node (lf 132506789404901) (lf 124803965485068) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3490139) (lf 999889283538255892) (lf 11476787339)) (node (lf 97318524510351) (lf 1117019159478976519) (lf 8560226106682844512324) (lf 97318524510351)) (node (lf 134155184308420) (lf 1117010363385823286) (lf 134155184308420) (lf 134155184308420)) (node (lf 7584210991) (lf 1022413882771505178) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838659603) (lf 139647037456389) (lf 8560036930209727168534) (lf 5838659603)) (node (lf 134152566751396) (lf 1135001672419475500) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956933029675210) (lf 8855473085556978401338) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566517) (lf 1130525564609478712) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375530511) (lf 1116991672695062580) (lf 8191093047033168429088) (lf 6375530511)) (node (lf 11953940559313576148996) (lf 9297996778346138517550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101305041) (lf 9372026971011221946454) (lf 15101305041) (lf 15101305041)) (node (lf 14020088513050675347516) (lf 7674584201973245181964) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1351813) (lf 3359031) (lf 990869989521588238) (lf 1351813)) (node (lf 15637881001) (lf 1035945571099918422) (lf 882802288551755824) (lf 15637881001)) (node (lf 1071978771065159822) (lf 8855419039062914973748) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8855486620552901755048) (lf 1022413881966198798) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3154255887) (lf 3408231) (lf 972878680487821332) (lf 3154255887)) (node (lf 62125695672337) (lf 1144050653854679160) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 1035953265466703926) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992464) (lf 124805307662368) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959257) (lf 1080958476085460999) (lf 990874387568099350) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 9150593961442522431532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353243) (lf 1135024762163740748) (lf 16980353243) (lf 16980353243)) (node (lf 8523800679) (lf 1022435875822960708) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476967587) (lf 125353251864630) (lf 8191183119025716002848) (lf 11476967587)) (node (lf 127008023060679) (lf 9371909855430677545006) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 9298194960918998990938) (lf 1876069) (lf 1876069)) (node (lf 2089201) (lf 936825693676208140) (lf 2089201) (lf 2089201)))) (node (node (node (lf 204817) (lf 3195205) (lf 720658405899026452) (lf 204817)) (node (lf 1417261) (lf 1080983766396960858) (lf 999900278654730296) (lf 1417261)) (node (lf 15101206729) (lf 9298194940028278063156) (lf 15101206729) (lf 15101206729)) (node (lf 1941675) (lf 124806918242324) (lf 1941675) (lf 1941675))) (node (node (lf 5436088337) (lf 3457393) (lf 5903651740395191353366) (lf 5436088337)) (node (lf 1466419) (lf 810742496027377708) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 981886979388571706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175145137) (lf 1022425978070679588) (lf 16175145137) (lf 16175145137))) (node (node (lf 14698111123) (lf 1008901983103090734) (lf 8560280124589605617686) (lf 14698111123)) (node (lf 1126002723126591642) (lf 9372080991117006307372) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321435) (lf 1135032458745249868) (lf 15101321435) (lf 15101321435)) (node (lf 13872496543863466164312) (lf 1044959923018727518) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125906229436579) (lf 102263507484730) (lf 8117504229121800667168) (lf 125906229436579)) (node (lf 7047159881) (lf 9371972905825460846638) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 9298276029010826690656) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 6051207674188580175886) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 6125039686479826386958) (lf 155659)) (node (lf 127004935774371) (lf 1144016568860000314) (lf 882795691481989156) (lf 127004935774371)) (node (lf 42336231399437) (lf 1144013269854765108) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243913) (lf 9372081032898448162936) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1646761) (lf 3424599) (lf 87964957016084) (lf 1646761)) (node (lf 1062946280693907596) (lf 1144037459110920199) (lf 972891874627551292) (lf 1062946280693907596)) (node (lf 14832836819) (lf 123151745384502) (lf 14832836819) (lf 14832836819)) (node (lf 8389500973) (lf 1022424877619511318) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013723795) (lf 3506557) (lf 6789140491931134230550) (lf 12013723795)) (node (lf 31339638464533) (lf 1144008871808253996) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 9298140900131284402234) (lf 16711885001) (lf 16711885001)) (node (lf 2056419) (lf 1022425978875985968) (lf 2056419) (lf 2056419))) (node (node (lf 270359) (lf 981883680853491717) (lf 972862187813437466) (lf 270359)) (node (lf 1450145) (lf 1080959575597170734) (lf 1450145) (lf 1450145)) (node (lf 12986944728738600517664) (lf 8486511197877514797142) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9187586568371679461560) (lf 7674521151578461880332) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1335435) (lf 3227943) (lf 7231916388498450808846) (lf 1335435)) (node (lf 3825606697) (lf 136348368306252) (lf 8117396146029278461990) (lf 3825606697)) (node (lf 14027382927) (lf 1135006070465986612) (lf 14027382927) (lf 14027382927)) (node (lf 132506789404873) (lf 1022435872064864268) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 1044926379994693652) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 1144040758115811430) (lf 7969930297422576746566) (lf 131403384938639)) (node (lf 52232775720983) (lf 1026940568519524406) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194343) (lf 1022425977399590938) (lf 16175194343) (lf 16175194343))) (node (node (lf 963853893275631750) (lf 94566926090284) (lf 7969786155846221561878) (lf 963853893275631750)) (node (lf 3825655831) (lf 8486466138791496826924) (lf 3825655831) (lf 3825655831)) (node (lf 9224371956382669815962) (lf 9150666026733141884986) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114357) (lf 108858295500860) (lf 16712114357) (lf 16712114357))) (node (node (lf 6509830169) (lf 1144013270459334708) (lf 7305658338692754096160) (lf 6509830169)) (node (lf 15369576645) (lf 1008901980485681198) (lf 15369576645) (lf 15369576645)) (node (lf 123709622460577) (lf 8412724223781565628506) (lf 123709622460577) (lf 123709622460577)) (node (lf 16980549869) (lf 6789194529629104635916) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 188423) (lf 3277113) (lf 8117459183229922230286) (lf 188423)) (node (lf 3959791659) (lf 1117010364392734806) (lf 990888681219260464) (lf 3959791659)) (node (lf 53331750395977) (lf 8412724202890844700724) (lf 53331750395977) (lf 53331750395977)) (node (lf 909421) (lf 1022424877082640398) (lf 909421) (lf 909421))) (node (node (lf 11745239183) (lf 3211625) (lf 118753161871380) (lf 11745239183)) (node (lf 11216124826914660876304) (lf 783720896786710572) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976631495) (lf 1144039658134208566) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577312604388730732592) (lf 1130517866417356832) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563877015) (lf 1144008872278605868) (lf 8191237156723686408214) (lf 14563877015)) (node (lf 136901614280873) (lf 8855464070661142249516) (lf 136901614280873) (lf 136901614280873)) (node (lf 1826911) (lf 1080983764853276748) (lf 1826911) (lf 1826911)) (node (lf 7986798647) (lf 1022431477910601798) (lf 7986798647) (lf 7986798647))) (node (node (lf 8338730055520019054755) (lf 131948911968261) (lf 972865486348320800) (lf 8338730055520019054755)) (node (lf 15503909063) (lf 9150566940944269787182) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076771388835266596) (lf 9372026973210245202010) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 2072817) (lf 1044912086343712780) (lf 2072817) (lf 2072817)))) (node (node (node (lf 598041) (lf 3342661) (lf 82467398795284) (lf 598041)) (node (lf 33538393350157) (lf 1135026961925505114) (lf 7674737348549831868472) (lf 33538393350157)) (node (lf 16174948497) (lf 9372026952319524274228) (lf 16174948497) (lf 16174948497)) (node (lf 1958059) (lf 124807857881108) (lf 1958059) (lf 1958059))) (node (node (lf 11879456911) (lf 3424627) (lf 7674539171474529533974) (lf 11879456911)) (node (lf 3557187603) (lf 8412526040109193527340) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348761) (lf 1080966172667117626) (lf 53332287348761) (lf 53332287348761)) (node (lf 974965) (lf 1044959919126413348) (lf 974965) (lf 974965))) (node (node (lf 981886983751221386) (lf 1080959577006932014) (lf 7305631313796454940698) (lf 981886983751221386)) (node (lf 68723570810925) (lf 7896017207143898185774) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612375) (lf 1135033558256894028) (lf 140202699612375) (lf 140202699612375)) (node (lf 16712130793) (lf 6051171644292049518604) (lf 16712130793) (lf 16712130793))) (node (node (lf 125906229502117) (lf 981886982274367546) (lf 8191327234213792120864) (lf 125906229502117)) (node (lf 15638012103) (lf 9371981913024715604014) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 9298194966416557129828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211529) (lf 675618013457858574) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 7305631307199385174030) (lf 548883)) (node (lf 8486285992611741450374) (lf 117656804573260) (lf 999889283538452516) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 8264979113515059462196) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454227497) (lf 1022399588180606988) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812045835) (lf 3227993) (lf 972865486348091412) (lf 1812045835)) (node (lf 26941189349415) (lf 1080989263820882020) (lf 990910671452045372) (lf 26941189349415)) (node (lf 16443482329) (lf 136347495530550) (lf 16443482329) (lf 16443482329)) (node (lf 16175177901) (lf 1022435872735952918) (lf 16175177901) (lf 16175177901))) (node (node (lf 945853788618670227) (lf 3408255) (lf 6494001593950499291158) (lf 945853788618670227)) (node (lf 93091568007182266614972436) (lf 8264979109117012951084) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 104576584825608357357961290) (lf 8855446063959214129210) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1859763) (lf 1044959919931719728) (lf 1859763) (lf 1859763))) (node (node (lf 778273) (lf 1008905279020367879) (lf 7969930273233320935450) (lf 778273)) (node (lf 13356277955) (lf 837765193303277614) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 9371954913417183887446) (lf 123710025179345) (lf 123710025179345)) (node (lf 1007675) (lf 6051252709085342334988) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597603) (lf 3522861) (lf 8191147080333092323342) (lf 1597603)) (node (lf 11879653543) (lf 139646903238732) (lf 8117504232420335550502) (lf 11879653543)) (node (lf 13624729743) (lf 8412679166894570913844) (lf 13624729743) (lf 13624729743)) (node (lf 136905372803301) (lf 1022399588314824718) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 891809487940616212) (lf 9887797105876965343236)) (node (lf 1071953480082866318) (lf 1135039056419192944) (lf 8560262142076933308496) (lf 1071953480082866318)) (node (lf 103367511432038939215151126) (lf 1135026961187029046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1958119) (lf 1022439171539320858) (lf 1958119) (lf 1958119))) (node (node (lf 1677910037) (lf 1008900883457245228) (lf 828744798835245078) (lf 1677910037)) (node (lf 93696104703966975552176150) (lf 9371909854331165917228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 68725718605901) (lf 9372062984415078187066) (lf 68725718605901) (lf 68725718605901)) (node (lf 2007269) (lf 120952923586620) (lf 2007269) (lf 2007269))) (node (node (lf 15100813465) (lf 9060319286) (lf 7231916398394055458848) (lf 15100813465)) (node (lf 56630687883331) (lf 1135002771931103278) (lf 56630687883331) (lf 56630687883331)) (node (lf 827491) (lf 9371954915616207143002) (lf 827491) (lf 827491)) (node (lf 17114783983) (lf 8191147079233580695564) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1237127) (lf 3473723) (lf 8560226076996030562318) (lf 1237127)) (node (lf 12550774955) (lf 1144031962157006934) (lf 7969930285327948841008) (lf 12550774955)) (node (lf 62127843418129) (lf 9298167918430513791028) (lf 62127843418129) (lf 62127843418129)) (node (lf 909387) (lf 1022439170734014478) (lf 909387) (lf 909387))) (node (node (lf 1140973581) (lf 3342697) (lf 999906875724562452) (lf 1140973581)) (node (lf 11879702673) (lf 8043564137036567134252) (lf 11879702673) (lf 11879702673)) (node (lf 122609976533143) (lf 1144040757645852726) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175194289) (lf 1130525562998865952) (lf 16175194289) (lf 16175194289))) (node (node (lf 972878685320454294) (lf 95666437537838) (lf 7969930271034297679894) (lf 972878685320454294)) (node (lf 1116994424494424216) (lf 8855473077860397006892) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825498701911) (lf 1026943867054456908) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712130775) (lf 1130522267685158992) (lf 16712130775) (lf 16712130775))) (node (node (lf 55528894341157) (lf 136348368306230) (lf 7305793446681575456800) (lf 55528894341157)) (node (lf 5436416071) (lf 8486511175887282241582) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644005) (lf 8486529217773582450784) (lf 134705812644005) (lf 134705812644005)) (node (lf 2040033) (lf 675618010907705358) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1253511) (lf 3260743) (lf 972859988789870612) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 1144034161180262490) (lf 8117504242315940200504) (lf 90673421238059478307651596)) (node (lf 5839151171) (lf 102259682132022) (lf 5839151171) (lf 5839151171)) (node (lf 2056363) (lf 124809468690452) (lf 2056363) (lf 2056363))) (node (node (lf 14026940557) (lf 3408249) (lf 6051252714582900473878) (lf 14026940557)) (node (lf 12148170899) (lf 9297969755648862617644) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 8043744288718243676218) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 811091) (lf 1022424878693253158) (lf 811091) (lf 811091))) (node (node (lf 14832377997) (lf 1135002772535476270) (lf 8560009910810986151962) (lf 14832377997)) (node (lf 483383) (lf 8486313017503677579310) (lf 483383) (lf 483383)) (node (lf 1843297) (lf 1144046255204073548) (lf 1843297) (lf 1843297)) (node (lf 136905775456441) (lf 7674485122781442850828) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8412526040113556504708) (lf 1026922978548154426) (lf 8560289137286418513952) (lf 8412526040113556504708)) (node (lf 14564335817) (lf 9298276001523035996206) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 9372026978707803340900) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326217) (lf 7969669057857863204878) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 8191075022739054264334) (lf 1204357)) (node (lf 1384489) (lf 123154362794060) (lf 8560280132286187012132) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 9150422829054728552500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642281) (lf 1022408384273760268) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3359067) (lf 90163980304404) (lf 10403029131)) (node (lf 7449485359) (lf 1135032459349426276) (lf 1044956066809086012) (lf 7449485359)) (node (lf 120960776290500) (lf 1008923970718318646) (lf 120960776290500) (lf 120960776290500)) (node (lf 1135039063399366828) (lf 1022405086678351898) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1243022085866012676) (lf 95666437472263) (lf 7674593214670058078230) (lf 1243022085866012676)) (node (lf 101167217918116) (lf 9371783753541599313964) (lf 101167217918116) (lf 101167217918116)) (node (lf 104576584825607806998102042) (lf 8486529196882861523002) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389599349) (lf 1022425979412856888) (lf 8389599349) (lf 8389599349))) (node (node (lf 221199) (lf 1035926879268028468) (lf 6789140497428692369440) (lf 221199)) (node (lf 8338874188302428700867) (lf 8412553062806469427246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321377) (lf 9298194958719975735382) (lf 15101321377) (lf 15101321377)) (node (lf 2056379) (lf 7674566187574735667212) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3260721) (lf 8117396132835138928654) (lf 172037)) (node (lf 12416524453) (lf 1008923973201428566) (lf 7674674293757002055728) (lf 12416524453)) (node (lf 16040845455) (lf 9371909858729212428340) (lf 16040845455) (lf 16040845455)) (node (lf 136905372803273) (lf 1022405085873045518) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11610988683) (lf 3457381) (lf 999895880608120852) (lf 11610988683)) (node (lf 62125695688749) (lf 1144046255808168048) (lf 8560289168072744091736) (lf 62125695688749)) (node (lf 122610110882003) (lf 1080987063388209206) (lf 122610110882003) (lf 122610110882003)) (node (lf 1958063) (lf 1022408385615937568) (lf 1958063) (lf 1958063))) (node (node (lf 2214797333) (lf 1035922481221517356) (lf 8191183113528157863958) (lf 2214797333)) (node (lf 66524279119913) (lf 9298140892434703007788) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218715) (lf 1026938369496236108) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523817079) (lf 127550328954940) (lf 8523817079) (lf 8523817079))) (node (node (lf 1335331) (lf 123154228576310) (lf 8560081971703559094304) (lf 1335331)) (node (lf 12027736550504451858438) (lf 8486466139891008454702) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1876195) (lf 9298185953719744233562) (lf 1876195) (lf 1876195)) (node (lf 17114833121) (lf 7674674273965792755724) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 139271) (lf 3350935) (lf 8191345238716696985614) (lf 139271)) (node (lf 11745452171) (lf 1026940570868416602) (lf 8560262124484747264048) (lf 11745452171)) (node (lf 12396644407632368042000) (lf 9150611980239078457396) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958125) (lf 124805307432980) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 3285391) (lf 999917870841004052) (lf 2214731789)) (node (lf 16174686381) (lf 9297942734051098345516) (lf 16174686381) (lf 16174686381)) (node (lf 8191327264458147414166) (lf 1135043453861691446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175177937) (lf 1022418281489170468) (lf 16175177937) (lf 16175177937))) (node (node (lf 6107127819) (lf 963865986829303854) (lf 8117540252421261557782) (lf 6107127819)) (node (lf 102816351084699) (lf 9298239971626505338924) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087639) (lf 1144037459110920268) (lf 6376087639) (lf 6376087639)) (node (lf 1144050661371723990) (lf 1022439175700070488) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 95119098552483) (lf 138546787041287) (lf 7969885240535582031904) (lf 95119098552483)) (node (lf 5973286981) (lf 8486529190285791756334) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 9371981940512506298464) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195139) (lf 999877188910219278) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253509) (lf 3440973) (lf 792718200033984532) (lf 1253509)) (node (lf 95119232770189) (lf 1035951068658057312) (lf 8191345261806441168952) (lf 95119232770189)) (node (lf 1794259) (lf 1026922976333217846) (lf 1794259) (lf 1794259)) (node (lf 7584194661) (lf 1130488178931875862) (lf 7584194661) (lf 7584194661))) (node (node (lf 7674638256168252850316) (lf 3506553) (lf 720658407778156566) (lf 7674638256168252850316)) (node (lf 1482805) (lf 963864884029079596) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 9150548933142830039098) (lf 14564384969) (lf 14564384969)) (node (lf 2056437) (lf 1130525563401519142) (lf 2056437) (lf 2056437))) (node (node (lf 120957017735308) (lf 1144009971319816199) (lf 7674638252865355120666) (lf 120957017735308)) (node (lf 1040443) (lf 9371756733043346669614) (lf 1040443) (lf 1040443)) (node (lf 53332690018385) (lf 8265123247394833252438) (lf 53332690018385) (lf 53332690018385)) (node (lf 16712114361) (lf 792710503452540940) (lf 16712114361) (lf 16712114361))) (node (node (lf 56628540153895) (lf 1035930177937129530) (lf 792723698397610020) (lf 56628540153895)) (node (lf 5167996995) (lf 98961147215924) (lf 5167996995) (lf 5167996995)) (node (lf 9076870068535266394278) (lf 9298240003512342544486) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293453) (lf 5903651735997144842254) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 7969687072256372719630) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1135009369605242938) (lf 7674674287159932289060) (lf 88859811120682653817520134)) (node (lf 14698504387) (lf 1080962874132054068) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 9298276037806919712880) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646737) (lf 3260753) (lf 747685501624123412) (lf 1646737)) (node (lf 792728653582860428) (lf 1135030260326170720) (lf 1044942872669356092) (lf 792728653582860428)) (node (lf 14430134419) (lf 1144016568389681206) (lf 14430134419) (lf 14430134419)) (node (lf 7315693645) (lf 1022413882503069718) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570207763) (lf 3416479) (lf 8117288050842128351254) (lf 5570207763)) (node (lf 29140480991253) (lf 1080958476085542956) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 8486484160886587736122) (lf 15101272265) (lf 15101272265)) (node (lf 2023651) (lf 96765278126128) (lf 2023651) (lf 2023651))) (node (node (lf 270363) (lf 98965106819124) (lf 8191183115727181119514) (lf 270363)) (node (lf 12416589985) (lf 1008901980485500974) (lf 12416589985) (lf 12416589985)) (node (lf 53332555735073) (lf 9298140915524447191126) (lf 53332555735073) (lf 53332555735073)) (node (lf 16712016057) (lf 6124994649384040972300) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1335431) (lf 3309861) (lf 8117315068041846112270) (lf 1335431)) (node (lf 3288670245) (lf 131950321729612) (lf 8560081975002093977638) (lf 3288670245)) (node (lf 14027415695) (lf 1026919677798481972) (lf 14027415695) (lf 14027415695)) (node (lf 136904835916005) (lf 1022424876948422668) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3539291) (lf 1044925280483049492) (lf 13624270987)) (node (lf 97318524477583) (lf 1117019160485757030) (lf 8560262135479863541828) (lf 97318524477583)) (node (lf 1761367) (lf 1135024762163740726) (lf 1761367) (lf 1761367)) (node (lf 8523735143) (lf 1022418280818081818) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838921751) (lf 783720902088310828) (lf 6789194535126662774806) (lf 5838921751)) (node (lf 134152768102564) (lf 1144008871808434220) (lf 134152768102564) (lf 134152768102564)) (node (lf 9224371956933029675162) (lf 9150620990736868098106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852564533) (lf 1044959920468590648) (lf 7852564533) (lf 7852564533))) (node (node (lf 778263) (lf 1135006071070359604) (lf 8560027928508030550048) (lf 778263)) (node (lf 11953940561512800755716) (lf 9371783754641110941742) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123709890896033) (lf 9298276023513268551766) (lf 123709890896033) (lf 123709890896033)) (node (lf 14020088513050675216444) (lf 7969732107153134878732) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1613957) (lf 3178809) (lf 999877188910546958) (lf 1613957)) (node (lf 8560118009301034123428) (lf 1080981567239487574) (lf 891809487940714544) (lf 8560118009301034123428)) (node (lf 1071978771065127054) (lf 9150566944242804670516) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9150634525732254580904) (lf 1022418280012775438) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3154239499) (lf 3424615) (lf 990893079265738772) (lf 3154239499)) (node (lf 11215841098488869093392) (lf 1144052852743716988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415303) (lf 1080989262411497526) (lf 135804250415303) (lf 135804250415303)) (node (lf 13577312605488510992432) (lf 1022424878290599968) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5973155865) (lf 1116987274514333740) (lf 999881586957058070) (lf 5973155865)) (node (lf 12416622761) (lf 9298167914032467279916) (lf 12416622761) (lf 12416622761)) (node (lf 16980386013) (lf 1144031961552699468) (lf 16980386013) (lf 16980386013)) (node (lf 8523800663) (lf 1022438074846249028) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013838499) (lf 125351036895239) (lf 8560118000500578123808) (lf 12013838499)) (node (lf 14430036163) (lf 8265123225404600696878) (lf 14430036163) (lf 14430036163)) (node (lf 57731139018789) (lf 9371981937213971415130) (lf 57731139018789) (lf 57731139018789)) (node (lf 2089185) (lf 972854491232043020) (lf 2089185) (lf 2089185)))) (node (node (node (lf 335889) (lf 3227973) (lf 747680004065902612) (lf 335889)) (node (lf 26941055131661) (lf 1117012563281772634) (lf 1044936275599523896) (lf 26941055131661)) (node (lf 16174948553) (lf 9371981916323250487348) (lf 16174948553) (lf 16174948553)) (node (lf 1958115) (lf 6644269076) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 3482023) (lf 6493947550754970746902) (lf 5436219409)) (node (lf 3691421747) (lf 7896017206044386557996) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1008908577555447866) (lf 1777753) (lf 1777753)) (node (lf 132506789224625) (lf 1022431475628900388) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627467) (lf 1026916381478387758) (lf 8560289131788860375062) (lf 12550627467)) (node (lf 33539064504365) (lf 810743594062610478) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321431) (lf 1144039658134208588) (lf 15101321431) (lf 15101321431)) (node (lf 13872496543863466164280) (lf 1130531064717836382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413531813) (lf 102263641702458) (lf 8191291205416773091360) (lf 99517413531813)) (node (lf 13490512069) (lf 8855473078959908634670) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 9372063005305799114848) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 6124994650483552600078) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3326229) (lf 6493974567954688507918) (lf 286731)) (node (lf 127005338443943) (lf 1144016568389681159) (lf 936838887815741476) (lf 127005338443943)) (node (lf 51132727140421) (lf 837768491838160948) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243881) (lf 16845135932) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7379454317793767374980) (lf 3490135) (lf 882793492458504212) (lf 7379454317793767374980)) (node (lf 1062944631225090188) (lf 1144037459715145824) (lf 990906273405468732) (lf 1062944631225090188)) (node (lf 14564352197) (lf 125351037075510) (lf 14564352197) (lf 14564352197)) (node (lf 7315497005) (lf 1022425977131155478) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 3539325) (lf 738672806287671318) (lf 14161207443)) (node (lf 33538661720085) (lf 837764093791649836) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711884953) (lf 9371927876426256826426) (lf 16711884953) (lf 16711884953)) (node (lf 2056403) (lf 1022431476434206768) (lf 2056403) (lf 2056403))) (node (node (lf 6375612439) (lf 981883683739484212) (lf 999883785980313626) (lf 6375612439)) (node (lf 12349472928) (lf 1116988373153005614) (lf 12349472928) (lf 12349472928)) (node (lf 12986944728738600452128) (lf 8855446079352376918102) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1024123) (lf 8191029985643268849676) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3309863) (lf 7674638246268285353998) (lf 1597579)) (node (lf 7046832169) (lf 136348502523980) (lf 8560118003799113007142) (lf 7046832169)) (node (lf 16040845521) (lf 1144013269854945332) (lf 16040845521) (lf 16040845521)) (node (lf 132506789404841) (lf 1022439170599796748) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3408225) (lf 828759092217905172) (lf 1155085)) (node (lf 792729753094504590) (lf 1144040758250029158) (lf 8117504250012521594950) (lf 792729753094504590)) (node (lf 48934106488855) (lf 1035947767908483126) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974511) (lf 1022431474957811738) (lf 1974511) (lf 1974511))) (node (node (lf 117657945956486) (lf 94563100622855) (lf 8117360108436166410262) (lf 117657945956486)) (node (lf 31339772698647) (lf 8855401020266358947884) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 9298239979323086733370) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 114355853721660) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830161) (lf 102263507337270) (lf 7674593220167616217120) (lf 6509830161)) (node (lf 1026930679425286276) (lf 1026916379263598638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101272225) (lf 8855446081551400173658) (lf 15101272225) (lf 15101272225)) (node (lf 1139548161054703836) (lf 792710504258076684) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 319495) (lf 3309881) (lf 8560181040999756775438) (lf 319495)) (node (lf 3959808043) (lf 1135024762768031830) (lf 999895880608219184) (lf 3959808043)) (node (lf 62127843418185) (lf 8486511179185817124916) (lf 62127843418185) (lf 62127843418185)) (node (lf 893003) (lf 1022425976594284558) (lf 893003) (lf 893003))) (node (node (lf 11745222795) (lf 3228009) (lf 120952453562388) (lf 11745222795)) (node (lf 11879702701) (lf 6862972516317008347180) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631447) (lf 1080990361923141686) (lf 122609976631447) (lf 122609976631447)) (node (lf 16175194345) (lf 1022435873407041568) (lf 16175194345) (lf 16175194345))) (node (node (lf 12416458905) (lf 1144008871808172039) (lf 7674737329858134196246) (lf 12416458905)) (node (lf 136901614280857) (lf 9150611975841031946284) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690034775) (lf 1117012562409111628) (lf 53332690034775) (lf 53332690034775)) (node (lf 7986667575) (lf 1022435875957178438) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 131950321729590) (lf 990879885126238240) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9298140893534214635566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132933) (lf 9298276025712291807322) (lf 130307766132933) (lf 130307766132933)) (node (lf 2072801) (lf 8560226075896518934540) (lf 2072801) (lf 2072801)))) (node (node (node (lf 598057) (lf 3162439) (lf 882787994900283412) (lf 598057)) (node (lf 33538124849165) (lf 1144034160575987717) (lf 7969885253729721565240) (lf 33538124849165)) (node (lf 1080987069898621072) (lf 9298276004821570879540) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1859787) (lf 124808529051668) (lf 1859787) (lf 1859787))) (node (node (lf 14026940559) (lf 3506547) (lf 7969687076654419230742) (lf 14026940559)) (node (lf 3959873587) (lf 8486313016404165951532) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 1116994970222952506) (lf 66526426882073) (lf 66526426882073)) (node (lf 958547) (lf 1022413883576811558) (lf 958547) (lf 958547))) (node (node (lf 10805797005) (lf 1080959577141149742) (lf 7674566195271317061658) (lf 10805797005)) (node (lf 1423171021246464044) (lf 8043591159733843034158) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 17114587355) (lf 1144040757645852748) (lf 17114587355) (lf 17114587355)) (node (lf 16712130777) (lf 6493893502061884063756) (lf 16712130777) (lf 16712130777))) (node (node (lf 6641602578041397330052) (lf 1008908577555300357) (lf 8560262115688654241824) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 9150666020136072118318) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777063) (lf 9371981942711529554020) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227913) (lf 7231799294908138962958) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 7674566188674247294990) (lf 548899)) (node (lf 1035920284480454790) (lf 119855693643852) (lf 1044925280483246116) (lf 1035920284480454790)) (node (lf 51132458639373) (lf 8412553066105004310580) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500738633) (lf 1022401787203895308) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5033271307) (lf 3277145) (lf 999887084514967572) (lf 5033271307)) (node (lf 3288719399) (lf 1080989262411497479) (lf 999917870841004092) (lf 3288719399)) (node (lf 16443449541) (lf 138546787221558) (lf 16443449541) (lf 16443449541)) (node (lf 16980484325) (lf 1022439171270885398) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 747680005542428694) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 8412553061706957799468) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357961242) (lf 9150593969139103825978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1728691) (lf 101161714024504) (lf 1728691) (lf 1728691))) (node (node (lf 1812127759) (lf 1008905281637974068) (lf 8560226083593100328986) (lf 1812127759)) (node (lf 13624713411) (lf 7896044228741662457902) (lf 13624713411) (lf 13624713411)) (node (lf 15101321433) (lf 8855464093750886432854) (lf 15101321433) (lf 15101321433)) (node (lf 2072827) (lf 6493974566855176880140) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 8560081961807954444302) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 139647037456460) (lf 8560226090190170095654) (lf 12416524455)) (node (lf 14966939791) (lf 8855401024664405458996) (lf 14966939791) (lf 14966939791)) (node (lf 132506789388489) (lf 1130485979371716622) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 936845484885409812) (lf 81000834017446539126980612)) (node (lf 1071953480082833550) (lf 1135039056553410672) (lf 8191345275000580702288) (lf 1071953480082833550)) (node (lf 103367511405016791359471638) (lf 1144034160575987766) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16040911023) (lf 1130525562596212762) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797335) (lf 1026915281966759980) (lf 7674674279463350894614) (lf 2214797335)) (node (lf 1515577) (lf 8412697176895033917484) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 9372080998813587701818) (lf 68725987057741) (lf 68725987057741)) (node (lf 16443547829) (lf 122052435230780) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319057) (lf 117656670355510) (lf 7674638256163890004000) (lf 1319057)) (node (lf 12027664485213765386246) (lf 1144009971320061998) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843875) (lf 8486529214475047567450) (lf 843875) (lf 843875)) (node (lf 17114783967) (lf 8560081960708442816524) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1368199) (lf 3506491) (lf 8117540248023215046670) (lf 1368199)) (node (lf 11611234443) (lf 1008926172224684122) (lf 8191291214212866113584) (lf 11611234443)) (node (lf 62128917192777) (lf 9371954894725486215220) (lf 62128917192777) (lf 62128917192777)) (node (lf 811083) (lf 1130525561790906382) (lf 811083) (lf 811083))) (node (node (lf 2214731791) (lf 3359083) (lf 1044943972181000212) (lf 2214731791)) (node (lf 16174686383) (lf 8264925065921484406828) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068439) (lf 1117024657037197366) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175177961) (lf 1044959918857977888) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269787) (lf 837765197128482862) (lf 8117504223624242528278) (lf 1269787)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 6510338135) (lf 1080987063388209228) (lf 6510338135) (lf 6510338135)) (node (lf 17114783975) (lf 1022439175163199568) (lf 17114783975) (lf 17114783975))) (node (node (lf 88253503491431971867082756) (lf 136347495350279) (lf 7674728328156437577760) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 9150593962542034059310) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 8855464099248444571744) (lf 128108474179749) (lf 128108474179749)) (node (lf 1974497) (lf 693632409685622798) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1384583) (lf 3293511) (lf 999881586956746772) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1026943867054456837) (lf 8191291218610912624696) (lf 90673421238057828838834188)) (node (lf 6107586627) (lf 963872580610506806) (lf 6107586627) (lf 6107586627)) (node (lf 1663147) (lf 138003608223764) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 3424633) (lf 6125039690877872898070) (lf 11879587985)) (node (lf 12550824099) (lf 9371756731943835041836) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 8265105217603160948794) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 679987) (lf 1022425978204897318) (lf 679987) (lf 679987))) (node (node (lf 10738679948) (lf 1135002772669693998) (lf 6494001596149522546714) (lf 10738679948)) (node (lf 8523309111) (lf 8855247898978539700270) (lf 8523309111) (lf 8523309111)) (node (lf 53332690051161) (lf 1135043453861691468) (lf 53332690051161) (lf 53332690051161)) (node (lf 136905775325369) (lf 8559928838321111941132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8412526040113757855876) (lf 1035930175722176517) (lf 747687702123823140) (lf 8412526040113757855876)) (node (lf 15638077641) (lf 9372062977818008420398) (lf 15638077641) (lf 15638077641)) (node (lf 131407143297191) (lf 9298276031209849946212) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195149) (lf 8117243010447808053262) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 8560009904213916385294) (lf 1335429)) (node (lf 2751782949) (lf 125353251864652) (lf 6789194543922755797030) (lf 2751782949)) (node (lf 100344827939107644646129676) (lf 9371783757939645825076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807456308923179341512744) (lf 1022413881831981068) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 3391835) (lf 882795691481792532) (lf 11476770955)) (node (lf 25841409253391) (lf 1144039658604183652) (lf 1044957166320730172) (lf 25841409253391)) (node (lf 134155184308434) (lf 1026938369496236086) (lf 134155184308434) (lf 134155184308434)) (node (lf 1957999) (lf 1130491477735243802) (lf 1957999) (lf 1957999))) (node (node (lf 1243022086067363844) (lf 9060319237) (lf 7969741119849947774998) (lf 1243022086067363844)) (node (lf 1098979476296319140) (lf 1026915279751970860) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350171) (lf 9150611983537613340730) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121131109) (lf 1022431476971077688) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375563279) (lf 1035926879402246196) (lf 738678303845810208) (lf 6375563279)) (node (lf 1613893) (lf 8486340039101441851438) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 9371981935014948159574) (lf 123709890961617) (lf 123709890961617)) (node (lf 2072701) (lf 8560009903114404757516) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3309873) (lf 8191183109130111352846) (lf 303109)) (node (lf 15637749925) (lf 1008923973335646294) (lf 7969822198936891752496) (lf 15637749925)) (node (lf 1071978771065159878) (lf 8265123228703135580212) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 136905372803241) (lf 1130491476929937422) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11611021453) (lf 3506533) (lf 1044931877552914452) (lf 11611021453)) (node (lf 62125695688745) (lf 1135043454465704056) (lf 8560289170271767347292) (lf 62125695688745)) (node (lf 119311441748167) (lf 1117015860944044086) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974385) (lf 1022413883174158368) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 1035922479140667399) (lf 8560117995003019984918) (lf 3825410069)) (node (lf 66524279119897) (lf 9371927868729675431980) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305051) (lf 1035945568885194828) (lf 15101305051) (lf 15101305051)) (node (lf 8121147495) (lf 127558583386172) (lf 8121147495) (lf 8121147495))) (node (node (lf 2617548835) (lf 123151745204231) (lf 828750296393383968) (lf 2617548835)) (node (lf 12027736550504384708614) (lf 8855401021365870575662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892579) (lf 9371972930014716657754) (lf 1892579) (lf 1892579)) (node (lf 2089213) (lf 8117396131735627300876) (lf 2089213) (lf 2089213)))) (node (node (node (lf 204807) (lf 3547567) (lf 8560280120191559106574) (lf 204807)) (node (lf 12550758563) (lf 1035947769988956250) (lf 8191345257408394657840) (lf 12550758563)) (node (lf 12396716465226405969936) (lf 9371972909123995729972) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941731) (lf 124805575901204) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 3375473) (lf 1044953867785797652) (lf 3288473613)) (node (lf 16174686377) (lf 9371729710346070769708) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571222) (lf 1144050653250650166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175177905) (lf 90166597746724) (lf 16175177905) (lf 16175177905))) (node (node (lf 6107389979) (lf 981880385204600878) (lf 8191327228716233981974) (lf 6107389979)) (node (lf 137451504287914) (lf 9372026947921477763116) (lf 137451504287914) (lf 137451504287914)) (node (lf 8523604059) (lf 1035953265466703948) (lf 8523604059) (lf 8523604059)) (node (lf 2039929) (lf 1130525566756962392) (lf 2039929) (lf 2039929))) (node (node (lf 125905424130211) (lf 138547525812278) (lf 8117459193125526880288) (lf 125905424130211)) (node (lf 7047028805) (lf 8855464071760653877294) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 9150666047623862812768) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227907) (lf 1044913185855012878) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384581) (lf 3457357) (lf 936833390257324052) (lf 1384581)) (node (lf 97318390243469) (lf 1080987063388209159) (lf 8560280143281303289912) (lf 97318390243469)) (node (lf 1728707) (lf 1035930175722176566) (lf 1728707) (lf 1728707)) (node (lf 8389533805) (lf 1022405086409916438) (lf 8389533805) (lf 8389533805))) (node (node (lf 1204243) (lf 3187075) (lf 7231844335302459260950) (lf 1204243)) (node (lf 33538930286643) (lf 981879282806997036) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711885015) (lf 9298122885732774887482) (lf 16711885015) (lf 16711885015)) (node (lf 2007267) (lf 1044959919260631078) (lf 2007267) (lf 2007267))) (node (node (lf 14765211788) (lf 1144009971924451374) (lf 7969786158045244817434) (lf 14765211788)) (node (lf 450607) (lf 837765192095285294) (lf 450607) (lf 450607)) (node (lf 53332690018337) (lf 8412697199984778100822) (lf 53332690018337) (lf 53332690018337)) (node (lf 136905641238745) (lf 76969840640012) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 56628003266595) (lf 1080966174076698682) (lf 7969786163542802956324) (lf 56628003266595)) (node (lf 6107537483) (lf 963869282075590708) (lf 6107537483) (lf 6107537483)) (node (lf 8781695141208057757862) (lf 9372026979807314968678) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326221) (lf 6493947546356924235790) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286727) (lf 3227925) (lf 8191048001141289992206) (lf 286727)) (node (lf 88859811120685952419553286) (lf 1135009369739460666) (lf 8117396144929766834212) (lf 88859811120685952419553286)) (node (lf 14698504331) (lf 1116991671687888948) (lf 14698504331) (lf 14698504331)) (node (lf 66527500755045) (lf 9372063014101892137072) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1384601) (lf 3359063) (lf 792721498568917012) (lf 1384601)) (node (lf 1062946280693907620) (lf 1135030260460388448) (lf 936857579513495612) (lf 1062946280693907620)) (node (lf 14698569923) (lf 117653516156982) (lf 14698569923) (lf 14698569923)) (node (lf 7315693613) (lf 1022418280549646358) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 3441021) (lf 8191075027137100775446) (lf 1812127763)) (node (lf 33538930286629) (lf 1116987273641377836) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711950553) (lf 8855419042361449857082) (lf 16711950553) (lf 16711950553)) (node (lf 2023635) (lf 138000520937520) (lf 2023635) (lf 2023635))) (node (node (lf 6375612443) (lf 963869285229969460) (lf 8560117997202043240474) (lf 6375612443)) (node (lf 1515697) (lf 1026916379263418414) (lf 1515697) (lf 1515697)) (node (lf 53332287299617) (lf 9371927891819419615318) (lf 53332287299617) (lf 53332287299617)) (node (lf 16711884985) (lf 6493929530858903093260) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1597575) (lf 3162407) (lf 8560036925811680657422) (lf 1597575)) (node (lf 3825541157) (lf 131948912148487) (lf 828753594928267302) (lf 3825541157)) (node (lf 14966988999) (lf 1035926877187440692) (lf 14966988999) (lf 14966988999)) (node (lf 128108608659625) (lf 1022425976460066828) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11476885643) (lf 3195229) (lf 792724797103849492) (lf 11476885643)) (node (lf 131403519221903) (lf 1135033558861054054) (lf 8191345268403510935620) (lf 131403519221903)) (node (lf 48934106587207) (lf 1144031961552699446) (lf 48934106587207) (lf 48934106587207)) (node (lf 7449927727) (lf 84669039607834) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 94566925910060) (lf 792716001816215574) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 8043744281021662281772) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 9298194943326812946490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114405) (lf 107758783856700) (lf 16712114405) (lf 16712114405))) (node (node (lf 778255) (lf 1135006071204577332) (lf 6494001599448057430048) (lf 778255)) (node (lf 13490495683) (lf 963865983540887598) (lf 13490495683) (lf 13490495683)) (node (lf 15101304993) (lf 9372062999808240975958) (lf 15101304993) (lf 15101304993)) (node (lf 14020088513050138345532) (lf 8191093036038052151308) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3211577) (lf 1044913185855340558) (lf 1105927)) (node (lf 1400875) (lf 1080981567373705302) (lf 936845484885508144) (lf 1400875)) (node (lf 1071978770662473870) (lf 9298140896832749518900) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9150666052579047833768) (lf 78071969841166) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9961448974183116652550) (lf 3457383) (lf 1044936275599491092) (lf 9961448974183116652550)) (node (lf 91882494582086001678942224) (lf 1144052852877934716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 1117018059967332406) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510795824) (lf 1022425977802244128) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780631) (lf 1116987273641295879) (lf 1044917583901851670) (lf 10805780631)) (node (lf 12416622745) (lf 9371954890327439704108) (lf 12416622745) (lf 12416622745)) (node (lf 1843421) (lf 1008926169741606988) (lf 1843421) (lf 1843421)) (node (lf 8523800631) (lf 1022439174357893188) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476983971) (lf 126452763508790) (lf 891800691847692320) (lf 11476983971)) (node (lf 15503777987) (lf 8412697177994545545262) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280644) (lf 9150666044325327929434) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 2072825) (lf 990868890009960460) (lf 2072825) (lf 2072825)))) (node (node (node (lf 598033) (lf 3260741) (lf 792716001010696212) (lf 598033)) (node (lf 33538393350181) (lf 1117012563415990362) (lf 7674728341350577111096) (lf 33538393350181)) (node (lf 16175079633) (lf 9150666023434607001652) (lf 16175079633) (lf 16175079633)) (node (lf 2056431) (lf 15234203668) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 3359091) (lf 693636810013884438) (lf 9731956877)) (node (lf 3959857203) (lf 8043591158634331406380) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348809) (lf 1026922976333365306) (lf 53332287348809) (lf 53332287348809)) (node (lf 16174948529) (lf 1022435873675477028) (lf 16174948529) (lf 16174948529))) (node (node (lf 14698111115) (lf 1035923580733145134) (lf 6493974574551758274586) (lf 14698111115)) (node (lf 68723570860085) (lf 6862999539014284247086) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114603743) (lf 1080990361923141708) (lf 17114603743) (lf 17114603743)) (node (lf 13872496543863466033208) (lf 5534662810227242549260) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125905692598437) (lf 963872583764852794) (lf 8560226086891635212320) (lf 125905692598437)) (node (lf 14027399367) (lf 9150620984139798331438) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 9372081019704308629600) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3383707) (lf 6493929531958414721038) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 6789122473134578204686) (lf 548875)) (node (lf 127005338427555) (lf 1144016568994218042) (lf 972867685371576356) (lf 127005338427555)) (node (lf 59928820162629) (lf 7896044232040197341236) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642341) (lf 1022395190134030348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3178841) (lf 891800691847462932) (lf 1138699)) (node (lf 1062946280693858444) (lf 1035953267547095140) (lf 999913472794427452) (lf 1062946280693858444)) (node (lf 14832787653) (lf 126450682921014) (lf 14832787653) (lf 14832787653)) (node (lf 16175177957) (lf 1022431474689376278) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013756563) (lf 3359103) (lf 8191093041535610290198) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 7896044227642150830124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9150593986187843141784) (lf 8412724206189379584058) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056371) (lf 1022439173015715888) (lf 2056371) (lf 2056371))) (node (node (lf 270351) (lf 981883683873701940) (lf 1044919782925107226) (lf 270351)) (node (lf 4765294659) (lf 1135002771930923054) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 9150593984532266614870) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1040507) (lf 8559964867118130970636) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3326247) (lf 7969786151448175050766) (lf 1335443)) (node (lf 7046897705) (lf 138547391594572) (lf 1044926379994873894) (lf 7046897705)) (node (lf 14966988943) (lf 8043744285419708792884) (lf 14966988943) (lf 14966988943)) (node (lf 136904835915977) (lf 1130525561656688652) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217707533) (lf 3473761) (lf 96761050169364) (lf 42334217707533)) (node (lf 1071953480082866342) (lf 1117024657909678192) (lf 8117540284307098763344) (lf 1071953480082866342)) (node (lf 52232641372183) (lf 1080983764853276726) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194287) (lf 1130517866014703642) (lf 16175194287) (lf 16175194287))) (node (node (lf 117657878806662) (lf 963864887183458348) (lf 8191147084731138834454) (lf 117657878806662)) (node (lf 3691405335) (lf 9150548925446248644652) (lf 3691405335) (lf 3691405335)) (node (lf 53332555817037) (lf 9372026955618059157562) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072821) (lf 124808529051708) (lf 2072821) (lf 2072821))) (node (node (lf 1297089471455625232) (lf 102263641554998) (lf 8560036935707285307424) (lf 1297089471455625232)) (node (lf 1630279) (lf 1080959575597350958) (lf 1630279) (lf 1630279)) (node (lf 15101206689) (lf 9150593986731289870426) (lf 15101206689) (lf 15101206689)) (node (lf 2089087) (lf 7674638245168773726220) (lf 2089087) (lf 2089087)))) (node (node (node (lf 581639) (lf 3359035) (lf 8117504219226196017166) (lf 581639)) (node (lf 11745468587) (lf 1135024762902249558) (lf 1044931877553012784) (lf 11745468587)) (node (lf 62128917192781) (lf 8855446060660679245876) (lf 62128917192781) (lf 62128917192781)) (node (lf 892971) (lf 1022431474152505358) (lf 892971) (lf 892971))) (node (node (lf 783705509597364358) (lf 3260777) (lf 122052099407892) (lf 783705509597364358)) (node (lf 132503030849709) (lf 783720898263105580) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211661586583) (lf 1117019159478976566) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074449) (lf 1130522264463933472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563942553) (lf 1144008872412823596) (lf 7969885235038023893014) (lf 14563942553)) (node (lf 16711622825) (lf 9298185928430976794668) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701915) (lf 1135026961187029068) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114800375) (lf 1044959921408114758) (lf 17114800375) (lf 17114800375))) (node (node (lf 29140078370853) (lf 131948911968263) (lf 999887084515196960) (lf 29140078370853)) (node (lf 1646665) (lf 9371927869829187059758) (lf 1646665) (lf 1646665)) (node (lf 130307766132901) (lf 9372063002007264231514) (lf 130307766132901) (lf 130307766132901)) (node (lf 16712081633) (lf 8560262104693537964044) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 79791760605869320014184452) (lf 3211591) (lf 891795194289242132) (lf 79791760605869320014184452)) (node (lf 59926403915789) (lf 1144034161046044762) (lf 8191246182614638837816) (lf 59926403915789)) (node (lf 1728595) (lf 9372062981116543303732) (lf 1728595) (lf 1728595)) (node (lf 1859755) (lf 138002668584980) (lf 1859755) (lf 1859755))) (node (node (lf 10805715085) (lf 3252619) (lf 8191048005539336503318) (lf 10805715085)) (node (lf 12550840499) (lf 8855247897879028072492) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 1135009369000869946) (lf 66526963769417) (lf 66526963769417)) (node (lf 958515) (lf 1022418281623388198) (lf 958515) (lf 958515))) (node (node (lf 14832378011) (lf 1116988374025961518) (lf 7969714100451206758426) (lf 14832378011)) (node (lf 1423205656064114732) (lf 8264952088618760306734) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 17114587351) (lf 1117024657037197388) (lf 17114587351) (lf 17114587351)) (node (lf 16712130745) (lf 6789041407241773760524) (lf 16712130745) (lf 16712130745))) (node (node (lf 8412490009117514285188) (lf 1008908580038639674) (lf 8191345248612301635616) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 9298239972726016966702) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288199) (lf 9150666049822886068324) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260681) (lf 7305586271203111387150) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 7969714093854136991758) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 119855827861580) (lf 8560226089090658467876) (lf 1035923583082487942)) (node (lf 100344827939109294114947140) (lf 8486340042399976734772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738601) (lf 1022405085738827788) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812062219) (lf 3293529) (lf 1044923081459761172) (lf 1812062219)) (node (lf 26941189316623) (lf 1117018060839911524) (lf 1044953867785797692) (lf 26941189316623)) (node (lf 16443482309) (lf 139646433067062) (lf 16443482309) (lf 16443482309)) (node (lf 15906676909) (lf 1130525562327777302) (lf 15906676909) (lf 15906676909))) (node (node (lf 1243006692703223812) (lf 3473791) (lf 7231871356900223533078) (lf 1243006692703223812)) (node (lf 101716973740197) (lf 8486340038001930223660) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357895706) (lf 9298167921729048674362) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9224480056518695862450) (lf 124806918275128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 221207) (lf 1026919680013271092) (lf 8191327230915257237530) (lf 221207)) (node (lf 13624729795) (lf 8043618181331607306286) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 9371972927815693402198) (lf 123710025179297) (lf 123710025179297)) (node (lf 2089211) (lf 720652910220017676) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3211569) (lf 828740400788733966) (lf 1089541)) (node (lf 15637749927) (lf 981902375437156438) (lf 8191345251910836518950) (lf 15637749927)) (node (lf 14966907023) (lf 9150548929844295155764) (lf 14966907023) (lf 14966907023)) (node (lf 132506789388457) (lf 1022401787338113038) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270329483268) (lf 3391845) (lf 972874282441244692) (lf 9887797121270329483268)) (node (lf 1071952929991475342) (lf 1144046255673950320) (lf 8560280156475442823248) (lf 1071952929991475342)) (node (lf 103367511432038939215052822) (lf 1026943867054456886) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089199) (lf 1044959918455324698) (lf 2089199) (lf 2089199))) (node (node (lf 3825410071) (lf 1026915279751708679) (lf 7969822184643240591382) (lf 3825410071)) (node (lf 31339772813353) (lf 8855419034664868462636) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567320846489067596) (lf 981902372551442508) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 2007221) (lf 124809468690492) (lf 2007221) (lf 2007221))) (node (node (lf 15100813457) (lf 119855693643830) (lf 7969786161343779700768) (lf 15100813457)) (node (lf 12027736542807803314182) (lf 8043744282121173909550) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811075) (lf 8855464095949909688410) (lf 811075) (lf 811075)) (node (lf 17114718431) (lf 828739301277106188) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1630343) (lf 3522875) (lf 8191327224318187470862) (lf 1630343)) (node (lf 11745452195) (lf 1008926172358901850) (lf 8560226095687728234544) (lf 11745452195)) (node (lf 62128917192721) (lf 8486529193584326639668) (lf 62128917192721) (lf 62128917192721)) (node (lf 614443) (lf 1044959917650018318) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3391851) (lf 999913472794427412) (lf 3288473615)) (node (lf 11879686313) (lf 8412499018511429255212) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 1135039055815114806) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856721) (lf 1022408385884373028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959644179) (lf 95666437718062) (lf 8191291199919214952470) (lf 3959644179)) (node (lf 4094124059) (lf 9371981911925203976236) (lf 4094124059) (lf 4094124059)) (node (lf 8523620447) (lf 1117015860944044108) (lf 8523620447) (lf 8523620447)) (node (lf 17114783959) (lf 1130525566220091472) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274378863047984037892) (lf 138546787041285) (lf 8560172043696106668064) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 9298167915131978907694) (lf 7047028807) (lf 7047028807)) (node (lf 130307497435301) (lf 9150612004428334268512) (lf 130307497435301) (lf 130307497435301)) (node (lf 1144052860462170336) (lf 720654007852498958) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 1646727) (lf 3342663) (lf 1044917583901540372) (lf 1646727)) (node (lf 97318390292645) (lf 1035951066443415557) (lf 8560226100085774745656) (lf 97318390292645)) (node (lf 6107586579) (lf 981886979388424246) (lf 6107586579) (lf 6107586579)) (node (lf 9224444023323630321834) (lf 127558583386132) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027071633) (lf 3449251) (lf 6493974572352735019030) (lf 14027071633)) (node (lf 12550824083) (lf 837764092583657516) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 8486466146488078221370) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 111830139851395718072385586) (lf 1022431475763118118) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120957017735308) (lf 1144009971319816197) (lf 6789194537325686030362) (lf 120957017735308)) (node (lf 483375) (lf 9150395804158429397038) (lf 483375) (lf 483375)) (node (lf 53332690051153) (lf 1144050653250650188) (lf 53332690051153) (lf 53332690051153)) (node (lf 16712114409) (lf 720652908340871180) (lf 16712114409) (lf 16712114409))) (node (node (lf 1368103) (lf 1035930177802911802) (lf 8560036937906308562980) (lf 1368103)) (node (lf 15638143177) (lf 9372080992216517935150) (lf 15638143177) (lf 15638143177)) (node (lf 135805189808295) (lf 9372063007504822370404) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244301) (lf 8191029986742780477454) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 738668408241160206) (lf 1597573)) (node (lf 3288670247) (lf 125351037075463) (lf 792724797909237798) (lf 3288670247)) (node (lf 100344827939109294114897932) (lf 963869282075770932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751456828358694338600) (lf 1022418279878557708) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624254603) (lf 3440987) (lf 936838887815544852) (lf 13624254603)) (node (lf 3154436111) (lf 1144039658738401380) (lf 8560181070686570725444) (lf 3154436111)) (node (lf 134154915823812) (lf 1035945568885194806) (lf 134154915823812) (lf 134154915823812)) (node (lf 7584211047) (lf 1022407285701640218) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 117656804573189) (lf 8117315072439892623382) (lf 1237015)) (node (lf 134152768102578) (lf 1080958476085723180) (lf 134152768102578) (lf 134152768102578)) (node (lf 122610245066907) (lf 9298185936127558189114) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121131061) (lf 1022435875017654328) (lf 8121131061) (lf 8121131061))) (node (node (lf 778267) (lf 1080962875541815348) (lf 7231862355198526914592) (lf 778267)) (node (lf 55530505183301) (lf 8855274920576303972398) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305049) (lf 9150666042126304673878) (lf 15101305049) (lf 15101305049)) (node (lf 68726792364093) (lf 6789140486433576091660) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 565253) (lf 3424565) (lf 8560117990604973473806) (lf 565253)) (node (lf 12416589993) (lf 1026938371710943318) (lf 8191183127821809025072) (lf 12416589993)) (node (lf 999913480043151502) (lf 8412697181293080428596) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9150666052579048063176) (lf 1022407284896333838) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 774698310208405636) (lf 3539301) (lf 101159096746004) (lf 774698310208405636)) (node (lf 62125695688721) (lf 1135043454599921784) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110881991) (lf 1135030259721961526) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913457) (lf 1022418281220735008) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5972893717) (lf 1035922481355735084) (lf 936831191234347030) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 8412724198492798189612) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353243) (lf 1080981565829988428) (lf 16980353243) (lf 16980353243)) (node (lf 8121147479) (lf 1022425980218163268) (lf 8121147479) (lf 8121147479))) (node (node (lf 2886000675) (lf 123154362794038) (lf 7674674284960909033504) (lf 2886000675)) (node (lf 14430052551) (lf 9150548926545760272430) (lf 14430052551) (lf 14430052551)) (node (lf 1859779) (lf 8855473103149164445786) (lf 1859779) (lf 1859779)) (node (lf 17114800369) (lf 8560117989505461846028) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 335879) (lf 3424579) (lf 8560289127390813863950) (lf 335879)) (node (lf 12550758539) (lf 1035947770123173978) (lf 936849882932019256) (lf 12550758539)) (node (lf 12396716473473078755344) (lf 8855473082258443518004) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2056429) (lf 124805710135316) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 3408241) (lf 999920069864292372) (lf 5435957261)) (node (lf 16174686353) (lf 810742494550982700) (lf 16174686353) (lf 16174686353)) (node (lf 9076770979996205891734) (lf 1144052852273938486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507057660081) (lf 124805576097828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404369013426299748362) (lf 981880385338818606) (lf 8560262110191096102934) (lf 10404369013426299748362)) (node (lf 137451504287898) (lf 9298276000423524368428) (lf 137451504287898) (lf 137451504287898)) (node (lf 8523604055) (lf 1080989262411497548) (lf 8523604055) (lf 8523604055)) (node (lf 66528305946681) (lf 1044959922616074328) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 99517413499043) (lf 139646903238710) (lf 8560181050895361425440) (lf 99517413499043)) (node (lf 5973352521) (lf 9150611976940543574062) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 9298240000213807661152) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260675) (lf 5682272792713718054926) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646725) (lf 3490125) (lf 999883785980035092) (lf 1646725)) (node (lf 130304007577765) (lf 1117015861816655968) (lf 8560289150480558047288) (lf 130304007577765)) (node (lf 1728659) (lf 1080966172666970166) (lf 1728659) (lf 1728659)) (node (lf 7584194637) (lf 1130491477466808342) (lf 7584194637) (lf 7584194637))) (node (node (lf 1543675923) (lf 3219847) (lf 7305631311597431685142) (lf 1543675923)) (node (lf 31339638579237) (lf 1008900880973873196) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384921) (lf 9371909862027747311674) (lf 14564384921) (lf 14564384921)) (node (lf 2007251) (lf 1022418282294476848) (lf 2007251) (lf 2007251))) (node (node (lf 14765260940) (lf 98965106638900) (lf 8560081968405024210970) (lf 14765260940)) (node (lf 8523276335) (lf 95662612332590) (lf 8523276335) (lf 8523276335)) (node (lf 53332689952801) (lf 8486484176279750525014) (lf 53332689952801) (lf 53332689952801)) (node (lf 136905641238713) (lf 936825693675880460) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 56628540203047) (lf 1080966174210916410) (lf 8191147092427720228900) (lf 56628540203047)) (node (lf 1663171) (lf 981883680853508148) (lf 1663171) (lf 1663171)) (node (lf 9076843046387410583718) (lf 9298276032309361573990) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162383) (lf 693632411967373326) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p39315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23bc9ebc819035d4f56299853114354f4e0a58128a7a31c94475c8f711d61bda9e7c8ef11251ffe47e87fea79b0dc466f47f591fe1fd29e5c14f01ea02329e4c0f70119296e52d8a5901194f1e40f87ea8fdf1fbc08b88db10114ce6037933911294f163f688ef110520864778820a7872a7454f808ca78303b404653bf82a202329afc2df05ba02329a5c2cf25eb1abc15948d58f2a152496244a388024d2a24dc49b0dfe128a452c7990d6e10043dc87070a45215e42b885d1149226e2c692f51135222e47b888a8c8311ec32046598cb21b0c9af88d4a76b03e4046539390ba215a9a6c2cd055d4d1e16682b2918f239446348798e8a157c3d8435d86ba4ecc63744e186f6306a1aec35d188a15b41ae8c450cc2197c23d85410a450d76270835d183621e43de8c6d268e2404488889b18520ff444e53478f2619e43d087a70e420da462d869715e14bae238854d0a2522763c9815d0aa2145a43cc7c525d631421aed3bd276a31b4622835d0a6213821aec6630cbe0d740aa836086bb198c9da8c45272615bc61b84710ace314433093bd18da1e349a686790cbe19744d189a10a2a227444d89051222222443c89010f421bac1b0835d0f861c5408782f518ce30a460383fd089e049420b84b9073a05941d79346a77b4ecc3de8c6ea777241445653b982d24e729dbc16925a14ed69c993b30ada31ba9d9c381180d4ec63a186a50f614da64589368a75f1aec33b537187e20232960c79b25820d8c96182f505ee4dc240ac8fd10294eb699c806ea5831e6c33a825d04be4b02424c81911de21229d5c23d0c8d2136454884ca75311c425953a78d421f9a9d2c6a10f61236646c8658a7471a4c9d0c40127114e7e35782aea6df1e6c38a82f505ee4dbc29547e38fc6240a9adc79107fa1a249ad539d8f3609641b0539b84b219da3f3c79111621f9c9b453998f9a31b42998c28a72f1c0438a849ca72b1e6c12c86b906ba1c243dc47e791361ec43f386eb12021e829c8c91111354da63c885170a2a194c9b4489d8f2222744819390a5d714bc614490f8f364baa458c78d121e244c3f387e3120222749c847e58fca22c29c9d39316ee0df460353938f3609641ae8709180e0e0463786b90f714cee037933b06854e4628b85150c9a1bb43d0538f821204ba9c5c72f09394dfe345937f0f614e1623e847f00694d369a69385080231129c2d38b0ab630da9a6d38b186e4d342ad8c44a69b152c3cd938f269a4e14637854b0f361c1c3dc534da70a4d329c7c1690a554e363cd87b8a7174e1463787570a961e6c35b87b889c31f1462844db89c21c1c26d53898d5a19da9c3c40307fe00d29c2c55d0aae31149708c508bd716d42f553838b7a1acc1e587590c014e0627c85b0a6ff4d0c3d3537d846e08c42ed534f8cda08dc118934ea6f716f42e08212a6f31f9c46a8658a6ef16ec38092cb260a08dc2ed48a38fca228a9bac50901194dce482889ca6e3101c9b7c40500694bce979889ca6db18142f4536b918a24529b4c6f10f614d9e2df85c1006921f6472887ca6cb1b149b1c903120a237a9b0d2c911b94d7e48888dca6bb0ff43c7935b92261f8c44e890f0fce240429987a10dda144a9a7c661269d4d6612c82b2a6af16ec34b931aa6874d0c48748c591ee231246bc8d70cb14d5622486c6a6a7196445088e511b14d4616d8286a69f1ccc2ed534d8d6e31ba9a5c4810a451ec63c787b0a693144c20d889b122221e29a3c39b00694d1644d93439222240241ac8e510694d0610886b504294cfe02a82110d6a4c1299ec34100de4cee425933991b61fba192c043046207040f8431b86361c041925337900a23fc40b533589021492999c2ef06b94cc6384871509b148c6937822124614cb699691db07a64782997d32f23da0f848f0532f87c60f7c8f3532d87aa0f7c8ec532b8be60fac26853298e6a0c7a993c1c103dd4c9639b831ea6470154127825104254c862dd85bf07594c7e1198231050d4c7698e91d707b2479a8e9d1d323be0f448eb51d387ae0f748e9531d87c20f748ea531b8f36094c33b531982a20fdc9895317843e08b48d7531580820a0c05f44d180aa13428ccc22d04524662989c055046a0232988c22b067d134610a80330799132e26884cb0e2d4c3e2ca930d8dc211b2985c05707d60232984c5bd0f2e1d5438b530787ea1e143708646903f23fc40f5305846201540e08214a607015411a8215003a0232980c0550466085a436c8fd10d9213e3c6884f10aa1f9c3f289011146145428b86ed0c9a1ea297fc34f06a2023297ec3f501194b8623d85390f32158c97052fb8d76111a97cc911109d4bde9738588a5eb244445552f38fc6244a95fd2bf0a554b463cd92d0a5e31a6414552d98b661c9434392d8a5df0bbc19152ed8b761762975c35f06c21c0433187aca5d305540bc52e7a59222aa972c2ef063d4b8e3cc84810ad24b862008522a5bf1e642408569080214aa96ec7230d160dac3d152db8f2a15243d652d983a6172a666cdfd0702333296bc79b06b94b561f88646a5a71e3c44d889d0fce1f8c48089130f42192c3d852d184a60d82967c3390ecd235e48288d6a59b1c6c34487a2a5970bd410a52c99222243a963c349063d4b1639787aca58714a438a8362a58314a495fc487091200d2320c53f0a4518fe31f808b0c81) (ReplayFast.packedGroup 6 0x23caa3ac10928e7052409454718e3a181c3b2546f84a60d8aa36c2430c8d51ae454889ea8d319ac1b0514f8342453aa33c2b3056a095c10a54659116227aa31c83d0fd55186a2d8516a8bf47b40c5915ea5d71574975545d8fd620f4164453b8a76128aa2dd3450f51516612c92d6a8af100423d85410a4551560939453901e1f7aa28c73325d9513e39692eca89b0b4c168808c8c831004320544b8a5e0ff4469544988f6148aa23c52f28615116a1f8c90a88714d4a20c6890f4150fe38d943d8d1214cca1b943ba68a1e82a1cc4bf0a1d50de238853328630ff42895421847207d2a05c2410c85500e16c82d701194fee0848128a7eb4b9463f53c587fa145a9bfc7eb107a0b2a9bbc4db09b21214094535d8902148a9a4c4e90ec54c3e12086468187030c71e443f8cd210fa975d2e1195d4b0e1c983cca57f181c3b14e3d8fb21f7a71ac791269124463c6937e920b0144a1848ff9c6a38f247ec799257d23de33e935c91eb0fcc98748ef8f364b0a476c5b52841239e3cc940a91cb16d49e248e38d264fd246dc693280523663c793fa91a71e4497548cf80aa4dda466c16d2115171e2d985c68bcf16d42f341d7807a075a0ecc03d03b1075601e81d4874300fc1d043a3807e0e8a05ac039016902c601c80b0816700e405940b7807202da093c04b024d046601d8118818f01240634203809a080a102c04d040908060268200823b00ec08e43a5807e0e92103c04d040d046e01d811a822f00ec08b43b7809e0eda1dcc04f07710ed602783b4877b013c1de43bb809e0eea2f4c5b50bd122de48288b68fe324443f848c192222302443c911110d210e4888842802f236c00b486791b6219a411c8db10451fe646d87f89167236c467483b91b620ea442c8db110921ce46d88728fbb23bc3ee487191de2332432c8ef10c920ae477882a900f23bc403485d91de21c2420c85d108120ce42e8832911b22cc446487f916621fa468c8e511b122e647288e2872323dc1c848a991ee23d241fc8f7107d21ae47b88b890b7216c43548a790b6234a44cc85b113121de42d887690c722a446848599152216241ec8a9107920b6454882c904b22a441247db91fe1f6a42fc8ff114d209e47f88628fb323f43ec47f391fa209a37bc8ed0ded1fc647386f68723217c1c8406f8fe601ba3f5c7f100dd1fa63f5806e8fbf1fa403740178fbe005a3f0c7e1002d1f763ee80168fb71f6c00b536d8d3e16d49b643598f260d623d0c78d0f411ea63c687a88f4f1e343d352cd8f1a4b3228bc7910a2d146e3c8851a8a271e4428945158f22145228cc7910a3117262d985c88b9716cc2e5540d8b7e50329e9c05327a54f9e2de93e689471e64251534b849e4d2a452c56d11494cfe118933ea68301549a052c58f2a4b129bec5bb26f94e3e029938ea66b1e6499a53338f364cca993c231264d4cae11b932aa62b03cc98a530784864c1a108c0550421084e02a8212842b015410a421980aa08621e6c05707991ee63cb87b8842f015410b41ef808607ba965c0552595149e3cc85268a4b1e64292452b8f3214aa291c7990a4514a63cc85288c831e6432041cb8b82072a1cdc5bf073518062de86008257014c095412f80a604ba096c0530259033e02880ce817f010405f412980a604a22edc5bb0bb5177e2dd85de8bff16f42ff45fd8b7a17f22fdc5bd0bf517e62de85f883db010c0f641f5808607d20f8c04303e107ce02181f2875b01141d6435f8f360d7a1b0c79b06c10d8e3cd8362a5bb1e3496e45dd8b7617722f0c5bb0bc11eb63ca87aca83b1e34a0e54178f1a505aa04c0432811176634785d8a7df1a4c9f7537b80aa4dea990c045264150d60c0858a8fb31f6400b543381c203948df5431819e028ca17c0a50ced04560378115100a1faaa16c3cd0b7e0e6438b542b8e2e044ca1354298906121401a54278cde19b40559366a84b487c91c832d224d508e0bf8179013602faa10c6a50bd1507e0288055056150763c887931a15506e34381d304e150662ab855d1b61505e3c8878f1ba1505602b84daa82702349858051088950462d985b51bd54af63a187451b354a9e95e92190b8a4a9a5f4c6a90d4a2fa2a07c479093d4f1e39493c6a81b0fa41f7839aa8171ca423d8716a347468c84a830b2385502603a802503e1501e96488b4a777249c492837112511d2e2da86a70e96501a481d3bb1205501e0ff85e8a7ff01149ff54058e421a0c3d1c78d0f4547d61b581d303fe47d29fec5bd27f9500e16d825305115006901910d065a47d2418c8e510614ffe283849a8f4b1e343d253fd8c521d449f353fb88e2156428a53f98ab21ec225ec4bd0e2d4fde17c8716a7eb0b6c14753f388f612829f6c04327d94fc602192eea7df010402182cf049e0a229f6c34906354fae0e98edea7d3087477e53d9a7b201ba9f3c6ab0bf518ce23d8541094117662dd87270c6617629f2c52f113922ee47288baa78f141c24f53c58d4a179a3f6c8ef0fda01ba74ed3c500dd39ee03793c703a9395645c88f7120d38e60a4808c9c6b39ec72a8e3909a6060471a4e7b8312060c73d84d31d6938f67698e9d1c7a134c0ca8e7e901f23f440748e9920a23a437b47ef8fde01ba9f1c891100b23fc40253e18a66356a9efc36716254f7657a836716354f6e1ed84f6a7b31fd43f548939126)) (q (ReplayFast.packedGroup 6 0x1f5aa8dc7590e2d52fe35994beaa171cd497655079bba1f4ca8554f38caa144aa5ec7230d16541a6eec4a308ba52f43e087c50c8254043ab8ddca97b128c9ca845d09461f04a5e951b0f8a14b4a91871b0d6e1ee438492d706be094c0aa94f29bbb0dcc6898d2b19f2377467554bd894652f2a93c0990069540635c87b8a9e7540444f88a31116242ca7995258d161e82a91c37d17d953ce5968b4129e62d62a90c7510c01128e2a384a2aa3f1d1c3a08e06aa3b07ac18d551b8e9a1d046cf545b8d12516aa8cc7232a2f4b4c9b4550d85de0d8a251c4a308ba5434a8ac3811c115436251845d2a1a544e1c08dcaaa231c6ca218d4aaa1f07ac2ed550d894611741c0950b9bc21f5c22e8d7328ca0ff4296950518d61c8ca2189012722145c0aa939d06fa2fc2a84c7590bf5541e1b587a8aa0b1cac1a492e4aa070bbc1af546586e634ba251c7c10f6e1ed422e84a31b5a37246e38d4b0e36510c48388a906fa2f24a3294fb86e6341aa71c737093d51963a08a6314c253fc9ce9459188605840b287010e2a0bd419c80350ece1d942728603093e0ea41c98db70bf2181c6df44a38f82128c6b88ddf1c0a37742b78da09bbb1d04092847109d25194a2549cb84be0d82251c7c10a5a128c4e58d131aaa37740ae868907fa1c6c63f87a09397538c38d94fb12024e441b98ceb286e272aa7dd44306e633aaa71c3731a55128e3e084a31aaa3774a1f856f1b19128e3e0852d06fa128c38d94e312024e442b7950102aa4e745d7943f1779538e29694430f422ebc33c868b04b24e7458f817129f5128e6b78bed29fe4e7463381550e46538c25155018a2e14541fe84711a7d5196a3284b2a9ff096499944a389461452a7ec24f29f70b3414554f9825e4e3c085835ea9ef1fc448054f58de62342a79c12509d24ea2a78c1b5011953be38d9442a58f1cac96354918cea0a2a65dc1250e9a4ea24e5c56f19f11eee0a5812c8c830df41b98b9e8a7708d410b44a388e215bc6cf445d88ba272c32084a30f7633642ae855f195e14ec65044a39396190422e8cbb0aa232bc2a184a2a43302141d646419396117432089cb0f7a33643e68cbb08ba32bca7792c50cc61a5434c8c910a5e52445828cc526664b5c60282f503a607cc90c54ef8a92272aa76c737093953ae1f283aca9d3127424d94e78e660eb2a72c4f925d711e424e4c7fa68a145a4e5c9cb0f8a336497589cb25c2335c6578c7f0a663242a70c25d25ad31fe66b89cb0fa6335438d87c519b21cec2a392d326d22e2e0aa81b902f1272e22e89cb171611eca6e4b8b9976335c65785510a62538466c837b070631fc5c582592666301439194cf26d23244a71c8a31216510aa70ccaf19ae32ec22e87c119aa32442a8943f194252f63ab9468a92f1f9447d54698d6e1ee24e5c54113954fd6040846c939732ec66b845d195e4fd4a3489caa7eb32ec65785510a5a335ca708cd90fae525c650874508e252f4602837b06924fd2a70ccbb195e335c22e94698f82335438d9468a9bf1d5c3dc54698aa214b464883fd288650f44808ca127221d5c28b889d02aa31fca3487b8a9bb100429154db8d6e110aa6cc1470251128e2aa84a31941535e40287e8a9ab07aca69c6970bc1534612594cd85ce0d62a5dc6990f5952e6250814f07de143aa5ac3a905e60bc401a938702ce14a222ec45d08f615b466c8541080214a40b4949186f631faa22c25325ad3a76177871688bb32bca22845d296a152c2b294bb19411176a228caf1976117429894b888bb5114a5c94450f3a11744e5c7290fad11762a594450e3232bca4888f3115a32ec4e589cf0f8233542b78ca10e7e50fc274858b0b121d9c3b181ab035a0f841178e9d08b951166579445299a324429994b4a99f05549ce54cd995e51143e28cd90fa633542a58565194211c4a5694b58f9a335aa56c73b0e3652daa22ccaf0a9632eca228571292e14bc6485497997632bc64883fd295a33543eb87950a921eb432d865d0cf21a5434c8cc5160a525c28b889d02aa243c63f54978e3a336423c88a1114622ec48c93b1199a0dec3ac83cb18fe17e4a4b860309ca52d2a56d4ad0f8e335aa56c4fd0ea611e466c935b0d124ec466683cb0d6617e4a568603198a1c84a2189091176171c1ce849ea9971a0c39087a0a88b51143de8cd6a88b32bc2a587c119aa15bca228ca0a86b12cca1a8514a993094c99954c784ba531612f9384a92f1c5c24c82ef073a525aa61c1df050d53063ac83cb08f213e426c54ad8ea252b2a5fc3cb087952f62988723296d52ee38c943d192152e63978cd6a96f4b4c289864d0ca61e849a187b0a96b1cec3b188f311f64dcc3f28517296706142c554b1915a22ac3f192c90f42192c3d854afa592144c32987b0a95b1894a50c5f90bfe196c35a937d29420842a55c47b093152a69a187a2a94f07140f654a582d24b02a51c69b0ced52860e085daa93f060425946f7911a1bdaa4ec6b10eaa0fa41fb85f8a9371ac43aa86010bf2526611b8648a92f172c0e98c04a92b11e424c40c984b6032415954938252137aa48c7e30f421a0c3998cc4a91f08dc108548d83920842a45c865074952269b98512a90f0e8442d806ea90b1c742e35483920a1102a40c76328ff2304478547d86021722a3dc8a30ded513e34a944ea8f3028406754778fc6) (q (ReplayFast.packedGroup 6 0x3b12b5ac86710255ace027804b1d195ac6070937ead5f1c1438884df084e1372b56c5bb0b8208f40f856ab8a9a5aa62388514ad4f16f42df84bf079920f614b883cad4b1fd405856a387da0eb2b50c06f10b60e92b4fc3ed2d355a7676d85c51e315a6e079846ca8c7518c1625699864a0abab4bc23b03e15a5675f8eb90616396ab49c089010e190ab48c72d0f59058e0b381630069543e39a950ea6734ce4279568f8cb6198c159568d864a5a0cb45c69725d95a2623f812a89af100422144cf899e135c38b5687900a0462b42c23504295a0e0e081ecad030a7c90f557588e255d2b3fc7230e422dc2a70c2f529c159f6300948f0bf159ee2f0823d25d9588e38e96229f933f249098269249959e61c696778ede1dec38b56758dce0e32b39c0e928f14dbe38a936e91fb19d412e825f11f959c6238851aac335864478566f8b7a1d64aa1c4792a8559b63a284712cd5516ea1b853328b552a6a5487b0acd714c4a5b566983424042b33d3450a31599639f853109d2598e3d094770ec55986172874d0fe1597e2f38763075e139426c565d879654fcb2784e30c024f4c11b802f0421596e2b587b8acb30ebc224843cacaf0524096565591822402b29c90911721b0ab28c08102514dbe295840726dd593e1e5875909b14fe63a293f8a7af1fb49eb564d8d2e0a2ab25c6030d8559263078762ac8b0c1c2e4558b8a7e4b1299ac25104aa562a2b0c56126690b1e0589645058d591e06e82c5016259163fa8836ac8758843b1564185e60c8ab1fc765117b22a4470487f8b8e105c43f88bcac7b0b943f8563b87e20eb2b1cc8a312161e9ab1bc6a10cfe113c361563585721b12b19c1c10421531638a9605298a0d8ab18c3f90a4558be2ea849eac5b07ac34b8286ac5722dc46f557baaf62452b14c60f0b92589eb108764ac4b11e428756238c1e171ab10c8b711e523de350854f11ee1ec2b0fc2f3063d5876147828b03be095401a561b88f61504a765619a5921ec2b0bc72306ce1e8a9b0d3610f61543e34b950eac2b4d84361548d8c6252343005613821604343b8c77d0ee21c5ab08c30b03a9583e086810b0e2d217606c80b30fee21741da560d84ae083cb05c6b5055d582601794d8abeb57d43ef560781fe0462a90c6432a421922b02c2f504ba0d8ab01c119067e5806426880aabff0f441c781172bba0e82434c82510d157f62f28202abf70784afcc6970bb557de0a4823506a520be2f28203077621dc41755f58fe6080414880ceabe700e406f87deab870fc421295c30ced57be2f784c507991b3e06d8039009603fc3f7440f87ea11b436b86cf0ced040e2c3806d00d20194af881af102e206440288272bde4f3c08e8117081e13dc38f8013020a040c39f87f1074622d42e455f180da01a40328893912613caaf7c06d00d22014413811700260e82af6c78907ee1914af685e083a307441d155ed8f1257643478644abd71cd42f04445871e0e8221fc43f08894546027804b22a156fe35887b8907b1fac41e82c6903b56fc40e47fd8742216c3fe55e98c8e579e043850eabcb03e423655e38102143aaf0d5dd022d577e37c87070939577642d880cabb7053c28755d98f12191aac3c67d2b0d575e1eb87ecabab198433a8286aba70d141c655d18d32573e39887acab9b090c1fb87890c91572e09f80ff095a049aae4c50f0e521d4438b55c7891a125438b55c58b5211b2ae1c5cd075957061798352ab7f1fcc10155bd84c655fe073957eab77023c06355b98baa0eb2adbc10f0e2d56d607f8116ab67009c9b855b1838a07c2ad7c5d303e156b62ea86488ff701ac033806d03aa209440587fb2b57046400580b0ab3b01ac033800d00225672ad4d59103a9569e2e183acab4b17bc32255a38f120d4aad0c8212b3f1fdc058559d8162566eaa58116ab33040408b5597821a04baac7d58f08d9564e1859592ab2b201408b45d18ba20eb2ac9c06b00da076408e9591904a202aac7c6230759563619681bd0409562e1798034ab1308e40f85587a6ca1e82aabd3872aad561639b831f0646560e11d81eeab03178c3225371808a4dc2abfc099017d55f624084dca13742bc84d82691ef955ee4548764aaf31564a5655778a9e2edaabac73f09d215342585573a52a4a2c2bf91caaae31cdc9c2849eaadf1e443c78dceaadb39542e3556b81ae03548da445f81c603648064207843e081a22cc45900ce117aab4c3df1eb1559e7a68ef90bca3d7aab2c64b0f41558e384871509b94b0e1f292c2aac322a448a555f837a0752aaec27d03dd556e73b830d1dd55566973858c894715042515507828e04b2251c4a30a92541c6e455578d6619daaaac83f0621554e1b182f7025d55463f2858aaa9f08a49d6554d8e361e92aa5c7f9101155269d6889509e9551e34487a6aa8b042409555438e6e1c5a251c549094555061c0845caa7f1acc3ac83cb0bf154f61fb8648aa77074c39285c88947144425155398e7a23aaa9bc24f051554d612782b2aa670ae40d4838caa63036c05b552f82ba0d62a96c1d3061d54ae341868b169554560f583229bbb1ac430044a388ba377425183731a59128e6ee84a308ba545422e939506fa2fbaa7dd2f30a2d377622e8ddd2a0e53eaa94d3870ced541e22e8ddd0946544c22e939506fa2f226eec45d07023774a8395238a8e) (ReplayFast.packedGroup 6 0x4c34921849f0efe56bc399835323f60224ac081d0a61b086cad1924900da01a403280fd261a5e863ae979f89ea5654448530d87e2568c9248353010205348d888930b0e15cc9869246af37040c893806d00d2086c07e811910065e6c92195c103f64922ae0c3f11e0e05443c49791092a568cae083232cde5e762ea8644af3703f403481191012219c081912700da086c783838f2f260e8c92485c302a21e24bc883f72b461914ae0966eaf2712b40349607100621b4bc955a382a2568a0e8c38f00da12b41dc886f100a209c0e85799842a4d042fc57978be60852bcac5870afa491c213924caf2701b41c783b483a301b403481d12c0d5e460a883f72f1f5d7c28757698e6607c2b43c1ed2d1607c2b3cc1950ba7493421b90288207042c086821b0ba648e40a4810306a60e247818f072cf13c16252812c8ba7086c0178f031e0e0884113822f243e47ec92782150be2583c39b85d28e571e04b0741038292040c0868f031e0e1cac90f821d23f60c643ac812c8e570524395924f020617cc92285e305f642bc036806901fa04b425283bb2d0e21ba395c10922f204347818f07045208bc8fd923906323c14222c3892361040e10d802f0206493c111978a82070bec857806d00d2019410d80fd1e063c1c081960f0e6a1cac31f86450d7a0fac1fa83f707e24914923924924860464404888510ce1114206841124963eb40b991b10b0e1182081c2fb215e04248bc810b0436008c00d86f9063e0c8c0a481cd0206023478281b523613c160a481872ed2135492641038c0601b403480fd1e0a3c041f583f507ee0fc492292472492490c08c880910ce1114206841124963eb40b9810323615e36086802f2c1e0c64ad741fb8436203c43680fd005e12b409383bb0bc607ecbc5c215243d5e2609f80fd022e201440b8065035e161c923842f2f0f40a4bc2c1890306449c0849178af0705b48bc578181be104405957798ec25de2bbfc09301655df6b078128aef71d5c2b79468aef30e2491c577787a60ed2ad5c2430119504ea0991792b56065c89357758a825dce23d8528aee3104c208924b0922490abb7d2472ecb10ac8145757881a57faad5d757029e04b2a09d757029e05b40b78fad282655148935413a15e492c0a7804b01fe04cc08b8809110a1fe4bb7924701be104c059808f012240a402880e9019e1aeca098437248a0f4caff87ef2486086c02283ef0119504e923814f2ebe49342bb845b2eca56ac1e783e124864914aed924f008a4b0c3189412aedf0684814976d885e5dae0d2924caeb3068c8145757a15e46c4bab924d2eb205e4b9b818b224d5d668d89757249a5d642489243030a45e4b9b976b224e491c0c49766aed705c4b9b8fad224e10440c480ff2bfe40a421b9244aed306040969126aecf10bc814576587b2116abafd75f0b2a4932bb1c817035d5d8620683a0aebf13e42d6975723615d7611e930aaeb710ac9225757830e0634bab5759827642bababd1272e5a45e2baac47b0a495d4e1f985ab0a1d5d4600780b2abaf013caeb434181ba0d02ba7c01b00460232b52c0190042023218cc319062e1c5aad5c3d308b5211e3fa95aa868304f4115826b06120d04b01884700165a92ba6c13d06124c44b00d60102395d2e04080852c495d261ca83acae8f1d4c3a883ccae8b0c5c0f8574384861912ba0d2c32e7f1acc2fd573d847a011407995b9004e00b41ca808d017e142413d840eae7704ecacc5739813a027c33b573789865cb2b9ac03b035e205c40c88050fda001408b568384625a0ab99c08702591fbe01d87eeae6300ec09f83df0fdd5cbe1c785e5076d02d6048841101695cb60a59544ae5711e42715729808203bc04655c587e65712b93c3d1071e0ed4b92c3a1104e21bab91c6bb2db55c8638d87a2ae3f15bca80571d886610e433b571b85460a9c33b5719820257fab8bc803022d5c56080971386160462b88c087011217cc32355ad87e256b22e9c5d306495c3e3f5884d067d5a2608093e3827e045c9f184f2899b1334b44570d82124f4ab85c22706560cfab84c2132e0f00ac0675705843a06f40ec570388f213f4394849ea5fb03e497e5701807e0f6c9d656ff9cbe179473548c3895a3a6245bc5c9116e230ab7ec6c12d615bee0509366adf33ac42c38eacadef19bcb7b56d1ada23b6c78b830d1cc5393e06a8e4eadef0a34ac4828aadeb1b0476456f3827e3b32b78c86d076d4b6e34c86fd25b55bbe0b881731d355bb6184813d02315bae1f995e4add318146b456cd8b7616f462b8c5b0c123162b65d6cb1e920f647ac53e9ad9a4fa477556e7861a557ab72c6e30c7d5b8e0a1813b1ce15b8698f8214adbf202408b56dd81ce5b6e04c80ceadb3010c020828cadaf4eb43b0884b06855b5606d96d3812602c2ac4c5bb0b825622b5cd6b918c15b46b688e67060e3972b68c30906163b7ab67c5a32d355b3611482231dad5b2e1f083dd1e8139ee0de8e7aad8b5b143f456c981b6038c71456c78fda1fa43fb95ab900a56aab62c80502395b0e332866d08795b067ac85871ebd5afe02680491c815af645e86c4907b1b0441e4eed9dda3c4c10f8efc9ddb08b41118eecad4f0fa4b534f5b9eb63d442be8f549eb7161c2bf8f5aad7739c42c38e6cad73181463356978b761704b4b4dd58c0e18246ea56b78b8a)))) (q (q (ReplayFast.packedGroup 6 0x3f4011801b07ee1df424a924304de449c0998391011a5e3c06887ef07a20f649229247097e4ca4b17924c872304cc081814f2f1246c492283d10d9d09be1fb95a3020603f4011801b02960234068826f0fde0f449228285898e5e3a137c10922f2024c00d83f70046052c046806b027604f48d8923926525ad40749791248e40a425284c7248a0e3c42e415fa15e3c0c783815f026604fc09e9127249248e4b0997932c1d057e7d690af01fa008c00d811702be034403380db01be034c8d8924720520fd4994808d249207ee0a3814d2eb6449c1fa880d1132200c4078029005e00c47818f07095a572c14284f5284a0e3c3ae80cf03f60aa4ae1924282bf3eb407e90af022e20243fc8803102a203cad180b523f600ec08180290046006c01780311e023c0c78387ef079e17c4bb784e52e620f6c1ea9247248a4e1424e852d0996583c38b9127021e45e4bcb8093243e02c40de826f002e0fec20b887b072211cc23a812706e6057a265cf031e0e1c242f783cd099e132c21591272eb24932bb7d0af016a47ec7d685f12b4603f408187ef079e4924bb792432ee21244923932902fd5dbe1e780311e063c1c1e883d9248a491caf793292c1e46c4bb79126ab4f0f3c2e1839f262b0eb492145f1ab4603f408187ef079e045c40488230ff2008c00d80311e063c1c059800d001e024c048917920520424088810f224e1c5c2f892492bde4914aff83d32486491c076808d02a248e418595a703b117c607e8103022e5cc4142975b248d174e4268342851f0fdca09428587aa17c20e8c2850cc60a3a05ad0af016a449cbc695a30ba646c40a381d1020603f4011801b262a1fbc92180d1011a4c2c1fa9245248e5e96aff80df2f4710347d6979b82e6492abc6cf031e0e04fc09e92492472584cbc6979389925e42ad1c02f2f254c5605a91270ba646c40a381d1215e040c07e80231e063c1cad19371248a0344409c04f0fdd174e857813b03a2040c07e8029005e3c0c78385d31026491cbc987ef01b603547d69029262a033c21286bb0cee09ec05f5793809e01349229797243d204e0e880b5224e04248bc90af08d3038c09d810301fa11a22e9d0af016a449c08491790276074408180fd01a211a63f7804f0092061c2e9924483a302d4893810b021a00c47818f07079e204c92295a324860f6c1ec9249248e052c263974f079a11a4ae440b59e063c1c0e892452b46490c05a83db24920f649238427249a0fac994962f831a46c2994c14f01ee5d3a05acf071e06074492295a324860fac8578133009600ec0818023005e00c4b1795ef2f26020406887ed0fee5e6cbb791b12e5203dc0748fad248e40a405a826303da07bc1799328af3700a4011801b005e3c0c78387892f2250a418c8352af27006c9859789829e46c4bb7c18d249a10dcbc3562f9e0e3c0c0e892452b4642bc099804b023e040c07e801b2c5e5e2498581530fde5dbc0b9849aaedf3eb406f80d32edd5e26099804b020603f4bafc0d10fdd58be099804b020603f4b1787eead6b0204b9480f71f5a1044923562f80360344985814d2362038cad2c0d52edd55c60148023003600bcab855a387d600a4011801b005e17549c281f105e61cdc99287170ee656920e8d0af0062204c0e892492b46490cadcc3f12b71570606f9246ab4712b4099802f071e17c4b0382fb03e2170c19bc3a3066e21822f8c4ad10060cde43683b483a3204c0e890af005e0fdc19b92432b82568c2f881f0ab83008c00d80d1011a0544ad7c32b2471568e2e1838f0266012c01d81032b0301bc42d83a290270f541e89249066e490a0e8d0af0266012c01d810303a249241fb833724860e3c40984af249a568c037885b2b02170c1d15581805e56040f855a38046006c068808d029e46c407180d52ece491a409c38f01fa204aac0d0af03a249242f8c2f307ee00a4011801b005e3c0c78393850e6e1dc418f97912cde191219bc02f0baa07c417995c12649074609980fd005e572c408880503a2490c2ea81f105f604620e8d5cb1022201409995812c0e170c17d81f0820700bc10d806d0206449c0e89239044e08bc8fd924f0be20fac1fb83f1248a492492190af2f260bec19b81f10b865602409c127102621cc1da5581871e572cb5a83a2a827053cb9445f183a217c42fbc2f3264917c6011801b005e00a49c290af03a248e4117924f044e47ec110921f043607c4ad785d5093e0854baf81d12472089c8fd822f249e175492185c30046006c0178029270a088490f806d1e063c1c2f185f30be218949228717071e043c1d1917910c2216c436880d07725cec25295db236117b6017824f042107ee2f682130d5e191a0e8d0af03a2493c11491fb005e086c0fd81ed03e21a5c111921f0422093c14593410e665a1c1d585f7282605348d892490206449cbc4818d2499504eba780e72a6917de10d81fb02a21e1c1a941fb843600bc0e8924f0446487c10a822923f6008c00d8029270a01a407e8f031e0e0bec17983192cde42bc2fb8119248a200c0fd930da82649220fdc103224e01b403481fa83a3008c00d802f00524e1410d80311e063c1c85781d1248a0facbcb921f043a47ec9868737063217bc3b995ef2c5e1912986d5a303e256bcb1741d18046006c0178029270a040c893821b2f360becad19249095a) (q (ReplayFast.packedGroup 6 0x2d404180cf0522040c11d824323f6493c0de882e851f01ac85780fd0bda005414783b48bdb013c035811f224e42bc01d810922f202d408183fb07761794927823d048647ec91c830b0bda4eb440497148bdb01ac85780b50106040c07e802901a63eb405f811904c656a21fdc06b215e03f4147d59510dd01ae08f9127215e04248bc80b5010e020c045810300523c0c783806b027e04f49249239046a0fec147823b0486487c922960f23f6493c0de87812f1e1294261924d08d206748144469819e0a44417411f88d2047c25285ed26191dd6b9f83cc8be30444adb45ed823e012c08184ad09564914926840f086e109c814924707be17c48bc90af00761fb43fb97850bda46c2395c4130ba302442e845f1823e12ac92684ad248a10dc0ca90288bdf034c7d6411f823e0684814411faeda047a2e8c0d30165047e923811f08d304cc857411f823e42ba137c27b0ced057e1c79776823f00ec02580b5020603f40af826f023e4eb440883e1100a493c11e824323f65c4c91c426f831646c406f8fad032e5e0a0afc0fd2dbd047e07e81270076057c8bc8111021e047a0afc04b016a040c0af924507a6132c234411f81fa049c01d818b2362012c08f81030062044c13787ed0fbe1fdc43685d1205217b60b7924b02da3eb420980910165174605a8469248a10dcbb54469823e0eec2f18469243e50942f28243249d11a6043808301164c0cad7444587d20232137c3cf07c20f4c92792451e063c1c1ec83df2486492424a95ef0e2d07ee6ea8ccc82bf0664b3c40b5820603f4011801b215e02d492781fb04de49241f1844502be11a40a385d1248e03dc04683e7102649122e8c44508d2051c0af80b5249e09bc92483e303f642bc08180fd0046006c3f78117009e012400180091012491481487f910ce03a404683e524865e04bd183a088d3057c05a924f04de49241f181fb215e040c8d88469248e161cb9a4475809e4f5a234d0af02be02d4927826f24920f8c0fd810301fa1fbc02780492eca49120afc15f248a034422280b5249e09bc92483e303f642bc07e8023003611a40468149028e48e48d8876101c60354bcf9247205212a4217924c88d302d4927826f24920f8c0fd90af01fa11a492380e301be46c47d681732496160408b880d11325de427b44698112057c92280b5249e09bc92483e303f642bc07e802f07da490c1c7971710da11a423a83b888d33c14222415f83f642bc07e811701a2111405a924f04de49241f181fb0046006c406889902be490c1f2808d0292051c91c91b10ec25e5427b415f888a04248bc80b5249e09bc92483e3215e057c8d884692b49057e40688991012219c4428445081e493406880b5249e09bc92483e303f6051cba783e7248e037c2bd8fad27b6057c1d2860f08b1111605a924f04de49241f181fb215e040c07e912700961fbc22284ab095a49342079244888b045c406889907c65e7c2798761035a111491c44cfa4721d84bcf44cb90ee01ba23ac5e30bca5e2a207c427086e491c06c902884df02d49278475248e0f8413791b1081e49141f481fb215e133c893814b2e9e132cbc344cf81c6040c07e804b0fdd132e07391b1086e49340c69127021205d223ac40f248a10ac13797872361103e13791b1081e491c1f98475224e052cba780ed2f0d11d613791b1081e491c0c697852ece4932207c1fb016a493c857810304de46c407183d7009e11d21c8c7790eda583a137c1fb016a493c85780230036053c207924704de449c0258391248a53c407e83ef24865e941f0810308eb03f43f7439184de449c0a78023003600c47818f0707d202340749029032a45e4088810f0722068c926439187d2053c25f85972b920f32137c14f0046006c0188f031e0e0434085826f248a0fa4263808d079a06dcae4426f816a493c207924707c2053c0fd90af020603f4011801b009e09bc92183ef2ebe0232137c04f021245e41f0803b020609bc7d6809301be4f64bc0426f821245e40af971883f742bc098806b027604cc09f813d2362449c9249239021245e40fd8fad01260e4492183fb248a0e3c1379247081f0fcc99443fb9e063c1c1f484c7051e1cacbc7439182163c0c78383ef2b8e0a3e3ba84c92f1d09be20887fd2f0107ee857813f249204ec8d8806b026202d49278023005e5ca41f483ef07e649149219247071e057cb92838f2e5e0edc90f85e30429057e206979a816b42bc011815f016a04ec09f91b1051e492205ac15f016a47ec8578023003607ec92483f7051e46c4137808d01ce5e1a137c0fd02960544893923906160464405884d2e1507ee85795a302be09bc07e81171012208c27281030722491cb9880e3236205cc92581fb07d60fc49229757248507ee0af802902e602fc05a81fb09350e4605a815f215e568c1378029017e575407e81171012208c272810307ea07ec9219701005202fc7818f07093605cc2a391b1081e035412780cf205107ee01883ad0b8617340fd426f820603f406880f32e62491a0fdd1fb0206098c14381d70bda06f490f415fa15e568c7d6815f04de492409f847501fa045c404810300620fec1c8974f249204fc03380db01be034c8d8924703f640a223ac10301fa0f3c1fa95c10fdd0fee07e813f022e2024ad18103006203441c8d7010ba2490a137d5a30206) (ReplayFast.packedGroup 6 0x1cd639a887aaf471a7c304873d0bd1158629e81690ac15e860808118af3f182439e8764a7ef2e54a9f8b9c8a4f10042b1852691bb00c401993f68efb1df446e579d8d7610f27dccfbb081a3ee2b15d62b0d855af633d860f2d7a5cd20e5c2f103955e6e35887550bf55e5e21b82b6af2b02ec0bd57938ace51a2bc8d1f3203a068c88441cb84a2072abc7c6610cea0a32bc6c04300820742204c4090d8d5e2e33f867b1ac55e26018816aaa2b17c40b552738e6a54527ded27308223ef29f3c75927cd5e1e07880beaf0b404487d81a3239d5e0e80c9105034647ba8fdd1fb031a062482255efabde470c87c81a3201d57beaf7913b03223fa2bc0d063212a068c7eb536f83fe5d926fdc6090d8923f647e936f06c537c66f886071bf537fe3078dfeac5319ecb14577f8d461b12bbcc7510bf55dc60bf80f128450f2602b83c900695dbe11a82129183230446e576d8d760abaa41c66b0cde19d4a41576b829604aa936d279226e12bc9364ded8c1237b29bed37d04295d9e99893d309c55d9639e869f0c1217a4a3f8764acf71784b3d81eca9134fe423885592912244aa61c25129855d7e30186c48a47595c18f44898d061c842e44407880a058c29285270912101c01a4405890e10142914c7f87fa14cc63f94caaeb700d402b96128397077c0e5575985de51bababc67b0c1e22ec45c9623081a1b0aba9c69304a60a1aba3c2430c911d2e303874aae8b1abc12782cf0d260abc1928286ae7b093c3498676ae6b1c943079722a8c30ff42999460ac7f58fc36248b78cf6181445b9724ae670dac12482bb25ba506cb97c83312195c96302874aae470ce43a08764ae3f04ecb9a55578b7a555ab8cc3f32e795c5e09f979eac0704f4b01548d8e125232ac7c3ed2b1d50b602b942c9c6b0ff471a41038e76040a367c1350d9d57b612195ecabd30fdcaf456138d62584aad2c1392b494ca609e9328a6070fb49814dd580a63752b8ac13d2e295c4e1ee972eadcf0874b73570b8276045aafec2232bf958461139610abb3090caec44a38a96128aa38c73d28e1569e11e95a6a9e308f4a7850af87da42bab80c14f2ea55bde11d9744ab5b08f4ad656b5846e5e5ab48c7572e3d557e10e955eac4719ecb1156798cba5bdaaaec2392ab955ae06c956a88bf039422f552b8cfa54aa476c74311d923963a188e4ac67039cb91562f846258caadfc7552b7d535639a94d4a67f070499f532780864c9ab09c7552cf957be0c4818d207945e61799178abc7150c39853bf847e4efaae4c3ad005a02faae1c23903d957061fa86e52b6f090432455b587be03943ef55a98e66177aad3c3f12f3956962568107024d542e0f6950b03dd075e0de81d6ab471c9c2ed42ab84b60aaca17559d8cc2110aacac6bb088153c62ea81f0a84b040409f811690cb1a4c37443a1807e21943f6800907414f6e0759478a79319ac33a84468ff756743fd53798dca5792994c30b02394c56a4d863ea61b196c3358286a6070114079808d25fb009c1d6524581e602fa91cc24125f902a605480a70ced1ff639987fca43f03dc23651fba28a06447f5517985e200d2857c5d707593c1e01981ee9d3b1a241fe8533082d37560a393c890f71e6c74e485d85e20bcc9c3482f82ca05849b3481581d624123c0d3630d8d0ad604295e2855b0ad433582ac8efb16d434f93788ee3159c65f47318d2a5a422b5d3330e62198c3d644cf921222ec2e5440f890215ac291428f85aa4bd2142c38b0dd1047e33e961682071c6ca5440b5826656d2035c0b500d6129408f9733224d01ae03590af007602d4045810301fa0a3c9228771099e493c11b823d04860a1490f91fb24724924026830b0232202440693ad1132103c279924d0af615d4923924b0dc25b3c7d6842b01a640a2267c28f248a1dc403590af016a03f43be9249099e1e04921877d2492180c14792450ee201ac857803b016a020c045810301fa00c408b979f101220343b08899247213cc11a8573243e01349d6840f249a15ec2ba924724960eb423684970ffb1a3c2ed44cf8476133a3c0c781051e491408f912709a64934084819f22f11e063be811f224e0e74301828f248a043405a808b00621e043fe87750df2127a3fec77d249242bc05a8235046248e48fd831b0ec20c2c61b4781851e49143be92490ee201ac85780fd2f411df61479245023e449c05a8087011600c47818f07098e5e3cba387292c1d1dc608f9127021602d4043808b00623c0c7838771249e0f8c1ee92492486131cbc797472b8d1dc6018811f224e019c03590af021245e405a8083020603f40148237047a090c90f91fb24720c2c08c88090ff2208caaf970504c6569cbbf80bf1f590a1608f91270216043405a808701163c0c783877105090a3e08f91270216043405a808701163c0c783828f07aa0f441eb92492486493c3b884952f1e1324b07428f823e449c857806b016a0a3c90f823123f608d491c810922f25c54857810300d62024405884d1046200c43680b5051e487c11a9239046247ec1858237249e0eec1da801503b20fee3038342851f0a3c91c806b023e449c857810922f202d41fd823d23f65c5405a83fb047a47ec857828f24720c2c0458031100620244368823076a5c141c785c326290fee92785e507f60eea2f6c26303e50a3e14790290052))) (q (ReplayFast.packedGroup 6 0x14d4a77890b0fca112c69494dd18fa15b4682447398fa34142a089f713f627e458b847304a2093c2038b9d18fa34142b683831a5111ce67484731a4627e458b98951a4e19f4c608d1118fa34142a0844f0a6a305c68d89f52995305ec608d11312a349c29a844f0cfa31f4682854113ee27ecc4d8c170e4627d4a2149f988e6348c63e8d05318234443408ce9089e27e469395e31a361f1c3de8d251a521cec30785570d4258549d249f988e6348cc608d1119d2113c3408c7d1a0a150423d89f713f614d44fc8c17094227d4a7794cb1a4a346ca5a92c693f314d42a092dd13eb242c3f2890910fa11ec24e84a109ca0e742c484170a9658c225bc2db2ff511ce3e58d2731823444674853518fa34143e58d270fa234943e18d290e76630468885570a8262ec674844b8e361cecc608d110aae31f468289f913ea53bc483888b11524b8c67b84e90b1616243b18767035606b40c5844b045e12dc25987df08e65bc2c57d45d045608b43b24c7db15e31f4694543b8d1214bc37886eb2876511ac57d8af0f823492c57cce931823444c57944b2ef633dac57c8a3121653bcc5758c992061632a8ac0a92a29552eaa580b498fb0e0463e58c782125faac62c109318702840b558c18f9a1f143e987d51a4e34a46928d233182602c97098c31a0963063e28d290aba6302c61d35b19d156ae1fa95aab1834b8468257bf8b120ebcbdf58bf8aa662f63a293a4b17752c438d87d11a4962e62ac943cb16f1ccc2ed58b58a62532ac59c14f011a0fa41f9843eb1630efc21f58af8f7a349ac56c47909fa1372c55c54902f562a6ab093f8b14f1d3c3dc4e7b843a39eac52c12d02521d4cb0758a387de011402880eb277d628617b8362822b04fc0808114a8f71e44a25847128f50c8e39b8322b03752f41b581d33036241ac4fc55b28795f3e06f9730a5cb1cdc97253af84b24ebab6ac8a32f9d39562448e5529954f669ec96d4a66b5354c4d927307524cd2c4ec0ff0fdd61ee1fe88d0903b087440e57f98d0e5fe29cdc79b273559b62a7966ca9831594a6057c58d1e5f12240c79909011cd62dd87348bd71d0c2f5578b8cfa5e2aa9dc6872a7557661fb95d8adef0714b7b48ef8a8605a41b1870130f623baafac04d2be911a61118468b1130d14c44589b8d2e53540f5828d24e60ea405d9178b07b0b34c1e589981061922c4bc3fd0a5e106ac4ac54931271a6496258918d0e181ca9d962128e1623e09d87eeb11b181c6f9588b8cc60adabe0c7552f81622611e831ab10f0d945b158458fca6112c42c1c70431620e1e3967cb10318243038c58b0ff4dcc46944b5809e012c25a46958d2a5ef2c3ec6230bb961ee33087acb0f30dc45f8587783c25752c3ac8ad0b1161ce34f86c2b0e30dc45bd586fa99659543a5586d8cc21782a27c39d0c06513ac17c759305d61ae72a87a0859f0b3c43258698c061222c33c39307595a2e399968ab0cb1ab422058638de6511ac30c44f0cfe1b1ac2fc6a10d852c8e33f8b22b0bb09acb2357c58d565f12c2dc6890d062c72bc4c02d2f116166971850eaa531ab4a9458578a825d529bac733094212741d59374b0ab0eb4250585382aa61460dc984f8a8e05e29f2c3fd27c9613634a88d4ae471c7cb91584b8f26092c34088d0b09311342299338a59f13a49675847873a139424c56498e3a5922c22c44f0b11610e1f784a0b0830e74250583f8e3a1a142e4583d849e0a1ac1dc4e90b1160de2a39836b073093c35782cf055d60de23c84f929d960d6329851ab06719d415853e78a9e511a40ec1bd103a0762620cc2f27ce3102c18c6f30a3160be1e584e2b05b10d433b582b810602041a9582984ee09fc33b58278d5617f21e1c62b0eb21aac1e185f8b04b19cc159564d84a65932c11c1690a4d608630488e48a7b14f497144818b7a1202c0fc45328c56076085812eb03720fc18758198a8652929a3c6b9268d605e33e87a0a6a716d43539352b02b020417054f78b6653dca655555878a0e6aa8dd555120d1206240951ab02318243a088c511525e8c1948764a9e7241c48088eb272253ca96fc4810ad2604496f5813a60a0abab21c60f2c86588ac08c7590796593cb8684e2b01f07fcbd1580d8c12179ac05c73b2749602646c92f3a5e64fe2a4fc55f293d601e1ac965ba5f222d2207d65b0cd2103ac02c2d50559600e971816f25bd6006335828aafff1a3c97657fd8abe2ee2476c60711d95fee349828aaff3181ca9d45eb8d4a17aabfbc2cd07195fd63f19616afe7183c6e957f18ada56fabf7c67b11a15fb62a59468afd705e40bf809b02d55fa611982e0aa5754ac3d057e78d6219dabf2c1c50e2d5f8e0769478afc31d5c38b57df8cea14a2beec16925bd5f6e0218322afb3150c97157d78d72596abeac56d28d1596e3ab965aafa70f2c3ac86b32cf95f4638487b8af9f242ca2057cd8c4654fabe5c55f1af55f26454979ea7371abc9cd573d8d5e5cf2be3c7970d724e6abe2c6230dd15f0e1e4967cac7b1d04b1e57c18d6217e2bdfc449087d5ef602280430bc15eee301953eaf7355fc0ba55398b6a54e2bdbc2b905152106420890caf6b201c44157b38cda1c5abd8c74926d9149e29e8526aafb1d4cabe57af87c21fb2bd6c3c72f571d442fc57a98e021c243c557a780aa015c3004dfb8d3e37eabd2c3fd0835) (q (ReplayFast.packedGroup 6 0x1c4c33792d70cca0e1cc8a82af0c8a3bf479e8f13052a2e945c8835706623adca3a8e98aacf16ec2de8beb17e218145f144f7aace13dc448880502325bfc73b5919b2363d2ac46d9191d8d37b66f685bb0b7a23f4c468dfcaad355a41f183e11ea155a6ab48f5eb23b16ec2df96a2b2373d642f28ef6b2333aec2f28ed4899f1a0c39084cf2995645e1ee83e31e8564562de85c12d093b8e79f85c51dc5644e4f08aad03fe25f2b5bd6b71da9636e6f998db18d520be3378713105d61c6c388c1cb20f337c6058367190919163c285bd048616ec322990701120fdc1a9871129c564461fb990f84824d32c6ec5bb0b826372c86ce2508263d02c85cebd04ce3b0a9eed90b27b94d46337865d26a1642e1b583691839641e2dd85bd0486641ac84ce231e521044797590787e21912c82d3e11bcd640e9f7894ab203385c75e82691d715c8614581ee9cf35c843b24e379cf238dc0c48e9ab1ff08cc9bd58fb8cba19bc14398fb1e2563f677f8edb04d2387ac7dc6fd0e260c747928eeb1e7a0c1c1338af4b1f31c1437e86e10f1563de2de85bf098e0f32c7aced70b8a3bcac79c36b27d563c6272849e905f20bc1b156b7ad6e3ae2c77c52f1ba1587e38998d10cde16ec32e85c10dfa0c74b0f8d5726ce02ec14558ed8cba2352c75d601067d63a6173824b030a0d62c73c30b2c05639638986fd063d638e2a6943ca7c3638c29893e0b1c736cc29a8d50b0d761ac2e3484981c22122c6fc14327ad38061738367061d37b62de8ded0c1e18147004ded8b7616f46f68df6b1bb08e40f756f59daa5bd475e58db83a62d72b7dc3ef09394f667628e251d52036c09d93d8a9030424b7d45e98e7a1c7430394810bd161d6184830b24214f061fa934ca6d70fcc9e045eba7624dac2f5559d8cb65672458c8b1276160d634b86252b455fbe2a88516aaf311c4abc463d8d121c6c3049653288118ee31d863d01195fb637c86ff09c5341638d8d04aecf180cbff575d880260d2bacc531257e61d2a5ed3b108954afe9b987e3288e1bb4c6b4e078e7a4afa702c6b10eaa5e9a6f7c3e907e610f2314c6292f55371ea258d07317e34326cfc0432eb9138e029805709c535be384976699f35dec67c4d2bae362412222c057088933560748b59b0560e32558c38107062e32557c5510aae373a47ed7591a562d646e38ab1155e23f425194a491fb5d646958b591b8e2ac4557816911f9319e2a092e297db0524aa24b599c0e1ef4c6d85511c0a37bc6338bed16b21c8cc6d853119aa0d9c695825306c20554c6e85171146242cc6f4cd5b1b614c466a8d2b04a60d840aa98dd2fde145a66ac72331b614c4173815d109e54bc32794611add2fb66f78c671c0a381cc6d8531297a240497c939106d62fb4695824b31752fb666a8bed31b614c4a5e890127224e749ca87b51b3d33561be8cd49bdf636c2b98ab1155e37bcbac8d2b1c0e0bbc1af816102ca538401a93330cde198c39b92e52b0a531c9778345075221ec984950b29c61d5caf44e07afda381abacc37319a937be6f781552eb205746954def9c0a35bc5588aaf266a31fc6f758db99aa0e04c6d58e18f9a233ac6fd8d71add63761fe8d6eb1b7233c3e28e06afdf4d14bf758d9847e0b82c6bc5332881634e1b594a8afdf5fbc3d349cb819e51e44e558358d6e111abf7c6891add5fb61c08cd49b3f055435c87b90a9605a46e385310a2a11c4bbd8d9eaf671a64ac557a587ce0f329cdc541114914ae3cc97b30a55107e2d997ee8833107c3268418a69b16f42dd86449a2b1a2429997a4919f233cc698d149bcb19f43d14de38dde0d626d7c24f2699363e12183529aaf08f40f743958d1e53849cd9459072a1c04b3d4cbd8e6631461d484a097ab4b249c884710ab260d49fc48cf919e3144a7f8bd506fa32f2467c8cf2fd92d0e35287e6919f32f4bbd8d8f1aae378c39188cf16860dac3c682e506fa1d340928bd5272a53e4744856d25ba36bc483847111d5375e2ac8745296d355e3de97ec95030ea4b3d48cf997a379465e8d571bae1a5c1298a8114fe511417b98d7119e4d341be8bd4a69b1ae49a658d7a9c21a5c129879b2aad37961c08de49aaf355cbf6cde5070232f26abcd5704a61ef4a2283611bc61c240aa81691b5e5fb463f58d5813600d2c69c3731979634639b80430641633e80b81a12205633640387dd00ba0462410c225058a20e441087ed000e075273dc04d1cf5632e39e97a328fe5922c60c607269162ee0ae952f0dea1452c4dc47102ba146a9a4c73f269159f6355967cacbf1cf4b2f57dfaa7e368ab90d4772e415c3e1d7860711c923b64848907118e22a4476832928e15bc6685837519655976356843cacab09d406e8270ac6316a42d691e4a95f4e44a57557b878a10f2ab0c1692fbe5432424c141035e212419f54dd8e76602cab09648a96b2e341ba8ba0a86f156ca1b4df587d608f43244d298d665972693c3c509c534962c585890282038cb874d238dd2346e330843c9a231abc16a86e89a0b1cf433e86092cc533de33e97a32caa1e82674c1372e1d31f607480ce982f0e046404b9d8e7655ecc054b1783720e324fdc6090c0a37d24fcd80b089e4bda4fbc6b7087921e6350887893eb0fa41e644738ea61e2a225cc7d1a0a15042398ce90e5e349cc608d110e52349463e8d0508f6) (ReplayFast.packedGroup 6 0xfa41f5937b1e863d243c582a50ec23c2437486c111f9188601d83fb1e8220441dd8f19027a4eb40248e4b009e3cfcc7b84371e863d1c2bd804d1de60eec78c813d0b764c1c1928ee1061618844c981af03723b12983c7130b7a1bf4982832090230f3c1ef83d32dfe3d0a1fdc3bb31ca204475483fb1d8a061c0c1930687f70e2c78498f31dc22044754810107763c6409e93d90232202c426880910465abcac183fb04ce3ca21fdc5bb0b7a2bac576955f07f63bccc908f48ab0763ccac143fb87763c6409e83fab1e72044754810107763c6409e93d90232202c42685bb2c3e0c947848ef306524c42c6ec09301ba02c29ecc3bb2dca3c62408d3d910223b12b72c3091e515abe2dd85bd043608bc1158f491e121b941fa8642ab0719bc32e8286a85b23cc3b14621902e201499443bb8c420eec76293d98326063c983cf47085e392a7a2c68510fd0eee1dd88118e221bf42c943bb90223b141dd87f51d523d147129307070a3c22983c0dd260e5b4a7a2cea91e8a4f64784942d1e5204041dd880502320bec18696971dc150b60a6862101e601041dd881f027e04cc7a18e8b07e64c4c6ea8ef304763b8479482672dcd4f66310804102020eec402823f27b2046409f81331e863a2c1f98dd4a7b317042dd955d1dc20c347944f459d8a204675483bb100a5cea310c3bb103e00ecc8a8ef3009a4f043108f09043e3d14762813b285a0a4414b8e4b2dba560c7a299151de61884784821f009a204401d8e25260e4f62ac1c6211e126454779803b009a0eec40f93c1043e3d14762813b285a0a5c7258051052220142e085bf28f2028403c803528bb03f4b85542d9e8263cc408945c9e8b188478483bb103e645477993c10fea1c4437e8f451c4a4fae0b984a09e8b02b498396d3016e3aa4c86816f1e894c1e2dd85c104c609a4ac18ee08c430eec40f99151de64f043fa93071c96188471280910162098cc6e93eb1dc118862e085bb2aba3b84c8a8ef30776207c4028f29061a5b9c131978701363aa4080811902761882983c3bb103e645477993c1285a4c1aae5c30d023150b6028823f07761fd42dd85c100865a5c0f7955d05f6098c71288472da604cc75494811d154c1e1dd881f322a3bcc77093071c4a4fae794826d2dcd4c1eabf93071e514f067a085bb0b82039406c80df1e12392c712955d2afe3ca4770930784c65b9a408c3cf323d0eeec8a83ba8b2705bc25043bb80763bcc02693071d1604ccb7293eb0fd20eec9e08f4087773bcc9838e8b02665b9401d804d27d61fa41dd85931c4a037406d8810877721bc1f983e707ea3d0c79f8f49095a17941dd53c181ca038c408cf090c430e1476245939de64c1c74588110e0a1c4c38585bd0dfa164c7a196af285a3cfc19895ca8b273bcc9838e8b2dca20449f588cb0e0a1c4c38585bd0dfa05449e08f4932461294c8b942d1e8e3cfc2c985e50a1e1d7431086bd2d35648e07f81330662049a9f5ce8b079e647c9f593c11e920f5c79f842708563d1c0d18e4aa783090c3c493c0a7d70f3c38287130e1616f437e8f4307aa5abc9f5591f8b7616f47a083df2d963d0c3c49742a60f3bccc8f8ef3106e0e1c784821f260e3d0407282c931e716ec2de86bd0d823d243c2863ea60f3bcc1c38f09043e013401d85bd260e3d24c79992b0fd20384c91592b8276648e1c48ec4b23f0a541c38f08b2370fac21e56e5843e088c78496e51e91645e25285bd0b7e12ac2578f4313ea3cfac7dc04d04461fa2b72c5bb0b7a1e14b7258f3879e645c1eb96ffb1ee3cfab0fc7130dfa0c7cac45567879e643cb6553eba85a3cfa76bc221065a08026f6c0d501c2390a322c6070c0a23f2244d9230302060c719431d863a559cc8f866f0cba0dcc1be8ba51dae122416682868913647cab3831d06fa0dcc5d28ed70b7a112c60e85bb27d6191458d8ded03a60ce4c8d8488a7d70dcc6904ed78cca19bc2de93052b120aba6f6cb1b0b76348432285c103e65bfc60e44899db63bac19499211dad0c7632287130dfa37b424492db16166374ab3831d27d632141b28c0a8913337c6f69567190a122466c82db161663741b493ea891337b4ab385bd19a6587c5c886a70b76332c66f86830572191438986fd0c0a1b1447088df10d61f8c2449405039a0c74c83561f9bda191438986fd059a2c2cc6e9567063a641c9f5c5bb1996191438986fd063a4faa6f6c5bd19a616ec6658ded19be63ec66c87d119ba181cc79961eb1f737b466f85bd19a616ec665860531f6587eb0f8f130cca19bc1578efd052a2e42c7dc5bd31e74c14c794dedac3e1914332866f0b7a4b6c3e587c7161633646f68f1305762e44157930531f5587e2dd85bd2c3e337c3e587c70c7d587eb0f98f38b76332c322866f0e26197437e98f2a7d74fac605561f93c21914b0f96acb1e70a1c18e8b0b31e6302ac94c5bd0b8208cc10a5927b1a226a2c92c11d009e0f5ca6b59239cfa065471d59218b7a1704c43c23704293a660b884a09d1b4f7469a988718e13a0e7418e990bca3a32c8fc64531c95bfe0e98edaaacf19bc38992d68c8b5bfcc8f83710c8a19941c3866f322a0abc2dd85bd2ace2fac5f187d10c0e2fd2c8fc6450e2619bc96b85bb0b7a348422586073237181469987d11a5d5bfe32285bb0b7a332c66986070c0a33743e88cd88c8b))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6e008991d0182038c0708c5f2d923c34758d6dd059a55fa756c819035e0302752c03b00723842727d9151d35230e25280c102860044c8e8f4b009e12b474781492a8a3ab42f68e6c90273d1c008431f802216ec2df94eb0182050c008991d2d820c7c7188f5901c655a47a7804f00721fa4402800b267239dc25288c32e16052423ac0fd02550c7e7a7804f01820044c8e8f5901c65b040a195691cee00ec409400b80226474ab480c10b7616fc727847500160c7c7af8f591c625b040718e77075a00ec1f28f4f009e204e99c87e911862014745973b1d6d0c7e008847500160304727991d2ad216ec2df831f1e3e3c7470f8e630b0e038c01d83ad07ca3c6c02793390fd212b44028e872e763a2c752431faa4e004423a800b0e0a1bf43c580c11c9e6474ab485bb0b7e15042a383ad07ca204c18f8f511ce238ac07181710fde0404758431f8a5a1c4c2dd86fd0ec2233c2be85872d7638a47a581712df23cbc18f8101061230a462d8c452e2e1a142538e34902700442dd85bf0dfa549c1d683e5323a1c143c580c1009e3d347a58587102517b608087ee88eb19bc2dd865d0b7a170410d8475045e08a41118edb1dde5b840f74475843616f42e08f250442085477e400b8bda030406d8011323a55a4005971f1ced002e008991d001617b406080db0072393cab48f4708ea3c6a005c5ed0e0a1bf43c595270016204c738400b8bda030438286fd0f16393c0089527323a55a47a3800b10271d842a388ce8017002c7a645ed8182393c008991d2ad216f47ad96c12d76204c78f822f00163d3496184d30d9e3a4a005c22f0182036c01c85bb0b82013caeb87e90fee2014b85811d2652002c17d8ee70bda02c2409c0c100226474b6096bb1eb6036c01c8e4f2ad201142c38f1d045e204c7708f4b009e1fa440286650cda02d4747805329021102770c0c1002216f496184d30d9e3a3a409c0c1002264747ad80db015a5be44098f4b086e3b82409c10110253bce2dd85bd1de64d3277ac24326e13bcec7c86429d9b038406d8e1c9d8f12b499c4e9b809e013477a4e4f8286050478f4d9584364dec9f44c5f81c6393a461cf5f11863d3a060c01101823bca575c099014205f24c9c6071b2903060608011323a124429689930e0a19942dd865d0b821bf40b9932101160e2c1c498e50dd21e2c0f896d131da2bcc7898e311e4a3cf4775826b15d639da579c5bd2d9a4f64322860f18bd264e78c8010818300440608e3b0b7616fcb1d899295d719bc38985bb0cba1bf40e6830b06420a245798ec515d5264ec8e8ed51d920f8472d8ec71c2e037c7a48993027a04fc75f98a31d99264e4c98eb91e863aec0de804d1daa08a401e80450fd22014ac195991d35560e7a18ebb01d6014405094811cfa0cc4afa4f499d923b1c70b80df1cb63b541f089931d7208a401e8051008a1994337865d2dea1ba4c80828912863d24a408f3f1cf93d264a18e171cb63a6cb6987f702ee1fb424896f29d8f396c2dd85bf1d8e04fcaaf8ecc9d8f01442df85c1008a026401a80fd1cb63b2476a89931d7208a476380e51d7a3d0c75d81bd1e92046440488232b7a07527a4c3872d293b1e76a89931d7208a476483e11d8e01442df85c1008a026401a80fd0fde396a763c5bb0b7e013c7a449939de63b544c98ebf323a1c1437e84911d9a1e2c3b0961f0cca1974b7a86e911f9264e76a991d1d920f842dd85c10b7e08ecb4b81ef05f6396c01d94271d9a04fc77989932aba0eb475e83e52dde03941168ec7009e04524c9c03b04c60f84337865d1c2e0a2c06f884731f6264c75d555f87de0eb2a93c7110dfa1272a13c4911de54f662de96b92d994f0607f9307865a580a7a4d4eb1d8d030600885bb0b7e5a8c00880c10cca19b42208f478b7616fca754f41828e4fea79fc13331393ca6332866d08811b962dd85bd0dca502a78cc5bb0b7e58ea784c3690f513bce38885bb0b7e1bf4b7d83ac9dc3647402286650cda1c4438985bd00ae4b0ca13844309a6044a762c7210d0661aa754c1472a893a2e02981091e9139a63c1863e9c9719b433284429c4b0fa4c7b4011802239a241ec0512a4d204637395e48c430fcc28743fb8dc218fa1ddc5bd0b7e5e92008c01107763c6411582271e12587c770401187f63d041dd8f19027a004474580ff27b20464404862110463d1a310c0ff00963d041dd8f19027a00ec2de85bf1006202440793ad079e5b2c1e98f3f079a1294093832d32423bca008c3fb1e820eec78c813d0076014c408862110123b149838e4b00921fa440f883d1dc20c2cb8a81191d5203f400881d51e9238941368f289e9317042df804131a920f61fd8f411d8a20441dd93071c961c4c37e831f0776587c78480491e3204f401d85bb0b820c94b5681f31de63d24131883ca60f1884404805307763c6409e93071dc2010ca408ea902025b9408c53078c4220249838f0907f63d04762881100a60eec78c813d00760c2cb8a81191d52001400894810fd2010440f8e2504d20752983c05307763c6409e961f1dc20c2cb8a81191d5203f4a40807b02513b1607280e31e120e2c762462187f63d0441186211e8f039406c93c11e12392c7798f438466264e152937a8c430fec7a0881107763c6409e803b0e0a199432e86fd275a013c02680491e7e3bcc72586210116) (q (ReplayFast.packedGroup 6 0x4cac3049164858f013402785ea80bf013489082a9260a443c0248ff7054a44bc14882890cc2000c02d805f1d2e3a5435e973d2afe3e3413482c68553013489080491fee0a9489782890cc2454474b8e950be64594154973d0d1e4c9cabf910f1f1a09a449b85c5139f452c2fac3e530cd0aa68a8804d224217cc8b280491fee56fc152912f05521b0421cc42b22ad0aa64e7838115710a260248ff70552032c0248ff7055203b48ab80e71f1a03ac8978083009a44848a88211042e58bc0e385f50be6443c14491650dd209a40ea8942855301247fb91511d2e3a541548439120927b602c8009000e0014001805b061a6334acf41d583aa1b0489742a980923fdc026912122a23a5c74a82a92e39075635e80491fee013489091511d2e3a540758233054a0b840ea971d2646013489080491fee03ac1528e951d2e45440ea85f51209075635e804d224201247fb82a5046603ac17081d5070e44ea0eac2811f1a01247fb82630006016c02f95a122a2001c74b8e9504c627b4b8e827703a927b6131827f03ab4514887830703a9230eac897149093151caef4813845621221c2c30b21a1040e30786a10d061cec9d2891702062e7445d964482330cdc000839d0e221bf41c2811927d639f208cc38500020e7438886fd1d320e1419b806300020e7438887130b76170408986cf1026396c71d80ff01b2035c7648ebd2aba1b94c948eb92d6e3aec761830d02325644b82483d80020e7438886fd0941204e388838500020e7437e93ea8d9f01042e085bf10790e16000839d0e221bf41c2849e8b273bf41968f24870b0e142c980df066e3b2406e838b1e19164e0008593070a03740698e4308563c2c1c78e8500ce10bc78784af076a21bc40280b51cc1164e06885928b3b00041ce85c531ea5a741968e808b271b9cae243858e2200041ce86fd070a389c2c98e2d2d4e127a2c9ce13066e385c000839d0e221bf40cc85931c290e1670981a51c26167470786cf1c52039470e8f431c36384407f83371c2e01941c2961f1c3e5b4498346cf9c5a16742178e0e8b3b3844000838f1c260cdc70b806701b2035c7148e1d0dca38c42ce85c51c320e14b0f459d80020e8c42d880d01690cde06d80d5066e5b24707859d1c2610bc0c68e2c8b3b036c19b86cf2d921b9471880d51c1e3d0c70d842b1c4e17942ce80512902204a2cec0010b7616f4021859d151d204e19b80db01aa383cb648e15085e061c716459d8b8a386219bc6cf01c6034419b8c5f01323d0c7978ef70b3a17042dd955d1dca39b4b738263017d167607183370b821b3c2dd955d1dca317c028804101324d9c07e80631046202479795cb1cd90eee0de806700ca20b44128863040a5c1419c861e866f000406a8813077639341c786cf0dca395c2e085bb2aba38fc2e2804100ce034419b805308c60fcc0a5808d074608cc4308e4110da5c4a231c001073a1c4437e849e866f035472680010d9e1b9472b85c50e0a1c442dd8e33066e0fcc2318e5109be12b40d68d88866f03547198001071e1b3c3728e570b8a019c2ce8e51095a0cda2cec0d51c6600042e286cf00ca03442dd85bd32523904b8985e510ea2a4441693bf2b1a39121ddc6cf01aa204c382871107760f9c21388c313da13742ce86e72d3527b600083e7073a1c4437e98f7093d230e000839d0e221bf446198f70931230e729818d1c65204e40986fd02e22266000839d0e221282423c001073a3b8c2f298f490271b3c372842f1026211c43bc1871d6d211e2e086cf0b765574217842b1026061c7a180010e0a199433787130b7a3a8474f8eab2e2606f42f288750f720d8c225882d063a0de4afe4813830a3aca372c3f50dc91b3e0708ecd1bda038c78686cf031a10bc78746cf9d0a3a2c2178ea3030e3c3a27bc21b045a08a427a431f8b7616f418f43fb8b7616f41fd431f8dc239a2008c0e1035d00060089427000103061e993ac80d30f5c9d64013823a002e40297628003004478c800b0002004c7af8223322a3be2009c00100160c7c00080130446002c008991d018213dc77b858700d113dec8a800a89eb19bc2dd865d0b825c8476c406980d2019410d85bb0b82645472f8e1b27d25a5c0f782fb04c613da009c00100d2019410d800b0022647406085bb0b825b0473b80132d2e07bc17d826309ea38c427bc8472ec513d60058001063f004c2dd85c12aba64547764013b22a4fa2000c00110263d3400980c1002264747a880e31ebe5b8c738803b2bae3ab2009c00100226474ab480c10b7a3d6c18f8e2b00264b0c2698e930d9e5aea009c00b063e3a940008e2b00226474ab48e4f1e9a0304008991d1ea2038c2dd85bf075a0224b7196bb00de1b3c2f688770fde3a4cb7c80132a8a1294bbb431f81820044a93991d00023d44071800b2ad216ec2df96e32d760eb41f28e4f0bda05c4b7c400180160044c8e80c10002161c18f80e1070e3c3218fc0c10002161c00580112a4e6474ab488131c9e050c18f803b0fd201bc40288771132230c2f684f52df21d7427b81711c5113de7a5970b0d9e04740098e8f05f60ee4afb9918863f03040008011323a5aea000d52700226474ab488131db616ec2df83ad00ee002c18f80c1028601142de85470a9220bcb8f8e671dc2000454189ed14ea29dc1b38607322a13da770ce4f31bd) (ReplayFast.packedGroup 6 0x387c721871d127a1cec0228e53096a180c5308aa70ec61d942728d25093e1cdc39786d89a4b24f423c8e5e954f24f42a78e430e76387c02288f911e623c447d88bb26e652bc3f2953b0a2e11bc738849f09ca52ca530d44b28d64d2225ace4f127a387c721854f1ca23914297871d0e7616cc3c7803714c24f9ca57889f114622ac478888b11d624649d88aa71cd213a49d4957526921d9c2c484b5065e0f4c30b89ad05ce3492553c93d0f5e2a9a530c93d1c861cec70f87af08de11c47348a611cf24ec4553caa7199939e648b8915117622a473c4a619c86387c49e87af0c0e2a9c5304e798e3a0114a9d876309ca127c738c7370e5e2692734c93d2a7e397e4f383751369394e49e8e1f1c86153c7288e451ca6378c5594e539ca60964722852f127a153c1fe8e1f1c861c7439d807b008a01fc48a891311524dcc9f3851708de05541b18701093e139428787630c06181ca9f8aa69ca7393c722893d0a9e387c721871d0e7601ec022807f27622a9ca2c87010e2a0bbc24f84e50a1e54fc301876311f222eca9d87cb13492a9e3e58aa69c9f24f470f8e430a9e39447228e4f27de378c4a44e4f9c9e2502728c6850d42183c22796153015393e02f8ab29c8b387c49e854f18fe05549ce837b127a0e044d64e43927a0e044e94e418de24e9270fc93d0f5e387c0ea8e290fad38ee22796529c670f2ca494e2b8a9e602a6f1c72f1bc5387e49e838113852a3e3048a8e94c3180c3078607148a54fc6664a5994c2183c52c49478e360c341858e78927b24f4519893d128e2b0471581d500fa01fc70f8649156e38ec71982fb158201ec021807d13be0d4c19c92091c7f431c18692649c6701f44a3807f1c3e38ac0ea86491c7e24f45608a9d0e3a2adc33f8e3b00f2010471988f9117622e4c1f87cd151211b402f844f1f9a252c13486ca9c7f24f44a38e3f158138ae49e80451c5626a439b8e410c6629ba720ce2b127a387c55b894715822b1438d8e3b31ae241c4548e331c7f1d044ef4e3393521cdc02287630eca139419a849f0e2a649a715c93d1c3e2adc4a38ac1158a1c6c71d8e2b14de635c48388a91c6538ee03d80790086011403e807f0c06183cad493c29c6724f44a38e33158138ae49e8e1f128e38aa719d72313bd38ae97087d69c3f24f471987370e5e26a45628e2b1466387c2998a6e9c6724f4519893d1c662b143e489471bc701ec022807f1c7611e46f14e3b808a37b2719c93d1c3e29bc2998e2b1352277ca7f8373141538ae49e8947158238a454e871d3206277c1728339303538a602180450e66389e34785e09c3f4b8470f4e0f88f601143978e0e9c3f251c70dc5411c2b01ec022807f30b2126a528c5b327a1251e34a89468def11c437b8cba928f251c49e80452e0629445448555003601ec095807900fe15c44ef81250fa22adc519846d089e455a709c26b23fd2ae603d804500fe1be455c4e1189d21cfc3b34e0f8a7e12826f6c5490941378e28785490935226e44d944a9b13180cad44a938cf21a0c33e97bd1525317e33e87a695731c1c3ab850f093d24f649e8045093601ec03f87c10f8a2a4249ec0410036006402285410a8e24f40ba816b28b21c0438a849f00f601fc54ac7c115235dec2874a7f82d605d249ec54902de4e7449e8a0506e6276249ec54702de4e7449e89ef06e626ea49ec541127a152c2aa85512a021d5c51b493d8a5a15042a385490f820b1c0b7939d14fe24f448587e512024be49c881a90b1613a45488a950cae0dcc1b48926952b5dec4f34a91aef628da32bc89d0cae62ea53fca0114fe2af44a28a6514560574125868b06d215444278de328c124f638d893c833b06740ca91069507406c0cc8fe094ef10442e84a75a3360c348de4a27808a1cdcc688a1f8e2a12824e7c6f90e0e12824a6c715093d251e02287290c65250e0a090c2927b53bca92892a926f270c0ea89d8925b1a0c345893490431c6cb32472d936e263419c8a648db327644d2833915791b5e0dc817e8d2b151c9ff44399422156450a42c7859a5e32154c04509f2126a144c55d0ab629420eac72d0d2901869668a1480bf093c34c96d880bb015402886750cd20ada02dc0eb2fd10166144915100b21a3c4e7805b22ae01348908061051201643479327221e01747c68411125a287c13485c5225e1b648b2405b809a4484030828900b21a3c993910f00ba3e348a883e70dbe1b5cc33912f22ca452c13485c5126d01660248ff722a210e402c916503aa017a02cc05b00c201747c68059051201247fb804d224208dc2e685cf2296443c208892d04d244bc07582e080bf016c030805d1f1a0a244a18a270822452c2eb910f04da451202dc06100ba3e34026912122a24c9c02f910f22ca075454a8a270b8a016cc33914a80c301747c68289009a44848a886930d2e017c8b2806107ce016c8ab81d5144d0186144869700923fdc8a89867229610e48a8804d22420a24349869700be459402e8f8d03aa1044513405f846e0fac2f9864280bb01247fb80592db9016e1f383e522ae10448a5405980923fdc0269121054a44bc148805900b6017403082a9260a443c02f8263228a2084186907480bf013489082a9260a443c0248ff7054a44bc02f82672289017e02f82a9009a4484144865b22a224f44a182c7129a1ee4c538757128e))) (q (ReplayFast.packedGroup 6 0x4f1a1cfce2913c6265c4d888db00be01141cf838312a224944b2836b25ba242445d953b0c06246c4ae861712b25c0ca9f896f2ff2259a48dc0410a8205a40be439f91b60e7c1bc892913e616cc35486890f1e092450283791212260445d883111a20dac0e992d9081609d21cfc8db0d12017c01b891b12a224944b2895513760dac96e81d304960dd41738909120e22ec418883f11524b64a9d82712caa380418a839f045e04f4c57933c93c7017c49e89c7127a0de41bf89ac932f1c8439189969377017c022873b0e8a25bcb8189589363010402188e292571d142a994a891b7017c0208043136228944ab892b06f2236c4f146298d5618a24d8c9b100be24f44dd89c792aa0dd44a949bb86f2278a4d8c05f136226ec1bf896a937701f402f801d0422010c02289bb27fa17644ab8983143a47d451049bb80be010c02289bb1456260c96e82e506720dac483883f11520c3cb91837f03a6180cad4896493771c6c39189a0932f38a44cb49418d1e010c022987c927b1cdc9f8493b85ca294249bd3a50f9f4d0cc0b472788162342319c7270bbd151684a90d70b0e436a197c6a10d89017e197863300bd01862a293fe80bf017c39480452e0624f402189c3126e26d4ad485d90c0626c44e68a930d42018430a8917136e22e429c86c3089e26ea396c04b1e7d0cbe19787cf0e59222602086d68f9f017c49e80452e061ca49ff85390a5a1514a658a69149a28bc1fe94890d421f3c559472d865e017c49e80452e061ca431989b51376154c396849b09421394237847b136e22244e6893b00c1222649e89b50aa61d1402f86af111218a44e393b1127724ec4894889936a0ebc2588889127726c49b994468e5b18cc29694cb0a92276236cc72128850a263d782890abe28da197c32f0c670e0449e432f80be1ca4022970312024b249c8893d136a01844e689b10f9e26eca258633136d0b1e3a287b127f2154c4db92e11375018635098bf27f226ec29c89b680bf24f449d805f128227aa02fc05f0a8e0b1c197868d00c21c6439b893d1c862504502890711521cec02f804509360aa427286d90ece4b843964a05a5ba1e8c1b48980928301843809458925f0acc9a082ac8db3018438c893d1c860cbcc6b8909117614ccabc87330e6e0b1c02f8987147e2504a9d40619276390c0308a05134a1c7c49d80611c86281402f853914d224c4526893d0ab224bc36c8b9d0faa2aca502c93d29fe27ae502837513b10186497805f0a720b1c721832f0e36284450a92dd00c226341b494ff13d52856497805f0a7224f4721873b008a241c45487630eca139419a849f0e2a63443964a11927a1c6c39d804531ae241c4548a110ec524be02f89310a720cbc7218043008a180cad4892f12821f5452c4941927a14ccabc8a3f0c1e1f54522492f808a010c30195a900be24ec72187d5125d24c6022847909f2127a497ca9b0c1e2aca163c2c70faa017a163c93b065e017c49e8043008a01f403f82c72b521ccc2f086470d2e25044a486a10a7224c430a94c1125d14e6022847b0a721282163c05f142a0b1c9708930942b01f403f864914322854163893494330b1c4a04a1580be011449e832f1c8624ec4f78a1189ca151c24d49ef8c1e1a84342871d0e760104a6e96492c86156447c88f311721f8c36198d70822293427c8fce92771f3402f46178ab2516a30ac3fd0a665222197ca2b00be24f4021804500fa01fc1978a1d03aa56a43998e29145e180c3238a250e361a8425a852d0a722854abc94c1142112d639d804509360aa425084e5142211ec3b198a914290cbe02f871d0b6624f439d80af09ca13e419788f1120259243b38a25066a4fbc3e4892b145e1a1c3d092dd0a5a289c4c1432f942224f43c7888725c2285421c847127521fc419789b0815f1c74022849b0a5a14e42a28a15145e55e434187a11422242423c88c7093e53042b286f914425c3c26c405f80be28647218e1f127a26c41ba89e329fe260c6f18a2f015e14c49dc8a14815f1a0c17283390e3a606c3d0892b120e4fbc45497351449017e6f18e1f1c86017c3038603015e12d449e94ff138e0dd422544b58e6e01ec022807f2a7e143c24f87152fb502be25a805f0c06387c72186070c2a295430b93ef015e15044c646178c1e550449e461580f6011403f849b1c2a143ca9f8a5c815f390c4f78e1f00be12d449e873b29de241c41f86070c061c74057953f1276271c0e9836b05d70ce4172830e815f01f403d835329de241c45486170c2a1c7400d812b05d602bc2a0872c85d7249c967892e815f074ca778907115214d438e8041006e010cc0d8f9f21321d9c88582e505d602bc09984e90096515252ac4b51c3629a202fca55127a1ebc9f7805f0fad295625a8e431c3e24f470d8931136e0dd44f594ff131a28eea9d96212e4527be25a8e1b14a924ce296849a896b01ec03f8e1f1c8612d451d850f08f21394342871d127a1cec2e1807d14c21d8c47c88f311e222ec3f192c90b92635c542872f1a4a29e42de953f0eb219244dd93ef06ea24cc4f781d310f62642692c93d154f15749d84a618c06181ca9f8a7894771c7449e8045093614b453094412af228ec23c849f0df22a9c53c88ed13752a9e03d801b1c65298649e8045150a1cbc24f871513760dd4a2c89ee896b393c722852f07fa) (q (ReplayFast.packedGroup 6 0x535449480432bd61a3c4fe82bb0d461cdc2ef86030cf226b436b871b0e82561cb1f852d066a289a03cc019008a0c3c03c94d500f501e618780190086011403c95eb00f70dc44e1407980f2093402f93ba80f30b1c00c93ed0dae0da4187805f003a01f4108838511be01e41b889c30d1e273203cc0190e6e00dc03d807900fa01fc35e86a305761b1415e860327862a5cbcd8438870b1b5c3f183710f461c6c4e9430f80be0dcc4a942c78dae006402180450cf257ac496424d927a00620ead00d053e469a020d01d052e46ba00fd3ed0031006e391981680331a5429c81d5006e00645628ab70036282c08f803700321a5429c8ab700be25e400f894b0576006c505824d03aa2b141b386a3121220c445c941b070a2a7200fc01f05725e3200fc03700be00644bc801b141609340ea8ac50d2a0d9c1738539156e19f43c686a300f601e403e807f003e2a2451980411212240497c835902aa0b1c34b93c3083e0ff42938a6e858f00dc0ea8ac50cfa0d9c00f8a89061e01060ea8037158a1c8c02082c70f510c3e01b801f1512242445c81d5006e2b1433e805f12f21a8c03d80790086011403e807f0d8a180c2ee93c30c1e1f4c560401f83aa00dc562867d00be25e4351830f2c2d006e01b853900322adc0ea8ac50cfa1a54391805f12f21a8c00f801b151228cca21844f0f010c3e48488b90d8e113c519401f806e017c4bc82b905765e344a5401b806e006451980370a72006455b805f12f21a8c34a807b00f201f403f87d31582006c01b8539156e0754562867d0f1a017c4bc86a30d2a01e4020804500fa0b844a5836b04924b7478092431f5a1c9c484401b84a65b644ef86972d7a4f0a00cc05f00320e7c3e0896e8033236c00c801b0572075402f801e80371a5400c82b900be01ec00d839f2f1a5dec492812b12b20dac96e8907107e1a5438f875d00be01ec020807d06a6254c1728339024a0c3c1348f88873f236c00c82b905765e341be8926803f0e7c4b940198f8a00643a78ab880331adc00c805f00f2033ca34854b2faa5e4cbbd86950dae1c8c29c807b0086011403f87c10a1e007c5228a4912b226d435196bd11c6561c6c48a3e803f01ec03f850f00fa017c00e82110d2a1c8c48d8471003e236e29c805f12d60df44e6401f91c6007c03f867d11b6242448088b92722144c1fc86532b0e1b1c30184490eea110248dc05f12ba0df44db48e3808a24ca46dc0451266605a444c18f0db3068487b46d783aa017c4b9837d13b11a5601b89a90f8a26440ea89a50f82268403d801b00fe5dec4c3850f025613a42aa86950eaa5f544c6943f13051a5600c805f00f2033c01b89a90f82268429c899f00fa01fc4cd86470c1241640d0915e8c2f00dc02f89790c06181cbcd89668a731f44020804311c6075402f807b0036007403e85391342251455e836b04220d4c4e98e29152e074c09494008a7300dc29c87c3135114e63e180410086238c01b894b03aa00dc562836b00be25e403d8079003a010c03e807f0422277c1a983392406489c0e981ff2786250455541d58f7a075221cc439151d12d6392952c85131cfca3d41d583aa00dc54e87c715821c743e58ab70c1e19ec02f89790d4601f403f8649051226a425a894b2f1a0ae41c386c511c221ac2e480af815e38fa25ac05f00f2010c03e82630576074c17092008513075401b8a9d0f8e2b0438e87cb156e183c33d805f12f21a8c02182890636252c19a89df05761d04b1f44398c1e181c550439f85765e344a443858e660af602180452f7a177c33c975e85530c341858fb680c31cdc97740378706018401b428980865e341c3831a80c31cdc02f804325de271a01bc05f00c225ac01b87cb12e5018602f8951006e25cc0ea896500c2074c154406193761af401b805f12e601e40208043008a01fc144895700c23de484e8411082a427c85085a308d9018602f89571c1e25740ea89650e4a16cc0228309060658a44b7970300c22564a3d89608513017c01b828912e50aa6c4a89248513017c0208043008a3e849058957082a152490840af860e0e1201bc05f006e0e0c4ab4037806e0e7c35e879d0f5e1f5c057839f0d420a24c5f805f008a5c0c4ac837f13690a26227867d00be010c0228917122622e43f186c30d8e1b6430182b92b525e344b282bb126902be01b805f0706258201bc0450a8e126c2728037015e14e4498843927fe0e7c350804314561c6c25a94dd0c0656a450e40af806e1ca43998289092628ac0578a1c85134b843948037073e011424d82a909ca10e4515873329ba287201bc39f006e0a2438c98170a5a2222144c037073e1a8402085390512185415e9817058f14b436b42bd8e361a5453242898a7224c40228a3731ae1c6c3918a49130e185cbed403792024b2401b87190e4624c429c828906f20af44f3893d130d0af61cf837f0d420b1a144c39f0d42017c4ac861512b900de2b9869505121ccc48d92e1120e22a448488b9073e19f435086bd00be00dc4ae8a651242236c52c873b094a1b1436187630eca0af415f844d028a4ce248dc69505121ccc2a3839f0d42185403e86bd00fe19243ce804509360aa42728a4913de28fa144c69512024b241cf86a1126214e446d86150512292246dc90125920e7c53282898512602a1cfc39f00be0e0c4b546178e2a) (ReplayFast.packedGroup 6 0x635c2999666950b5ce405f4a798e0e53b2537c2ef24e529a615d977e94cb1e44c3d4a6194c247742c091d894c3160c2c392ac949b00e401f8a4c94bb14ccaa3441d8d12107252cc2f7138d2956c199594883b00e401f83fd0a661072526c44f083129262a4856a948b15045024a3f80660eb251bd6e7061a208c4048964803300649b54a3380325202417c019105d18ee00c863a888b00642224a2f803262ca515c0192669289e00c9374944b0064a944a2180325f0a50ec01930310f2600c83c894330064bb844078032101a50ac0192eb5284600c8dd490bb006442e4a0b803245e2502c0192949058e00c81629403006491c49fd803258724f9c019298d27be00c94c493db0064aab49eb803250a24f3c0192899278e00c942293bf0064a1549d98032500a4e9c0192795273600c935e9393006496049c780324e1a4e1c019270926ee00c9366936f006498949b580324c624d8c019261500d600c8034811b006404649af82723b1a4d6c26b04ce3daa4d4c26b04ce3e8a4d2d4b506fe0de464049a1803220bc43d4945ae46251447848ed91da532a4cfc7972fc1266e00c94c70e2a4b5a4cbc2b52b8926462d9872505ca23a24c6c01907e64ed24c3c0eb19a9260e01d98cc8183013c06049818e2a35ba4bcc03d1cf5255e390895692a319cc4a8407b809e01ea126c52f049925ce3cd93ae92df0fd4779496d8e4638024b5c68b1e1125a62ad8cba92cf1c6c67b49658266581a4b1c1012dd9017e201805e80b70a9402d496184da27b2241c4832aa925762b6975c90f71cdc43d4059809601624acc2db2ea511a61eb846892af1e34a7b49558f2253ca4a9c745293d254633194828a471cdc291494b8eb234a24a4c71d2c85251638f963c927f1c74b14493587ea4de21d0d91d2e310a762a7966a83f3093c9a3401d80320fdc12093ca801f10441d087f70166000c007801c8183038c06040c380a2015c21f80c3053a15c420084412b2a1ab40fc8921870625b20fcc0c3053a015c028843f0ae21004aca81f900a2015c49480c3087e0a742b88401124224fc2a593b112261f8c49a977302d225149628a06928b4b144a0c37513b924d6a21977302d224d249fc0c312420a7402b8051087e15c420084410d66290cc5f89130fc624fc5549443144524fe061805700a210fc14e8571080211043598a43317e245c45c959512d21a74511844f0cfe1b1c15d97b3127d2486061829d00ae014421f8571080256540fc805700a210fc2a580c3053a15c420089290dd64e9448c87e512821c8c490898508f6558449a4921889e14d449049418e321eb4bb98169127b0dec503429da5c6030c14e8381137124ce35997a692374ec43bec38113910a7614e80c300a2015c494843f0a9624cc3be88a312324ec41c0838312361aec3598968923707f44e4477d8186246c0288057125210fc2a5893d26d2145c1fe877c927b1e6c0288057125201c40aa939d29060d8249ac37b13c924ce29785310efb4b14518429d8186014402b81f900ba56520fec7592f4d07e61c189628247602ca039622824311e427e84388187030c51a40c580a2015c49488d4818724cc3598aad0d5a2aec35d897d12462a3402880571252113c14e92e314a6030c29a958b158d030e02b8055008e0144029915524664ab48278121024607f40fc83b107660314061429d92661ab455d867f151a113c3598aad0d7625f434e805100ae015453987910a5e0ff491992ad209e179414e877d0d8524ce546805100ae24a421f854b00e6014c03a844107f219d42008a350ae229cc29792c5158e24c456194ef12024e4444e8517141e0554a8689e106a626ac19c903b032a44e2498c05700a61d4c27e892d88f2137a494c65b0cc21102493c18f03424402492c6f90dfe137a490c05100a6455482781890b19246e1c0837b135d24360c7818b1fed238e2c091e491b74d0cc5f485582125944a3c443b887660b2190c7370641204626187ba89ab0524094812d09aa583a3c0c26b31b91da600c92fe8e970064ad5407b87ae01ea36fc6df0d351c9e33d867d19911b5e1c783d107451a5601c80df0fd5185e1c797608bbb1e6c177966e8a73021404186468a4f1dbc3bd85f088731ca424e439f87e620421c2c3d907c24a7a187c03b00723dda163c73f09d2592215ed031052a4092126c44f289615349c888ab307502ae166807faa6a0ab499f930c80fb0d9412582e703a61c943438909120e240445d8831107e4be496c82712caa380418a835907ba08ac09e85ec80f700f4aa740798e6e590202fc25b019a02aa021c8552726228c48685190c9a1e9a01bc259055d007e00c80531c71007601f841107b2521a00cc0190e6e007417197da803b017c01b801d06ee254a00ec0370dae007c1b4801c803f010c126805f003e4eea022c65b0cd60a3200fc3872f19007601b80790dae501400f89071152010c19a807d00be0074108872106e21d0430b8764803f007c02f896f06e2274a01bc0370a5a006439b8045143e5f6a01bc0370dae532c03c4037803209344d6801f14021d0402f8955006e282c021833500fa007410886d700f21c842d9878d0e6e01144848907118e22a4475874b08de112cbcd860331e21da2021c01900860c6a03cc24d003201e403d93ed140101ee126805f00f22554022801913e6)))) (q (q (ReplayFast.packedGroup 6 0x29cc4f0854d0ae2516409291211266644a46dc0a30e2a151c54689f325ad12c605185410a9211e423785471a8a361c6c98da9096230ec39188d91146242cc6b44b188f2028c2a08d871a8a15246d485471b2611bc2588901272223662a8944689670f6c1d144b188f21c54a7792c71b4d0c0e05184790a8e15242a083031a8a361c6c98da928760c0c23c80a30a8e15046c385511b250c0e3a680a30a92337c37580a30a8e15041818d5b313e36ca181c0a30a821d3465a874d0a9a50ec64b42ff8e2a4b1a051c4790a8212cc46c8ac505fe028c3a28c1f11b630ba051c2ff09662b1446c80a3091e11e438a846f0dfe15042968303096230bc6108ab9187e1c8418287d118852ae634485d9188662fc2278917122622e43f1985f0f4e180c97686630d2e4b5c3e7cae706d23042258c52d0a821bfc2378479091e028c25988d9158a0bfc181829d0e421f3c47b84b1186a176461947cf930a266c1bd8c0c896311bc29684b3158a0a7439085410dfe11e424780a311b20bfc18187150c2a23dc35484b10fa23162258c5d916ea516460c837518090c0e61b8c4518522b0430a88f70e421a9447e8c5b0962318217fc4b3158a028c2a08549282e11e438a846f0a5a1c8c17f8cbb1582360c6a685532886241c48092c90f62194435488eb17960b9c55c42ff89662b142a08549282e123c23c846f05fe0c0c3a387451932153ca1d8c8686071c8c296829d0606154c18287cf2886241c48092c90f62194447582e5195e176465547cf9a9217646a543058f9e62fa181c723053a34dc6be94430bb224046c092c90aae4e9217fc4b30e462b1423c846f0a8214b4a65890125920bfcc5f8303053a2af2181cac5096614b4a65890125920bfcc5f939108f211bc2a0874719324f9c64342ff89662b1446c85410a92505c23c870708de151c17f87470e8a1f4465042ff8a5a532c48092c90b861c8c14e895705ca0bfc55e855327621ec434e8cad0bf60c942b8830186060c0418290ce8607428c181921285ff14b44ab94cb121222ec48386830e46180c72a8c4f060a0bfc3c290be958b236425980a30a82123c23c871508de151c56288ce989f51f45284ac58a5a2b1466a8c3d1846375c30a87210d42312c2ec8c4e99ab1c8c6eb8383178a0deca2c8d00958b34e46bd8c310d120ff439187a112024e442ae851291b3028c38a854711b24b1c46749118d4a185246cc4b301461c5496388d891b7153ca1d48d9891e11e438a846f0a8214b446c88fd0d4232ec19188db0e422b14a6a81e319aa360c5338b390aa6270c48883691a1205944f74cd5891e150446c88fd0a5a11bc23c8cbb11b61c8456294d50d4219f42a787e7295e23dc0aa8901145a2c844f787a706d233b2562cac51b71236e14e981711b6360a65dc6eb0e8a2b046c14ac591ee3582560c54f296e59b4a1d8d4091b32364516899b12a70dec67648d9891e11e438a846f0a8214b446c8d8319621d144a98db912ae0dfc1768bcb15735164684495394ce1c549928347064608ec388870d0dfe1a3cbff81e30c6a270c04681b5017205d435680a891b31c1c23786ff0a9e50eca5b935b0e424ec43d8869d11b2266c4a98375089612c468e4953998e12c466748d9af4e2a92259c5410a9211e42a380a30966254c46c8d750fa215042a484790a8e1c5405184b312a623646a7852d1a8635c43509809192a05541af837519dd254e2a9854f1b0923662a085490a8e11bc23c80a3096623644a994471146246455c8381317e329255cc38119ad254e1c08cb291b315042a4854708de11e405184b311b2228c9f3895291b311e42a4891911b21f446d249538fa2373246cc5490fa21d143d886a90e2a2fcca2c837b1a6112ce29688cf1b2236c46ac83fd29121a843e88dde8963188cbff40a38a8215242a38ab908de1c5423c8ac119aa1cec24787070a5a2b1448a89131232222c45493730fca32ec274858b0b1212c42598449075e254c051818111b1028e27486ff1a9e27e46e480a32692180c30397ff1b75028e3568a6b08fe1c4438686ff0e3a1c7c6dd8c470d1e17840f189c7144a270c051844099ab154c2ac8db092a71cec65d84e90b1612c41d789531a9e370c4fc86b30bf2372430186230ec61c746dd495392a6236265dcdb128623562562cac51b624fe43548bd728b20dec68b4ac58e7614b42a987b10d522b145e694592de12b1639d85530f62194c27494af0a2622ac44f858b1116062c2594ac19b0a350c6c893e71146246454b86a9178251641bd8cfc9573150423c8ab9157a123c38a846f0dfe151c2a0852d19762b041c18bc528b22b12560c71b0e762b0265dc71b122a244c45487e329965104c0b8d471a92352cbb39348958b1c6c39d846f0a5a2b14560c55315821ec44809564958b151c2a08d010a8e15041ba8ca89583221c38d873b09d2154c25994b10316162a55ec38119312ae6296846f0aba52b255bd84309392ace0aa8aaf0a2d260ead695a70d9a180241cd87106ea0dfc5b3482b852a036c10f9647058a003441c882b0401001e08098e6800b002400380050006260cacf4aab86420bc41084aa181fe5bb254ec03901ba4eb254dc04b2b4a0f54a2944098cfe22e420488d0952f1cec2a787b095270d8cb02871305ee289200ac007002a5602547c03b027603843ef4a8987fa) (q (ReplayFast.packedGroup 6 0x14400c4e298e021c5424c4e1f827e050c0a290889c37199c33884409c2b00a40674e138142029c1594e0f80765b1a700c5d51e0e56e2555d62f046e2aaa6fec45d067223f20cec1830339378e04398149baf3ff48b3818921c9362609290e485f300ac17c4ac5958a36226eac1c9042936ee09e814120c517b67f78fd31fda013c1e885ec85db0b9c1768c0a9b7307243004db3977215645e24d938e8e1d0c3a28c9e9b132c7458d4d8581d602326becd7d1efe037485a4d7d81be03947bd4d6f8f8215c2694cc191a52364c2ad8db285f300a417c4d5980aa08dc0464c4f838a07ca4d4c9a9189d353e330865b00a2015c2234d298aba5f2a692cfc919ef33dc133826d1f6533de7098fa689630dec2584cd587022bd265dc26d195f171447b4cad810a022c1704c618ea662b2627d20d04d23f0a61fc2691f8926b64d6901f04d23dc261ac45d07020dcc2b58d2e98670dcc64b4c198aae15542a88d8696eb113c6974b0187020e0c5b24ac5958a2c025a8cb511a3233041b88bd896a32d445cc837f18f12d461bc837517092d3e1be8377070632125a6cba516970e045be4b49ad0607d416882ae967f4b7c2254b35a1de06248034b29990a0b9460e4b1d87062b3258ac38316cd2c06585837115b92b161bc837515952ae61fe852f0a2d2a9e35684d6943b113caac49f98a86240a49cc54112071004bb948f795722d4449c8b0111ee2d3c3e687cb0f8e2cfc5a58b4d0d420dd458a8a1d166a153c54b8903122e244c43e9373163a0ff433f844f288e27e420b846f09ca0e742a4872f093123de55c8b51160224e447b8b350a8228141ba8b1491ef2a9c55c8b5116021d1c5628b4d0fa22d2c47b8b1c954f2ae45a88b0112722cfc3e98547169a0dd458a8a05166a2a9c58e4ad785e207ba562cb0115722d44481854f0e8e1c6c969936902aa2ae45a88375162a4e741bf8ad6954f1c6c55c8b510a66635cabc890116524b24a608aa716912ae655c87c5167d2ae63de8b4f15722b14bbd8b28958b2b1459a87bd169e1f045a687c3169613a468297f116912b163de8b4f0f822d3438d87c3120654ac48389011216222c9c887e50aa25dec59484710e7e13a4a1a4ab98a6a2c72481c52f1639231611593d690ff163448187a68e4b0e7400045e78cc62352253c73f118a22a4a9c85e7094e1d8a2b5c7250f9653fc2b588db0f7a1e5465a8cd917221f346608c97157221fca828cdc90ff19fc1fe86a30f220bbc18e824d194e550c2ee873919a616d430486c311c2237c56288d7199609245378b0a8e4b15ac3de8725181515ae3e6856a8d0b0f1c1cd456b8e4a1ef43e387cb0ad630b46bb94ff05de1d042a487312b9e574433c8b748ad7152460c83fd0f961f1c39287bd0e6215ac62a8c6f18ba31ac297844f049a15443a0871d0d0a183c397887f18760e7423c849909ca5924a4b85889833236c3de8725189253fc602c37d179d2dd66b28d73176a2c943078ac511c229a2562c71d10d622a42e48765039a0cd41904725b09a1c9255cccd9192e113c6604ab3a19e0c2c9094a51946a2aec2278a8c94770ce43a0876692af19fc22786ca91f70e9c285849e8e4b1f1c39248b5815a0ae49784725b12a1c923d5cb59017d1c962a487bd0f562d443de8b61164a1c943de87cb16ba183c33d88db167a0ff43e6872f168e0934297844f166621fc5858479073a5cd424c88fb09ca1f942a885888f571ef43d58df70f9a1ef46b2890f02aa236c6de83fd0e3e1f2c6f986811bb214bc22788b517c6516466587010e2a0ce43a089570a5e0ff428b88a1113e21f44548417308e1d9a4abc5511bb122d6340879104921a8c15d86c711be4dccc1888d68f57243c51d92c50f7a255c3e688cf0f9623f43c888db0f5635dc66e83fd0a5e113c17288b525b20e745598aaf113e4e44455858909ca1264237847914a21d346d348b58a5e0ff445a9391156528ee487815512ae2ae43e587bd158a28ec66c4ac58f961ef43e687250b66180c3228dfd19b20b943a08de11ae651ecbef4ab98c1e54ec45d88f9116a4e443de87cd2e6a330464b899b87fa14bcbf749578f96236c3de8dcb1b9e183ca9d88bb11f25cd465a48efa17e0e2484548dbab16198c477469d81124fd22ecc23d04860c82181c69f18c9028e46d80a30a8e0c0c258cd1906e63302181cab911b612c418180a30e2a11bc2a0852d0bb2354464b8cf10a9a0bb434e8c2d258e35dc38d895712aa35944b5927316491a76176872306ce25543d245d99572236c25880a30a821764391869d31c6343234ec541014612c455c85d90e461a2429683670f5224049c8944b06e632d22eccab90d12236c25883030146150424787150a5a2b142ec869d258e2dd46e7469d8d12236c25883030146123c38887070e1a11bc37f85410a5a31246058c1d18d61534a2582ed089e22849c8899b12ae38d445c88ab27ba3174056858d0d2e06a497681750c06545434e86c28bb3306496385d91892302c60e8c5d05da301260cc6891b9e31bc5bacd332896228c4858b74980b16cc390947a96eb532c3d38df706d249cc5b04ac5a9de1c6c2748907120222a49c8876728960cd49928c489573028c2a488db157234d2560c67f089e61ca55cc37319bd266e34496392895236e46d84b1014611e438387150a8e15044cd805300aa) (ReplayFast.packedGroup 6 0x4c9438a8ed72182460c7dd925f0202046c3c04207801a1b0400182c51d6a0cb40a78737264a0c6c38a8ab7040e034406b80dd20723eec0288aeb2e52079405f4207865a00343608003058a43041168e2f0ce644d491480b50e5a0cc414a88030c161fcc103432d801a1b0400182c5218200ec11682fb237e50cc09d811d101201a49358e75264901a60278068858b0cb435e82c50e6e4c9438a8ed69d6b3ad4a7642c58d7a0cb416245d38276047499b8010865b174c7738eb506593b9e00686c1000643042b982fb237e50cc00945d38b5e174a009c13b0025174e2e9817e9d6b1c54992484b9f063e641ee872c901703b440045d38e6e4c9418d81790e2a026ca7684a1248a14240f2950f26050b1699287151d9d000e006822d0d820ae439b82fb0d7a4c9438a82c51412000c2a3800901a20e3471786731d6a3b82004c2fb027a0474405884d068618643b0860f1012219c402803b0ba64eb4c7d800907460e347178673223a124488b4003801a0bec11682c514124c9438a86c105721cdc35e84a11096000c0688801071a38bc3398ee186562c5e194911a80070034a9982c5264a1c54425873709420bec116813d023a202c42683430c3220243fc880500761b0435e85d3275a63ec0278003162e3b3cb4f8e2f0ce63e1488a826b01612c5e9928b171c5e19cc88d4b179cea4762425c2b9162d0b16a99800d0d821af442582c49daf06d475ac46d10023ad2425d3250e2a3b5c770884b02ea06d47178ee71de657147764ee7836a41c47738eed88da0fb4a714ee18e6e05cc765909090970ae40b7838c867f0f8cb6b42c58572003436095331dae4c9438a87370d7a53b42508ef71dc205fc0da8eed0d7a0034360822d264a1c54a7695331dae1cdc2508ef71dc205fc0da8e2f0ce63b9c09b82fb06560cfc425883b1df23dfc8548295058a09ac8644ef982fe06d4992871529da1af4ae24ef7a64a1c5439b84a102f205f4717969f20e23bce0cb907c9ddb57146be4ee7ab8a41c2770c16d2d3e424276bd3250e2a06e42a390910b5253b22e9c11d0e5a202c30c85d29da71fd400180b09d9f1cdc0bf969f09413b2eb4d969f1d6b0fcc24f4eaf8f16143427e812a9ceb015c73a400d801a3a5a73ac17f1cea05e274bc2b9071939fe269812e9ceb1c5439b8171013612841c98a0a801b19cc00648458e6e05cc55b941329d919ce02a81b503624c9418d93050e121c5499f82310bf2023422283e529c50cb62a385ad29d9003633982b91d760cb4863922d24ca02d440187f306620a541008197001a461c0b68fbf04d6037472f432d8ce60ae475d82fb065a0cac504432d8ce60ae475d82fb2156434409b832d262221143f982951dae00340cb908102da61747c046738ce641dc717c1470bee04a208dc7f7100e046a504c13d31d519ce0d885f70252448c89e914706525d3226ed0970e5a4422142c67309ba19cc1428f570b0e3d740c587bb1d2d19ce1428ee10ce63d5c2c38f5d098e062c74b46738afa15fc7a984c7031a3a42142c2851da63b2c7678ee10f321e5c60c84c7034a39fa2f5c3e9098e0ebe0a5850e86af1b8c3c187d6850b0a14757838b071217ac7ae8f390b023d840b78173075d0a161ab8eaf0ae617ac1c582852bb61e1c79187831eca199c32f8f110dd21b0422e950706563a5a142c7970cce197c3ca850b07ee0a143eb45eb86ae13763cc879718310ebe7178f111e463ad473a826b061204f41b6434186560d021abc3af06ae13741b987990f2e154465a44dd8f321e5c3cd8ee686af0ebc3388667088603a421e83bf1d5e1e5c32f879b0f2a15cc1ab83891e460e2c26e87d70dd2321419583291d2e3bec0a38d5889bb0e2c788822b01ca1e5c3cd8a0d14121c34381875d0fa234bc22a86c11eca1e0c7ae84dd028a051c99e8d5906523bea1abc37307121e643cb879b0f2a3ce41ab8eb5014205ac2fb9906875f19c4333843d075e52fc2ab837b0f36112c1c183810ce6199c3cd85eb071607dc1578b7c9dcf15446864eaf9eae06940cf8e911e823aba772c6710cce110a771c7970f3215c2767ced30af63b3a770c6670ce210f276dc27d2f0d3b36026804920153b1e027804d23553aee75d8ec7045a087c9164ec79d76487411192409d770884117822b24493ace111822f23513ab68d7822123893aaeaee86d69d4b052c2224ea3845e5eba750c12f0252159434e4e9f846608421b6d7a106ae202c42c836c9d3304a40a4814707193a5691f92750d8249fa749c4e912d13a3e17b89809d170e0c742c38116fd3a063ac84de952f153ca7d8a9692e751644b98a59a9c2296273dc5b50c12251273cd01122d2065487d4e71833606140cb8fe0833b2a0c0ce8181030e3fda541ce71033a2a0a738cffb21c6068c8b84e69826a04cc8434a9b86622a6a72fd54b0161394e09e87ee9ca30f640074e4f8752177a400c3ed08d9055e04b83d1071e00fc02487ed0fbe200443687d9018e0edc0ab815903fe31da722c39b0069390e07898d89c7f1824b2f4e398cfe22e443e8417289e1b0a0a6c14d01ee1d2a28ac4710ab61452545c24f14fb16ec34b8676937b4b7403e8a7d15160dd44de407d921222ec03e953a94fb4b7448488bb2a761f0c3e088cf0c1e29f403e4e3388f213ec24f48d78f22113c1fe86c711be4dccc3188d68033))) (q (ReplayFast.packedGroup 6 0x23bc98e80b6800b005405881272e1a0bec0dd86c1045a05fc2488f0d000a0f740c591488377049c058801505f65c342f68efb0276174c08e844f10121fe40c58f8f228e09aca9841278162000c3c38151002a05c404d85c30bca1b04848861714c2440409980ff016a200c40781bb0a1e12940939101124e0cc480a8849235906ee3609091016a202443388030fe608b439b8077079e0fa41f78ab70e5a47648ea847d08fe270c15f86d7042606ec302820323592986b8680b08c2f000c00a80b10b86179436098370b2a58c430b89ef834a440230bc00301620544aa245e582e21e1c0a891e7212e47c4b869109026603fc05a88031012203c43385e50c2e143c252812703420cc480e91af1093039c4db4617879e0fa41f791df0c2e475a2f2c595034a47ca2e1c1710162000c3c38151002a0bec2f286c1153a3c3478485c303161cdc44c8e91229a39d41f4850f098a550a3fac7371132054402a81c113862adc18c850f0eb24c122f2c1710006005417d94751df617b42e985850316458a2e1c5730ba502c62e181750d7a000c42485e50a9223bc4f785c3002a02c499780b7816e1b0411691011f36424406e872c816f1cdc17d8f07212e2a6c26e8ee700a2028498b8317260a07044e1930881630bec05886c1045a3c3400283e30316454a002c13b023a202401d80e10e5a4eb489f8f8b04d60012058c0e101623be440487f90bda174c2278587252e3f3c13580b68bdb062c8ac40b181c24364868907721ba3e0474b826b0096161c1ef803900224f5c40b95f10fea12b425580b121aa438421b85ec93df170c71945ffa8ea05d22f2c17f0b87170c424801500060bec35e85e50d8208b453085ff13de44049979091239245b40998f118e5a0b0c1b649ef845a0bec0708f0b02763c242e9811d101227bc8c9818122a527be09d803b07c627bc39690eb229a10dc7384f0ba0fa060483845ff8a9223bc3cb87370bfd29862e181788bcb170c424801500061cdc35e81790a9223bc3cb85e50bff0524b2b84790eae538c1ce80012ef9179678382fb0bca17fc8e8932f22e63bcc26e82c185820db22ffc13b0ba60b14a2f957f0b0e098c8ca836d2521179684b9081030241da2e1c171013653b423e847f0426170c36094ed08f200540018bed2bbe126cba085ff05f63c6c7888a611e1244048d691e10bca12b41988c9e9e1300ec11680e102766492530ca612555170e00a8f0729da11e4aef849b2e82000c17d8bed0b863c24a2f85870b064ada424c015000615cc2a39837109253b424d847d08fe3c2c360984f02fe0bec04d8bed04265d0478dcf110ba644048ec932f23c203fc25693e29e234244786c18b20e13c2e2a3817f002a3c1c2a394ed08fe11f424d8849306e15cc00182fb309e026c109974117da170c784c5d31df5084e02a82129e0f038407291e69df7425c0c590769df304744b2813f22bd3bde13480b69ddb01247f74caf84d232ba773cf9d01ba46948848f9d044a09a43fd872c9d8f0e6425049af809626ba00ac01502370e2400140158236151c35e869d0a92000c00a83f31d6b23bc3c38a909cbf15bc2874e3382ea2a76a3a8002953744248e8901d1f3a035c54d482b84d620aa54dc26b0122397a4f7c3e30afa01649d6430f832206248b24213941600d40e08322822b06440c49074802b000c08d85470d7a00540ba82130a9223bca3a82fb2b7e5deca3487090e0e0c8ca71930510024b0c06880ed022a0c3c76393170b862a6c4f783e307ae476a54dcf771fae024471948ef86921f5a109c01502ea046c35e854105721cdc17d842f085a109c54d88ef00ee022c1e783ed093e55c438385f9134200ac0478e13042604541878ec7262e38cc4f7cef3023a20249d68a9d01ae3da208ac0e11dce0452477c6bd0006046c00a81751536151c213842d085e1a742a4846d00e2034447789ee9c673ddc776908a91df08b40ba85410a92151c19a82fb06921f5c3cb87b51c6626840478ee7061e23bc779811d1d6a202403490129de704fc09991029d6b0474404880500d23ad2477cf7711de3bb67eb826b0532591a773c22d1d4200ec09d811d101220140348eb503163fba75ac049229e0f8c3f44ea1831e062c7e94e97826a050c83949a1934205aa719c737006217c4ab885bb07592686a7089c313412a6e0848ea093df034404182b906921f5cbe0977b28ce551429d81150b8517b67ee80911f01170e98b91ed23be0f5426e4115831e062c7fc40158236151c35e87371d96028c35b969b07ce5f0438a832302e201dc4f7847f0e221c1c386969f1c660fcc1e780f30d3a15042a482fb02564c14a34842f1d2e08b40ab80150b863b1c08a806301ae0b0c808836d1ff5045601d872d21c6045488145c381c204ec0c7872d0bda3f7a00ac0152126423483c9063210a3f5c847803f0272035c54d4157839602ec4e1401581c21af4542869b0b8600540c481851fa90056830907320da41947e9906f028600fc00a81569d2f0b1498b901d01ae1372162ce71031e402208dc6bd023603dc162832d0f030fcc236432d81ee200424d42c58372046a103c3f30b5611b208dc6bd00060036006815107e616a43c396251d9d00360bf8179013653b424d871508fa0fb492292730759000e39b82fb0d7a00343608003040e151c74b816f02e6) (q (ReplayFast.packedGroup 6 0x3c1c77d4f09924e4052783c0df01b23da277dcf9b01a64052767c0db01c603547b9400d9d9e003277cc32b24753b3e04189e2801b00340bf4069a4ae01a49284e69a36a46ec87b8e4387c21cb244cd10103464792424c189031a40ca407c03b201e40547f0901d027a012c4b2822f07c2535a3facff1031a41423c4c141026a41a22eed0b9216a419c85d90b121661034257972681930144073808c801b55fc064878902f2026c2ee85eb016e17741a480c900060bec35e8387001a22643cb845f1c86115622f880f1092403487b91b52376012473480ff08aa1fbc8cc82230fea469a721ce43119d117eab5845f2059390e6eb861b0c320bfc009872d21ed375e8dd8013217924ce30497f291331af4006834901921cdc3eb88d50e62278cba584a10bea24a2424c889205a161481845eb868e0d240bc86bd0bd65514b9b84791d9e10fa407d0b9216a1614843478982f2032400182fb0ae660dc28285092a8a203c04680d101e2039c17f872580261b6636c900c8bbb1cdc18d93250e2a0bc425081ef075217744f146cb868a4c9203dcfe31ff201ec7f746c9a01a43dc0d191b88c97222430bc18b1fcd0bfe843818f1fb1078e7388dd6819353b438a849b02fe05e4191809b101e032404289e2819311f44e181e3075902de35e80b70192185c0bf82ff0f120fdc286951d063608f432181b51ab226c4359952085ff0bfca7646178e6e02f430b878907ee1434a8e831b264a08f438a808d0942009cb1d4617a9da126c38a847d2b720c8a064c0c9016d06de8bb917d22ea41ec8bd90e51f22013411080ff2f9d06ce0d981b70119032639b8349258e0c6c38a82f1094217546ab40b78d7a02dc30b80c92b9a57649398a2b0e1224ca160c3f70a1d07f6365864b0d9102de0fe80b70d7a0d1c30b83f7058211e428781b902fe390c39242c18c2e5764ae6834704861cdc25095ad058206e40da8ef885830c8c50c884883fb1af406441779c0a1ac40bb8034816f1af430b83f70e6e622432486470192054405b84a10e2a11e4191850f0b9e078c0dc81fc816f185c1fb98890c8e1ad43248737113256b42e6832305821c3c05b80a902f9032639b932506361c540644ef984861cdca7684a1156e5734aec83a92b1e4dc41b680c290931cdc250817f07521c2477c807110913be61f893712d4a5e9c98680be83fb1c44383870d0d6a07f44e18177ae7202a40bb4df5a80a1c84ab645d98e6e176498486468d0b1a145054ddd950a5ce42eec07114150b06384870f0c92191c1d486b503fa5ce450541fd8d6a5e9a064d5ad094102de38483f12f4e282c1c983a929321802001c003016e0b0435e80c907ee57340a88ef9309a3ad2064c6bd0572000c16080b701921e1439b86170a8e15243eb838902ea07f424f87150e0e0c8cb1785dd0c7e37d46ee45dd8d7a0ae400182c1016e03243c286170a92151c39b87d7071205d40fe849f0e2a0c8c23e87112ae21e5c2e781e30bba51b403b89c3142b1adc05445dd8f2e1ac40548a1483fb1e5c1218f1907e256b496a97470646381435885cd075202a450540c98f0a032423c81fd02fe185c2d683f72bb507f623d847f08fa028ca7f86b9071205d4c618e1304260ab2064c2430f0a1cdc77983f72b9a57640a886b51df2143cc2681fd0bba1f5c1c4808d26125f5c0ba80c905e605aa77cc5470b5a05fa779c2430f0a185ca7185470a920fc4ad692d511de5d1c1918e050d620d1c1d48a0b01924dc2773c5cd0d353a4609d8ef29ceb113c74e4a9d827a58041a14a7f84b650bc15840b7a5ca0b0400187370d7a4c9418d870f0e121c4c38a823d016e151c2a4854114fe0fdc3c186490c8e1f5c2e786b12a2a05d40a781b506d929fe35e800306364c9438a80b70a8208f42fb92e50582538cadc8027005a29840da8a7e94c30fc404681b114fd0b0600182c104861e1415c87370d7a1c942a3854911de1e5c1a38a6107ee5734aec84910916143c9a6836d0eaa56fc98484bf01ce0c6417896132d1e1782530c2c10d7a0ae400187250a921e142a3834711de090c39b8a61064656b424f87111cea0db403b8a9d06461e5c00180bf005656142e786b7150939d6042807101725d1c719c1e313852a7605d81df13852a6e06b901494c3090c38a94e307e24b54ba3836d1c0a0ea4424c0b914151c963c2861707ee5734aec81510e4a02dc0f581e308f2143c2d6984f0136270c407c07113c51c9639b832300f21c2438a82f109420e241d48179013600d403897a7261a278a30bd4ed09361c54ad6832286db191c702808c858b009c4f642c180060ae435e81bba64a0c6c38a80b7023705cc1c640b78e6e53b425087832b5902c6ba0843e802b1cdca7187250e2d001602b83e50119000e08d800502ea0014058801505f606ec00180b70d8208b4848916d220204cc0bc91c909224c7478840b7800606ec00280b1002a0bec783909722e64424099817923a2124498e82c10e59000e0dd8005000602c40a8801505f61af405b85470a9223bc1a282c50d823c2c09d8f090bca039cabf844504c64a1c1b691908bcb39c480185d3831243aa162c2c500a2039cabf808d293a170eb6e8daf057f37549828322837702c405b85470a92000c35e88ef024f5dec3dd40b782f20016058801500061af4093970d000a05fc2a385490922) (ReplayFast.packedGroup 6 0x19cc75d8e2f036a06c402884910a92151c00182fb0d7a0bfc2f285c3011a0f3c2f5861b1ef517ae034800d00061cb48988009224917963eb885d0eba3bea2e1c08b101d0bfe06f845708a63eac7d48329191504c6c618174823702e40068491091615242a386bd2afe039ca6a8ea302360d1cae6844511de3a8cbe085c28237026402898e5264a0c6c505828304f61c3c0288130817301a40068003017217ac1a2811b071240b407d91b502ea179417f411b823640b22f5d02d0bee17ac0b78e2f22f6184e0ca91288bd746d49e982ff831244a208dc17302e2201c8da40b980d20034248848b0a92151c35e811b068a0d241a382ff07ee5734aec934d05821d642f597a7011a06d407d80b90bb31d641a28349269a17acbd3873711de1e5c2ec8685063261b217fc93302360d14034800d0922122c2a085490a8e000c17d86bd071223bc0ba80fb0bca1cd41e782ff01b635f440487f910ce29dc0098889089e3c7c81a902b0c260e9253bcf95236629dc8064735868e0d241a2850f2e9e0234b528757004a05aca6480610e6a07ba499c11b001a05c40b9834700d215242a38003126613ec3dd81e292671af475a411b801a15242a386bd06361ffc0d881b5023608f42e8c3f70f060db43eb411b8ffe1af4001800d00d2046c71785d101be19cc75d816f036212442a085490a8e0bec42e880f079e24cc30dd0ad2162186c83349339e0e066c78f485d8fae1d7427e8e431ade34a485d480f801a151c54a47ff871a01a600685470d7a5bac1c380688bd71cdc32d8667063217822eec933119d0d5e015802f02d5031e35b951480d34c9417887090e1e0c6c2fb98e525ca3c6400685410e6e0bec35e838b00d205d4c6180c682632174b8e839a818f0e2c35e82fb0e6e003478c98e506364c94387870905e201a40ba85f725ca12442a085490a8e031c16c81ef06ae542c098865b1d5e5cdc207c7b90fad0d5e0428783261e17ac1ab413185a608441c58ecf081e0e2c767803b0266047440488050ff204c4009816b011e063c3ff85dd089e02ca3ffc18b1fe104c698e8ecd02621fa2063c38b0d7a0bec39b800d1e32639418d93250e1e1c24178806902ea4b942a085490a8e179406383f70f064c3c1ab86490bd71ac42e795148bcb014c0a5954509f60232063c38b0d7a0bec39b800d1e32639418d93250e1e1c2417880691d9e05d42fb92e509221504207838b1d9e031c099c13d027604cc87c440f9d420cb2063c0c7101e062c7f885eb1ecd031e0c78049023a200c3ff880500764c743f480c7042204c67598eac818f0a44add816a813b5a940b54069892215242a3817104fa557476d957f01e20b84047809f013a01a41fb8783261e0d5c2e797e680d30a44a85865b056e4c14a5084451d4a04c42f28069018e103c7ea40c7831e41e40ca906280d3047440187ff018e203c73880688bcb361478880e30bc93c467388ffa9b0b03644934d7d816a047409d90f699d30f641d1461b826e003a306c61b0c2618346f4484580a23612403c18322f51c9601d83e10e5a63ec88946cb8d7254522f5c13b023a20243fc816b011e02cc22780128bbb063c7ba8f671e3a3dba207c40f030606047e9440fa0c606547eb432da1224c7484490631eee425c8468137100d02de738818f00d3062c7ef400d816e0034a87806929da0cb438a86cb02fd01a635e806907e6103c0dc921e88ab0dcc5c8440f80d2003435e817f017a5712034c00d1d4602dca8780690e6e0e24207932502fa1c542508ab725fa2112034c00d1d4602dca87800305f605fc0bc80bd19d201a42b998370a121414aa284450192023422f8027075a165439285dc80d3003405b950f02fe02f4751806903be33a439b84551afa2adc064815107191156001800d016e543c751817f017a33a422f80bb312a0bec35e838d06920d1c2f588ef088a1e5cbe08455119e24cc6eb4ea383ca0d1418d4d7d80a22bac4e14ce984fa01a2196c0bb29da126c23e847f04260eb403b815680d31cdc191831b0e2a05442508ab725fa0232006c6bd001a01a40dc832c80d30034751800d00d203a457580cf0d7a0e2c05b80032afe05f47a0817d29fe06e417d8389081e17dc339976d043605ac33188a52b9e1f5c3ae8efb0072390c83390b5217a35f4856804b07c20cac6744e43953a490491d8e4322493bee7bd8a9d1f55390e06f8e4280d3003435e81b900d20cb61968207836a081a034c00d1df60e2c0348ea3a9da1c54365c389264901a60be970d00d2103e0da81b903621cdc1c492e5264a17dc38a8ab7011a5a94061816b0f82103caed45d180063c2c1c486731d7501a605b80030e6e0bec10d83450d963c2c18d871501a607a42508ea301a600e478888090ff23c7c2e885f51e4648ec09e80689e471cac226872d22593c7e81690351c863f9a069c0d301be40b2751d0b521723a8c7ec4f1d87c208bc3964f1b816a047409f912a9d47104c2e84807845e003a2e8c039009217443fb88071e22419c85a90bd215a04dc7514f19847208fc18d4f11816a047409e91249e173dec7b68fb51f5e3e1c06c8e429e0f3ff48bf90e522f63e440698e429df7003407781b11df60e2439b93250e2a2adcb5280be9df71cdc04586cb068a1c5418d84a103d2572206dcefb01b6038c7d74efb9f2a037c8da4ecf9d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a441f784950d0a1af43e080bd073a00043cb8151071a05dc2f246cb801a0472358c13b0f11185e30b8849032244ba342c7c1000619cc0788b588ce712444f1464b8cb61ee2321c0e51535186e120836c891b1cb484442c5891a418c0068dbb0589123609b872d2106046c4bc908482ef0e74000849507de12342488797261e09043aa86b1261205e44f195bf0c9217c413c8281075229f40bb84311b7117fe88090912392468451b91ac8bcb09f413c82810bb65d2435b867681a70f742e280d31ded175611682250456123c90443a5891e0e922e1c0a9006913d662781f309bb170438b448f84365a3475d43a5844e08bc900433f844e0c2c54e431786122a7217cc2f902d50bfe01e85c507ba5a82177d31d0e5a440213fc04f009a44620f2c04d00923f92007c00f00c7078c8e282292335003e224931d001e018c0f2827e801f112498e84dd065a04cc425872d001d0afe903822924f9003e00790fc84ff3e4c8cf80df001d079606f845708a63e747cc85c51aa506de22b845318450026224931d220a442400481b683c7089c11791a4837b562411c97e52d0d06ee02a8233011906de87990f521fa06f42e2840d03b221a41d2400d801a442c186913282af29d4184830b233904c609890c704524262098c227045e429208dc8cd21120c1c84140dba27a062481f4069844e08bc888818920410056904830924290036184830b2219002687990f9060e43ea002c18b1fd1000e001800500a201a400685410a92151c35e82ef0012028c47787d729c64b1c06d85f706361c3c38482f12f520264abf828304f607942ea801513da190a004c003000a00342a0800901b717fc0984009801a09fc0b8838d068e000c24787070e0a046a001c00500d200342a387370d7a002400180ed100210bc24f870728d100262a085490a8e23bc3eb81bb264a04c4387870902ad000e13f8069001a000c17d86bd0f82036c0b9816f07124c9418d871529c656b43398ebb036e002485a923b02023b84b01400984fe01a4006854700060bec17f8009216e3dec83390ad217a00e40258139067d002613f8ebb00d2000c17d8f1b100a00241ef813f0e5a1c94898400984fe01a40068003247a002492d40db8f82001413f8069001a15042a3800305f61af418b817101b604c41a284f50e121c1c3da87550646538c15f95ad0bca078c46780131bae182483390a7066232e227ac131068a02843cb805109ea2682098d2e50bee04c218bc05102ea039c04c957f1d460e341a3808d062e1c24383832329c6044c0ef85c2891f1af413f800502ea0e34abf8069062f3a8c04c80512dba36bca8082bf086e083cbe089c31de50bce467844f2ef635346768c931a8205746c4415780a2039c04c957f05e60d341a5808d002a11f423f821302ad005639b801511f6282a179c737264a0c6c0a9878b0e2a07949b894e2818f066c0d090e4800b003400280690d7a06ec06382ef871238ba0ddc5490a8e028c47787d729c606c40da932506365ea4c4495b32b71031e006800502de05cc13f80690a8e000c39b86bd07121f04992831b0e2a538c76b95ad0ce63aec06381b703363c7c7ec40d3a9161fda063c06501a63c2a002c00d0a8e1af4002869d00d21cdc0dd849f2ae211e409580c683771af40068547000a1a74b4f80c727f605d2063c27f0006009e32586d8800b01a400295710e6e127c23c8715264a0d1c095800304fe117c17d86d905de3a8400988890b0e40ba002c27f00d200342a085490a8e1af40dd80fb000a23bc3eb92e5264a17dc18d97a92b7208f4013802d14c100163cb81bb02ea09fc07d839d0002003424785410a921cdc1c695d3068e001421f87b5018e1c5a177c8892059031e07d8797073a000439b86bd0e120bcc177831702d60744b5283ab0d36031a0f1c5eb03c6494a2f5c57f0b0e49620f1c57d24a906ee006848f000609fc03485490a8e1af40b881e311de1f5c0dd97a92649078e1ce8001071a0d1c0f1811b8e6e046c74c427f870e09fa2e1c3a700690b863318257049e542a162c72d0bb201247f0427f87161af400685470a9201a4c728f19264a0c6c178871529c6170c2a092e50bee05d4387873705c2547413f82770bd60fc4adc82c5281517ae384870f0d7a5ea406387d685c301a4006854125ca3c64992871529c61af42a3854931ca0c6c17885c302ea07bc70083a92f521f5c18d82f11e3207bc2eb86bd0e1e63942f582e100e2285450545eb8e121c3c39b86ca8bb300ecb6245c38e1e03c413e955d05c238042eb97a9150a1ae43eb433f845e0cfa08dc12d05e6267a05cce1f128501a600685490a8e1af403483f30d3a3ad435e8737001a151c24580691dae1ffa034c069001a000c05c85c3023617641c4800300d2170c08d91b502ea5c340c591288bb3150497285f7026205bc717917b032e44a22e1c5c30712170c1a38349023602e40068491091615242a386bd02ea02842f583f72b9a57642ec82c08bd702e408d81750b860d1c1a28069001a12442a085490a8e1af447785eb010a3ad227ac73700f217c40e684f48bd71114be082bf014251e4a7f8daf2eda05ac33182572a1601e22f2d087234e46ec1118e688b87046c05c8051001a150497285f7063604c40d881b50b860fdc11e808c8b8701a400685410172046c97285f70262) (ReplayFast.packedGroup 6 0xcb22f0c2b30cea11022efc009091b5deca83427f891a09fc2edd0d924ee5d3494845cf891a0b1444c860f21b25d3493b44dd96be0d9c58c448da16a491c91d830914110f3601a89c30735001e90b90d924ee495c8ca8225000d0e5e29885351a990b063c182c0824f5da4b434009824e0022007c397001e4324185920c874b27641c64397801e0c24183909e865b02bc90a430f8cfa1a0459142ef93f637fc6f5427f84fe0aec47b860f15e109fe5b8860f16ed09de2258c152f62303a0dec7231bc9003e90290c1061a497a004c0030f82003c00481510bbd002635e80030f2e1f04004800f04fe1ed42ff864b0926122c0ba838d2b1208e40de87170be256c41fb85cf0c8e0714a538e0504ee27b2162c5dd180231e465f8367252109feadf860b001e00243e0827f0c310a9616b838c84ff05fc1c684930d7a000c13f82392d0e05fc015802f29c215040b5427f87ee4eaa0f1d6872b62137203dc72f1bd901a61f98e5e808b08d46ea400f8f82003c02285950589003e02287c10d7a0e9402287b70f6a165400487c10d7a05fc2498491071a003c1fb930f061e534c2f0866300d212fc2f99797100d01a60bf84910926178433094d30d7a180402d8440801f000c0ba817f0926122c248838d0f2e1504246800f0a9256a403d83e92d4e12fc1cb87170be2021c21b806902fe15040ba800303c65e6c0e48057078e00d40b282f883c71ac41e6802d02d64b2c0f2818b031e3a840068ff11ff20f842ec407b8d620e343cb86bd00f64f6c21a82cd054a1a6c13f971b2ace5b449f48af30bb239da034c18f00d2001203dc6b1031e3a840c586cb00f62022007c6bd0bb612fc1cb8437001e0c3cb8894d30bc2622c403400fab52003c19691bf03c60bba2edc6bd0bb60fdc987830f0c02534c2f0805b1251176ead4800f2f820cb442582ee891b046476787170be20144050843731860bd421a8e448867013c77643a58b2a15bc4cb41338266418c09b9088870b06140c590e4861f0fdc3249315010e0e5a022c7c1008a1f1442e42ff861e064c82f42a38c1e2d52069c41501a501163e2804482630e7400097492945046e2ea83a4808b176c00487c10d7a56fc31f86190c9615242a08491071a0e7c3d98045071a1af4adf863f0236098c166930127b6123208dc6b1071a1b6435e95bf0c7e1e5c34d818f0bda038c17f80a127b6016c1519501272a1c140b5971d01fa09fc08d838502621b2c4028817035e15fc22792312bfe4aa21c2c0e327ae1fbc2bf90e085ff038c35895ef20923dd40348e50808b0e3417f80452f1e0b349ed844285ff56fc2e8860d0bba1ac41c687970d7a1a6c0d686b728d25dec38282b5100e02a49ca82d102d600bc07e8215070a34ac219827f0fde3c342bf844f21460bfc86943858bba06b430681e507091ece00789ef23c91b6601d803d00723de2342d1b9034a43da325c00902fd186e302860f199d186600481748c2300040e88e1d1e063c4c65d8ed88bb71f1435e87c10c2212442ed4611ab7e1cccad485e12bd2196ca6f45db8d7a1f04adf87330c22176cad484a108f257a22edc6bd2b7e1ccc2dd87972b8e5dec3d98997258657a468d85da8c2356fc39987092ef6192caf485da8c1700242ffc49102fd177e11d8352886340740d09108872f0fa4a1c43858bba174475081ab0fdd002600483970f8a1f04162c0030ade06de0a8850f02ef022c1a940098c3605c41c682c50011046e1e98384801306dc0438089072e1ed40bb861b02e222241c6883d0f6e1f143e0879700061af42ff826304fa09e414082cd288a0e7c33b85210862002410b949b0e66177a004c1710d7a180498795a90012046c2e8818f12660f4c8264009a63a00222ffc38d02e228622e8c6110c32182c6f442bf857e089c117921a836f186c1c68171036e0b164a196dc836f1af43e087c5072e219c30d838d01e205dc0b88889107a1edc3de879712f21a14131827d04f20a0416b94450cee11142e885212f824c044cf83cf0012046ead486d90d620794bf580fd1d421b2c3f788050c1a205c0c781af20a6161482e4009ab5205c4001811b109617fc00481b70589267eba797ea8d0b1af434249798c360e340b88943859a2862499c18f20a5249eb6e80b68c37186c1c64899995633246618899198d23ee47d8b17226923ee1958331245123761958331245523361958331235122662988d048d0b15bc403461b9d6202de05b86848bbf03c444c802b0176570c6568de30c36177a44cd7871db6534a1cbc177072e05c44e7946891131c0450f47f591121fd40c4819122ad222644c901490d311fc23d97ea872f1f143e0885d072d219e1f98a9090bb000c0a8835301162a42425c6bd0c7e078c30691c4872f0e5c1c6480f822626ea1cbc80f0d7a05e424987c509163b2c16695bf2dba1adc221843f2ef60e5c4fa480f8d7a05e424987c509163b2c407838c909316fc46e480faafe5e1c04f94da900f32b46f1850e84f7065c8b441db850609ec0ed89c70ced1ffeb41968b06491b2e05a86ca83cb012c0f2478983223f7a39ac1c900691c964938ff0891b0c3c8138fdd1ff2408451b904684ff012c13f42c5858a123222fc0e108bd1b6607180d5035a177482946859ce23fec0d090e28bcb0ca487a41578c86117a08dc157023505de3e283ef0f82)) (q (ReplayFast.packedGroup 6 0x29a210ec21d2b190cb61968e4a96ab11f465e464381c2190a591c7331c9d2c5e09d8e9683af08740eb439f8b520e7a519c0511465120e1ff8482872b16ec1ca46578aa2195a081c71f020518f634f863c94431d645104aeb9fce065c7fe4ae187060dec5a64ad7831a06447fa448f809e012482541c78cce19c422341c3838e070c12241c98392091208dc48f02352a761958329223d240e48185708bc31aec2f04a9b87c2187a2e4d62b0b91269602b803513860e4c25049a1934a2684699837119b926864d28bf4826704cc4d04a958bea189c9614a919f72104c20a926694fb196c33182ae94ef47cc8dc86c123c929d60f380a494c3038c06a9050946f42ec87086c121ad28be926929d0d824a3a50fd4bb2afd28560b485709413099c1358f9293f743348628307214127de68085331a2d1cd602b973f078e1cd24f7c6a11b264d8436349bd8cf61a0447b49a98bfe07d24d0d6e91ac1267e17f97908d934a142088fca8c2f185c364494394160c8a474c1ef00f122de2fa97490881226605281e1015d219e39986972a29174e29a852f179912265eb8bc50a662eaa22fc4891c6d055e22f81568807100c43381830ba5219e80181811fe12176110922e9097212c87581a12005212e0cd81971fe1203e3968a310a5e29aa3ffd6dd02f91dc6aea84408e5b286c543853314ad1bde80990ff032a45aa2f6c5ed030606047f345eda01a065487b4403a20240540ca916c857b100c2f682bc8de7062c0c78fea8d631a7c225464ba20a068480c461b832e459a309c25702c5182e04d80be8bff4c9456b831a8bdb0a7c91045df8e261c4440745db94164c922eac73f0e821cf464f41df83be00d2219c04b0865101620297888237046c2ea91f9045249022e7c15106a516b604595e68b1f474c75f8e531cb5122e120884488070a6415e432dad4e3ca2179c2950532402a170c14126750b161198dd4851b1974337828c850311ec202985484f309e4140867685831974337828a85071984a48427f8cb66002057c9c3015d09de38f88e9285904ce30786091ab9049e358813281a756fc35c98128013070c0f9400780120e24bbd8006815f1ccc6288034813b5d3c04e40a58e6657e2003c7c1000d00564e38440800f049c004814f0b5a0ad43de838b2bb652741f783e9079e022cb8080070582177c27280030d6e4e6c069817302de00549ce80a52b525a0c17082ae814b07d4052800f015e21744d4837315c102be5fd8c0717fe2ff41268c00814b1adc05782f30a9627dca3486750e720abc0fb82c504ee311c2a88c52802b0fbc04582b509ca272cb8480cf005602940f68def2b52152c00a80af05e5034e1c5939b0f7a1e5c44489cf15d651a4067945901a509de30c871b0ec623e447988c70fc65e8c13b8de506d22bb2057c27f050602bc888832b24110a0e17786c110960d9c1b585ff163109fe14188990c3602bc305921481a7152c4e7883d000655fc0be98c3005e17c40f682150e663aec13f88fb01a6003c2e78c0684ff09fc17941278012053c2d6838b000e0b042ef82b50f7a576ca4e83ef07d20f3c04580772e0206a43cb84e500061adc9cd8a2f088224a4794854b0cea100ca288a85056607d410b80151d760bcc196852d02de0d84245858f00360bbc093458f920e242c45487e50b16233c2ee97228917152c4338770865b22240be92d704fe05aa179c2f3058b233c2278c2884ff0cb42f685ff024f192c072872c802b3aec47d800f04fd001e004814f0b5a0b042ef84e500060b14074838b0f82576cb80808b07de5274003817303a21ffc0938daf2e0d001e00180e927365a2cc4a8797107a2bac44489cf019e5114a348daf049e07dc10a87ff087600bc0b58015001e0d7430c800724ee0cac8ac40158a9600541ae82f385e630ac2278c5285e7267c61389331a090056bc5848b05e60bbc057801521490bce179872306721d043b3976511e65fd4225448b8a961dc41798943191a632c64742c58f8200240a785ad05820b14248968b0926122c0b9879700060ad4aed838b00ee022c0e881e30f6a28ba162c7c127361adcc4a8009029e16b416085df0352139400182b52bb65c041c581f900ee022c1f483ef293a2544517844112522224b45821725ae152caea828b039a05b437988fb0c260b1444c858f115a1f8c2ed82ef0c1e0e5ca6546f38a961bcc37b8c6d188e30ac629824d18711bde37b899f18522da46138c250e3622da4cfc44f119e265e61e943f18611bde4a18bfa8de750742a589970dda1bc437986f5133e1dc437b844f176635ac45b8d628def36c437b8d90933f219c1798339100e1d9c49f836711e6340c68792bf19cd265ea0e854b132e0bbca088771128a233c2278d748ee332542278770932f507443382f31cf60ce42258367100d0bce46782f30bda0e5c4bcc6c12535219e433894306ee31ca4a1c44f119e32a4a1f8c9a926730ac61085311845219e5bf844f1709217677c9128909756bc8934807a2660cc49134283996e31e457f89bd197d09be141826e8c2745ec309902c8f67483494885c52501034e7e19291241a4a04946924701ba034a396d201249e0c1c920464b815e429439691108c331af4c40860f18ad182e05790a524125d3490045ff85de18241b3844a8bdb233c2278d7506ce33b2196c06b0d82) (q (ReplayFast.packedGroup 6 0x744141827f15165bda030c5790872059403081df29da38cc6c4457984a210e42bc817f0a424e5ca2c96dd02ca126c9228161140a182cbc3808102561fd421f86170bea4b0c44c8d530fae1b04312899e8af305fc21c80bd272e5164a3c95df093610e40bf816502c214842bc86130fae10fc39489a50bea4b0c0f098348af3094c3cd89590d2628942bc81e108ca28fa21cc17908721cdc6dd443984a210e44c185211a5215dc94c990525320dec4fb443983be260c3bb87d710d210e23bbc3572f120b6c6dd86ff0e661ddc98681f1011653a2290c521142a27242b845218a421cbc6dd4b458e3a183c350980b173a245c19a88b92c6a0e32325cd2b0c952ba6abf817e9307094450284b08a43148448147718dba0e32258c4b11a320e0463c452182fe14842b845798d5a0b6c44c88650fa2260c3b845778af215dc1b593de8af3314c609836915d115de5a283651a2d14862908d630fad148650a8dbb0e66126c2908dd70d5a15e43cc80bd0aee5cf42fa89509baf15c42908799142a026c1288613248a5cf45a84ce78272339a3b8d30d0ee1339e0a290f8987f050409a9136962b339c9078c3f249109461288178884b45c40cb910684a310941288575162a05fa128c2510ae136e612b8d858d760aca44cc5f52f8a4b0a212c25111321094309817e884b094421288998ae215d2212c2510ae21b4437086931b7205840b2931b084a22646c24db985b61b446eb87769b0b126c6dc8d849baf1ccc6ddc869093936e61f697489b0b126c6bac5f51a351dde34997890f3e126a28fd5410a3d1dae3bb876b0e2d358e23d84389a3f0214c4c425184a21492613cb0b06e62c6a28fd46508b9094661385750a3e10e461385750a3e09449c587d693df26f44f74c27984e05fa673cce71f6209b48fe4ce784d6099c7d24c2784a2184a606c18b031e3fca22ac45516992c76580883918152c56079860a961b04dc88148e3995a57923b3c18922c5184eb4f849a84a32814128428f84b20a3a303c3ed07ce0e6a247c68b30b50de61bd838119050946292825108021ab43038379091e15e2303c6072c3609443e5848f11c63a343b3837b162a0dac58e46078d5a1004128848f0c0e15e41bcc6ad08021e6434783790c2619da303c2512c36123c6c286070f963a343b3c37b07062e8a303c5350c0e30341b58b0c8c0f0d9c1b48ae28af305fc24d957f0bea1102247c46b13c50c1e39d96190ec9094616d9457060e098c23d86bd0f3210042bb85252e7a09440b183790af2492c8e692930b0e050c070928d0dc2109c217929b091e08b41f1937f007643322bcc6ad0fa2152c3e58d850dc2109c2bc8d630a6a33c41bb8bb48af315e429a849d0df217e43038901280a0dec6734607a592171e1bd94bc8af31f2c24e86f90e3217e495e8be90f62347c48a88a906f6171a183d457060e586c23d87cb0f3210042bb85252e7a09440b183790c0e15e46b146078aee09440b183790802586c23d87990ece15e624e973d0d5a1f4437c871909360e742fa817f015a02f44a884490dc217e43038579184e510a303cec52996181c613c90910fa10623b3c57704a2058c1bc879908025cf423d849d0d5a1f442a587cb0df2126c1ce85f502fe02b405e895108921b842fc92bd17d21ec448b891910fa1f9420c85891a8613a46ba46078ece0d9c225860719d91e7eb1d96a30dd1171e67e844b318234c2183d61b0f961e6429285210aee5cf4128816306f20c1c6b1853519e20d9c61643798e660ea4a5543078aee1e64290973d0d5a1f442a5961b1b261be438c849b073a17d41bc817f0a6a1e7c05e857912a21b842fc83072762112c1b38c26860f245c48a88bb1152172c2e3876706ce0c1c225947119d91d9e6148607184d0de638c86f90d5a1f4416d87cb0bea05fc05e89510dc217e495e8be90f6224544548d1f06f20e3419a876728e213a46cd4d1f86f6347a6c9c47b093915e6612836719cd146e35092f30a3515d62ba85789b1353b41a6c47d093648644f1426984d246721a5c34d0695238e94991cd0b0e4a322bcc57911c615f42bf92ae8af347a48f7857b23c515d62ba85789b0b36142c185852515238e95a85872571149623d89030a4915e66c488e323d515de3cc93a28aeb15d42bc857723c136262c18585256136168e585812391077ea7681790e2a11fc23e817f0646026c0ef4d7da03606848834ba98da22ea21bccbf306f234c26b5c6932711358e5fb93cd1a6935863ac967c9abb0c2c1348ae29aa7377c6d685331aa93536c2092d893ef27dc6724ba98db619da4c1d4f10382260a2e1c3572f1204242e145d38ba62ea42988bb28d570fdc1f986e88c5b1aac31685f89a57062c0c78ff49a47062c83a4d1b8d5a111a687c2ad0d5e083c10494669a0700041ee83d11e9d32f63038e549973014402b843e993f1ab46914c8fa6b64ec21a5c34b011931461e28034982b1ae412c82c5056d301e27d84ff2d492ff633e936518bd2dfe33e93a695af5e0c56b91610312416a575c37306fe2d32063c0c715d51e06076878096e30e3c1e883b8966b271cbce4a8390da0ee237bc6f7150640040c490e89507060c0c08fee8f1306745418b35031a1e225b4c0df1ca12d668fd9784943f1cbc50f40b9827602e20cec15503392ca63418df485db0bb45944a698d02) (ReplayFast.packedGroup 6 0x14b427286650cde1c4c2dd865d0b820a2c3c3932503e65b441cf87830dd21f1c2cec0d1035216ec2de85770f820c742ab858b115a22ac3f192c92762333462b8c630e42605a1cfc713264a59e4000839d1e06399c76f8e233212357478b432d800216ec7b18e2d19763ba2068c0d10686118c3c1832d00aa088c02b8d03000200fc0238053023239f43f48805073d141e0008edf0b8a3cf21cfc05700aa014c38985bb0b7a587c19096d112fe26644ce859d1d063c9479e8aa11ced088e1cf822f04463bba1cfcf2504423bf2196c0d108c60e7c41e846300020e7406885070cca19b42de85bf2e06142c28689f50f822764196843d2afe3b2c0ba478182e2177a1a1c78708c509ae2ab831c81a320f423187870e264c9413583f30b76170406881f305821f44b6742e1800200fc19b8141311e4dfc73040d180020e7423187830dfa1e1c3899325023616f42df970313ea09ac3e987d108c61e1cb6887831a060fcc3ae8001007e57143c0969b01a2213475d82e102821764731426b88c61e0c000839d2d9639343c3803f0e2616ec2de85c10b7e1bf4992811b2e0627d413581f303e25024118826305823a6c05d803501fa163cc4781411cc239dcb7e8e6c84d700041ce84630f061bf43c38713264a046cb65865d1c9a1d7433785bb2da20a1c196957f02ea3aec3088a3302825acc2ec83431cee1b04736426784ce09ac70c4ed1aafe0cb272cc00107a20f647a54135827604d472c45078a0e118a766c001007e3b4478796b1028304ec0a04ecb8a3a15c20a0c1411cc53b264268f431d353ae675c96b7321623da75ec05300a2117a75dc28d000216ec75d4caf800216ec7118edf195e3cf270bc3371d7a037470b4ec789a604b2762c001073a19742e0823b2a15393619b8ec901ca3af2426c04f009239321a1c001007e1fac42683431dfe63f49bf4ebb9d723b0c70b8cbb1da9295635d8a549d0f01dc038846c875f199432e83ae9cfb3a1c75f81371cf93a1e09a81411d0d3ad623d94b91b253ace1be837718f1186e771861a9363054c4d846418c821172758c22f0442089c8fb4e9182823a421d7c4c3075d3abe4e1849c9d5b09fc0e8828326ae07c2752cb8d170213a45c24e998d1e59ea748c137028a440a30dd3a10ae10e161c2861b21ed0ebe35583ae81b7036c8e24e4588462ea213dce4504f643ea0bbc08902ed3a0687381891ffd39160c5818521cd25e64bc924a987f53a41f8849a961b13fc0a94143828630fc58691c09c3f08ac11292029aeb04cc22781fa92f325e49464d2b91325a0a343c3cb1d010a6614c86869673090c324808906a52176399849e900f2ce415d8bca893308bc42e432b89be17d424c4329900e0cac1949114953b1d4c27e8e4491bb237454e9138898b1cec3a384c4962f1c5426f4299852a0a62410c463093e1becb9c4699aae61a644104139962e04e2693c03513d6349a262c743199d12f626284bc99cf15ec8db41399d2235d409c90628be7339c74c92b307ba4a8229ccd2b0be614e2673c3df1d4902e605c8e1f1d59050e0a18ce69d5b470409e814121253a961ec83e125493a661ed83e325453a5e2818501011939ee02580491fd517962f290f884d33e5c13491b085330a648114677a5b619da5edc6090c1e2f6a738c3df26711a662be857b239119de129869904fe0a0c33b4687ad0240a213ac1d30d0e09d244dc54d089e226a50ec553143a62fa51dc4e9147520869478587239d19369a4882111e61934c3f495588e215344aa4e6989d2341272fc71f1475395624584428b9319ec2e44d1b80a2015c68d451b88e2146a460c609118139466d28339194938de3a28e369c9f1c6c3918c369c8b1ca43c54e378e8e38da318c71b18de1c8c70542738d020aec12482728c5f51fcbcf43c18d660f0431797aa841b083431897789c871c6c3b14e378e76328a13bc2e704ed38ce1ba8c869183603c4608a689c3b5e7c19384a69c034ccc4f9887a9bff23043614df58d665de26f7c8a31216551a6f6c3a9093d2396307953a895319f438d86a11bca52a44848907118e22a430488e509521d8a6f5c6b9006d37a6106960a95672acc93149e78a1a142c4f346c98d924a422eec9c7079907ee46785dd03f5375e4fa92c31d8d36ee8b4819921f536260cf81a521c535d658b8e912125258e01d94d712c5354e0c291929a570facb888d58981b46240cb913e97db00ec01c8f7c973b08ac116926495170e4cadc4a3f847607b2154cf7d05523e8250ac6e7100127de9ce89ca939316ec39985f08cd319a40cb819b1fe5260e0cd81971fed2266545824f2d3121a637e87050f1518de31b863501190946128916f0336405a334d005034243b2309c6610cd21ba2212c6130849205e24d83ed29d11fd68ae8197232d1dfe1f88d58827f04e409f814520d11dde60698ce8ee706140c790068c270614309461785aa4f6a309c18b032643ba290c77f0ee61c5a21cc6630cd61ba213ecedb04fa00acae1434d830606047f5427981e209e45424251830a063c8024061822a3f6a009d5270026624c398834d2715004e21c8013140a34a2009c1790872148412880610025035612984b6802747bc0bf90df2572050c94c939728b25b7482d80d5002606bc184881724f620145f680b522c115e6ba48d7483bf1e6c1669459071a)))) (q (q (ReplayFast.packedGroup 6 0x54522c9c001144902a600080a88b1f0004be3452b80022052291c0012e790aae00082aa8a37000443d450780025ce227bc0010be10e4600083908633000418c44e38002583a244c0011209118e00088e688bf000438b44118d422ff21c7c38f0771103e3759816859f1abc16741ef875207ba1fdcdcb0ab6368a08dc69304a6046a1f5c38117050d0e38d9817120e22a448488b90cfa34144b3863d1bf65e7c026821f08a60d0a1f3c3fd0cfa1e34c0b8a8929ea24221d7c55d03c50e563178394873f1c6cc0b890711521e3434f86091c3a259a1cac73d066d0d8e71f844a8687051473842138aba2dfa0e5c213039501860309780866f1a7cc06432d8f5e2b8218fc22d28c50c766dd8187031a439a17ccd2321290b860c98d8885970b2c0cf8193034e3fea165c77322e2066c80d42a38a5e226a146c5590a3509ae65c8b3484cf60742914225a91a5eaa111c0f91429083635a820c83c714cc9ad93a50dd60ff437896d50a25057e33f88d682831ebc61a413580122d2208dc79b152504661ea89ae821f53fc1ca40d18ba6122204ec7090e6901a608782f8807f2a0c3ef4001907a1524000803f0e221c1423185a101a201dcaed84e302de01d4332866f0e2616ec32e85c106c605cc1c58389283e0a2c08c98e50f8607bcb688b1c807f0004039807100ea01dc33787130a8200fc96b809c807f3af4000c03f0716000201fc549000201a42a387050e2219bc38985bb0cba1bf401f828b023604d43088323195e099c196882f02de15dc29583892da21544573411b8cde197401f828b000201a42a380d10e2616ec2de85c10c7e355c19183fb07120e7c41785770f860c742ab8e731e1e3ba47908e2d03c6357201fc1730003152408d854700d200fc0af87050cca05d4111961f1d7605043dc8ebb051a0344000839d0fae185c16a86e731fe3654ab396bf0b3a164c135832c84470e1c01f41e380023d542088e2c82bf0344332866d0dca646cc87411b80d200fc0b8811b02be03c4231957f2f0e00a416e8c072ed6117a0afc5bb0b82557418f8713064603441c396d115e63d8c43b8ed4823700fc16d854700d24b6c06887050cca103a01fc001007e19bc2dd865d0446046c1458e17026a057c3088caf04ce23dc0f183dd09ee0a8c2e286bd1c323974165813b106e3b4cb5841e384ce3bac73b8e312ab608944b0813b0ff6383a08dc22300d2151c0688001073a1c1438887130e1616ec2de86fd066e4c9408d8343026a078c192826325b6022c0b880bb0a5626ec2ef846301fa38942d68d031d3612941d786bd1d9a0b847618e5b1d7e62341848c4d0aa231021d7cd0308c60344000839d0fae5a6c0038e4d05c2163a19bc22300d2151c38286650cba05c41a181352d2e08ec96d80bb017a177c231801f0d560cda1a1c17104461994337865d050e0d0c37480f3017e55fc014846327a6117a1a1c66f0cba0a1c03486650cda0d0cb6783e72afe111a1a1c66f0cba0a1c03485be866f1ee4477422380d203441fd838d01a216ec2de974307d65b0a034c06907160d0c03482230dca0344c72961f0dce5b445798ed5085e063c72b422380d20e2c0348343063e0344000839d2ace587cc7296d1075e05d475d83370282118cb5397371d9264a411185070bb22bcc30b8ea0875f587cc7296d101a200041ce956702e2118cb538ec9075e2bcc9a885a50296130c09586cf80525e1a2d2c7110e26044c367845e875f3cf476a8f251dd639dc75b83370282089c4b14343870e01a218fc0d13222118a160c15100310a8e06885bb0b7a23dc32282a316a5057e337865d050e00041ce85bb1d7101a62a484630a8e0344000839d0e0a1994388866f0e261c2c2dd865d0b7a170437e8069029e20bc0b781730516046435583af13be5614074842f03e6023437495ed046e1f0cb6887e8823319bc32e8173051606a4272854b0a5a034438985bb0b7a18fc09a83230c2232bc2bb82670b160e2445796d111722bcc5778ae315822bb2034c4630a8e03440af8069075e046409a82c101761e0209ac7130b7617042d281f28233118cb53854701a201a41d796b302321974332815f0dd21aac35e8d03000200fc33785bb050e0c7c0ba8ebb0c22147409a8caf04ce1f0c9bf8571043611ac27f808c863f05c4217845e80d3118c0af838d00d23b1416080bb02e220442ef406981a2151c23187d7071a0544034815f0cde16ec32e8287063e05d4308834304ce16ec47b851d02aa03443eb854b000e2d6c58f8c7f166d0c7e2318547063e19bc32e82871da2118a18fc3f32d35057e23196a70a8e0344000803f0b7616f41fb863f269a5d0c1d7821b0b5a08f408c8e7d2d661294b68831f1cb21f7c2ec886d1cda057c73545bfaafe392a2d2cec526491676000803f066e4f5a2c9cec31c92064479b450780023d645b48e3086870344000839d0b7616f4c8485071e7a04cc6af43218e5a203c9ea8535142d034623180d100ae015402987130b7616f43c38783264a5024b688999133a25fc42385931d05034641e80d107160d0c06885c10e264c942dd81732cf207ccb68882f064213942df85a50a5a1e0c3088caf109a1f442ce484d8f96081a190c3430b7e1994337871310d225bc3728237047a0c8441796d10f821fa61578b1c8b7f20f441780d108c60e2c06881730b42) (q (ReplayFast.packedGroup 6 0x4ec44899373122a1e3c2cd857300ae01445148a2d30ca1c6c33a8a17123a011c028805308e259c40aa86f702b605740ac84030766116444189e52a721f74174950d1309036e3e98cb901b6159c4c440db8f8a32e406d856514a5036e3ea8abb000632e42fe87d515861c6c55d86090e7a19f434f892300ea178c03b86470b3616542b9804700a2014c4d580db066a0e1cbb283952c7e517c2188157043e0ec427693d681b7036c19c89e081b7014402980da8bfb1f543e98cb90a961df470285fd1586158c2b28a7314a628d4a1f89898f9a2b1a2feccb91312287c512854b00ae015435985fd0c06602c48a88a90f9a2774b918003134d262665c89d10e7626224e8c54b11fa158c4d9ca6703c628b24c4ccb90b2a164402b805513121acc53c86009313152c02b80550ac6159435985fd0c06274448a891311524dcc4d98989131e50dc4c249d1b0160e044e849b38e361d94b918dfd1372078c4d9477d8ace1df45564a258f9a2ad250fc7cd157d1c16382913a942b4e0c2b849f58cf62d124efc72331a526ee27c87fa8def015c02880530ded26be2908d8e91cf05a4c2b41c7abbe4bac473849a803354fc1fb9383046e1d6435997a708f260bc0a5808d003210fc065894a803311e4c17814b2a7e13f43ac86b32f4e0fdc9c18237011a11ac00c953d038e1ccc264428797322e545cb828717251e46a25879107fa09249a94447a586111a4d1c4e90a9a512c297889f2722222c45597bf2ae925562bf8ce6916b1c44485458f8e9a1386298895486bb585ca3b8e5e850f1534a1f421395be0da4604415fa86e14cc6f740d3a76631bc3de8c6f0f8a31b40af8af1050e306c2708c4506ba268c46785510f86034c47e944525a253845bb867d05ee05543518165185200d495f844f18fe237c3618c5b0c060ea4a28415f82be23f49d98a1482bf1af4109815f277a1f5a0afc28718360d744d1815f0b1e2964a2c415f96ee0aec35182490426233c2708c450aa2057c61442138f8a22d463784e1188a1f346369853042522d62708c4506ba14b445a8531258a31b245ac4e1188a4e64467428789c231141438c6d116a30a429798e0916b0a1c63698e109c2311461483fd050e31b43de87cb18de23f422786a10a2638e445a8c5a8a27153c45089171c82144a45ac5b3050e31b43de8c6f0f9623f4350844f0cfe138462283fd0f2221f445c841f3096625c3638247116a2bc2143c9bb135e0da4578835d01a60ddc5bb40d38f2e07e412782cd0876034c14349af89c231144ef837b02ba31bc4fa89ae942b1f0c63749f589c2311446785310f3a1af462f87d712024e44b55977b186d277e3e289bb86f631ba270c9a328ae15b46378a4509c126be3e188fc8e4b3c240c58724933b1aec9ac497f8a9252524b7c22b045e1b123d6c7cd0a0d1a4619684548a0f1524348405f8a0e017a348c72f0f5a1a444b784bf09f6138c0bd820712fd138e39787ad0d22287c2714999a70654fc68f8d5892ff1cbca5d87ad0cb619842208973aafe05f24b7c72f25d5138eb4d8928865711e41954181a28a06048e744c989c613243dd496d8e6600d41d48e9892c70f549f149619d56045a3f5c3df028a1faa482c6ad2d3d239e26c87330be9235e0e8827f05062262457c14b09f2551244dc3f51ab12236209845b2f6a045a395d59b0e5521ee2dd868f2b911c16382926c90ef1ceca8b48698b0e49e2433c57f0afa49c2426c2f702c251ba423c6a30c1237fcc07483db10e5a143c5483787ee6224046482f9bbe13a447e48158a1214144e6480f86ce0da4564480b80062bc2271c4e327a51f3e2dd81748e174e3c0bc468b8d161f3c1b5836716211a2e6858b3b06ca311a138c68b0e165cbc13847fb80a650523f4d4732f510e7e1cf8bd2888f111c405843c8fbf14b41cf47a3839a25b23c0c7c70ee60e0464987cd309a322c3e58c8d0aa613a4a6e8c908ee71cd46a2876b8f8a1c5a396c1f7057237aa2d8c5470b611c5e38b87bd0e2e1cb43e58d3e8e5b351438b87c71a72613469d8c871a82155cc05891511525cd40018c1e8caf14c432b47179a861c5c60f87231a72284c643872d0e6a35143e08d4106e633849dc939d28b2538469b87c302c2059438087090a6234fc01a801b120e22a4c0897232e6a34f43018d3b078e528239ac381190d1cb6643837d174d1c5e38b8d4500061f0c69f47178e2e0e0c5d34717a9fe38cc67047138ea61ca423c845e8cb316cc30786588e23228c3f2888d2d56162c0c093a88e1b1c8c96e836b2a351c2e34587a28df71bec386849c85e70bcc3228be50c1e2f9a179cbdf17b62f720eac2f303a91c1625684ab24dd1bf638d96628d0708d4bb643fb87f615742af8d8088ab2d3c22a44258d121a0c6af42e185c21092378c9c72af600d2375c38307d51b961bd8c16844b0f2c11246b5a73a5164a70816102ca3144747466f8c0654fc6b6466d8ea627ac28d46658cfe1a345ae465d8d7600da000c0011c89186e000861a897b000425e462f8002380213cc00104f1148600085208c2300043b545f180022ea22efc0011ad5174e00096768b8700042e145c58002219a137c00104dd076e00081da8b8300044b945bf800237722dec00114fd16ee0008a8489ab000426a45278002149a21dc0010875169600098288b430004c52459d8002) (ReplayFast.packedGroup 6 0x10402880530b4616640238ad680ab010402a805104b210b415b40c58f9a01c203bc0250aba00942af807681874b8403840778a960a8c038c041018601c403b87d108d9030e0ad80250082030c06294570a8211ec211852902d20dec4f440c5804a056c0618a4b0e760ec4527871b147a1ebc02084491472153c29894b12a2e16340aa81a90ae20db2061c3b1004a030c54388cf018a295c1909578818b00943d7815b28ae1504481816906f627c2061c159018615040fe40c382b20ec455f80250aa61d140ad80db14ce0a7439087231532034c00188fd018628b448880c483fb056c01287af28ae240c0b4837b140505660ad807300821884038807709d205642a081fd08da00943d7815b28ae150448187cb043e0dec01241fd80a2014c82a81a122b5056627480250aa61d14020844903fa162415888ad0ca61aa4350937311a6257c0ac8a6283fb01041ca832082b70a3c0fe83b100ae014c0ad80252e561c2449e9459064d0a3e198804083fb056c4dd815b28ae07f40128381137d07f601285570f3a015c029815b09b61394020844900aa4e0c190858925ce009402084490765056e01287af0082112402a854b02b606a40dc83b1051e07f42728569142a0c84201858d11564b241d9d3b114be5d6451141fd8ad2015401287af02b606e402b8053124a07f41d9828f076206a42a5804108920c84201858d11564b2448d440394ae286c6478a7a851f056c0dc83b1051d0ece2408a14851f00941c089dc82b715941d981550a9600940208055004600840288e870ad24e0c1d8816b06420a3c4988403150e29ac55f8a3117d2056a201c40314ce22c455244038e761c6ca8b83d38706257a1d9c05100a602da1d8c041072b1f2c743436d80a2014c3c443318b5216643fd42e98a0e240a158d2f70f61087e1908169140e279429a89f0808f0094023821f054726ec9708a38843f14cc4dd8734808f26ec52740258082014402980250b32168c2d7804715ad060e02b80530e09011e10f8025146a011c53985331311011e9708025843e01045468025008e3a1c51a8d1b0a5e1004539404780ae009402893c91a9e087c0238ac3151a010402a8e87146a1b9c36886e10306346c1588aad080225f453986a71346294c3fd97ed09ca644c2f48a9f25da12442a89236804b0094023c7d1008d060e02b80550dc2609a012c21f1586152c546804108920094028805300ea011c36d86e70dc21f2c563871b146a510c29a89091202242c43e93910fca16342c481a909d2294c2b48a7327ca0ff468a8e9d141e145c056839d01aa17b40c1950b135a253a10fc7c50f86011a06dca6708e2292a061c05700aa030a062ca5f14462aa4521943f1549030e3119826808f3a1c020c0411972014402980c505d2087c02387c1119e030c533856f149628b422782a303521c92061c05700a22572023ccb90082011c17480db0f3a1f5c19880c300a2014c28e8a511095036e02080470f3a0ba43eb8cb9018a087c06d854b0d4224c4001836d122662f43d88a3d0e6a50ec51c436d8f3a0c849b987e3302e006c3768995130a511c4c74331926215c2174c0c5008e010465c854b0f861f4456188cf00ae0144c328a2d0802299c9ad943b0f621aa40ac8970843f23f43e08abb0186128c1bd89fe818b011c0208cb9018a1e743ae87d70e36152c2b6856f0642087cc0b890b0fca0ba450d8a57287e28f2174ce0505d2288c734876a85d3113c31e983b1485087e5148a63287e291a062c047008232e40ac87c30eba0314348807100ae055c061807300e2015c03a816f071a25449998352818b1f0c061852d02b21c6c2a5807300e2015c02a802500a201d403b838705b61b7437198270d22087c0aa851d018a4b94a20986503da24041fc98b72722145c52d8a7314be23b44dc421f80e2015c0ab415980aa0144c0240c58e3628d443b8a16808f010402380c502b2087c1748051051e2b1c193c38312e90ba63e18159950e1d74039807100aa014c03a8077156a1f5c702836d15520564304923522b20cc44ee421f940e1f0c4a08ac683fb015c0298709162d056e1fe8a9682af25441b04047818a011c55f87c102ad05662278a3082af010455a8ac7150e24c452798bf12264dcc5188931149e2a1ca258a6b01b715040614047808232e42a5805700a21f2c55f8a870f7e18a45638aa92762244c9b98931149e28c4a258a6b08026192020c041008e1f343ea8ab4808f1f4c0208a1f1972159403a85fd0bc6036c3e980770d7a191c020854b2762245c45c88c70b3616542c8857330425e8c30480471bf607f433f867b02ae293c3988a4082af0f4c029815701b2116c440885f0a6e1d9c8f8404780ae015402882b914aa011c0ab82970f9a25d20abc05100a63fe42569058808f1f345274041997217f406d87d30a964ec448a88a9122e22e446387430bc6166c2ca857300ae0154023805100a601d403b81570d7a19f432385630aca26cc38d98212f465e7c3048dfb1d221d8c15c864314aa05641ea895b123e231402041598e3622a43a186090ec65e7c352878f0952129c19382fd095a204c8844157997217f406d854b2762055c2a585630aca28e49ad8a1282af32e42fe80db0d4a055c30a85630faa298a0abccb90ac6055c1fc805700a261945144157997217f406d87d30a96))) (q (ReplayFast.packedGroup 6 0x15ac26284a5309a1f2c3e687bd02821a8403d88cf155e1ec448b891910fa231c45c87e5035604cc30281231b8104ce33d88cf098a58dc1978c931ad20ae41bf936d176207dc32e4123919e18340998d750ba218142978a4d0b1a1624551812283570e046634123835606b4aa4407b8f8e15ac3e681410d420844262984d0f961ef403d81230f62245c48a88c7117222a41e485db1ba632dc0fd980f2e462f44a7f8c4a8bb71f1c2b587cd098a1a843d889190fca244c9b989151152245c45c887d0f961ef42ed9637191a0dfcb918bad29fe30922edc1331aea19fc1fe852f0b1a625c28b81a9015a0554c5543c99a9236ac6da86092c6d048e2ae83c880f715ac03d854b0aba12042ed407b828215ac03d872f02460e744bf45db8dd615aa0a0c7cb028215aa271c55d0aae36b21e4c5571b5501ee03d87090bce4b5a03dc7950e5e13fc27d84e508f2613422f851b05ee01ec4c0854b312a13d4c4a82110f8e15ac3e5984d0c7e1f342a484e302fe06a41c581b5071201cc12281f72a82131435087b1122e246445d88c70fca0e042ed83c9119e324c297858a87935374bd18cc280f711e4c2685f500f50cae12f816506c1084610898950a920e2c50c42118f2a1cbc2f184790eb2117c17b82f5309a1f2c3e388d50a92196c1e48211011213ec094832a8793178cc2687cb0f8e022c043899884231d6432495090bf208441e48e132739178e52485dd8a92243c3de87cd1a521cbca5d87c70ad661343e581550f020e0471b845d0d421ec448b891311764dcc2ed83fd0b520a3464d45db95fa32ac65888e517fd16a629780508ab31ef42ac85a90f8234c22acc75d0b521ef42ac45a98f8a16a42ed977b19e9176e3e185350b52176c227977b0f8233eca77863d1202242c22593910fca56fc2a5858d0ada33cc1fe81850a2d176e67c85a98bb61f043e184a52736170c2d445db8f861f142ed85dd0a961554adf8d131a0231e422587df114917763e285db27363404683836389d253bc29a83628bb71c6cc4f45c38e461c6c069800311f9170629983428b5333ecc4f8d088b4f1eec097812d2b2e127424d80310112539a2acc7c52736342c6988d172ef633f4274944b113e222c4b48c8286c761144854287850e2e5c5a5939b17490a1e5a58ba506c6169c2ac85110f7a0a1c5d145598ab2000c3ea8b9e8ab3169c5b3871f06c62e543e287cd174a2e8c9708b970ab250f45c943638b522e941b187bd174516a61b18ba30f9616a41b187cd174516a65cf85c11732169c2d489170aae602a2d4c5a70c1216a45cc45c19732169c5cf84a508964fdc96f8603172e38ac48b85a9917258dc5c943638b822e642d48b9f0cfa169c38d84790b862e5c29887a11212241c48088c711524b247158ba50ade0d8c4a586b086c71d5c2b7894b06c5170e5c985c11732169c2d48b9f0a6a113c31e8b3e8b8317042d48b9f25c22e5c2ae81e3172517063e28ba48b5f151c9c045a98b521f545cc45a98b521f0c5d245a98b522e5c2a785af173617049ad8b928b5f16bc5b385a70b522e5c2a784a5316a241c48088a925924ec49fb86032e462df22d7c5a70b522e5c298854f0e3616bc5cd8321159a549448092c90b835f34a5e45af8a9e169c39d871b094a62d4483890111524b249d8844b27ee4e0c3018765066a2aaa2d4c5a70b52244c3f194ef172516a696f844b0aae4ec22d3cba10f822d322d1c6b331050676016802901760672152d44525a256c4b7b816f0549167e30c80d28b3315c4269986480a7014c8e091bf0af6470a100c1b10401164e391892a8acf159400cc3cb00310d4e0a583528ac716442d185a70b3e16c229bc2b930c114a6298871b0c99008601088368a3b008440a450780422912276c02112d912a601086f0894f0084336448180421ad208dc02102350536010814c802b008400a446780423aba22dc0211d2d11660108d26885b00844f34423804218ba203c0210bb9100e0108636869700841a540138042004a1e9c0210b850f3601085da876700844a143b180420f32057c021015d076e01081da874b00841d24395804217020d9c02103650db60108ef486a700844c643378042504a00ec02100390cc6010874a864f008431d4321804228aa151c021144d0a760108592851f0084203421f8042282a100c0212e5107f60108a0482c700840b141bf804228020cec02113f9060e01089f282b700849b84159804227b206dc02113d5031601089d8818700844e9408d8042273203bc021138d01d601089c2806b008401a407380420232038c0210ed101762f5925280af23342f240558bd64952029c86710d249d2028c5732d56145c1fe8716808f1c6c33e87a1120e22a448488b9118e16d434f860912ce341439e8dfb2f3e011c4b786c3028a0fe4ada88d10fe60a4c0df8200808f1a7c30483372cb21b0a020d1b912aa46d2012c8ef0719008e0d090ee80430084011805700a2015402e92fa80470094023874500ee01c43c7804100e601d4062802308e2014c06193a503c62f5414689151202195400189850e4606f42d485990fa623ac17e83530305030e038804108ce2484012405380e206e4020805100a616640ce4023804a01c4010982307a5008602080710372008c010805100a6030c0b585990f11031606283270049011e06280710372) (q (ReplayFast.packedGroup 6 0x124479980111d12399407f814f07de3cb4025813b0b7216d406f872b022e391c40180e92ce61fcc03982910436080c3f78ef107c21dfc79d406780223a2403380ff1cc9019e796803f1d82019c7538e65027605b4710806f02de3cca037c0df07be160444640678022065c744402982da388200ec01d0bb600742db85b30746019c79683f300de3b040a780f700e6086c73283dd07a200a479d8f2b105205346cf881f1e2a076476e406f80ce01347964067803a16dc2d98ce8809b00447448189031a052c72340498b6e16d41db403f8022062c744402980223a242da83db07b20f741e88f311e5a3cec795814f01ee226c0a68d9f1de23c5410e8edc803b216c40680111d1202d473240119cca00747a08ea702020044793813b0b6a541c252802910de2dc479584c71e6257842594029803a00447938827096604f4798401d9d820074798970d10223a9c0c38f34803b007473280111e4e04ec1ed8519104e216c448880d09e65cec25280f8803b39940088f270b6a007479883db0afa146479a886110b621b4406973b2e163a9c07e938f1cfe12941c78f2a803b39940088f27027616cc9e987bb098e03f44b08f2a802300fc7968011003a3b042c3857f1e62204479a401d80923a9c732801d1e0238340a3950729b200c401780290216013479d806701823c541e6882329e22024037404daa0e12940a380111cca00ec00e8f01007e3cb407285b70b6a16cc11683e10d82103c30e8f31119215ec4368f3507723b1c7954011807e3cb400e8f010b6a16cc00881472a0e5364085804d1166208c0608f3b045a0f84360861c818300a401780311cca38340338f15079a08ac0ec94f11db9013600894d9021600a401780312a0e051c0248ea71cca3834404804d1e76019c78a83cd29e201beb8a8edc80cf121429089af00f20c643ac95a6809b22540089507094a399401d801d1e0200fc79680e5027608b41f0840f09e63cc2008c01d1e0204ec760804d10360042026c03f1e5a16dc439804d0f76129426397771e55013601f8f2d1e620f7c41188b3110a0124732801d1e020394706804d094a565cc0e96571e2a118411585d103b21af479d8edd0c2256b2026cf311cca5a2475340499cca00ec00e8f01007e3cb4072813b1e8251d4b86938f1d823c5479884a50b0e08ac1ef8067112e2254412886301824eb40ec85d11e56013476e8f3b1de20704b5a403f807e3cc47068495099100fe1f6801d1e0204ec0378ec101c201240328e650186052478a822b007e3cac2138f350afa03d4b8f8edd07c62a2c79d403f8456038402783d5007e4eb4252880928ba04ba0a5c42f1e6900fe2db85b507aa00fa061c07327f603cc0ba406580763992024c21b010e020c0378ec107da007478085b90b6e4fec094812d1d4e00a407e84a51cca012401d8f1506da26dc79d8ef107c601340328a8f1c8e025c3ec406f87da0074780813b0b7216dc0a38a111e8203dc10d8ea72a0e5364252802901fa399401d80491e2a0db44db8f3b1de20f8c02680651c8e035c04b8e3c80cb16e421584691e55012673280290b6a16cc0248f3b047a226c76e8ef1061620741488297019e391a024ce651d4e174446588052849007600e83ed00ca3c540248ec1028e28440df821b04723cec76e806f1e621744465881f03b23992037c1471c1a01bc09583912e01012600e80490352030c38540f9a71e3a9a07ac22703b2564499440c38a8e088a024c01d00ca3c541f6806f1e6201242b9822280df03e40a58353037e06ec10d82391e763bc407a8edc80cb08fc2f14049894a012403383e300ca3cea033c13b09e5019673285b90b660f547958a8b2b263b72024c4e5094a04ec44b888f279e2094431886d1032174479d804900ce06ba024ce65035216dc2da80c30772019479581d9072656e476e401d803a012403784a51d823cb4798858707be038c061cf311d8204ec449406f803a3b040978109030a3a9a024c01d1d820e1c78a8f2d027616e42db814b07de01bc79d82410916056c72380f10092388401c8091018604ac07e80171cc9030e26181911e6901be0a580e3027616e42db822f07c201bc76e823900e621140788e471c42012401c95f30122103c23a87d880df08bc01e840f2e5a3a9c73288c303b100761c38f1500de3cc41f7801d018608cc79d849904723bc476e87bb01eb00f42da85b30792103c1dd887480df03d40a383871e2a3cb409d85b90b6a0f7c2f281bb00e63bc410d82410472013479d8edd0ba200f446488a710c601bc3f9869501b2080c7108e4705225b6a2f2c3df028e16dc2da83f107ca3cec79585d1119221b478283b88bc70fb407c801e83b316e42d9830b03b11776120815a8bb73cc4259c5b70b6612ca2e8c5b50b661d8411783e30c3d14662db85b30745132e1de8f2a846708cc061440f898e3cac027813b07920f5c26543c98b6e16d425284c71e560f5c1dc4327a9e200ccadc413d829616dc2d983a319d21b5c1e783dd1e5a3cac79d85ab01ee487c26383272bb504ee09e8ec10276399209ec3891e2a04f4732432fa0fe065c83a42118f3612c20fdc1fb07020df45ec41fb970a0e0c66041ab9212245c20793a482831a7cb1f4105820a040428c4017802e5b7a099c55b3135048e23f82f708bd01ee0a0807b0006177203dc2110f8e) (ReplayFast.packedGroup 6 0x1f2c6b940efb12a03bc3de8b251aa201ec0ae8265000630b2077c7bd0f9a150c077823884cb0b9c472824b06ca601a11cd2e30ee503be3e580ef000635ca077c7cb312a01ec5928d731ab630b44729621058d01ee3e387bd04ca35dc3de87c704ca01ecaf18df7312a2d842b58d330f9623f43e680ef05d620c445d85b304960d9496c953b283609d435f840b309503be699989516c2092c42980030472034c0778155299909963e380f70dc901ee185807b06f60ba203dc30b0f8e1f3446787cb11fa1ef4ab7807b312a2354c2680030cf2034c4a986a1089e0ff4297851310fa22e420d986106620cdc132841f1a390cde1b2801130950cc658c8375160d0c2e3e387cd119e1ef46e78d770a5e0ff403d8d33312a2d8412587cb11fa000c06980ef05ce06ba175c00301a50ba63e3807b1a110a96333982480bf1aec02f4297a64e0ab2023c04705d23322023c047198a0bac66582a5052e32da155c2e919920aac175829719950bae02387c319890ba602387cb19890aae65b8047198a0aac3e48cc88557011c66282ab0fa2331a155c71b191a627c9708caa808f0aac6658007008e0aac665854b0f82331c3de8cc90e361c9c1748cb72ef615b464e8cab0e7e13a429888b50f41011e1558ccb0f7a33243c687c1198e0ba465b89c1138a0bac2a885551956327497192df0d6e14b40238cc285d70aac665977b0556332c3e08cc705d232dc35e8c9d09d256fc661863f0c124aea174c2ab0f8a332a155c2ab06f631ea155c0f705563322152c2a50fa6331a152c2a5195615743e48cc90e363234c5c935b193a4ec4a608cc2854b0a943e58cc885570a94655855d03c63232152c29725c232da14bc37b18f60a5c2838caa852f0dec63d854f0a623234a1d935b0f621aa45c394ff1806533ca8c42838796159cbe984db2c1216c20f4c1e901e601ca13fc18329d9007600e803484ef11ac23292e504bb0d1c1a28072803b0074a8541ef83de154cabb41498cea097c12e83b08077052401d426f8e061c4c3a780128483589ca4242398a7e0ba4baa423384b616f415582b2833f06940d3819f1fbd08b6a708eac844f0ab4b1982ae840f093c145865f11ad0536c3a9207061a498209dc1d12c9a089c152817f04a60534bfd8207050609fc0e8879b044e04ec9689673088505360a68253045a0874bd492d6845b59340e8823d04a6089cad892d6844f54140a6422184560884911418d831a3122111cc4719660ce46e6418d996a0ce46e7414d84a65fec111818d029a06e43eb422384a65fec0c6814d2a4605fa10ec2532c9a0744b7b92d6831b09fc10e4115af0204547e9818d00c10876be89444842764149f098ef1af108165fa8bcf176a2f0ca1f8bf6840713fc27d808c80af015c47d858511b907be5e7854d178507668a181a12085075e55e8d86838f071c2ae855f164d071e59e855b166507063ad851a83771cfc2748710835f227442b952e8347092c1b4855102ba213c32b835911461bbc485896a8333213c48093910cad0646aa2817481bb1ab424440d781ba035c2f740dda05203747b840f38e6603ca047c08b011d062638f82ea830f1c74703405f8152017a0b9c0330b4505363cd867682971ebc57541238f36048a0a3c67d0849006600c964e827b1e4c13b413b8b4a2262085c70f0b7d041e285850d00e5040633a844281eb04043ce80f506d60d9c57b41019612320c1b28c0881f3320c1bb8b8e81ef236c03d40f584262fe2079c3ab08065ffa077c0d31a660d945b0406d9e8201b2061cb7b17ee0dac56e40c187020dcc60e409786e6024e1be828681230e0c1be8cdc811f1ccc1d596872b5101be380894c80db0d7c17b94d880cf019c8a281972319019e0cf81a521cd01960d281a71fd5013668887d680930fdc6ac403f89ee05aa01dc4d50e6e1c0437c84cd046a51cc76389af005e5e6201cc1510696143a014c6bd0d39007601981ee802f11e40e340118052399400e8f310072013476080111c4205b40378ea6802300747988e65005200e40088e8901fe0194025813b0b7216dc2da80b5002e200c048886d1c8e10ac265401d8052007472380111d1210bc0d28f34803b00fc795803b1c4200447448e6501fe0194014801d1e4e012c2dc85b70b6a02443f087db105a21bc1de8049076e01340928f3b00da3b04102814f01ee1dfc778403f8052109c79a80111d1200a421581a31c8d00ee0088e891cca03fc00e8f2700520fb409d8e0d01e600ecb4d890510f602ec349811700ce200c79d886d00923cac2fa803f316d00ee01485ab007501261eb804880cf00a400e8f27248a098c0798e6500223a2470683a11dba019c411880912ca0c2c78a81510661019e73285b90b66075cb088ef1136a3c5201fc0f3072642bc214842104de16ea01cc029002200e4744403b809a3b0201cc4ab095a3cd42138f2a805300a401f8ec080530044744804b027616e42db80291d4e041c01d8e210072024c3ec88032b32399201dce65003a3c9c0338f3107de0cdc07780111d1200a47538107009604ec2dc85b70076005c047806f094a025c79a84af1e5617d405f8a9514e9025e00e8f2702e60fbc19b85970b5a1f04481406f80223a24025813b0b72041c01d85b7002e025c7238117100621b42da81991e6a10dc26540298052019c798801d1e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x6048c6406980d2088a102c06904090136034804c818701a406140f980d203e207ac06901e9009603480248bc701a441745db80d21a2a2e8c0690c610de603483788b9701a4728457780d215da068c06901a1084e034821285df01a4177430f80d20c3a26ec06909b904c603481308b9301a449945bf80d223ba2dec0691dcd16e603486de8b6f01a474645ab80d237c22d3c0692831169603494108b4701a45f4459780d2505a2c2c0691bf115fe03489da8afb01a44eb457b80d233422b5c0691965159e0348ca48abf01a45e6454f80d22de22a4c0691781150e0348b5e8a7f01a46d2453d80d234c2290c0691bbd146e0348db08a3301a467e451380d23732286c0691a1513ce0348dc2899b01a463444cb80d232fa263c06918a5130e0348de6897301a45c744b380d2337a257c0691a2d12ae0348d90893301a466d449580d22fca245c0691c1512260348bd6890f01a45fb448580d2366a23ac0691b5111a60348d3488c301a4701442980d23682213c06919ad10960348bee884301a46bc441f80d2382220dc06916c5103e0348d2c881701a46e8440980d23722202c06918110fd60348c7087db01a461c43df80d2311a1ecc0691ae10f5e0348bb287ab01a464a43d180d230aa1e4c06919dd0ef60348ada877701a459843b980d22d6a1dbc0690d350eae0348be086a70bdc01a423587121e1c3e987c10ef61e641a885a106a608d21d1d08b2196161c864405580d21a6402a8e8c846b1504009410d8f32121c424409980d234d458d870d183900be16582e102ea5b7404c80e7017e093c1668227071a08d4b2b9473005e043400c8214874308d42e74391829e01220a6c14d13f509d636986dd015106ee02e8aff03764b8457e41bb80d206ec584853315f106ee1c8827503760e84585439180d2017457f8af907222c140dd8b0b161214f41d78afc87430e8457d427592261f8c0348b09072209d458243a1872221e4582439180ba1f5457f41bb80ba1f1457f405d872206ec1d183a1160a4b8c02e8afc87470e8c1d08b048747150457e8391037601763ab856f2a0201721d0c7c307230e8457e854107422bf41c892e315f50e860348b090a622c2c1d08901299623dc2a7839115f62be40f1935b160a4ec4be68b02874301a4584837b15ee153c298939126d20e0c0aa939d15950e460348b0b16120e4458283a115fa14c4abc87d1160d0e86585854108025dcc0b4837b15ed0e460348b0b161262fc48987e3072214d457c41bb80d22c2457d81bb160a4e6c57e838f0f822c1a1c8c069161209d600d8274871f14c42aa871b0e7e13a445a9816837706ec9cd8afc83772bec2a68af900d22c24a1f87bf160d017602e8b0b07062b2a02ec7c50f822bfc5838069161214c438d981712161544bbd81bb15f501561c080f48083010402a857d00b90dd65ba8cf086db1ae4119404faa76011a025c04f009612e21acc5550aa2360a1a9c5692af90d2e1248831081209ca19bc86b1a990cc600290f90342403a0a0c73d028101a63e68068864b24a41e38c1486170fc498a430395223ef493441418c1205020ebc55f0aba075a175c71d0e3e3162080c36113ee19ac080409d813a17e2174c48300690a8e03a82a2858f33741b98d3280871e943d386ed0dde193c02183588557538c051849a84eb000c56f4133a72211c409986550fe1008e4c18023200d099635c935884730fdc1fa85b0841f063c0c28ffc800b063c00241af802e169a0c3d3050c56188c12e8324827b01a43eb40d994c2479406c901a81ef05bc202407b841e00d202ac055237101a607b807b00d203be1c0837b18e5021e132804680f701a41bd80ef01ee021c034807b17f231e438f9895309a2bdc3e58c7b08ba183c0e986a1089e1722077c38100d1021e00187cb2a8201a617480870f7a15ac03d9895309a15243e682eb00d237645a3826518a901a603d856b01de1ef404382e9312a6134175854900d2317447b82e706ca092c09e82391b2e27e4274815506b221444548e5f055504f662e82e725c606bc6de406981de0ba403d87bd312a61342a4872f0f8e01a409e860f0e3a113c35e92e3167a0ff42978f45073a525427284ff09f626645ab8ac1117a061a09ec0870f7a62540348af505d201ec30785b30ad6613417585490e5e2ccc39f84e9027a2524237984080d30ba403d80ef089e15ac3de8087312a613417587930a921cbc3e3824b04ca01a4b11839d04ea30ec12693f3189109d633f86bd25c6525462484ff09f60ff44cc83030cb101a6307872f0f2a21ac45d88e111f22b041638c65187611e4971875908be006403487ac84cb092c1b288e504ca22fc0aa883302fa02b413a42eb9636307469088e5117623e4b9a8c8485d31f2c04387bd01de15ac03d8d2f18d662543e6984d0a921c7c1738b5d0cca37846f998db04960d9417582e91b950bae6358b5d06ca092c17381af87fa14bc0d742e98e5e11ec4fc84a102aa0e741ac965b0b95021e3de80ef0f8e1f2c00198950f9a3784c26854919b20ba42ff932505d6022c04393970a5e143cbec8dca85d3000c3e587bd0ad6336446a86630cb61524c4a82e91a5d0bae2ff831b010608c44f18e2f11b90ba61c4838702fe55fc1599878847336f41268d9681df1ef4077984d1ac903be2b580ef0f7a33c2077c7bd01de) (q (ReplayFast.packedGroup 6 0x5ec069848b16c24b744838337015e37da0bdc03d28b21c04a7094ff0faa037c0dc817902ca0b3432e838d0742119a01ec17b0faa037c0dc88fd091619f40fe8dcf17ea00f43518d770a66170cc0b989f1212091c45c93550b5d05ee0bd859103fa373c3ea854b0916170ca1e8d76890b0b4c065899c88db15046b143e3836206d4039434d9cf20d3474043db87c60f6c59441b38a821492047c69714de21342a3945114ea023c1d481b3006a0594bca44478b9214cc29a8c3c882b1194c5841cb88fa11fc0e5807487bb23740a68b64872f31fc47b434b8d460d2a12ac0a902e907aea6a81eb2c5a0ea412a83b2862b38eca2141d383a621ac41f953b25b212d418a822f07ba394a139c6b700ae4e3201ec273007a14b40fe8415072e14bc2894415919e1f14048403d807a105424a43e78d7a04f201ec03d04e72ec41be8c92807b00f400180d300362404283939101221f1446792d102aa073c138837d196109c61fe97ee839f104c5c6417b8aca091a01ec03d0a8605ec40381cf16c215740f18b20839f150c35e87c50376233c298880b0b860b9400d977b0b1e091a0bdc03d15b2141c1bb8b1881bf158c09e403d807a0246558809117e902ce1b583650a7902562b1817a807b00f41bb83e6807b0254bbd803c812b025c640403d80ae00f421180d2807b015c1f382490d460aec3e288cf0d0210543c692dd0e460dacb998909121609c40088831117200f40e7834b11a209cc53486c7012a037c05983e10fee21c454d82470e925f541ac837d13aa32c43f6853109d61c4220ac37d09310f9e5c683e7050e104e02b84950f8a233c35e97d52ef62f2c12385310e9a170c001981709c20b9406943e786e62e32123c24719f60dcc6514247848e328ca7f83e68793015c2114247848e14fc72783c9165e4b449db877302aa360c1ac9443268a16a21e4c2470a7e034c96e89012722328c1be8bbf273a4ee40aa8d8306b214fc2988050848f0f2446787c51b4e091c9dc8d8308261f5447e44138a7e078c6a043c9977e233c3e283831b4d091ec1181d6841f51d4c50947283ff083c8b3820f0336403202bc7c500ad017687d87b5034a473a02bc74f00ae233c123871b03fe1c24283945900ba0f24c4f837d17890f261be8baa848f015c38484cb28b20df4244405d9952156ca1e8c8a80af015c209805d079207fc3aa874f0eae1c2420a84e9199e141ca2c8cb11d4a091c649441583fe155438494590eae1ed41af94f922ba062c0d091eb2ce6415a209c7092889103629a853119110f2600380570f86117202bc7b50e120d7c96b825f0cea19aca70875528b208643ab94f9288a1d3c38386f90f86015c0b783c9071a32b46f1850f08190f26384835f0df21c1c3ab874f29c21d5496b867504be1f0c0b080350cd60f24206c447093d015ea708161006a015c1e483890aea181ca76982b08d9015ea7080572972119a02bc38d11c6015a1e4c2b5036e503401c42478d1a1e420ffc70928b21d5c3b9870906be05a43aa82470e9e1d5c3e284ab1936233c6c58bb91af607fc29989670f863632123c3c90eaa1d3c3ab87390e1251143e1824703762cbc5958b2d081a5164568440d8c1219f4c07884703fe231c4b388f90b02390a123c74f0eae1c241238ca328b20f9e1be8bbe848f0f243e187550eae1c2438d840d1b32516496b835f1776091c0aa81690d460f9c6bf440d87921c6c3e187570e1210342098b8119421a8c15d860906be561c0b485311931104e1e487c3081a1d5c38492d706be091c0aa816908260df45de44138e361d5c34f88c1176e0f9e29883e70ee51036384945887b3241c19c97c887931d3c3ab87090a7e51141dd83c907da1c7c2e583d90f8610a21ecc7550eae12142b3874f0a7e1ce4304869f0d024dbcbb2963f0e5a15221e4c7570e1251141dd8755090a159c3a7853f29fe15243e188c108510ee605e84b6871f0e3c0778cf0871f0e3c3e28ce4871f0f243e08ced2ef61dcc9cd8ce30f860e3c67543138c720774ad1430d8cfe183cb2486fd2eae23e204ccd331a5e02646424021836206d401081b1055606d4c44815a860715446f04211850a084217ec14906c10afe2098415250104de15f914325064a347e39261026e2da2175cd551a9614c41ec428991fa0bac13785ab0b4a148426683d908121b2418182fd051109be186826f1ace627c6df430d9aaa627c6d6426f828e23f41378d5f1a961914294426f91fa1cfca77853512021bf49c88645289636da114cb37168214c41dc41a38a62068a082c40d1f810296384876d04dd02660018c1d08d219f435e8723013214b405185470a82605c6788d191a1a2424483837507fa21f445484171cbe5cd41ce84e510ba348204cc4690e4604146788099120e08a204cc33905f60b9404c84690e4620fc45483132e465cd40e68603014a3482114c22908d104162348723020a139472f88f30fc633c4114d44331ae34649708d0c820b33c4234872304523794420810484531d0419c84690e460c3449f8d210e66364c24e92eb1a1a11bc67f824d15122e2c68c410589360e74234867d0e821c8c5068de5031224244838901128e08a443e88a92722183c72f8d210e66364c68683fd0a663a7408284532e61179e16d89e28bcb0fdc0a88072863b156467542238342066c8784181863a) (ReplayFast.packedGroup 6 0xb6016842680a7089c103402d805a007c207402d8702107c3e28521085200b43e094ff11fa178c2668e5f11e24ee44438e93081100b61be8424803f0dcc22e401d82e2126a002c01d0da6014c00f802d07161dc4101800505b60b7c1df892d0e061f3a00ec01f003a1f440bb402d803e00743e881770faa1b4c1c587712cea007c00280530f86080c16d82d505be11e40ba81792dba1504bc385bb013e2084381859907ca136200fc00500a6080c23c801d05b60b7416f838b00aa007c3b886d30dc605d4bc3827d005a20843fe83ac80ab001416a838b124e05d2002c05307160b7c16e861700b20234029820308f20e2c16f82dd05aa007430b80590d0e015435681550f860b6c3e88089079e03cc23283bf082a508449498651c3625444968433124a15a405483f90e12503c30592d702ee085c1f88ecf02fe05ac0a1852d01fa07241d187ef00c63ac4002405981b204243568061003e15a426996750ee2005470d805881b302249fd408d811a0e1c58640558f860b5402a81fa80c31ab4084801f2cea1dc42218aa71dca01dc02cd4e107a5015616f838b0a8e179a029c2dd0fa2007402987c30a3a0b6c16a82df0716173c3dd96750dc60154a7085070a26272cae18e9f0ae2079406c812700c21c94198899f16b20f840ee40558f860b5434840538f86014c02a838b011a0e1ca7c815280ab06fc2a08547003a15c437382d507160b6c02a8b5080a702241c582db00a604ac367819080a71b8c373838705b6007404482df01e650841e781bf0a82151c16a838b038a34a40768b5903f603b406c80590286014c2a281dd86121764031822f05fd072605985b70bb62a5c35286a90b46203c22541c5837e15042a38570837f0b6c16f838b13c5007616d82dd05be0e2c1c386dd0dc61b4c2fb932506361c3c0e2801d0b7609d40ba4163a10a0a7c7eb414fa78a5aa43b940b38166053a08acb592bde0c2408a40b38166034a0a7c4dd01a504ee0df8e5481db03b43cb879b0d2103b60a789cb01d60e34017827301425b7409d80ed29c2058c0e0c1bb07020df456e41639a4a28fc99983490cd619d421e8161006a12a41e383990381053e0a796dd005e5f8c9ed9479071a02141458157012e1a443e195bf0c8251b429d8a7703163e34890882b225d055e8a2818b239d053eb6e802f28f263140408191080215049ae40df8d7a037a0a5c40308ca0b3a0a4c0a102125384254938e828f09e43d541378922120a091d78702e9043624787a0820b0f441ef852f098d040627c8e28816350140de8c5c814f515c60c404987160ab41c481b9027a00ac25f84fb029e06d403986ad009223d412286db0892130431684bb09ca138406882b106522374248849325da029c06a8690814f13d4061879b029501261c481b9027a06d41c585e10882184c1c8823d2baa012406880a702de0f72053c1230d2101261c585e1036a06e414c8049057a05bc091832c80930e0c10940339a1a14c4234403189c60c0c6e5402b805606e408295db036a1f44ae2402b836a053c0828073043606e4aed875d014e0e2c1c487d1005605bc2a08d6f1a521e0c01981010a3d00ae01580a703720414aed814f036a01cc08681471a520e2c3e8821b0eba0e240188049046200cc3dd80a703720414aed814f036a01cc0a38d2904361d741c58389016205b4692813703a208a2058c0b1065e0cfc18b9212816340f40cd9184806728bc74a8317146d00c601580a703720414aed810d0e521db43c18211006202c4444403188be11f40a4402b805659cc3ff402b820a06d40a780730372576c015810d07161ca41068dd704d61aec21e803108fe19d425082af269e557a015c1b5029e0414039838b005600cc067820904ae5db2019c1b9036a0414aed814f00e6043439480330416375c21f4033820a06e4aed8033021a1db43c181498eea10fa0a3c72905020a3ca248661062504360dc814f020a576c6b78389014e240c3b684630f061ca423d84a1071606d4039814703720414aed876d0a0e1f4439480a7021a000c28f4147aabe058c0ee81c8826f3f4492e927b22c2437c1a0929882474e740ab4105814e06e4285813d07d20fcc1fb80a703720e2c30981052eea15c464f4105836a053c079838b07ee0fcc21c83ef0116029c1c4816d02de3aa425b88890bfe07d496b84b5026e048c02387b3020a03bc64b4105857e0412091c0c106e60aa415f838e814f048c3e180a6824706e43e095da814f001c3cb81b907160e2404583f707e60fbc1f4850b293a23f4091816d02de222499285d5014e1ccc4528389037213941448d8d1b3210a46c08531028d029e44489cf1d6a13dc053814925ad029e1ab816b3186029c4978640824714941f783e909260fb402b812305f90fb6003826f87da11720a3c8fd0e36051c13789930df9149600383ef08ba22241af83ed86e60c721ddc3bb161e0d9c57243658a320eec1b283ec844348fc85d912f249a488c11083092781144e2a588e71a5113162ab97fc85632e445c284b91706155c26286a50a620ac2270cb8907022faa25ac5b709570e0407a433780f251ca196c32d0b6d0a8e06682e8851708d429398c283c30e24972417b859a093c34b983d051607840f380bb8a8e02f405d82a2807b1f5406f81b902f205840b2803d29fe5164a7087010e2a))) (q (ReplayFast.packedGroup 6 0x1f443e0832b29c21e6c3b787870f0a1dec11a838706a20e242d0812b05c61c540788131002604f49688171043904f600f8a3f01862c8c1db4131878a137a095c79b25ae060c2e9402580ae0092061c0c317b212245c28b6f15aa1a846d9867d0e8e277a061c1ef150226f40588bcf0abe2db45698bb70d4259fc1b5892a816302c4079967f0a6224dc182812a8163121c5c880c3178602c4b3f858e82571d1c5c041058a0e03cc028801f1d0a078c1f540f3870212e2028c0510aba152c47386ea80a301442528057003e121c4bb810517ea03cc2b98561179e53045da85c117d503ce5ec8551179e4b7c079410580ae014408297dd179d041602b85510fa62f62028c05700a22f0c2aa8bd9020a608c5e741058aba0412028c05130461312082c55b178503ce2438bf517b22fac5da867d0e361a7c304831481d3015c09e40818f361324a70836125ae0cac0b0870908b1015e02b94690a9603a430180f30f82020402b801f2faa5dec0e787c10f8a034409183c90209048e2448bc5177250fc5d54105820a1c6cc0b890711524d245c0972316d5041624a855f0a9209341eb40e980ae5f5407987c50102034419594e100ea0f240918161006a1f1407980e9020a5deca7c801f000e1f04040812b1d4a104c09884e9073e1222098c54916d62eec72783d9302d04aea2f82f30e6637b2091c10506560d8433a866325a2540c35b87c10f36051c0ba4105a9c20cac00f80070d6e03cc3e281e1036a272c082836106be198c33a870101e201bc400844125a22a042fa410581e606d44e586b729c20cac00f80070f8a05840b78035093602bc1d38801116d03ce00f939d28b21c0438a80f302de001c24e40f3a8b20cac07882f70e2a09649ca86b90f821e6c0798435086e10ec1cd8105013a048c1db8daf059a01141c6412386560ea407841058b9a0c2a079c32b28b21ae412c82b704ca0b1407882f70e2a53843e08077072a0f1c04e832507361734ae040f185ea0d4a06ccc8b195214cc26540c788e204aa062c4c7187a308c63f8c4a817305b41034081803e000c040832b0716007c00380b902fe05e49cb80f1288a182a05cc081018e058404083870716007c00394e1006a02e4a22806f074e03140a9977b29f102e604094e1006a031c0b8838705224f6c1c5801f000e02e474f87c10f8a378c65695c311c604a436c8ecf03ca036439984972b6e17cc1988eb1275a20243658ea102c503661488081195a031ca708075003e001c02b879b08be127c1ad83a902621edc13940c787164b440914081803e020415d80c701b20df40dd40e982c253840b2803500ae05ca06cd44525a205bc0039396818f031c06c80570f7219ac107838c81b3031c3cd838d09aa1c04a3a835e818f031c05b80810522015c0b2816129c200d40b9821903aa062c0c782951fc9031e3e08291003e272c04fc003130d02163bc84c88103027c040802703fe51d41c64081813e0a4402b879b2dba02041c2816502c251e435b9469086e10d4042808329c2018c01a83b100ea0ea4098835b08be125c0bf4081aef604b409780811c29027e148809f01d2272a04fc7c5003e001c03680c702ca05840b794e1272e126c01a92d7074e0e4c335921f00290276384809c811308fc3414063a99208b2030c447020901663cb836c80a31ebc0eb4031811203ca016c2430bc9007e02c801f2a8201440d7879b00c614440168061006204f4a828c6b013e128c6b9815f1b461c4c27e8c6105ee51cc3f49703064e2aca04fd299024215c2030c1af00a2018400f81af0fa623f42b98051037e550406c8907115220fc031802d0f1a31ac0a18df308ba027c6fe8d7312760b9472f831102be11dc1ed93e28287007caa080510a8e018c01687331ae6057ca728da280b355040288063005a14cc6b9405180c600b43e2805900a206bc00f80572ef651a425194f9032e450a028c01f005a1f0447e954d12024e440a187c500c61454bbd80511b1906be137851e832315641c740598a661444175401f803e00b4aa0806300b214cc6b98059005a018c29985110f8a0baa02cc191035e0c7401687c111fa1c6c031977b00b24e740aa83950cf21e840e2c9012722053a02cd77b0f8223f4016871b00c60164a1e81c480b301645de41c580b22eba0d7d5411a5e06bc6f081c50b7e4b920e2c02d2a8206fc0318c6b06d62d746b998d712024e44138815525a106feaa0802d0e46170ca828c6a835f5504697802d0322018c0d78da300c231ac391943d1ae50186aa08060835f00b4aa081b90a8e0644031983718d61c8c6b983fd31ae24049c892e90a2d064603185110a96050c01883fb09f2151c0dc80558b5e06bc02a414380c6156c2a887c52ef63632095c78d25ba5984480412784fe4cca06cc063005a29746b9409f91fa1ceca8f8cd8811b0ab41528dd50e25018e046939b00c5023604f808c80c7027c031808d811a04f2031c08d005a027c6d680631b0223f438d845d003e341c02b8423188628ec47987e32a21027e97087c5013d023606c8507011904260b481b281b31f0428f40a9878e1802053c54b014d027eaa08dca811b11741c087c11b95018e633845d2a26319c03196911791018e63380632ef6372a031c37f08b90186a7f8bf100b30df422e405589b610ac56b402d805a5dec20f8381084d) (q (ReplayFast.packedGroup 6 0x15ecc05867f0b6a182448b88c711722994bd1985f0d8a0a4c226981e84cb608c080860904c9040608083810ad50996c1184f30202180c04782ee8283015c022848b08421c7c33f826508c212cc19c936f02825d9424382b903ee014a132c057008a122c04e8057084219fc38f98230816165c42682530f3612cc3a0833904ca5c8c47988f10d66530423a84712cc2264432885852c7e1a5c9ab82b930ee0562132c0570c06183c0478584808b011404ec05707cd011602b884d288a0cac0dc824101560b340ef828b0cba58cc1c68265013a0112120cb0118160df45bd408f8e6657ec047410387ea0e0420240bb81761c6c38f83d0817702ec081838117f5040e12080bb06720f54644855d02060afc02342418176090405d81010c1e0afc162c381008d0afe05d828b1d1509061c08c8882031a842ae83068177015c1298213185a10842e8867d192e1d0419c81011aca05ec34b9445176a0bd4351936f011e35b430186272c7e02ecbdb410180ae30b42108c9706721d0433e8d510ba2084c29685970b66183c4a2824108e20e74a2281010ee50af64868d7c856f631c0bc42b19a4a4a9c47b407b89a20f1c03d42af8de60aba032c065228a068482242afacd243ea0d3c1a50326069c7f042a9898615442054195a26646040ca9036853f063c0c58fe281ff03fc256858112c50a761ce8e74851f180c144422782ca03c2100c277000a0cd43b282272665013e02781ba803f06fc065812b000a0e340ea82010362007a100c2cd071a0804a9b428b8d2e0e520a3c13d273a0e54a2c832b02c2051c04e4243ac6e6124c2f42278c06090a0a5c24f14fa089ca9b4053849e014a012c6bd0049014635e805080af1af402b401f8296007a002c005003d026635e809885131ff400f42818772007a13fc2cf003d09f635e837484f31af41854187830e007a13bc277003d07a60f4801e81bb037400f40318062007a13ac6bd0b8509ce9cf801e84e3597400f411b8236007a000c001003d09be30d801e84cb1af459c42578d7a14e2122d865003d090e21c801e847f4bd400f423d8be2007a11dc4b7003d08c62ef801e845f389c00f422d8f3e007a114c771003d0876687801e84331aac00f4217993e007a108c6bd0b79082e35e8de284131af465642058d7a5a4a101c959003d016e35e805a83ff0f0c00f410f821e007a0fac6bd1b8d07bebe6801e83cb0a7400f41ddb072007a0ebc523003d0756ba2801e839f219400f41c98d7a4c3a0dfd34b003d06be31a801e83071f4400f417d8dc2007a0b1c6dd003d054e36d801e828f1b5400f41438d9a007a09ec6af003d04de356801e82571a4c00f41218d1e007a083c46b003d0416232801e81d31f0c00f40d58d7a18fa069c7d5003d034635e83b681871ba400f40498e361c8c06940178f86015a004c0a506561e6c004801725a20d7c1b082f70cc619ac02480051bc614ac09480b680930e34c159473019e02da00bd4e1065602940b08035002e03a42a38b55014a005c02b8051003e055400485070092030c4fa83ab178e078c5d640c3892a2f2c5ef8c7f176101262438bcf176a31fc5f14017a9c20cac0b0803502aa002403a8507014a1f0c002838d0faa005c96b820f0e1203540988513040a03440378e370752030c02440d5b05606dc2e7823b2ea619cca70832b02c20ba200bc009000a1f541c687c329c20cac0b0803500ea141c052879b0cc619ac33a825306b6005ca0681510a1e03542488493097a0ec206ac32b0f36051c0bf4017a9c2094c19581610cea00d400b94e104a628fc195816109da00d40aa817101aa041c08284830ae1041e2418512820b34941de8ad3072e2b3a06ac52d29c2094c195816109da0d6c01a80750f36125c1c983a708be03542b8851301da15e206ac739066a05543ac947509b6152c02480c317ea2b745f1989117d5030e07995190dd501262a78b7b16da59fca8b401780ea05fc00995df2dba49140988599002d002628380a5065653840dc81b5036203a43e1800902aa05840b7816d006a2d5406a81f30712012406195df09360e4c1d380d100e60534316854f16f62dbc5b68b73091e155c5a140c38712538406a803516aa07cc015866b29c201b4510988501a20f72024c1b901d21f0c19581b5019e141ca7092d700da1c043849397134a00ac6b0972b04320122004d2d106c202940dc80e9065653841af82f709da002433586630f8606d41c585070f36030c2b885130b7634940e040c3836a5384195835f0e1201b4078807502624b4409b832b017e05f2052c32b29c21e6c3e087d1003e1f4c09580a50362141c39480750b4202c4968835f06c20b8c38480f10cc6041c06140b18e5205bc090802b08cd0296283838d0fa61f44028801f0f82538405894452b865384195835f02c200d496b866302aa51143cd87290e2601d42b880c308be02942968301027902c61c682b90fa61f44028801f0f820caca70879b0e020b8c384871501e23a7c08295c31bc632b42d081070ae2030c07681fb0cb6198409d8b23028602c45e741438cb65de459189ef08925672083c4fd02610416380838d0fa61f443e094e105b20b5c083845b08e624d4082413d8a9e2dec5bf8b6c820b007c082970317b22dec5da94f1089e003a083d4f9020e054c38487010f161774037412b8fa6) (ReplayFast.packedGroup 6 0x4e7416882cd28b20bdc38a87090e0253841c382d307160014080816500b60a9c078839500ee02a401b8045085a1e2a022c00d273a516438a816501e20e54a7082f7000a1c0400b80df134a01dc166826b07360ea42dc4037800a0e2c1c38017006e1f4c11c81c8806f0f9c3c1821113620e6a00cc00d28b21c24380939d070e001412c80170f36006404a803707ce1e2c0228e8f02ca0f140784045a73a096400c94e128b2134c11394590e2a011403d86610b9a0e6a03dc2cd28b21c04a7f8a80808b0b3400280d1072900de00682cd0716151c50c4019a71e554a006c00d0fa600742a394e104b206e4574819e801b0064a2c82e329c24e7400694ff04b2005c0b48037030601141c68055041e28fc3c395630a26004c29681711a4a06ec1c0808f19aa2cf45a387230b1e006a022d459036a06c432e804500e60f0496540458cba538412c94590e121c04106883d010200aa01bd4e128b20bdc9ce8165006a05a400c800d29fe096400b801d006e05b40b7865d2d0601140458de9046e0f9c09e810f007a0e5424081530a26027415840458cba516400b92cb07ce051a01bd4e128b20bdc9ce8165006a53fc12c80170f360e34044817707ce0ffc240865d047a01ec138401984b24e74a70945905ee006424286bb1c2600dc38a899d086e10d401a839b008a1aec044835102b6076a022d39d0d76384ca70801901620e3200cc0190a964e740aa945905ee1c5438494e1001a53fc12c80170f360074024816902ca15c44ce843708760a8c0f181e503be06a4022816f09be13941c480af007a04340a6890b2aa2031201ec2130702103406c40198a8e1f4c2cd801d090a278a006c03d001a4e7406980190a8e07940bf4019a9fe1f4c00c400d83fa005c01e93b9273a01540df81d702064e3c2b8800d04b20224a7f945902ae529c1c38cf6820707f401e81df0901003600b93b90ae200f49ce938f00aa075ca7f810329c20e34ae1800c83fb4e7402a81e4801b468c17c818b0019067e0cf838c83cb026c12c80bf2f0e55fc04194e1125d077e0ef94e1273a05840b2803509060f141ca94590e1209643cd81e502fe1244068892d000a09cc01d822883cb0ea424141e38bae313a0edc0352f5a085201ed3b9071653fc00b81b9273a05bc0b6865d040e5a0c1c481db07020fd401e814c83b710142b584cb029a14bc1ea41d78b4e0aa20dfc1bb0702106a079c0f309660df424341a7846a0e320cfc089125d058e9ed810081e70e0c079415f83ae10d40df41419a020e3c0af8cf4825f44cc0cb9180824b033402f825b02c60aca08dcc8b1936516c6544117aef604543e288cf06b2045c29882470cfa015c0018049017250f448093910a2a05741c7411780ae34241b98cb0822b126402b83730a7904060d382bc81bb47ac0c5915c81771cec3a08c84817301243d040ab87120b8204ed2c32e9210f204ac7010991023e1c08b328017002c08b40858a3603a402b80031a020d9c61e4023833e008a02ac01d00c2021402a8787071a094cb39816d2666081a02ac061010a0074a828055017259ca02ac05500ae018404280a1003a094ca22838d0e121c54078834f041e04c403181710025021616693da80c30074a70806102ca02c2030c06100aa015ca2282f70e2a1c24a70801d02ca05a401a806902621e1c2808503074901a669485710579018602a8057288a0bdca7080ab003a1e6c9c78129010a1fa4a47806102ca05a401a8a1509060ea41024061a71e5384998832b05ee0f1401a405583060072022cf413142536200ed4c9002e094c00c823b000a04ac426879b008a04dc118811b03ca0ffc00e98770459011600c80d3109a4f4c283879b04a60064140812b008a037411d8203000a04dc08d81db043205b40b885cf00e62c341378ad7022a0182022c12b072900f629681fd0425006628380690092011402b8095007a006465a818d0e820b9402a98170426023c4788843013a361c092837d06662f3c0fb82cd0cb9027602b8cb5298215946e2848126de2f3a047c057196a5c8cb9a8603011e36f202ac057196a241c45497351b7a0a2c6024019813a05540348049008a015c04a803d025e006405d801b120e240445493910a2a040200cc57300ae635c299989f15122424483890108de21f44549391083a4f141a1854b00aa006465397232e6a180c0478d9680ab06e46ce84f90a8e0152097c0570426006c4848907120221f445493910a2a0404544841d278a266c237854b0a260d0c00c8dda8203325c3b983392e465e7c337409d80ae61441f3403d80ae00f41f3409580d219f43508095276e4b440aa8381192632c42ae85330fcd025604a873b0d4201a41c09445276e4b44a70832b0e020274644828b059a011c103830d02e21394233409da5a205549db86a100d219f42ae87e703c602ea04ac0691d164edc1d786ea80d301a424c8381028101a60a0809d3046011438f80690202050404e860f0c060e04097406984ca0504022871f013a608c426835504c601a419e833b06720f5404a86030c1e04be0478046812b1574c0589151152245c45c86a10e760ff433f81b90afe15f4c2f86c50ec6113422987eb0486518c42c94c1051a0a441b7812f02aa0254b6e834c84cb011438f81410d420274c11826304ca01a419e833b067215741ea857d0afe)))) (q (q (ReplayFast.packedGroup 6 0xed201bc00f00c600dc01e950102ae064c02e403d801e018c01b8b59030202843e0809f019d00debbd800f271e00ba007c081000e1f042b6811700c60e241c580570006020c021842f086e0214044806f2f8200dcc61816d02de0d5c035820717da25e45ce81f3001e4a4494b9147251203942c08118801f1b04007859e806f04bc01b8761007901be0448043010a033404084370106001c3e0838b01aa09e4b06840700ea126c037816f022502260218085019a0204217808300c61f043da856f0ada045c2a581b900ae1e5c3998017004a00fc2ac871b181a113c1b98054810b0204021842f0106018c3e0856f0ada045c2a581b92ce6303400b844f010d010e04180030102018c3e087b50ade15b41c481b90085020e040856f2a0d0206246806300ca019cb39816f2a02001caef406380064e6c3d78057008a018c3e0811680f714d400b40638f8a5dec02b806301020d9c03d85550aa230ba03dc75d0cfa020c03d8c2e810714c40ae81c50171020602b819080f70d8c00b4063802e018c03d836719ea156c680407b9862156c61e406380c60d9c4cb406399ea50fc680405986ca0eec1b58369181d010e031838b036a06c42b881170d6e015c771854b00da39ec04184f109de010c148968f1b0a0ab402c86751a5601ec042889b04ae178203dc16d02d6035c5f680fd00d6387c3f7909b28c5010e036808309d2025c07c8c7500863262031c38b0ae2015c036807b06ae19a47598db900c501ee001838b0ae2045c35b80570a9601b4040808300f615da041d14103424102040c003071615c408b86b700ae3b8c2a5808100f615dc00881950ebe020c02a408780ae048c0128377028101ee02b9535002e048c012807b287e0ddc6804085832a1d8411190468103000c1c5806d02de05b4bc4849b010217140e881f101160eb2040c0030aee004475980631c2605ac01f871901062724040408386e6340467a8b131826031c2574081980231e404381ba80c7025c752401d80da15c435b87c1022e015c05b8357003a0abc2a58063010a015c00b8123004a50fc03dc37719e9018e03685710d6e1f0408b8057016e0d5c00e81550eee152c27480630c96005c29a802480c7015c2968017004a53bc4809391029e009e5db837719e5007615780b70eee015c0fc80030aee007427483bb00c6009c2c1829f0c9609b40b8818b031e3d9a013c0b70eee01ec0138e13248a282203dc387126a0cc43b0843080c7018c392406d800e018403685950ae101b6015806d00ef0404b9682ca80db1eec015800700da03ac1709479085a0b441f380df02fe141428480c880db00ac003806d02a21e1c1f380df05c21414050817f2dba039c4db814b017d01b6015838c80c7113c00b406180c2018c216802b034d018e970800702121a42030c00725c20f9a02dd2e11a11015608d84ca80a31544021c15d0a6206640214045804a11a41b984b2804b4e6c012850d06e615aa012d77b004a14641b98566804b005c3e280250f8204541268373095d0096265824d0f82126200bc02507aa01140128421002e0dcc1c74025801201443e2802480a300240128009071e4e6c02a977b01d21dcc02d87c10f1a045c02882750e7e0b9c08f81331201016e33e855b02ba14c4b5488a30006242c3e080b880ab5dec9cd8d47071e1dcc07487c1022e3224274867d06ba000c61040518006308a022c00901dd00f68c78197228d00de8c58197228100961c780ef18650066338866711fe110200ac0050185003606d81308013002400680152a060d7c17b8019000a0e340c1982b28e6272c05b401980120054968950306be0bdc00680170031007651f95c30719006607981c104820dac13d812928e6016a00ad4e1001200740068017002a21540fd96dd28f25f8c9ed80f301060e3403181c1003200941f3824103da1e1c1b58269162a062c2c3913e8033005c00680f3030660ac048871b006e23cc3f194ef003100de100873908450056004801d001a00549fd9475071a01841058004802b005c00680f329c2002400e82af006e07041b58241266605a4034825f02c24ccc335801d002e00d41e28015094e0f9c13b4037803a0152004c01d001a005c03680f303c20cac1208c7d001201540b4816f03820dac01e81d880130034195835f06c21c24078800902e66212004c017001a03cc0f0824125a207041b5832b18fa0e2c14c8008803b06e40698037001a00bc02285b12fc61f4c080801d00ed011601b802f001a01ec0b1838d006e0404006802f02c6034c02294e101da5dbc0c981a500a243d414a868480f700dc457802e808b034c0228037001a005c3e98389070e0074017807b28ea040203dc02f25c203b4bf18193034a01443598283029243dc15d81c6808b06e43e9801d01a600dc006838d0416082402280810e1201ec1b0807702c5020606987d3003a0034104820b006e0d7c96b807b0eb255140b1407b8cea19ac09d85fa808b00341c694e11d3d00de3e9801d0b2a034c2b181b9001a005c07981c1008a09041b58179003a003401b82af00ef51d49fd805b84160e32022c5630b2a049a01bc00d28f2049c4c340199d162ed41be8c96801b4ee401b8019001a0b44a2c87150e121c041c382d30716001400b80450a8e16549cb404587ce15c422d84731362137a01bc019001a) (q (ReplayFast.packedGroup 6 0x256075807501aa5344068408d830210bc1a6406d813200ec004801b0016000c075805100da00cc0218699006e02fa028cc67008613f43a98051125a318421b808c80a3010c00d80090016000c0758033013200ec0288a9d0c0619f415b97030a5a005c1ce87a7089e242443e88b9082e194c361408d8086006c004800b000603ac01980990076014454e86030cfa0e3415782b9056e14b400b87a726c6255a028c04309fa1d4c1a78785070e0254028953f011902566309475005d014621b892d28ea5ee2019c0330012006c005800301d606e401d8389036a06c40218729153a13f423c8603093e0e740ad8b290c7223dc03781a33006018a019c0090036002c00180eb037200ec1c4838b035219f4021802b006e029c05f924d24c64a540288033023221fa028c22b028a06e401d801b0016010c3ae805106e6025403c80e901ce139c161933c80d302fc03498c3005d02c6225837301bd012e005844b01b20dc406f401b8006012c633801a80ff0a1c9f280968037026401d8017089e01fc058801b12161f944809391121221f4004867d01c21544c4b899b0b1a02b40aa81a902e90386005807180e202a2058c00b0012048a025c04b001602c400480d48163012c00583730161012e025807f80f6047a025c04b094a19f40058043013200ec01b87a112024e449648009002e512c08d807186e6023a02ec07f0151012e021800b0e46000c252804b006e0272025c11f0e42000c391800b002e018434b86ed0cfa153495f844f2896237c71a88a1015a21f4a7e8e9d016a0e74351964b2d15002e350805d023e02ec03880fd04c601ec093800b0e8a62fc2a98305122e245448c86ed000622e444587e50096262c00b844f143a58dcc30858901c22ffc27584e706fe0c7a005c12700e2002c02e8003185d049e08f80bb00f601c4005805d0e460c1455e40fd80e2002c05d867d023e0174350800906f633cc00185db0b263042038c127001703c4094812f0176047c2ab80170a6a113c0d588b92c6e180ca9f80430ea612943ae872909fa11e454e8351069e0e2404680cb00e20f3c1df937709be10bca3994750b4203f400597171cdd04be05d811f0086002402e82b9059a0e1c0018a9d0bb6180c00b8535082104a605d811f002e14d435080430aae06acc0188b90a6e069a078c38301e1049e01b804280bb002402e8378823f010c088c7d3007502663e9804280ff023c1b8809680b7020c15d80b48087010c022807f0012005c1d7809900b60dec03f409980fe01140888099023e010c1bd8017001204a4c0b817b0d42049c48b9757058904a600489012592049a04cc0030131049e1c081293015026608f8045008601fc093812f12261f8c6f28009013104be004838130160dec094c55d25c231da093c0090dca01fa08fc2750089044603f83830221026604c8016822301fc078c00906f60a1a04cc3af25c2176a03fc0030012048c0948177023e00240218045037203c4166809906ce158c03f814b074257dc13d92e131865e2408894e881e300240788043008a01240934129823e00240788043008a01240dc97f7024f03ac6f2890125f204a409381028253002404c412786e6092ca9792e1011d048e042837301c5047e004809906aa042a022c0bb0012011205dc00906f102ce02c84e90165001e00380ba81e7001c0794069800e01a208dc00703e90466003827c8133001c04c40a7800e029a08bc007036500ce00380328043001c0104115800e0b1a089c0070555043e003818c809b001c02640c1800e0302085c0070d2104260038454820f001c5a74103800e309a009c007002503fe00389a081f3001c56240f1800e0bb2051c007014503be003883881d7001c2db40e9800e29c2073c00714d903960038b1a81c7001c60540df800e334a06cc00717d5035e003897a81ab001c67f40d1800e30ea063c0071bed03160038d328187001c6e740bf800e15c205ac00716f502c60038ca6815f001c64240a9800e343204fc007141902760038c48812f001c5e74095800e361a048c0071b89023e0038cb48117001c2594089800e11a2043c00718c902160038c1c8107001c57a4081800e2b7203cc007167901d60038b3280e7001c5ab406f800e3482035c00717c5018e0038dbc80c3001c62e405d875e005a02bcc67006d00d6001812106421ccc144822f064601e40a183a90e1e0bc401a810b04a900c6018807280ab000c002831b071a06c40da81e88087001c1f3403d94ca005a01dc007001212c201bc06108d9009e0e6828e804b14d4c6494ee803b0414083825c800f001c074400fabbe364c01f400b9aa64782003c0370ade015c031800f000e1f142b6800b271e007401b856f00ae018c00780070f8a15b43e081170a9605d412880ad002e0094966890910fa00ec043867f09d2113cc4b80268077018c3e080370ada045c02b801d001e15bc0bc87c5000e094401280170e3614b400582670a9607e4187855906e60154966890125f213a4227805110fe30bcc748b26803b018c003800f006e15bc02b87c50ada002cc6281752dba5ee40078797059a36bc01d838c8017007413d842f086e630c07e8139007a43ec835913f2282038c2c3800a807b062c84591c9238e472c99680ff095a473405a93e302e2200c404844f08ae3e5c43687f92ea2) (ReplayFast.packedGroup 6 0x2e0018007001a3b8c0af80090215001e004800700160044085800302560014029824f263e007a008c00300160024003812b001a060c1c49657020202ac0db982b28f20044009400b800600140058015003a0e3200ac00d00560052005c0030012001c0958005033a0054001800d0306001401582b500ee0e3400580ce802b000c0048007001a099c0958005033a00ec0538113002a3a8c1e6838d074e0f8a00ac003025600341c481010156004c076801182e253f2005c0030256077413f81873079001e0018005000e0e340069507001600ac01d80a70fea615c01b810700ce0cbc09f80110a5a005c00a82fb06360154089811d039a26a4993839d1012133c10d8221107623dc164836900350056001800d03060164024943d0bb500464b980228017000c0028007071a0034015950702de002c0329397264a0042005c00301ee05bc006802b000a0284001849b2bbe1beca2b803f0dfe1ccc40b8c3f0bea085a003c003001a060c00283890016001c15a85ad02a200b41608445042d001e0018007001a0e2401d9657003a029c001800d030600ec0ab80b301b9002eb2b8100800f000c1c4803b050a04dc00384d72b3a00ca003c38900761a6400a800b000e030407a400b801a029c01d400780060d1400283890076010434c800d002614b419a80070196595c12e802f00161504034835711d1001e001800d030600ec07c80f301fe0da438d8007050e549414d8907120222a49648e110f62035200ac2fb002312ac075400d98ce002400b8003001a04ac00c8011030600ec01080a9018653bc483883f002a017404e810f0f4660f200ac0030306006401080c300760044006807b025600140f58063004a093cc1e8015039a32f404840258006008400c8005001a060c0f580630256530c008803b018653bc4809391011e01ec03f986f2fa60242010c00300320044344803b001a01ec0c1800500424f94451890b017207ac0214021800600ec00c8011001a01ec0c180c529de242445d887d0216000c0958011000a04f4a7e983d015a02f40e68d15005211240379869039d003600b8019007601c42a8800c8037000c0c1803b035a1144012400d8032006c03880032afe00640818109002200ec29a8183257e068c45688f3018a02bca77890712024e4446c8ab90dea11dc0aa8185004a162c22884e5019a00840ba83891c5e4c941e6870905e20032010c003107e004438d809f01d602140e981892e46009c037401b800600640848005043a0a9409e968f0466036c11f8675055a040c0088689007614d40c1801b0172045448488bb0246008401880b12ff201bc1b980468063000c1e5953f02fa0912010c0030e6607bc9be401b8e6e006c02a937d07121d6418c803480371cdcac293270e120c6c19b859d071202da00cc003000a00f402280f100320c6c00d8055052d006e001803d0012006499282f10e121c3c2fb831b008a03c40c180052afe630c0ba81b1036a536401081e9264e29f402f804d085e116200cc00301760024022803d002e03c401d85350e6e11e42ab8389068a0d1c025801902ea0d5cbc4801b0142087c1d99585019607a200dc003068e0d141c48005026e007407d825d006213ec1df89290035006600183890e6e55fc0b882cb016e135400e801880970adc55b817f0192192a022c0f1000600f4095824f307a005498281dc807b000c05d803b030601240788045025601eca7e983d002e02b405e9443121221f40ea80298006005c39981e7006213fc014839d075256e401e8418808b000c05d81830092002401d8557008a005ca21890125924ec41bd81ef089501160018009017600ec2ab8183091e0114298837b01722424480838111764b245fc85c72f76013a022c38106f631da021c003030600ecc5a94ef018d00f6224827e804b009437280c4806f02ec0084029893e028c24d401b800608b4089401580060a04002812b298607fc12e93250bee1c3c0ac4011811600241b980888017000c0908137020a06bc00a4003808a002c00d8011000600dc01e86a30096026401d8531021a242445c802911ee0aecc3080168053014400d800b007a004400180370096026401d80572e6614c40868909118e00a4021879b03760b94b92858f00e601d435982250e25014602b803d2e66014202bc0110016000c01b804b013200ec298801b021a24049c88909106a00f435180290086016c04180612b0e09243018605010e1d44b9f953f03ee0344150819b2d55012e390872300c100f602181110016006c0148081000600dc035967f016a035c02180110a62043403e80a5050d00de004800b005200dc04980ae806f004401b8533002d00de001800b005200dc39180ef01c500de005867d0052000c00d80eb00861ea4484887d01f200f402587d30006010c312801b007600dcb418df4807b1a7c2da80110cfa092c01e403780860044319829d002d0046021801100ae00da028c0290036002c040837701c900de014800b00b9004601b80110052006c3c6800b0006141c04b8079013a0aec0de89090696005a01bc01b0016000c283807906d60272019c10107a60b2a014c0510066002400d800b000603ac33e8043002e026401d8535089e1e9c480890b27224be43f2806d005204b40468155133602542aa858d006e027405498e900f1))) (q (ReplayFast.packedGroup 2 0x2fa000c007001a02fc08b8003001a001c002838d02de005c09b8ee300020494005802b001200ec0078733026a00dc29a814d024603041bd8bf88003000c005800d000a0e3401581b5000e02fc20080091dc600440b7947902ce003c24d87330bea09140be810500020f8c0e18260802300340038939017d) (q (ReplayFast.packedGroup 1 0x586c05f400580060034002838d0012000c39b800d0306004c0bc817f056a00e404d8ab70396182a000c003000e00340c18001071206dc00980098a82) (ReplayFast.packedGroup 0 0x180d3001a001c00080050056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39315 : (runProg 6 (evenMask 217) (s39315,get4 s39315 0) p39315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h64 h74 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39315 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,Z6925,(R u1 Z5 1)⟩,⟨Z938,Z4410,Z7510,Z938⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5320 u91 91),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2665,Z5867,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z168 68),Z3690,(R Z7066 u74 74),(R u68 Z168 68)⟩,⟨Z1118,Z4664,(R Z7742 u94 94),Z1118⟩,⟨(R u121 Z2121 121),(R Z5428 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2757 53),Z6178,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3873,Z7196,(R u1 Z392 1)⟩,⟨Z1293,(R Z5096 u91 91),Z1293,Z1293⟩,⟨Z2276,Z5559,Z2276,Z2276⟩,⟨(R u121 Z2934 121),(R Z6453 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4258,(R Z7343 u94 94),(R u15 Z706 15)⟩,⟨(R u31 (R u15 Z1572 15) 31),(R Z5213 u91 91),(R u31 (R u15 Z1572 15) 31),(R u31 (R u15 Z1572 15) 31)⟩,⟨Z2465,Z5792,Z2465,Z2465⟩,⟨Z3094,(R Z6746 u74 74),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3491,Z6957,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4494 u102 102),Z7574,(R u4 Z978 4)⟩,⟨(R u103 Z2004 103),(R Z5355 u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2691,(R Z5989 u94 94),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z212 65),Z3738,(R Z7091 u74 74),(R u65 Z212 65)⟩,⟨Z1152,Z4694,Z7803,Z1152⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5477 u91 91),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u53 Z2808 53),Z6242,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z500 15),Z3943,Z7224,(R u15 Z500 15)⟩,⟨(R Z1338 u74 74),(R Z5135 u102 102),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2336,Z5576,Z2336,Z2336⟩,⟨(R u57 Z2951 57),Z6522,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),Z4302,Z7405,(R u31 (R u15 Z722 15) 31)⟩,⟨(R Z1734 u42 42),Z5232,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2493,Z5812,Z2493,Z2493⟩,⟨(R Z3179 u64 64),(R Z6796 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3570,(R Z6996 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4600,Z7641,(R u68 Z1015 68)⟩,⟨(R u103 Z2026 103),Z5392,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2714,Z6050,Z2714,Z2714⟩⟩,⟨⟨Z281,Z3784,(R Z7122 u74 74),Z281⟩,⟨Z1195,Z4726,Z1195,Z1195⟩,⟨Z2221,(R Z5493 u91 91),Z2221,Z2221⟩,⟨Z2878,(R Z6309 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z563 4),Z4174,(R Z7252 u94 94),(R u4 Z563 4)⟩,⟨(R Z1419 u32 32),Z5174,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5677 u102 102),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u57 Z3003 57),Z6606,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4345 u91 91),Z7439,(R u65 Z840 65)⟩,⟨(R u103 Z1797 103),Z5283,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5829,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z6840 u94 94),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3632,(R Z7037 u74 74),(R u4 Z147 4)⟩,⟨Z1070,Z4634,(R Z7693 u94 94),Z1070⟩,⟨(R Z2055 u39 39),Z5409,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2740 117),(R Z6122 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3828,(R Z7170 u74 74),(R u4 Z351 4)⟩,⟨Z1231,Z5074,Z1231,Z1231⟩,⟨Z2240,(R Z5523 u102 102),Z2240,Z2240⟩,⟨(R u128 Z2902 128),Z6370,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4226,Z7287,(R u78 Z631 78)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5191,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2428,(R Z5695 u102 102),Z2428,Z2428⟩,⟨Z3072,Z6692,Z3072,Z3072⟩⟩,⟨⟨Z897,(R Z4368 u91 91),Z7474,Z897⟩,⟨(R u4 Z1837 4),Z5301,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,Z5849,Z2611,Z2611⟩,⟨Z3325,Z6902,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z6930,(R u1 Z11 1)⟩,⟨Z944,Z4417,Z7520,Z944⟩,⟨Z1928,(R Z5325 u91 91),Z1928,Z1928⟩,⟨Z2671,Z5871,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z172 68),Z3718,(R Z7071 u74 74),(R u68 Z172 68)⟩,⟨Z1125,Z4670,(R Z7752 u94 94),Z1125⟩,⟨(R u121 Z2128 121),(R (R Z5446 u91 91) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2761 53),(R Z6193 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3877,Z7200,(R u65 Z424 65)⟩,⟨Z1300,(R Z5100 u91 91),Z1300,Z1300⟩,⟨(R u106 Z2281 106),Z5563,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2938 121),Z6462,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4280,(R Z7356 u94 94),(R u15 Z710 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5217 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2475 u64 64),Z5796,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3098,Z6753,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R Z6972 u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z4500 u102 102),Z7582,(R u4 Z986 4)⟩,⟨(R u103 Z2009 103),(R Z5360 u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2697,Z6006,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3756,(R Z7101 u74 74),(R u65 Z219 65)⟩,⟨Z1167,Z4704,Z7815,Z1167⟩,⟨Z2194,(R Z5481 u91 91),Z2194,Z2194⟩,⟨(R u53 Z2821 53),Z6262,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4134,Z7232,(R (R Z540 u79 79) u91 91)⟩,⟨(R u31 Z1346 31),Z5159,(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨Z2346,Z5580,Z2346,Z2346⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6538 u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z758,Z4310,Z7412,Z758⟩,⟨(R u106 Z1746 106),(R Z5250 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u128 Z2497 128),Z5816,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3183,Z6806,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3583,Z7014,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z4610,(R Z7647 u94 94),(R u53 Z1027 53)⟩,⟨Z2030,Z5396,Z2030,Z2030⟩,⟨Z2718,(R Z6062 u94 94),Z2718,Z2718⟩⟩,⟨⟨Z310,Z3793,(R (R Z7131 u74 74) u94 94),Z310⟩,⟨(R Z1207 u32 32),Z5057,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2225,(R Z5497 u91 91),Z2225,Z2225⟩,⟨(R Z2884 u64 64),Z6326,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4182,Z7266,(R u68 Z580 68)⟩,⟨(R u96 Z1433 96),Z5178,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z5681 u102 102),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u57 Z3013 57),Z6622,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4352 u91 91),(R Z7447 u94 94),(R u65 Z851 65)⟩,⟨Z1805,Z5288,Z1805,Z1805⟩,⟨Z2582,Z5833,Z2582,Z2582⟩,⟨(R u128 Z3304 128),(R Z6845 u94 94),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3639,(R Z7042 u74 74),(R u4 Z155 4)⟩,⟨Z1088,Z4642,Z7708,Z1088⟩,⟨(R u103 Z2065 103),Z5413,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2744 117),(R Z6138 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3835,Z7181,(R u68 Z365 68)⟩,⟨(R u57 Z1244 57),Z5081,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2248,(R Z5527 u102 102),Z2248,Z2248⟩,⟨Z2908,Z6390,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z635 78),Z4236,(R Z7297 u94 94),(R u78 Z635 78)⟩,⟨Z1509,(R Z5196 u102 102),Z1509,Z1509⟩,⟨(R u103 Z2438 103),(R Z5699 u102 102),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3076,Z6716,Z3076,Z3076⟩⟩,⟨⟨Z905,Z4388,Z7479,Z905⟩,⟨(R u68 Z1853 68),Z5305,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,Z5854,Z2635,Z2635⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R Z6936 u94 94),(R u1 Z15 1)⟩,⟨(R Z964 u91 91),(R Z4478 u102 102),(R Z7527 u94 94),(R Z964 u91 91)⟩,⟨Z1937,Z5332,Z1937,Z1937⟩,⟨Z2678,(R Z5958 u74 74),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z176 1),Z3726,(R Z7076 u74 74),(R u1 Z176 1)⟩,⟨Z1129,Z4676,(R Z7757 u94 94),Z1129⟩,⟨(R u106 Z2173 106),(R (R Z5450 u91 91) u102 102),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2781 117),Z6212,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3881,Z7213,(R u65 Z431 65)⟩,⟨Z1311,Z5107,Z1311,Z1311⟩,⟨Z2295,Z5567,Z2295,Z2295⟩,⟨(R u121 Z2942 121),Z6484,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4286,Z7377,(R u15 Z714 15)⟩,⟨Z1680,(R Z5221 u91 91),Z1680,Z1680⟩,⟨(R u128 Z2483 128),Z5800,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6767,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z6978,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4508 u102 102),Z7615,(R u68 Z999 68)⟩,⟨(R u103 Z2014 103),Z5383,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2701,Z6022,Z2701,Z2701⟩⟩,⟨⟨(R Z249 u14 14),Z3762,(R Z7110 u74 74),(R Z249 u14 14)⟩,⟨Z1178,Z4712,Z7834,Z1178⟩,⟨Z2210,(R Z5485 u91 91),Z2210,Z2210⟩,⟨(R u117 Z2843 117),Z6274,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,Z4158,Z7236,Z546⟩,⟨(R u31 Z1358 31),Z5163,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2351,Z5584,Z2351,Z2351⟩,⟨(R u121 Z2979 121),(R Z6549 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4322 u91 91) u102 102),(R Z7424 u94 94),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1773,(R Z5255 u102 102),Z1773,Z1773⟩,⟨Z2502,Z5821,Z2502,Z2502⟩,⟨(R Z3232 u64 64),Z6824,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,Z7024,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z4618,Z7667,(R u117 Z1056 117)⟩,⟨Z2045,Z5400,Z2045,Z2045⟩,⟨(R u53 Z2726 53),Z6082,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z334,Z3799,(R (R Z7135 u74 74) u94 94),Z334⟩,⟨(R u96 Z1213 96),Z5064,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2232,(R Z5501 u91 91),Z2232,Z2232⟩,⟨(R u128 Z2893 128),Z6338,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4190,Z7275,(R u68 Z592 68)⟩,⟨(R u96 Z1439 96),Z5182,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2405 15),(R Z5686 u102 102),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 Z3027 121),Z6654,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z879,(R Z4356 u91 91),(R Z7451 u94 94),Z879⟩,⟨(R u4 Z1822 4),Z5292,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,Z5837,Z2600,Z2600⟩,⟨(R u128 (R u96 Z3308 96) 128),Z6878,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,(R Z7047 u74 74),(R u68 Z160 68)⟩,⟨Z1098,Z4647,Z7718,Z1098⟩,⟨(R u57 Z2095 57),Z5417,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2749 117),(R Z6150 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3858,Z7186,(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5085,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,(R Z5531 u102 102),Z2261,Z2261⟩,⟨(R u57 Z2921 57),(R Z6409 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4244,Z7304,(R u78 Z687 78)⟩,⟨(R u31 Z1564 31),Z5202,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2450 u79 79),(R Z5703 u102 102),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3086,(R Z6721 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z914,Z4396,Z7484,Z914⟩,⟨(R u68 Z1860 68),Z5309,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,Z5858,Z2648,Z2648⟩,⟨Z3357,Z6911,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,Z6942,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z4486 u102 102),Z7561,(R Z969 u91 91)⟩,⟨Z1946,Z5336,Z1946,Z1946⟩,⟨Z2683,Z5974,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z202 65),Z3732,(R Z7084 u74 74),(R u65 Z202 65)⟩,⟨(R u31 Z1137 31),Z4684,(R Z7763 u94 94),(R u31 Z1137 31)⟩,⟨(R u106 Z2183 106),(R Z5473 u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u117 Z2788 117),Z6226,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3885,Z7220,(R Z464 u42 42)⟩,⟨Z1329,Z5112,Z1329,Z1329⟩,⟨Z2320,Z5571,Z2320,Z2320⟩,⟨Z2946,Z6502,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z718 15),Z4292,Z7399,(R u15 Z718 15)⟩,⟨(R u65 Z1700 65),Z5228,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2488 128),Z5807,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6785,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3547,Z6986,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4592,(R Z7633 u94 94),(R u68 Z1008 68)⟩,⟨(R u103 Z2022 103),Z5388,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2707,Z6040,Z2707,Z2707⟩⟩,⟨⟨(R u78 Z256 78),Z3778,(R Z7114 u74 74),(R u78 Z256 78)⟩,⟨Z1182,Z4719,Z7843,Z1182⟩,⟨Z2215,(R Z5489 u91 91),Z2215,Z2215⟩,⟨(R u117 Z2847 117),Z6294,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4168,Z7244,(R u4 Z555 4)⟩,⟨Z1398,Z5169,Z1398,Z1398⟩,⟨(R u106 Z2375 106),(R Z5673 u102 102),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z2999,(R Z6560 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4340 u91 91),Z7431,(R u96 (R u78 Z800 78) 96)⟩,⟨Z1789,Z5278,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5825,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3263 u95 95),Z6831,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3603,Z7029,(R u4 Z143 4)⟩,⟨(R u117 Z1064 117),Z4626,Z7679,(R u117 Z1064 117)⟩,⟨(R Z2051 u39 39),Z5404,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u53 Z2736 53),(R Z6102 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3806,(R Z7161 u74 74),(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),Z5070,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2236,(R Z5505 u91 91),Z2236,Z2236⟩,⟨Z2898,Z6354,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z612 15),Z4218,Z7281,(R u15 Z612 15)⟩,⟨Z1472,Z5187,Z1472,Z1472⟩,⟨Z2413,(R Z5691 u102 102),Z2413,Z2413⟩,⟨(R u121 Z3039 121),Z6666,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z888,(R Z4362 u91 91),Z7468,Z888⟩,⟨(R u4 Z1831 4),Z5297,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,Z5842,Z2607,Z2607⟩,⟨Z3317,(R Z6889 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R Z7053 u74 74),(R u68 Z164 68)⟩,⟨Z1105,Z4654,Z7724,Z1105⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5424 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2753,Z6170,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z379 68),Z3862,Z7191,(R u68 Z379 68)⟩,⟨(R Z1282 u91 91),(R (R Z5090 u91 91) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2269 106),Z5555,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2930 121),Z6430,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z4250,(R Z7333 u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u31 Z1568 31),Z5206,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2458,(R Z5707 u102 102),Z2458,Z2458⟩,⟨(R u128 Z3090 128),(R Z6734 u74 74),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z924,Z4403,Z7501,Z924⟩,⟨Z1871,(R Z5313 u91 91),Z1871,Z1871⟩,⟨Z2660,Z5862,Z2660,Z2660⟩,⟨Z3376,Z6915,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z6926,(R u1 Z8 1)⟩,⟨Z940,Z4412,(R Z7512 u94 94),Z940⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5321 u91 91),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2666,Z5868,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z169 68),Z3691,(R Z7068 u74 74),(R u68 Z169 68)⟩,⟨Z1121,Z4665,(R Z7744 u94 94),Z1121⟩,⟨(R u121 Z2123 121),(R Z5429 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2758 53),Z6182,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3874,Z7197,(R u1 Z395 1)⟩,⟨Z1294,(R Z5097 u91 91),Z1294,Z1294⟩,⟨Z2278,Z5560,Z2278,Z2278⟩,⟨(R u121 Z2935 121),(R Z6454 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4266 u102 102),Z7347,(R u15 Z707 15)⟩,⟨(R u31 (R u15 Z1573 15) 31),(R Z5214 u91 91),(R u31 (R u15 Z1573 15) 31),(R u31 (R u15 Z1573 15) 31)⟩,⟨Z2467,Z5793,Z2467,Z2467⟩,⟨(R u128 Z3095 128),Z6749,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3493,(R Z6961 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4496 u102 102),Z7575,(R u4 Z980 4)⟩,⟨(R u103 Z2005 103),(R Z5356 u102 102),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2693,(R Z5990 u94 94),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3739,(R Z7092 u74 74),(R u65 Z213 65)⟩,⟨Z1158,Z4699,Z7806,Z1158⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z5478 u91 91),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u53 Z2810 53),Z6246,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z506 15),Z3970,Z7225,(R u15 Z506 15)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5136 u102 102),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2342,Z5577,Z2342,Z2342⟩,⟨(R u57 Z2953 57),Z6524,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4304,Z7408,(R u15 Z723 15)⟩,⟨(R Z1736 u42 42),Z5233,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u128 Z2494 128),Z5813,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨(R Z3180 u64 64),Z6800,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3572,(R Z6997 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z4604,(R Z7644 u94 94),(R u68 Z1016 68)⟩,⟨(R u103 Z2027 103),Z5393,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2715,Z6054,Z2715,Z2715⟩⟩,⟨⟨(R u15 Z289 15),Z3786,(R Z7123 u74 74),(R u15 Z289 15)⟩,⟨Z1198,Z4728,Z1198,Z1198⟩,⟨Z2222,(R Z5494 u91 91),Z2222,Z2222⟩,⟨(R Z2880 u64 64),(R Z6310 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4175,(R Z7253 u94 94),(R u4 Z564 4)⟩,⟨(R Z1420 u32 32),Z5175,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u78 Z2384 78),(R Z5678 u102 102),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 Z3010 57),Z6610,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4346 u91 91),Z7441,(R u65 Z843 65)⟩,⟨Z1799,Z5284,Z1799,Z1799⟩,⟨Z2560,Z5830,Z2560,Z2560⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6842 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3633,(R Z7038 u74 74),(R u4 Z152 4)⟩,⟨Z1076,Z4636,(R Z7694 u94 94),Z1076⟩,⟨(R u103 Z2061 103),Z5410,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2741 117),(R Z6126 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3829,Z7173,(R u4 Z352 4)⟩,⟨Z1235,(R Z5076 u102 102),Z1235,Z1235⟩,⟨Z2241,(R Z5524 u102 102),Z2241,Z2241⟩,⟨(R u128 Z2903 128),Z6374,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z632 78),Z4228,Z7288,(R u78 Z632 78)⟩,⟨(R Z1498 u94 94),Z5192,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2429 103),(R Z5696 u102 102),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3073 u64 64),Z6702,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z899,(R Z4374 u102 102),Z7475,Z899⟩,⟨(R u4 Z1838 4),Z5302,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z5850,Z2613,Z2613⟩,⟨Z3331,Z6903,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z6933,(R u1 Z12 1)⟩,⟨Z947,Z4418,(R Z7523 u94 94),Z947⟩,⟨Z1931,(R Z5326 u91 91),Z1931,Z1931⟩,⟨Z2672,Z5872,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z173 68),Z3719,(R (R Z7072 u74 74) u94 94),(R u68 Z173 68)⟩,⟨(R Z1126 u94 94),Z4671,(R Z7754 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2163 106),(R (R Z5447 u91 91) u102 102),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2762 53),Z6202,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3878,Z7204,(R u65 Z427 65)⟩,⟨Z1302,(R Z5101 u91 91),Z1302,Z1302⟩,⟨(R u106 Z2282 106),Z5564,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2939 121),Z6466,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),Z4281,(R Z7357 u94 94),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5218 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2477 u64 64),Z5797,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3102,Z6758,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,Z6974,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z4502 u102 102),Z7584,(R u4 Z987 4)⟩,⟨(R u103 Z2010 103),(R Z5361 u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2698,Z6010,Z2698,Z2698⟩⟩,⟨⟨Z225,Z3758,(R Z7105 u74 74),Z225⟩,⟨Z1174,Z4706,Z7818,Z1174⟩,⟨Z2196,(R Z5482 u91 91),Z2196,Z2196⟩,⟨(R u117 Z2833 117),Z6266,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4142 u102 102),Z7233,(R Z543 u91 91)⟩,⟨(R u31 Z1347 31),Z5160,(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2347,Z5581,Z2347,Z2347⟩,⟨(R u121 Z2976 121),(R Z6541 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4312,Z7416,(R u15 Z765 15)⟩,⟨(R u106 Z1752 106),(R Z5251 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2498,Z5817,Z2498,Z2498⟩,⟨(R u128 Z3195 128),Z6818,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3585,Z7018,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z4612,(R Z7648 u94 94),(R u53 Z1032 53)⟩,⟨Z2041,Z5397,Z2041,Z2041⟩,⟨(R u53 Z2721 53),Z6070,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3794,(R (R Z7132 u74 74) u94 94),(R u103 Z317 103)⟩,⟨(R Z1208 u32 32),(R Z5058 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2226,(R Z5498 u91 91),Z2226,Z2226⟩,⟨(R Z2885 u64 64),Z6328,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4186,Z7269,(R u68 Z581 68)⟩,⟨Z1435,Z5179,Z1435,Z1435⟩,⟨Z2401,(R Z5683 u102 102),Z2401,Z2401⟩,⟨(R u57 Z3014 57),Z6630,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z859,(R Z4353 u91 91),(R Z7448 u94 94),Z859⟩,⟨(R u103 Z1808 103),Z5289,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2585,Z5834,Z2585,Z2585⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6846 u94 94),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3641,(R (R Z7043 u74 74) u94 94),(R u4 Z156 4)⟩,⟨Z1090,Z4644,Z7712,Z1090⟩,⟨(R u103 Z2066 103),Z5414,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2745 117),(R Z6142 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3837,Z7182,(R u68 Z366 68)⟩,⟨(R u57 Z1245 57),Z5082,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2249,(R Z5528 u102 102),Z2249,Z2249⟩,⟨(R u57 Z2914 57),Z6394,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4238,Z7300,(R Z651 u79 79)⟩,⟨Z1518,Z5199,Z1518,Z1518⟩,⟨Z2439,(R Z5700 u102 102),Z2439,Z2439⟩,⟨(R u128 Z3083 128),Z6717,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z908,Z4390,Z7480,Z908⟩,⟨(R u68 Z1854 68),Z5306,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z5855,Z2639,Z2639⟩,⟨Z3352,(R Z6907 u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,Z6939,(R u1 Z16 1)⟩,⟨Z966,(R Z4480 u102 102),(R Z7528 u94 94),Z966⟩,⟨Z1939,Z5333,Z1939,Z1939⟩,⟨Z2679,Z5962,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z180 1),Z3727,(R Z7077 u74 74),(R u1 Z180 1)⟩,⟨Z1130,Z4678,(R Z7759 u94 94),Z1130⟩,⟨(R u106 Z2174 106),(R (R Z5451 u91 91) u102 102),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2783 117),Z6214,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3882,Z7215,(R Z436 u74 74)⟩,⟨Z1312,Z5108,Z1312,Z1312⟩,⟨Z2316,Z5568,Z2316,Z2316⟩,⟨(R u121 Z2943 121),Z6486,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u31 (R u15 Z715 15) 31),Z4287,Z7383,(R u31 (R u15 Z715 15) 31)⟩,⟨(R u65 Z1689 65),(R Z5223 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z5801,Z2485,Z2485⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6779,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,Z6979,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4510 u102 102),Z7619,(R u68 Z1002 68)⟩,⟨(R u103 Z2016 103),Z5384,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2703,Z6034,Z2703,Z2703⟩⟩,⟨⟨(R Z250 u14 14),Z3763,(R Z7111 u74 74),(R Z250 u14 14)⟩,⟨(R Z1179 u95 95),Z4714,Z7835,(R Z1179 u95 95)⟩,⟨Z2212,(R Z5486 u91 91),Z2212,Z2212⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6282,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4162,(R Z7238 u94 94),(R u4 Z548 4)⟩,⟨Z1365,Z5164,Z1365,Z1365⟩,⟨Z2356,Z5585,Z2356,Z2356⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6553 u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4324 u91 91) u102 102),Z7426,(R u78 Z797 78)⟩,⟨Z1779,(R Z5256 u102 102),Z1779,Z1779⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5822,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 Z3242 128),Z6826,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3594,Z7025,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z4620,Z7673,(R u117 Z1058 117)⟩,⟨Z2046,Z5401,Z2046,Z2046⟩,⟨(R u53 Z2728 53),Z6090,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3800,(R Z7149 u74 74),(R u4 Z335 4)⟩,⟨(R u96 Z1216 96),Z5065,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2233,(R Z5502 u91 91),Z2233,Z2233⟩,⟨(R u128 Z2894 128),Z6340,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z595 u74 74),(R Z4194 u91 91),Z7278,(R Z595 u74 74)⟩,⟨(R Z1444 u91 91),Z5183,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2407,(R Z5687 u102 102),Z2407,Z2407⟩,⟨(R u121 Z3028 121),Z6656,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z882,(R Z4358 u91 91),Z7461,Z882⟩,⟨(R u4 Z1825 4),Z5293,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2601,Z5838,Z2601,Z2601⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z6884 u74 74),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,(R Z7048 u74 74),(R u68 Z161 68)⟩,⟨Z1100,Z4648,Z7719,Z1100⟩,⟨(R u57 Z2097 57),(R (R Z5419 u91 91) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2750 117),(R Z6158 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3859,Z7188,(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),Z5086,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u42 42),Z5551,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2926 57),Z6418,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4246,Z7305,(R u78 Z693 78)⟩,⟨(R u31 (R u15 Z1565 15) 31),Z5203,(R u31 (R u15 Z1565 15) 31),(R u31 (R u15 Z1565 15) 31)⟩,⟨Z2454,(R Z5704 u102 102),Z2454,Z2454⟩,⟨Z3087,Z6725,Z3087,Z3087⟩⟩,⟨⟨Z915,Z4398,Z7486,Z915⟩,⟨(R u68 Z1862 68),Z5310,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,Z5859,Z2649,Z2649⟩,⟨Z3359,Z6912,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,Z6943,(R u65 Z21 65)⟩,⟨Z970,(R Z4488 u102 102),Z7562,Z970⟩,⟨Z1948,Z5337,Z1948,Z1948⟩,⟨Z2684,Z5978,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z206 65),Z3733,(R (R Z7085 u74 74) u94 94),(R u65 Z206 65)⟩,⟨(R u31 Z1138 31),Z4686,(R Z7764 u94 94),(R u31 Z1138 31)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z5474 u91 91),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R Z2805 u102 102),Z6234,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3907,Z7221,(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5114,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2321,Z5572,Z2321,Z2321⟩,⟨(R u57 Z2947 57),Z6506,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),Z4294,Z7400,(R u31 (R u15 Z719 15) 31)⟩,⟨Z1706,Z5229,Z1706,Z1706⟩,⟨(R u128 Z2490 128),Z5809,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6787,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3548,Z6988,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4594,Z7637,(R u68 Z1010 68)⟩,⟨(R u103 Z2023 103),Z5389,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2709,Z6042,Z2709,Z2709⟩⟩,⟨⟨(R u78 Z262 78),Z3780,(R Z7115 u74 74),(R u78 Z262 78)⟩,⟨Z1186,Z4720,Z7846,Z1186⟩,⟨Z2216,(R Z5490 u91 91),Z2216,Z2216⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6298,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4170,Z7245,(R u4 Z557 4)⟩,⟨Z1409,Z5170,Z1409,Z1409⟩,⟨Z2377,(R Z5674 u102 102),Z2377,Z2377⟩,⟨(R u57 Z3000 57),(R Z6561 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z811,(R Z4342 u91 91),Z7432,Z811⟩,⟨(R Z1790 u39 39),Z5280,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5826,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u128 Z3293 128),Z6833,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,Z7031,(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),Z4628,Z7680,(R u117 Z1065 117)⟩,⟨(R Z2052 u39 39),Z5405,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2737 117),(R Z6110 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3823,(R Z7164 u74 74),(R u4 Z345 4)⟩,⟨(R u96 Z1223 96),Z5071,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2237,(R Z5506 u91 91),Z2237,Z2237⟩,⟨(R u128 Z2899 128),Z6358,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z614 15),Z4220,Z7283,(R u15 Z614 15)⟩,⟨Z1490,Z5188,Z1490,Z1490⟩,⟨(R u15 Z2414 15),(R Z5692 u102 102),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3050 u91 91),Z6678,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z891,(R Z4363 u91 91),Z7469,Z891⟩,⟨(R u4 Z1833 4),Z5298,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,Z5846,Z2608,Z2608⟩,⟨Z3319,(R Z6898 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3674,(R Z7056 u74 74),(R u68 Z165 68)⟩,⟨Z1108,Z4656,Z7727,Z1108⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5425 u91 91),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2754 53),Z6172,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z384,Z3863,(R Z7192 u94 94),Z384⟩,⟨Z1288,(R Z5093 u91 91),Z1288,Z1288⟩,⟨(R u106 Z2270 106),Z5556,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2931 121),Z6440,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4251,Z7337,(R (R u78 Z702 78) u94 94)⟩,⟨(R u31 (R u15 Z1569 15) 31),Z5207,(R u31 (R u15 Z1569 15) 31),(R u31 (R u15 Z1569 15) 31)⟩,⟨Z2459,Z5789,Z2459,Z2459⟩,⟨(R u128 Z3091 128),(R Z6736 u74 74),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z926,Z4404,(R Z7502 u94 94),Z926⟩,⟨(R u53 Z1877 53),(R (R Z5315 u91 91) u102 102),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2661,Z5864,Z2661,Z2661⟩,⟨Z3378,Z6917,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z6927,(R u1 Z9 1)⟩,⟨Z941,Z4414,Z7516,Z941⟩,⟨(R u117 Z1914 117),(R Z5323 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,Z5869,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z170 68),Z3692,(R Z7069 u74 74),(R u68 Z170 68)⟩,⟨(R Z1123 u94 94),Z4666,(R Z7746 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5430 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2759 53),Z6186,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3875,Z7198,(R u1 Z396 1)⟩,⟨Z1296,(R Z5098 u91 91),Z1296,Z1296⟩,⟨(R u106 Z2279 106),Z5561,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2936 121),(R Z6455 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R Z4268 u102 102),Z7350,(R u31 (R u15 Z708 15) 31)⟩,⟨(R u96 Z1649 96),(R Z5215 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2469,Z5794,Z2469,Z2469⟩,⟨(R u128 Z3096 128),Z6751,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,Z6967,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R Z4498 u102 102),Z7576,(R u4 Z982 4)⟩,⟨(R u103 Z2007 103),(R Z5357 u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2694,Z5998,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3741,(R Z7093 u74 74),(R u65 Z214 65)⟩,⟨Z1161,Z4700,Z7810,Z1161⟩,⟨Z2189,(R Z5479 u91 91),Z2189,Z2189⟩,⟨(R u53 Z2817 53),Z6250,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4122,Z7227,(R u15 Z512 15)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5137 u102 102),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2344,Z5578,Z2344,Z2344⟩,⟨(R u57 Z2955 57),Z6526,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u31 (R u15 Z724 15) 31),Z4306,Z7409,(R u31 (R u15 Z724 15) 31)⟩,⟨(R Z1738 u42 42),Z5234,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2495,Z5814,Z2495,Z2495⟩,⟨(R Z3181 u64 64),Z6801,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3581,(R Z6998 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,Z4606,(R Z7645 u94 94),Z1018⟩,⟨(R u103 Z2028 103),Z5394,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2716,Z6058,Z2716,Z2716⟩⟩,⟨⟨(R u15 Z295 15),Z3787,(R Z7124 u74 74),(R u15 Z295 15)⟩,⟨(R Z1203 u32 32),Z4730,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2223,(R Z5495 u91 91),Z2223,Z2223⟩,⟨(R Z2881 u64 64),Z6318,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4178,(R Z7254 u94 94),(R u4 Z566 4)⟩,⟨(R u96 Z1431 96),Z5176,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2386 106),(R Z5679 u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u57 Z3011 57),Z6614,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4347 u91 91),Z7442,(R u65 Z845 65)⟩,⟨(R u103 Z1802 103),Z5285,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2576,Z5831,Z2576,Z2576⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6843 u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3635,(R Z7040 u74 74),(R u4 Z153 4)⟩,⟨Z1079,Z4638,(R Z7695 u94 94),Z1079⟩,⟨(R u103 Z2062 103),Z5411,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2742 117),(R (R Z6129 u74 74) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3830,Z7176,(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),Z5079,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z5525 u102 102),Z2242,Z2242⟩,⟨Z2904,Z6378,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z633 78),Z4230,Z7290,(R u78 Z633 78)⟩,⟨Z1505,(R Z5193 u91 91),Z1505,Z1505⟩,⟨(R u103 Z2432 103),(R Z5697 u102 102),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3074 u64 64),Z6704,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z901,(R Z4376 u102 102),Z7476,Z901⟩,⟨(R u68 Z1848 68),Z5303,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,Z5851,Z2623,Z2623⟩,⟨Z3337,Z6904,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,Z6934,(R u1 Z13 1)⟩,⟨Z950,Z4419,(R Z7525 u94 94),Z950⟩,⟨Z1935,(R Z5328 u102 102),Z1935,Z1935⟩,⟨Z2673,(R Z5914 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z174 68),Z3722,(R Z7074 u74 74),(R u68 Z174 68)⟩,⟨(R Z1127 u94 94),Z4672,(R Z7755 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2164 106),(R (R Z5448 u91 91) u102 102),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2763 53),Z6206,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3879,(R Z7205 u94 94),(R u65 Z428 65)⟩,⟨Z1305,(R Z5103 u102 102),Z1305,Z1305⟩,⟨(R u106 Z2284 106),Z5565,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2940 121),Z6470,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4282,(R Z7359 u94 94),(R u15 Z712 15)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z5219 u91 91),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨(R Z2478 u64 64),Z5798,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6761,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,Z6976,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4504 u102 102),Z7586,(R u4 Z989 4)⟩,⟨(R u103 Z2011 103),(R Z5362 u102 102),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2699,Z6018,Z2699,Z2699⟩⟩,⟨⟨Z228,Z3759,(R Z7107 u74 74),Z228⟩,⟨(R Z1176 u95 95),Z4708,Z7819,(R Z1176 u95 95)⟩,⟨Z2198,(R Z5483 u91 91),Z2198,Z2198⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6270,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4143 u102 102),Z7234,(R (R Z544 u79 79) u91 91)⟩,⟨Z1349,Z5161,Z1349,Z1349⟩,⟨Z2348,Z5582,Z2348,Z2348⟩,⟨(R u121 Z2977 121),(R Z6545 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4314 u91 91),Z7417,(R u15 Z767 15)⟩,⟨(R Z1761 u102 102),(R Z5252 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u128 Z2499 128),Z5819,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨(R Z3209 u94 94),(R Z6819 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3586,Z7020,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4614,(R Z7649 u94 94),(R u53 Z1038 53)⟩,⟨Z2042,Z5398,Z2042,Z2042⟩,⟨(R u53 Z2724 53),Z6074,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3795,(R (R Z7133 u74 74) u94 94),(R u103 Z323 103)⟩,⟨(R u96 Z1210 96),Z5059,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2228,(R Z5499 u91 91),Z2228,Z2228⟩,⟨(R u128 Z2890 128),Z6330,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4187,Z7272,(R u68 Z589 68)⟩,⟨Z1436,Z5180,Z1436,Z1436⟩,⟨Z2402,(R Z5684 u102 102),Z2402,Z2402⟩,⟨(R u57 Z3015 57),Z6634,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z864,(R Z4354 u91 91),(R Z7449 u94 94),Z864⟩,⟨Z1815,Z5290,Z1815,Z1815⟩,⟨Z2598,Z5835,Z2598,Z2598⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6872,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3642,(R Z7045 u74 74),(R u4 Z157 4)⟩,⟨Z1093,Z4645,Z7713,Z1093⟩,⟨(R Z2082 u102 102),Z5415,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2747 117),(R Z6146 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3840,Z7183,(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),Z5083,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R Z5529 u102 102),Z2252,Z2252⟩,⟨(R u57 Z2917 57),Z6402,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4240,Z7301,(R u78 Z680 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5200,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u103 Z2441 103),(R Z5701 u102 102),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u128 Z3084 128),Z6719,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z911,Z4393,Z7481,Z911⟩,⟨(R u68 Z1857 68),Z5307,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2646,Z5856,Z2646,Z2646⟩,⟨Z3353,Z6909,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,Z6940,(R u1 Z17 1)⟩,⟨(R Z967 u91 91),(R Z4482 u102 102),(R Z7529 u94 94),(R Z967 u91 91)⟩,⟨Z1942,Z5334,Z1942,Z1942⟩,⟨Z2680,Z5966,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z182 1),Z3729,(R Z7079 u74 74),(R u1 Z182 1)⟩,⟨(R u31 Z1134 31),Z4679,(R Z7760 u94 94),(R u31 Z1134 31)⟩,⟨(R u106 Z2176 106),(R (R Z5452 u91 91) u102 102),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2784 117),Z6222,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3883,(R Z7217 u94 94),(R Z461 u14 14)⟩,⟨Z1313,Z5109,Z1313,Z1313⟩,⟨Z2318,Z5569,Z2318,Z2318⟩,⟨(R u121 Z2944 121),(R Z6493 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4288,Z7386,(R u15 Z716 15)⟩,⟨(R u65 Z1692 65),Z5226,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2486 128),Z5803,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6781,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,Z6980,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4512 u102 102),Z7621,(R u68 Z1004 68)⟩,⟨(R u103 Z2018 103),Z5386,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2704,Z6036,Z2704,Z2704⟩⟩,⟨⟨Z251,Z3775,(R Z7112 u74 74),Z251⟩,⟨(R Z1180 u95 95),Z4716,Z7837,(R Z1180 u95 95)⟩,⟨Z2213,(R Z5487 u91 91),Z2213,Z2213⟩,⟨(R u117 Z2845 117),Z6284,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4166,Z7242,(R u4 Z551 4)⟩,⟨Z1394,Z5166,Z1394,Z1394⟩,⟨Z2362,Z5586,Z2362,Z2362⟩,⟨(R u121 Z2981 121),(R Z6557 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4334 u91 91),Z7428,(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1787 u39 39),(R Z5257 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5823,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u128 Z3243 128),Z6827,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,Z7027,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z4622,Z7675,(R u117 Z1059 117)⟩,⟨Z2047,Z5402,Z2047,Z2047⟩,⟨(R u53 Z2731 53),Z6092,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3801,(R Z7156 u74 74),(R u4 Z339 4)⟩,⟨(R u96 Z1217 96),Z5066,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2234,(R Z5503 u91 91),Z2234,Z2234⟩,⟨(R u128 Z2896 128),Z6342,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z599,Z4198,Z7279,Z599⟩,⟨Z1447,Z5184,Z1447,Z1447⟩,⟨(R u15 Z2408 15),(R Z5689 u102 102),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 Z3036 121),Z6662,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z885,(R Z4359 u91 91),Z7462,Z885⟩,⟨(R u4 Z1827 4),Z5295,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,Z5839,Z2602,Z2602⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z6885 u74 74),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,(R Z7050 u74 74),(R u68 Z162 68)⟩,⟨Z1101,Z4649,Z7720,Z1101⟩,⟨(R u57 Z2100 57),(R Z5422 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2751 117),(R Z6160 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3860,Z7189,(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),Z5087,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u42 42),Z5552,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2928 57),Z6422,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4248,Z7320,(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u31 Z1566 31),Z5204,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2455,(R Z5705 u102 102),Z2455,Z2455⟩,⟨Z3088,Z6729,Z3088,Z3088⟩⟩,⟨⟨Z916,Z4401,(R Z7491 u94 94),Z916⟩,⟨(R u68 Z1863 68),Z5311,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2658,Z5860,Z2658,Z2658⟩,⟨Z3373,Z6913,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z6944,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4490 u102 102),Z7567,(R u4 Z973 4)⟩,⟨Z1949,Z5339,Z1949,Z1949⟩,⟨Z2689,Z5982,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z207 65),Z3735,(R Z7087 u74 74),(R u65 Z207 65)⟩,⟨Z1141,Z4690,(R Z7766 u94 94),Z1141⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z5475 u91 91),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨Z2806,Z6236,Z2806,Z2806⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z3926 u102 102),Z7222,(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1336 u94 94),(R Z5132 u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2325,Z5574,Z2325,Z2325⟩,⟨(R u57 Z2948 57),Z6510,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4296,(R Z7401 u94 94),(R u15 Z720 15)⟩,⟨Z1712,Z5230,Z1712,Z1712⟩,⟨Z2491,Z5810,Z2491,Z2491⟩,⟨Z3158,Z6791,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3550,Z6989,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4596,Z7638,(R u68 Z1012 68)⟩,⟨(R u103 Z2024 103),Z5390,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2710,Z6044,Z2710,Z2710⟩⟩,⟨⟨(R u78 Z268 78),Z3782,(R Z7116 u74 74),(R u78 Z268 78)⟩,⟨Z1189,Z4722,Z7849,Z1189⟩,⟨Z2217,(R Z5491 u91 91),Z2217,Z2217⟩,⟨Z2859,Z6302,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),Z4171,Z7246,(R u4 Z560 4)⟩,⟨Z1410,Z5171,Z1410,Z1410⟩,⟨(R u78 Z2378 78),(R Z5675 u102 102),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3001 57),(R Z6562 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4343 u91 91),(R Z7434 u94 94),(R u1 Z814 1)⟩,⟨(R Z1791 u39 39),Z5281,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5827,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6835,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3620,Z7032,(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),Z4630,Z7682,(R u117 Z1067 117)⟩,⟨(R Z2053 u39 39),Z5407,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2738 117),(R Z6114 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3826,(R Z7165 u74 74),(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),Z5072,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2238,(R Z5507 u91 91),Z2238,Z2238⟩,⟨(R u128 Z2900 128),(R Z6361 u94 94),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4222,Z7284,(R u15 Z615 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5189,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u15 Z2417 15),(R Z5693 u102 102),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3052,Z6680,Z3052,Z3052⟩⟩,⟨⟨Z894,(R Z4364 u91 91),Z7470,Z894⟩,⟨(R u4 Z1834 4),Z5299,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,Z5847,Z2609,Z2609⟩,⟨Z3321,(R Z6899 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3675,(R Z7062 u74 74),(R u68 Z166 68)⟩,⟨Z1114,Z4659,Z7728,Z1114⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5426 u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2755 53),Z6174,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z387,Z3866,Z7194,Z387⟩,⟨Z1289,(R Z5094 u91 91),Z1289,Z1289⟩,⟨(R u106 Z2271 106),Z5557,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2932 121),Z6442,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z4252,Z7338,(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u31 (R u15 Z1570 15) 31),(R Z5208 u91 91),(R u31 (R u15 Z1570 15) 31),(R u31 (R u15 Z1570 15) 31)⟩,⟨Z2461,Z5790,Z2461,Z2461⟩,⟨Z3092,(R (R Z6738 u74 74) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z930,Z4406,Z7507,Z930⟩,⟨(R u53 Z1879 53),(R Z5318 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2662,Z5865,Z2662,Z2662⟩,⟨Z3380,Z6920,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3415,Z6929,(R u1 Z10 1)⟩,⟨Z942,Z4416,Z7518,Z942⟩,⟨(R u117 Z1917 117),(R Z5324 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2668,Z5870,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z171 68),Z3716,(R Z7070 u74 74),(R u68 Z171 68)⟩,⟨(R Z1124 u94 94),Z4668,(R Z7748 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),(R (R Z5445 u91 91) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2760 53),Z6190,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,Z7199,(R u1 Z398 1)⟩,⟨Z1299,(R Z5099 u91 91),Z1299,Z1299⟩,⟨(R u106 Z2280 106),Z5562,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z2937 121),(R Z6456 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4278,Z7351,(R u15 Z709 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5216 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2472,Z5795,Z2472,Z2472⟩,⟨(R u128 Z3097 128),Z6752,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,Z6969,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z4499 u102 102),(R Z7578 u94 94),(R u4 Z984 4)⟩,⟨(R u103 Z2008 103),(R Z5358 u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2696,Z6002,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z218 65),Z3743,(R Z7095 u74 74),(R u65 Z218 65)⟩,⟨Z1165,Z4702,Z7812,Z1165⟩,⟨Z2191,(R Z5480 u91 91),Z2191,Z2191⟩,⟨(R u53 Z2819 53),(R Z6253 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,(R Z4130 u91 91),(R Z7228 u94 94),Z517⟩,⟨Z1343,Z5157,Z1343,Z1343⟩,⟨Z2345,Z5579,Z2345,Z2345⟩,⟨(R u121 Z2974 121),(R Z6537 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u31 (R u15 Z725 15) 31),Z4308,Z7411,(R u31 (R u15 Z725 15) 31)⟩,⟨(R u106 Z1740 106),(R Z5249 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u128 Z2496 128),Z5815,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨(R Z3182 u64 64),Z6803,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R Z6999 u94 94),Z88⟩,⟨Z1023,Z4608,(R Z7646 u94 94),Z1023⟩,⟨(R u103 Z2029 103),Z5395,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2717,(R Z6061 u94 94),Z2717,Z2717⟩⟩,⟨⟨(R Z304 u39 39),Z3789,(R Z7126 u74 74),(R Z304 u39 39)⟩,⟨Z1205,Z4732,Z1205,Z1205⟩,⟨Z2224,(R Z5496 u91 91),Z2224,Z2224⟩,⟨(R Z2883 u64 64),Z6322,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4179,(R Z7255 u94 94),(R u68 Z577 68)⟩,⟨(R u96 Z1432 96),Z5177,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z5680 u102 102),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u57 Z3012 57),Z6618,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4350 u91 91),(R Z7446 u94 94),(R u65 Z849 65)⟩,⟨(R u103 Z1803 103),Z5286,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2581,Z5832,Z2581,Z2581⟩,⟨(R u128 (R u96 Z3303 96) 128),(R Z6844 u94 94),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3637,(R Z7041 u74 74),(R u4 Z154 4)⟩,⟨Z1087,Z4640,Z7706,Z1087⟩,⟨(R u103 Z2064 103),Z5412,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2743 117),(R (R Z6130 u74 74) u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3833,(R Z7178 u94 94),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z5080,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2247,(R Z5526 u102 102),Z2247,Z2247⟩,⟨(R u128 Z2905 128),Z6382,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z634 78),Z4234,Z7295,(R u78 Z634 78)⟩,⟨Z1507,Z5194,Z1507,Z1507⟩,⟨(R u103 Z2435 103),(R Z5698 u102 102),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3075 u64 64),Z6714,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z903,Z4386,Z7477,Z903⟩,⟨(R u68 Z1851 68),Z5304,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,Z5852,Z2634,Z2634⟩,⟨Z3341,Z6905,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,Z6935,(R u1 Z14 1)⟩,⟨Z956,Z4420,(R Z7526 u94 94),Z956⟩,⟨Z1936,Z5331,Z1936,Z1936⟩,⟨Z2677,Z5954,Z2677,Z2677⟩⟩,⟨⟨Z175,Z3725,(R Z7075 u74 74),Z175⟩,⟨(R Z1128 u94 94),Z4674,(R Z7756 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2167 106),(R (R Z5449 u91 91) u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u117 Z2780 117),Z6210,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3880,Z7212,(R u65 Z430 65)⟩,⟨Z1310,Z5106,Z1310,Z1310⟩,⟨Z2293,Z5566,Z2293,Z2293⟩,⟨(R u121 Z2941 121),Z6482,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),Z4284,(R Z7360 u94 94),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u1 Z1663 1),(R Z5220 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),Z5799,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6762,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,Z6977,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4506 u102 102),(R Z7595 u94 94),(R u4 Z990 4)⟩,⟨(R u103 Z2012 103),Z5382,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2700,Z6020,Z2700,Z2700⟩⟩,⟨⟨Z244,Z3761,(R (R Z7108 u74 74) u94 94),Z244⟩,⟨(R Z1177 u95 95),Z4710,Z7833,(R Z1177 u95 95)⟩,⟨Z2207,(R Z5484 u91 91),Z2207,Z2207⟩,⟨(R u117 Z2836 117),Z6272,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4154,Z7235,(R (R Z545 u79 79) u91 91)⟩,⟨(R u31 Z1353 31),Z5162,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2350,Z5583,Z2350,Z2350⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6546 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4316 u91 91),Z7421,(R (R Z784 u14 14) u32 32)⟩,⟨Z1765,(R Z5254 u102 102),Z1765,Z1765⟩,⟨(R u128 Z2500 128),Z5820,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3211,Z6823,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3589,Z7023,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),Z4616,(R Z7650 u94 94),(R u117 Z1053 117)⟩,⟨Z2044,Z5399,Z2044,Z2044⟩,⟨(R u53 Z2725 53),Z6078,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3797,(R (R Z7134 u74 74) u94 94),(R Z328 u79 79)⟩,⟨Z1212,(R Z5061 u102 102),Z1212,Z1212⟩,⟨Z2230,(R Z5500 u91 91),Z2230,Z2230⟩,⟨Z2891,Z6332,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z590 68),Z4188,Z7273,(R u68 Z590 68)⟩,⟨(R u96 Z1438 96),Z5181,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2404,(R Z5685 u102 102),Z2404,Z2404⟩,⟨(R u121 Z3026 121),Z6646,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z875,(R Z4355 u91 91),(R Z7450 u94 94),Z875⟩,⟨Z1818,Z5291,Z1818,Z1818⟩,⟨Z2599,Z5836,Z2599,Z2599⟩,⟨(R u128 Z3307 128),Z6876,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3644,(R Z7046 u74 74),(R u4 Z158 4)⟩,⟨Z1095,Z4646,Z7715,Z1095⟩,⟨Z2083,Z5416,Z2083,Z2083⟩,⟨(R u117 Z2748 117),(R Z6148 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3854,Z7185,(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z5084,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,(R Z5530 u102 102),Z2259,Z2259⟩,⟨(R u57 Z2918 57),Z6406,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4242,Z7302,(R u78 Z682 78)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5201,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u103 Z2444 103),(R Z5702 u102 102),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u128 Z3085 128),Z6720,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z913,Z4394,Z7483,Z913⟩,⟨(R u68 Z1859 68),Z5308,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,Z5857,Z2647,Z2647⟩,⟨Z3355,Z6910,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,Z6941,(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R Z4484 u102 102),Z7555,(R Z968 u91 91)⟩,⟨Z1945,Z5335,Z1945,Z1945⟩,⟨Z2681,Z5970,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z186 1),Z3730,(R Z7080 u74 74),(R u1 Z186 1)⟩,⟨Z1135,Z4682,(R Z7761 u94 94),Z1135⟩,⟨(R u106 Z2179 106),(R (R Z5453 u91 91) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u117 Z2786 117),Z6224,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3884,Z7219,(R (R Z462 u14 14) u42 42)⟩,⟨Z1316,Z5110,Z1316,Z1316⟩,⟨Z2319,Z5570,Z2319,Z2319⟩,⟨(R u121 Z2945 121),(R Z6494 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),Z4290,Z7389,(R u31 (R u15 Z717 15) 31)⟩,⟨(R u65 Z1698 65),Z5227,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z5806,Z2487,Z2487⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6783 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3546,(R Z6982 u94 94),Z35⟩,⟨(R u68 Z1006 68),Z4590,Z7627,(R u68 Z1006 68)⟩,⟨(R u103 Z2021 103),Z5387,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2705,Z6038,Z2705,Z2705⟩⟩,⟨⟨(R Z254 u14 14),Z3776,(R Z7113 u74 74),(R Z254 u14 14)⟩,⟨(R Z1181 u95 95),Z4718,Z7838,(R Z1181 u95 95)⟩,⟨Z2214,(R Z5488 u91 91),Z2214,Z2214⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6286,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4167,Z7243,(R u4 Z554 4)⟩,⟨Z1396,Z5168,Z1396,Z1396⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z5672 u102 102),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6558 u94 94),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4338 u91 91),Z7429,(R u78 Z799 78)⟩,⟨(R Z1788 u39 39),Z5277,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5824,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u128 Z3245 128),(R Z6829 u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,Z7028,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z4624,Z7676,(R u117 Z1062 117)⟩,⟨Z2050,Z5403,Z2050,Z2050⟩,⟨(R u53 Z2735 53),Z6094,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3803,(R Z7160 u74 74),(R u4 Z340 4)⟩,⟨(R u96 Z1219 96),Z5067,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2235,(R Z5504 u91 91),Z2235,Z2235⟩,⟨Z2897,Z6350,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z611 15),(R Z4206 u102 102),Z7280,(R u15 Z611 15)⟩,⟨(R u31 Z1450 31),Z5186,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u15 Z2411 15),(R Z5690 u102 102),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u121 Z3037 121),Z6664,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z887,(R Z4361 u91 91),Z7466,Z887⟩,⟨(R u4 Z1828 4),Z5296,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2605,Z5840,Z2605,Z2605⟩,⟨(R u128 Z3311 128),(R Z6886 u74 74),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R Z7051 u74 74),(R u68 Z163 68)⟩,⟨Z1103,Z4653,Z7721,Z1103⟩,⟨(R u57 Z2102 57),(R Z5423 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2752 117),(R Z6162 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3861,Z7190,(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R Z5088 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u42 42),Z5554,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2929 57),Z6426,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4249,Z7332,(R u78 (R Z700 u74 74) 78)⟩,⟨(R u31 (R u15 Z1567 15) 31),Z5205,(R u31 (R u15 Z1567 15) 31),(R u31 (R u15 Z1567 15) 31)⟩,⟨Z2456,(R Z5706 u102 102),Z2456,Z2456⟩,⟨(R u128 Z3089 128),(R Z6733 u74 74),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z917,Z4402,Z7499,Z917⟩,⟨(R u68 Z1864 68),Z5312,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2659,Z5861,Z2659,Z2659⟩,⟨Z3375,Z6914,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z6949 u94 94),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4491 u102 102),(R Z7568 u94 94),(R u4 Z976 4)⟩,⟨Z1950,(R Z5354 u102 102),Z1950,Z1950⟩,⟨Z2690,Z5986,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z208 65),Z3737,(R Z7089 u74 74),(R u65 Z208 65)⟩,⟨(R u31 Z1146 31),Z4692,Z7801,(R u31 Z1146 31)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z5476 u91 91),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u53 Z2807 53),Z6238,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,Z3938,Z7223,Z493⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5134 u102 102),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2334,Z5575,Z2334,Z2334⟩,⟨(R u57 Z2950 57),Z6514,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u31 (R u15 Z721 15) 31),Z4298,Z7403,(R u31 (R u15 Z721 15) 31)⟩,⟨Z1724,Z5231,Z1724,Z1724⟩,⟨(R u128 Z2492 128),Z5811,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3178,Z6795,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3566,Z6990,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4598,Z7640,(R u68 Z1013 68)⟩,⟨(R u103 Z2025 103),Z5391,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2713,Z6046,Z2713,Z2713⟩⟩,⟨⟨(R Z277 u102 102),Z3783,(R (R Z7118 u74 74) u94 94),(R Z277 u102 102)⟩,⟨Z1192,Z4724,Z1192,Z1192⟩,⟨Z2220,(R Z5492 u91 91),Z2220,Z2220⟩,⟨Z2866,Z6306,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z561 4),Z4172,(R Z7251 u94 94),(R u4 Z561 4)⟩,⟨(R Z1415 u32 32),Z5172,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2380 106),(R Z5676 u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u57 Z3002 57),Z6602,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4344 u91 91),Z7438,(R u1 Z823 1)⟩,⟨(R u103 Z1796 103),Z5282,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5828,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u128 Z3295 128),Z6837,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3625,Z7034,(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),Z4632,(R Z7691 u94 94),(R u117 Z1069 117)⟩,⟨(R Z2054 u39 39),Z5408,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2739 117),(R Z6118 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3827,(R Z7167 u74 74),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),(R Z5073 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2239,(R Z5508 u91 91),Z2239,Z2239⟩,⟨Z2901,(R Z6362 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R Z624 u14 14),Z4224,Z7285,(R Z624 u14 14)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5190,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u15 Z2420 15),(R Z5694 u102 102),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3068,Z6682,Z3068,Z3068⟩⟩,⟨⟨Z895,(R Z4366 u91 91),Z7472,Z895⟩,⟨(R u4 Z1836 4),Z5300,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,Z5848,Z2610,Z2610⟩,⟨Z3323,Z6901,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3677,(R Z7065 u74 74),(R u68 Z167 68)⟩,⟨Z1115,Z4662,Z7730,Z1115⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5427 u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2756 53),Z6176,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3868,Z7195,(R u1 Z389 1)⟩,⟨Z1290,(R Z5095 u91 91),Z1290,Z1290⟩,⟨(R u106 Z2272 106),Z5558,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2933 121),Z6450,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R Z4256 u91 91),Z7341,(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u31 Z1571 31),(R (R Z5210 u91 91) u102 102),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2463,Z5791,Z2463,Z2463⟩,⟨Z3093,(R Z6742 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z935,Z4408,Z7509,Z935⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5319 u91 91),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2663,Z5866,Z2663,Z2663⟩,⟨Z3382,(R Z6922 u94 94),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39315 ok39315)
