import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s24593 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 3959791659) (lf 138553498501216) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 7010456384819777716246) (lf 13758980235) (lf 13758980235)) (lf 131407277777063)) (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 1135024762163740726) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573265) (lf 114359947362336) (lf 123709085573265) (lf 123709085573265)) (lf 15906480301)) (node (node (lf 14161240211) (lf 138546787041285) (lf 14161240211) (lf 14161240211)) (node (lf 136901614280873) (lf 1135024762163773526) (lf 136901614280873) (lf 136901614280873)) (lf 135804653068439) (lf 2072821)) (node (node (lf 6375858209) (lf 139650057355316) (lf 6375858209) (lf 6375858209)) (node (lf 103366442483872) (lf 7674638245168773726220) (lf 103366442483872) (lf 103366442483872)) (lf 6510338135) (lf 9408965512754617893054))) (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 9371756731943835041836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 936861435992506508) (lf 7674674279463350894614) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712016103)) (node (node (lf 9887797105876965343236) (lf 12080701492) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286643) (lf 8855392020763685584954) (lf 33538930286643) (lf 33538930286643)) (node (lf 6107619411) (lf 6936804525309719674918) (lf 6107619411) (lf 6107619411)) (lf 1958095)) (node (node (lf 5838659603) (lf 1117005965339246599) (lf 5838659603) (lf 5838659603)) (node (lf 103916399583387) (lf 9372026976508780085344) (lf 103916399583387) (lf 103916399583387)) (lf 53332287332377) (lf 17114800375)) (node (node (lf 15100813465) (lf 12482986042) (lf 15100813465) (lf 15100813465)) (node (lf 117111747322053) (lf 7010438366023221690382) (lf 117111747322053) (lf 117111747322053)) (lf 140202833862863) (lf 3326221))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488437388) (lf 98962086740020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967751) (lf 7010483408616565243930) (lf 131405666967751) (lf 131405666967751)) (lf 909411)) (node (node (lf 1140973581) (lf 15436144742) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 1117004865827717196) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 122057602613296) (lf 119311307530389) (lf 119311307530389)) (lf 1085497268139327664)) (node (node (lf 3825475609) (lf 136348368306266) (lf 3825475609) (lf 3825475609)) (node (lf 12685107373) (lf 16845635616) (lf 12685107373) (lf 12685107373)) (lf 123709622493385) (lf 136905641107641)) (node (node (lf 12148056227) (lf 139651667968076) (lf 12148056227) (lf 12148056227)) (node (lf 127008023109831) (lf 104463134605326) (lf 127008023109831) (lf 127008023109831)) (lf 12986944728738332016672) (lf 3195173))) (node (node (node (lf 79791760605869320014184452) (lf 3506547) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071953479747289230) (lf 9371900851529957670964) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1712209) (lf 107762474844186) (lf 1712209) (lf 1712209)) (lf 1126030764565676202)) (node (node (lf 14026940557) (lf 98964972421172) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 963886874530332756) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 127555966140476) (lf 48934106488855) (lf 48934106488855)) (lf 2023603)) (node (node (lf 50031738707979) (lf 131952938975276) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325179) (lf 14496325720) (lf 17114325179) (lf 17114325179)) (lf 6510305357) (lf 139105000128748)) (node (node (lf 3825541159) (lf 14362034262) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 90169885884436) (lf 13490512069) (lf 13490512069)) (lf 15637979301) (lf 3211577)))) (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 139653412798566) (lf 11611234443) (lf 11611234443)) (node (lf 5436448837) (lf 7010483406417541988374) (lf 5436448837) (lf 5436448837)) (lf 131407143297191)) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 138546787336246) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 91270471270436) (lf 132505178579089) (lf 132505178579089)) (lf 8523735143)) (node (node (lf 10182981044251920580612) (lf 927843786745823290) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1116994424494424216) (lf 8855473100950141190230) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 9076798002144061571222) (lf 2007221)) (node (node (lf 4228079631) (lf 14227767350) (lf 4228079631) (lf 4228079631)) (node (lf 13624713411) (lf 103363488743436) (lf 13624713411) (lf 13624713411)) (lf 52232909938767) (lf 3514795))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 9371783753541599313964) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062963875027648652) (lf 103364159832086) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 136904835915977)) (node (node (lf 112711552868493) (lf 1105974) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661720085) (lf 9298122885732774887482) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 8191210143922015158310) (lf 14430134467) (lf 14430134467)) (lf 13577312605488510992432)) (node (node (lf 83573018345606) (lf 1035944471454072916) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224227824150620029098) (lf 9372081028500401651824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 103972048106303450790821912) (lf 17114783959)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 7010456380421731205134) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139653010940118) (lf 3195157))) (node (node (node (lf 319495) (lf 3260777) (lf 319495) (lf 319495)) (node (lf 12819243175) (lf 7896044232040197341236) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967695) (lf 90170288537626) (lf 131405666967695) (lf 131405666967695)) (lf 811051)) (node (node (lf 2214731789) (lf 16912523388) (lf 2214731789) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 8855401038958056620110) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 8191210153817619808312) (lf 134704738771093) (lf 134704738771093)) (lf 974947)) (node (node (lf 10805780631) (lf 1144050653720461432) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 16845766704) (lf 16980091061) (lf 16980091061)) (lf 136903762026649) (lf 1121531563521802424)) (node (node (lf 12148121765) (lf 123159127523406) (lf 12148121765) (lf 12148121765)) (node (lf 8486466157489772093574) (lf 118756785979406) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 123709622460577) (lf 3457325))) (node (node (node (lf 1187973) (lf 3408249) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 1135006070466101300) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 127553684439066) (lf 62128917192783) (lf 62128917192783)) (lf 7584194605)) (node (node (lf 1204243) (lf 954862082686615559) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 1035944469373599828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 122058542137406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1126035163149123762)) (node (node (lf 12483518602) (lf 12080037940) (lf 12483518602) (lf 12483518602)) (node (lf 12819308721) (lf 6051198665889813790732) (lf 12819308721) (lf 12819308721)) (lf 8389353549) (lf 1139548161054703804)) (node (node (lf 3825606697) (lf 136353804124246) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 101165002326036) (lf 14027399365) (lf 14027399365)) (lf 134156258181284) (lf 3326265)))) (node (node (node (node (lf 548883) (lf 3440975) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 138555109113976) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 90170020102166) (lf 114912724082885) (lf 114912724082885)) (lf 1108016365720617126)) (node (node (lf 10403045515) (lf 8925921287) (lf 10403045515) (lf 10403045515)) (node (lf 3959840803) (lf 1135039055815114806) (lf 3959840803) (lf 3959840803)) (node (lf 8265082710607389065360) (lf 7010609514903689986084) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17114734831)) (node (node (lf 117110136283283) (lf 1080966174076698682) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665770) (lf 1135030259721961562) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1777753) (lf 8121147495)) (node (node (lf 6375530511) (lf 16107044918) (lf 6375530511) (lf 6375530511)) (node (lf 945866985711370435) (lf 122055186694156) (lf 945866985711370435) (lf 945866985711370435)) (lf 6376087631) (lf 3227913))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 8855401020266358947884) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784527) (lf 104463671476246) (lf 52232238784527) (lf 52232238784527)) (lf 16175145129)) (node (node (lf 918828891648401540) (lf 12483354682) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025196665124454420) (lf 9371954898024021098554) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973385299) (lf 127554489745446) (lf 5973385299) (lf 5973385299)) (lf 132507057856721)) (node (node (lf 1253401) (lf 1135023663256404052) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 16845553686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 119311441764553) (lf 13872496543863466164312)) (node (node (lf 12013854883) (lf 116561923440716) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 8191075022739054264334) (lf 56630687948871) (lf 56630687948871)) (lf 6510338137) (lf 3326229))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 16040583345) (lf 9297996781644673400884) (lf 16040583345) (lf 16040583345)) (node (lf 122609439662223) (lf 8191183115727181119514) (lf 122609439662223) (lf 122609439662223)) (lf 2056429)) (node (node (lf 5436088337) (lf 17046741118) (lf 5436088337) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 1117005965339344974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 118759604551736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 679987)) (node (node (lf 12416393365) (lf 102266124582956) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 16845865020) (lf 1564735) (lf 1564735)) (lf 8265118743802991411352) (lf 1040507)) (node (node (lf 10847144904496058220550) (lf 139651802185806) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 5903633724897170210836) (lf 5436416071) (lf 5436416071)) (lf 123709555343520) (lf 3309873))) (node (node (node (lf 1253521) (lf 3187075) (lf 1253521) (lf 1253521)) (node (lf 1369155862660448272) (lf 1008908577555300406) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62128917192777) (lf 96767761055776) (lf 62128917192777) (lf 62128917192777)) (lf 16980517101)) (node (node (lf 10134659219) (lf 1116991671687872519) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 9298167936022699835476) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804653084887) (lf 114362497499206) (lf 135804653084887) (lf 135804653084887)) (lf 8121131061)) (node (node (lf 2214813711) (lf 116560312827956) (lf 2214813711) (lf 2214813711)) (node (lf 12685090977) (lf 84671790792716) (lf 12685090977) (lf 12685090977)) (lf 8389304397) (lf 14093884496544902398014)) (node (node (lf 12416524455) (lf 15435874394) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 104463537258516) (lf 15638077641) (lf 15638077641)) (lf 1892455) (lf 3473723)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 7822230229749414133804) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 7010555464011580047382) (lf 114912724033677) (lf 114912724033677)) (lf 66528037642313)) (node (node (lf 13624369291) (lf 11543830572) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 8855364999165921312826) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609772716176) (lf 118758262374436) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16040911055)) (node (node (lf 7822230218758660702340) (lf 112159112249420) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124557991190806554) (lf 1135039055815114842) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 66526426882121) (lf 8523800663)) (node (node (lf 10551960982613441822734) (lf 112162668904506) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 11953868503918762827780) (lf 5903624714399380570126) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 8523604055) (lf 3195149))) (node (node (node (lf 303109) (lf 3490145) (lf 303109) (lf 303109)) (node (lf 8707709976289488486564) (lf 8855473077860397006892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 114359276273686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905372803241)) (node (node (lf 13892722831) (lf 14362402902) (lf 13892722831) (lf 13892722831)) (node (lf 103915996995749) (lf 954875277229064268) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 107763951239216) (lf 48933972254741) (lf 48933972254741)) (lf 1085498367919587536)) (node (node (lf 5972893719) (lf 1008923973201428566) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 1130525562596212762) (lf 68723570860077) (lf 68723570860077)) (lf 136904298930391) (lf 136905775456441)) (node (node (lf 10773096719422698307588) (lf 126457528238156) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127007486189767) (lf 96766553096206) (lf 127007486189767) (lf 127007486189767)) (lf 6510288977) (lf 3178785))) (node (node (node (lf 598023) (lf 3457393) (lf 598023) (lf 598023)) (node (lf 12819161231) (lf 954862083089530932) (lf 12819161231) (lf 12819161231)) (node (lf 8781587041621250719886) (lf 7969849208440028119066) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1958091)) (node (node (lf 11879456911) (lf 918828890909671468) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930775) (lf 9371954909019137376334) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587207) (lf 108864268189756) (lf 48934106587207) (lf 48934106587207)) (lf 2007251)) (node (node (lf 14564139161) (lf 117659287601196) (lf 14564139161) (lf 14564139161)) (node (lf 8523341879) (lf 16845881406) (lf 8523341879) (lf 8523341879)) (lf 9150593986187708924056) (lf 2089211)) (node (node (lf 1035920284480454790) (lf 131955623329876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 84672327663636) (lf 5973286981) (lf 5973286981)) (lf 15906709701) (lf 3522869))) (node (node (node (lf 1646745) (lf 3416479) (lf 1646745) (lf 1646745)) (node (lf 1450153) (lf 963886874261880886) (lf 1450153) (lf 1450153)) (node (lf 132505178595533) (lf 7969849211738563002400) (lf 132505178595533) (lf 132505178595533)) (lf 1941709)) (node (node (lf 10403111059) (lf 117656670355510) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 9298276022413756923988) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631447) (lf 122060286967896) (lf 122609976631447) (lf 122609976631447)) (lf 16980582645)) (node (node (lf 4228128791) (lf 126455917625396) (lf 4228128791) (lf 4228128791)) (node (lf 104466222612656) (lf 7231862344203410636812) (lf 104466222612656) (lf 104466222612656)) (lf 69825498701915) (lf 1148555360443678942)) (node (node (lf 15637749925) (lf 17046683738) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 122055723565076) (lf 6107537483) (lf 6107537483)) (lf 108203214782563847118798918) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 90119) (lf 90119)) (node (lf 1417387) (lf 139653010145376) (lf 1417387) (lf 1417387)) (node (lf 13893198019) (lf 8191048005539336503318) (lf 13893198019) (lf 13893198019)) (lf 135805324288199)) (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 16174686381) (lf 126450683035702) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 118757993938976) (lf 123709085556937) (lf 123709085556937)) (lf 7584211047)) (node (node (lf 7748434236364146507923) (lf 138547391594550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614280857) (lf 1144031961552732246) (lf 136901614280857) (lf 136901614280857)) (lf 135804116066455) (lf 16980549845)) (node (node (lf 1812127759) (lf 12482723894) (lf 1812127759) (lf 1812127759)) (node (lf 1597507) (lf 96766418878476) (lf 1597507) (lf 1597507)) (lf 69825498701903) (lf 3162371))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 837764092583657516) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 8560117995003019984918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15638257865)) (node (node (lf 81000834017446539126980612) (lf 442373) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286629) (lf 9150539925943575281722) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 101166210285606) (lf 14430150867) (lf 14430150867)) (lf 1974385)) (node (node (lf 5838921751) (lf 963886877416013908) (lf 5838921751) (lf 5838921751)) (node (lf 105015911276715) (lf 9372081019704308629600) (lf 105015911276715) (lf 105015911276715)) (lf 66526426865737) (lf 16712130791)) (node (node (lf 15100813457) (lf 123157785346106) (lf 15100813457) (lf 15100813457)) (node (lf 13758963909) (lf 8191029986742780477454) (lf 13758963909) (lf 13758963909)) (lf 140202699579599) (lf 3162383))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 11879669927) (lf 1135006070465806388) (lf 11879669927) (lf 11879669927)) (node (lf 114912858267791) (lf 8191075029336124031002) (lf 114912858267791) (lf 114912858267791)) (lf 909387)) (node (node (lf 2214731791) (lf 16107233392) (lf 2214731791) (lf 2214731791)) (node (lf 101716973625493) (lf 1135019264605634636) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 127555160834096) (lf 117112149942421) (lf 117112149942421)) (lf 974965)) (node (node (lf 5972959257) (lf 138547391594586) (lf 5972959257) (lf 5972959257)) (node (lf 16980091067) (lf 16845684774) (lf 16980091067) (lf 16980091067)) (lf 136904298930389) (lf 136904835801273)) (node (node (lf 99517413531813) (lf 116562057658446) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 107761669537806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 123710025179345) (lf 3260709))) (node (node (node (lf 1253511) (lf 3539315) (lf 1253511) (lf 1253511)) (node (lf 1071961176731369614) (lf 8855401024664405458996) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412365) (lf 114359544709146) (lf 53331750412365) (lf 53331750412365)) (lf 1941613)) (node (node (lf 11879587985) (lf 837768495663366196) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 8855401042256591503444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 7969930293024530235454) (lf 52232641372183) (lf 52232641372183)) (lf 2056403)) (node (node (lf 102264984453258) (lf 136350985551916) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819341497) (lf 16846094424) (lf 12819341497) (lf 12819341497)) (lf 8389402715) (lf 1139548161054703804)) (node (node (lf 7046766631) (lf 123159664394326) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 91269397528596) (lf 14027399367) (lf 14027399367)) (lf 15906414757) (lf 3227961)))) (node (node (node (node (lf 286731) (lf 3227975) (lf 286731) (lf 286731)) (node (lf 1400995) (lf 136355548954736) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 8191075027137100775446) (lf 44535388872717) (lf 44535388872717)) (lf 135805189808295)) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 1135030259721961526) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 96768029491236) (lf 132506252353737) (lf 132506252353737)) (lf 7449927759)) (node (node (lf 83418980840614172431630340) (lf 954865384510095418) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 9372026971011221946454) (lf 1531963) (lf 1531963)) (lf 9076770979996205891734) (lf 16443416757)) (node (node (lf 6375563279) (lf 14362001462) (lf 6375563279) (lf 6375563279)) (node (lf 14161584323) (lf 104463000387596) (lf 14161584323) (lf 14161584323)) (lf 69825364451415) (lf 3383707))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 8855364991469339918380) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 7969849206241004863510) (lf 1695823) (lf 1695823)) (lf 136904835915945)) (node (node (lf 774698310208405636) (lf 12482723845) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337380) (lf 1080966172667232314) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 104464745218086) (lf 14430134419) (lf 14430134419)) (lf 13577312605488510795824)) (node (node (lf 963853893275631750) (lf 1080980467727859796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 16845488142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 103972048137830297584074776) (lf 16577781975)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 8191048001141289992206) (lf 1630279) (lf 1630279)) (lf 139653010940110) (lf 3227925))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 11879637135) (lf 837768492777685044) (lf 11879637135) (lf 11879637135)) (node (lf 122609439695047) (lf 91269800181786) (lf 122609439695047) (lf 122609439695047)) (lf 614443)) (node (node (lf 3288473613) (lf 16912449543) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 9371909873022863589454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070630109380) (lf 104465953177656) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 974931)) (node (node (lf 12416393367) (lf 1144050653250650119) (lf 12416393367) (lf 12416393367)) (node (lf 16980091053) (lf 1130507972423172152) (lf 16980091053) (lf 16980091053)) (lf 136904298930377) (lf 1121531562716496056)) (node (node (lf 6641602578041397330052) (lf 131955220676686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 122055320911886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 123709958062288) (lf 3211569))) (node (node (node (lf 1253509) (lf 3424633) (lf 1253509) (lf 1253509)) (node (lf 62125695672361) (lf 8855473082258443518004) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434513) (lf 90170691190816) (lf 62127843434513) (lf 62127843434513)) (lf 8389501005)) (node (node (lf 1543675923) (lf 98964972716084) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1080980466318393428) (lf 1515577) (lf 1515577)) (node (lf 122610110882003) (lf 127556100358206) (lf 122610110882003) (lf 122610110882003)) (lf 2007157)) (node (node (lf 102264984453258) (lf 102266661453876) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819308705) (lf 8191020978444014092300) (lf 12819308705) (lf 12819308705)) (lf 6510256205) (lf 2089087)) (node (node (lf 7046832169) (lf 138552827412566) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 7010609506107596963860) (lf 14564270277) (lf 14564270277)) (lf 129757942939812) (lf 3359035)))) (node (node (node (node (lf 548899) (lf 3457359) (lf 548899) (lf 548899)) (node (lf 12550758539) (lf 139654620758136) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 6936723451720333836310) (lf 114912724082829) (lf 114912724082829)) (lf 1908841)) (node (node (lf 11476787339) (lf 116557158711303) (lf 11476787339) (lf 11476787339)) (node (lf 12550840499) (lf 1135043453861691446) (lf 12550840499) (lf 12550840499)) (node (lf 8855378520966094717072) (lf 103365099356196) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16175194319)) (node (node (lf 117110136316053) (lf 1135009369605242938) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 1144037459110920282) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53332287348821) (lf 8121147479)) (node (node (lf 6375858199) (lf 16643981366) (lf 6375858199) (lf 6375858199)) (node (lf 1613893) (lf 127552744914956) (lf 1613893) (lf 1613893)) (lf 8523604059) (lf 3260681))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 9150548925446248644652) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 107762206408726) (lf 52232104501263) (lf 52232104501263)) (lf 16712016073)) (node (node (lf 1171471) (lf 13690830855) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 9298239979323086733370) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972369429) (lf 101166881374256) (lf 48933972369429) (lf 48933972369429)) (lf 132507057856689)) (node (node (lf 1677910037) (lf 1135023662652096519) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 1130491477735243802) (lf 1548349) (lf 1548349)) (lf 136903762043093) (lf 13872496543863466164280)) (node (node (lf 801734203301724323) (lf 117661435084876) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 98530627489893313900199942) (lf 87970459942926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 6510338081) (lf 3162391))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 16040468623) (lf 9371783757939645825076) (lf 16040468623) (lf 16040468623)) (node (lf 131406606491791) (lf 101165404979226) (lf 131406606491791) (lf 131406606491791)) (lf 1941707)) (node (node (lf 5436219409) (lf 17046757502) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 1135020364117262414) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 122058139484216) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 111830139851395718072385586)) (node (node (lf 14563877013) (lf 112161729380396) (lf 14563877013) (lf 14563877013)) (node (lf 4228341815) (lf 1130522266477199422) (lf 4228341815) (lf 4228341815)) (lf 9150593986187843240088) (lf 1007707)) (node (node (lf 10847144912192706764806) (lf 14227816532) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5973286983) (lf 82473304375316) (lf 5973286983) (lf 5973286983)) (lf 843875) (lf 3391797))) (node (node (node (lf 1384593) (lf 3219847) (lf 1384593) (lf 1384593)) (node (lf 11216124826914660876304) (lf 1135009369000722486) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553310987325458780586000) (lf 101165807632416) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16175177933)) (node (node (lf 10403094675) (lf 102263507337270) (lf 10403094675) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 9298194957620464107604) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110881943) (lf 118760544075846) (lf 122610110881943) (lf 122610110881943)) (lf 8389566549)) (node (node (lf 4228128795) (lf 117659824472116) (lf 4228128795) (lf 4228128795)) (node (lf 12685025441) (lf 6493974566855176880140) (lf 12685025441) (lf 12685025441)) (lf 1826911) (lf 14093884496544365527102)) (node (node (lf 15637749927) (lf 16107044954) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 107762072190996) (lf 15638143177) (lf 15638143177)) (lf 57731273252903) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 7896017206044386557996) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 8191147084731138834454) (lf 130306155323533) (lf 130306155323533)) (lf 66528037642281)) (node (node (lf 7453250302387237781643) (lf 12080021509) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 9298086856935755857978) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 122056797306916) (lf 1728595) (lf 1728595)) (lf 1958119)) (node (node (lf 954862087049461892) (lf 1080976069681348684) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105016045559979) (lf 1144046255204073562) (lf 105016045559979) (lf 105016045559979)) (lf 66526426882073) (lf 8523800631)) (node (node (lf 1318945) (lf 113262180548666) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 81373390077966) (lf 117111747289283) (lf 117111747289283)) (lf 8523604047) (lf 3244301))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 8707655931444491223180) (lf 9372080991117006307372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300615) (lf 118757322850326) (lf 114912858300615) (lf 114912858300615)) (lf 9150666052579047833768)) (node (node (lf 13892706443) (lf 1089626) (lf 13892706443) (lf 13892706443)) (node (lf 103915996995733) (lf 8265096220299510841420) (lf 103915996995733) (lf 103915996995733)) (node (lf 5704818709) (lf 108863462883376) (lf 5704818709) (lf 5704818709)) (lf 1085498367919587504)) (node (node (lf 2214797333) (lf 1135024762768031830) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810925) (lf 16845586458) (lf 68723570810925) (lf 68723570810925)) (lf 123709622509721) (lf 136905775325369)) (node (node (lf 10773132748219717271556) (lf 131955086458956) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023060679) (lf 101164599672846) (lf 127008023060679) (lf 127008023060679)) (lf 6510288929) (lf 3211553))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 16040386703) (lf 8486457135990288580660) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297806) (lf 8191210137324945391642) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1958059)) (node (node (lf 14026940559) (lf 954857687928700972) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 8855473096552094679118) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 114361826410556) (lf 48934106587159) (lf 48934106587159)) (lf 2007219)) (node (node (lf 1269787) (lf 11543461932) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 16845930564) (lf 1564859) (lf 1564859)) (lf 6376087579) (lf 2056379)) (node (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 7969714097152671875092) (lf 5973352521) (lf 5973352521)) (lf 15906709669) (lf 3408183))) (node (node (node (lf 1646761) (lf 3441021) (lf 1646761) (lf 1646761)) (node (lf 1450129) (lf 1035944469373550646) (lf 1450129) (lf 1450129)) (node (lf 114912858316945) (lf 8191210140623480274976) (lf 114912858316945) (lf 114912858316945)) (lf 1941677)) (node (node (lf 12013723795) (lf 8926216246) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 1008923970718351446) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 127557845188696) (lf 118211661586583) (lf 118211661586583)) (lf 2040053)) (node (node (lf 6375612439) (lf 131953475846196) (lf 6375612439) (lf 6375612439)) (node (lf 104466222612640) (lf 7305649320498383061004) (lf 104466222612640) (lf 104466222612640)) (lf 6510338139) (lf 1148555360443678910)) (node (node (lf 12416589993) (lf 126458870415456) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 127553281785876) (lf 6107553867) (lf 6107553867)) (lf 108203214782563847118798886) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 11611234467) (lf 131956831289446) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 8559982887014198624278) (lf 13893197963) (lf 13893197963)) (lf 135805324288167)) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 16174686377) (lf 131948912263222) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 122056528871456) (lf 132506252353741) (lf 132506252353741)) (lf 8523751535)) (node (node (lf 1220629) (lf 139646903238710) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 8855446079352376918102) (lf 16711622825) (lf 16711622825)) (lf 9076798002144061571270) (lf 16980549813)) (node (node (lf 4228079639) (lf 13690830902) (lf 4228079639) (lf 4228079639)) (node (lf 4765294659) (lf 8191183108030599725068) (lf 4765294659) (lf 4765294659)) (lf 6510338127) (lf 3260675))) (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1135001672419295276) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697804) (lf 101165136543766) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 15638257833)) (node (node (lf 9887797121270329483268) (lf 1089590) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538930286613) (lf 963872580879171642) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916739) (lf 7010609516003201613862) (lf 14295916739) (lf 14295916739)) (lf 62129454063665)) (node (node (lf 84023517546404981246148614) (lf 116557158760532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 9372026979807314968678) (lf 105015911276699) (lf 105015911276699)) (lf 66526963769417) (lf 16712130775)) (node (node (lf 123156108083344) (lf 126456320278586) (lf 123156108083344) (lf 123156108083344)) (node (lf 14295834821) (lf 82472901722126) (lf 14295834821) (lf 14295834821)) (lf 1144037465621446862) (lf 3244303))) (node (node (node (lf 122887) (lf 3506535) (lf 122887) (lf 122887)) (node (lf 12819243179) (lf 1144013269854765108) (lf 12819243179) (lf 12819243179)) (node (lf 131406606508239) (lf 87971265249306) (lf 131406606508239) (lf 131406606508239)) (lf 909355)) (node (node (lf 3288473615) (lf 16644104312) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025301) (lf 9298167931624653324364) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 7010609525898806263864) (lf 134704738771141) (lf 134704738771141)) (lf 958563)) (node (node (lf 5973155865) (lf 1135039056419192944) (lf 5973155865) (lf 5973155865)) (node (lf 103916399665325) (lf 11811971120) (lf 103916399665325) (lf 103916399665325)) (lf 123709622493337) (lf 1121531563521933528)) (node (node (lf 11611218085) (lf 117661569302606) (lf 11611218085) (lf 11611218085)) (node (lf 8486430125394151096454) (lf 108861181181966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 123710025179297) (lf 3309861))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 1071961176731336846) (lf 1080962874132348980) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434573) (lf 118757591285786) (lf 62127843434573) (lf 62127843434573)) (lf 8389533805)) (node (node (lf 14027071633) (lf 918833288956182580) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 9298122900026426048596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 114361960628286) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056371)) (node (node (lf 10403070090) (lf 138550008840236) (lf 10403070090) (lf 10403070090)) (node (lf 12819341489) (lf 16846143582) (lf 12819341489) (lf 12819341489)) (lf 6107603021) (lf 139105000128700)) (node (node (lf 3288670245) (lf 126458199326806) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 96766955749396) (lf 14564270279) (lf 14564270279)) (lf 16443285669) (lf 3277113)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 1532075) (lf 138554572243056) (lf 1532075) (lf 1532075)) (node (lf 5436448781) (lf 87970996813846) (lf 5436448781) (lf 5436448781)) (lf 1108016365787996358)) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 1144037459110920246) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353681) (lf 7010591500505180471332) (lf 132506252353681) (lf 132506252353681)) (lf 8523735119)) (node (node (lf 10182981059645284720644) (lf 963872583764852794) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638710399003) (lf 9298276023513268551766) (lf 34638710399003) (lf 34638710399003)) (lf 9076798002144061472918) (lf 2023543)) (node (node (lf 6375858203) (lf 737334) (lf 6375858203) (lf 6375858203)) (node (lf 13624729795) (lf 107761535320076) (lf 13624729795) (lf 13624729795)) (lf 6376087639) (lf 3178761))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 9298113870836938735660) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784583) (lf 8191210135125922136086) (lf 52232238784583) (lf 52232238784583)) (lf 16712081641)) (node (node (lf 918813498284261508) (lf 12483338298) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 1116994970223067194) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 963886882651390098) (lf 118758396592166) (lf 963886882651390098) (lf 963886882651390098)) (lf 132507192074417)) (node (node (lf 117657945956486) (lf 1117009264746889300) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227824150619963546) (lf 16845537300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 103972048137830297449857048) (lf 2039929)) (node (node (lf 12013838499) (lf 139650460008506) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 84671925010446) (lf 47834058006599) (lf 47834058006599)) (lf 139652943757518) (lf 3277077))) (node (node (node (lf 1171591) (lf 3391851) (lf 1171591) (lf 1171591)) (node (lf 16040468647) (lf 8264979113515059462196) (lf 16040468647) (lf 16040468647)) (node (lf 113813078204559) (lf 7010555466210603302938) (lf 113813078204559) (lf 113813078204559)) (lf 109412288176133264657432618)) (node (node (lf 5435957261) (lf 16912539772) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 1008919572671840334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 972894631594852500) (lf 108863999754296) (lf 972894631594852500) (lf 972894631594852500)) (lf 974899)) (node (node (lf 14563877015) (lf 98967589650476) (lf 14563877015) (lf 14563877015)) (node (lf 139100905971885) (lf 882806688678707256) (lf 139100905971885) (lf 139100905971885)) (lf 136904298930329) (lf 1121530463204868280)) (node (node (lf 1368103) (lf 136353267253326) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 127552879132686) (lf 1646665) (lf 1646665)) (lf 123709958062240) (lf 3244337))) (node (node (node (lf 1384581) (lf 3449251) (lf 1384581) (lf 1384581)) (node (lf 62125695672337) (lf 9298276004821570879540) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 91270202834976) (lf 62128917192781) (lf 62128917192781)) (lf 8389500973)) (node (node (lf 1812111379) (lf 1035926879268028468) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 1117009263874228308) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748119) (lf 114362363281476) (lf 119311441748119) (lf 119311441748119)) (lf 8389599349)) (node (node (lf 102264984453258) (lf 112162266251316) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819243169) (lf 6051207673089068548108) (lf 12819243169) (lf 12819243169)) (lf 8389402709) (lf 14093884496544902529118)) (node (node (lf 7046897705) (lf 139652339056726) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 103364025614356) (lf 15638012101) (lf 15638012101)) (lf 134155989450916) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 91269531746326) (lf 112713566560397) (lf 112713566560397)) (lf 66528037642343)) (node (node (lf 13624270987) (lf 136348368306183) (lf 13624270987) (lf 13624270987)) (node (lf 12148170915) (lf 7822347331036307374138) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966672) (lf 8191210142822503530532) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1974511)) (node (node (lf 810731505810817156) (lf 1144016568860000314) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 1117019159478976602) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 66526426882133) (lf 8121147447)) (node (node (lf 6375858191) (lf 16912449590) (lf 6375858191) (lf 6375858191)) (node (lf 97926090784102505085681668) (lf 5534689832924518449166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69825364418639) (lf 3293449))) (node (node (node (lf 106501) (lf 3539291) (lf 106501) (lf 106501)) (node (lf 103915460010125) (lf 1135001672419590188) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 8191246163922941165590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16712016041)) (node (node (lf 9961593089371192508422) (lf 13691314252) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447603) (lf 9298276008120105762874) (lf 103916265447603) (lf 103916265447603)) (node (lf 5973385285) (lf 103365904662576) (lf 5973385285) (lf 5973385285)) (lf 132507057660081)) (node (node (lf 2214797335) (lf 1144030862511161428) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504365) (lf 1130507970409906202) (lf 33539064504365) (lf 33539064504365)) (lf 119311441764505) (lf 13872496543863466033208)) (node (node (lf 1351717) (lf 13690945612) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 90169483231246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 53332690018385) (lf 3359007))) (node (node (node (lf 204807) (lf 3408241) (lf 204807) (lf 204807)) (node (lf 11476983951) (lf 8855364995867386429492) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297862) (lf 7674692296060883664922) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1941675)) (node (node (lf 9731956877) (lf 94566925910060) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 1144027563506221134) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070629994644) (lf 104466221613116) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2023669)) (node (node (lf 12416458905) (lf 113261241024556) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705591) (lf 1130525565012131902) (lf 69823216705591) (lf 69823216705591)) (lf 9150562459341049888920) (lf 1007675)) (node (node (lf 15503532199) (lf 123159530176596) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 5903651739295679725588) (lf 7047028807) (lf 7047028807)) (lf 811075) (lf 3424565))) (node (node (node (lf 1646737) (lf 3375485) (lf 1646737) (lf 1646737)) (node (lf 1450157) (lf 954876376337989686) (lf 1450157) (lf 1450157)) (node (lf 101553901350691461164236816) (lf 103364830920736) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16175177901)) (node (node (lf 12013707411) (lf 112159112134710) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750364184) (lf 9150666041026793046100) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 119311441649815) (lf 122059079008326) (lf 119311441649815) (lf 119311441649815)) (lf 8389566517)) (node (node (lf 6375612443) (lf 12080332852) (lf 6375612443) (lf 6375612443)) (node (lf 12416589985) (lf 7674566187574735667212) (lf 12416589985) (lf 12416589985)) (lf 53332690034775) (lf 115457101795695841518534718)) (node (node (lf 11879653541) (lf 16643981402) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 108861583835156) (lf 1663051) (lf 1663051)) (lf 61029808136231) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 810742496966901804) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 96767089967126) (lf 130305886822541) (lf 130305886822541)) (lf 13282196222757367775272)) (node (node (lf 1155085) (lf 12080685108) (lf 1155085) (lf 1155085)) (node (lf 837768498751226002) (lf 7896161328929044070458) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839167571) (lf 127554355527716) (lf 5839167571) (lf 5839167571)) (lf 17114718415)) (node (node (lf 954862087250813060) (lf 1117004866700378188) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105016045559963) (lf 1135043453861691482) (lf 105016045559963) (lf 105016045559963)) (lf 53332287332425) (lf 7986798679)) (node (node (lf 6509830161) (lf 116560715481146) (lf 6509830161) (lf 6509830161)) (node (lf 13758931139) (lf 5682272792713718054926) (lf 13758931139) (lf 13758931139)) (lf 123710025162959) (lf 3260685))) (node (node (node (lf 1155205) (lf 3359079) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488486540) (lf 837768490630168628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300559) (lf 122055857782806) (lf 114912858300559) (lf 114912858300559)) (lf 909421)) (node (node (lf 927820697673220230) (lf 1106010) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 99517816152213) (lf 9298113888429124780108) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974708232082422267924) (lf 114361021104176) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1085498367919390896)) (node (node (lf 3825410069) (lf 123154228576346) (lf 3825410069) (lf 3825410069)) (node (lf 1423205656064065580) (lf 10738229280) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 136903762043081) (lf 136905641238745)) (node (node (lf 99517413499043) (lf 136353133035596) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 103363622961166) (lf 127007486173379) (lf 127007486173379)) (lf 6510223393) (lf 3244321))) (node (node (node (lf 598041) (lf 3391859) (lf 598041) (lf 598041)) (node (lf 855780697633505422) (lf 8855392017465150701620) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125265038) (lf 8560145018799807512602) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056395)) (node (node (lf 10805715085) (lf 94566926204972) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680295) (lf 9372026966613175435342) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775721031) (lf 118759872987196) (lf 52232775721031) (lf 52232775721031)) (lf 2056439)) (node (node (lf 6107389979) (lf 123156845821996) (lf 6107389979) (lf 6107389979)) (node (lf 17114325179) (lf 16845946950) (lf 17114325179) (lf 17114325179)) (lf 104576584825607806998102042) (lf 2072701)) (node (node (lf 2751782949) (lf 138552693194836) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 87970862596116) (lf 7047094345) (lf 7047094345)) (lf 16443580613) (lf 3424567))) (node (node (node (lf 7379454317793767374980) (lf 3473789) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1974449) (lf 1117009263874179126) (lf 1974449) (lf 1974449)) (node (lf 123709085573321) (lf 104464342564896) (lf 123709085573321) (lf 123709085573321)) (lf 16980484301)) (node (node (lf 14161207443) (lf 126452763508790) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1080981565830021206) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 127558247841886) (lf 135804653068487) (lf 135804653068487)) (lf 16712114389)) (node (node (lf 4228128783) (lf 136351522422836) (lf 4228128783) (lf 4228128783)) (node (lf 104466222547104) (lf 8191093036038052151308) (lf 104466222547104) (lf 104466222547104)) (lf 53332690001999) (lf 1148555360443547838)) (node (node (lf 15637815465) (lf 131956428636256) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 5903651740395191353366) (lf 13893214411) (lf 13893214411)) (lf 108203214782563297027211302) (lf 3178821))))) (node (node (node (node (node (lf 548871) (lf 3162439) (lf 548871) (lf 548871)) (node (lf 12550774955) (lf 138553901154406) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 84672461881366) (lf 1679437) (lf 1679437)) (lf 128108608413863)) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 16174686353) (lf 136347495645238) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556881) (lf 127554087092256) (lf 123709085556881) (lf 123709085556881)) (lf 7584211023)) (node (node (lf 10182836929063844724740) (lf 918836587491065914) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 9371954913417183887446) (lf 16711622809) (lf 16711622809)) (lf 8191327264458147414166) (lf 2007253)) (node (node (lf 6375563287) (lf 13825065014) (lf 6375563287) (lf 6375563287)) (node (lf 13356277955) (lf 101164465455116) (lf 13356277955) (lf 13356277955)) (lf 8523620447) (lf 3416479))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 8855274919476792344620) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 7010609507207108591638) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 136905372803303)) (node (node (lf 112711552835723) (lf 442375) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638464533) (lf 8855401027962940342330) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 103365233573926) (lf 14295916691) (lf 14295916691)) (lf 13577312605488510992464)) (node (node (lf 118207768879251) (lf 1008922873689800788) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911211163) (lf 9298276032309361573990) (lf 105015911211163) (lf 105015911211163)) (lf 103971162662587912732344344) (lf 17114783975)) (node (node (lf 2617548835) (lf 131953878499386) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 5903651735997144842254) (lf 14295867589) (lf 14295867589)) (lf 123160269340878) (lf 3178773))) (node (node (node (lf 188423) (lf 3178857) (lf 188423) (lf 188423)) (node (lf 11879669903) (lf 7822257255745224917044) (lf 11879669903) (lf 11879669903)) (node (lf 122609573945487) (lf 8191093043734633545754) (lf 122609573945487) (lf 122609573945487)) (lf 811083)) (node (node (lf 5435957263) (lf 16912449541) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 9298113889528636407886) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 103366441533496) (lf 119311307415701) (lf 119311307415701)) (lf 958515)) (node (node (lf 10268893333) (lf 1135043454465704056) (lf 10268893333) (lf 10268893333)) (node (lf 12685058221) (lf 11812167728) (lf 12685058221) (lf 12685058221)) (lf 136903762026697) (lf 1121531563521933496)) (node (node (lf 12148088997) (lf 13825163342) (lf 12148088997) (lf 12148088997)) (node (lf 8486466154191170060422) (lf 114358739402766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 123710025113761) (lf 3162407))) (node (node (node (lf 1646727) (lf 3375481) (lf 1646727) (lf 1646727)) (node (lf 1071961176328683662) (lf 1116991671688183860) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434569) (lf 122056126218266) (lf 62127843434569) (lf 62127843434569)) (lf 7584194637)) (node (node (lf 14027202705) (lf 954862085975212084) (lf 14027202705) (lf 14027202705)) (node (lf 93696104703966975552176150) (lf 1008922871206723668) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 118760007204926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1728691)) (node (node (lf 12483518610) (lf 139649520484396) (lf 12483518610) (lf 12483518610)) (node (lf 12819341473) (lf 78074720927756) (lf 12819341473) (lf 12819341473)) (lf 8389353557) (lf 139105000063164)) (node (node (lf 3825541157) (lf 131955757547606) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 7010591491709087449108) (lf 15638012103) (lf 15638012103)) (lf 134156258181316) (lf 3309881)))) (node (node (node (node (lf 286739) (lf 3408207) (lf 286739) (lf 286739)) (node (lf 1400971) (lf 139654083887216) (lf 1400971) (lf 1400971)) (node (lf 5167947789) (lf 8191093041535610290198) (lf 5167947789) (lf 5167947789)) (lf 1108016365787996326)) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 1135033558256894006) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906966728) (lf 101166076067876) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16175194343)) (node (node (lf 117108257235091) (lf 1008908580038639674) (lf 117108257235091) (lf 117108257235091)) (node (lf 33539064422427) (lf 1080987063388209242) (lf 33539064422427) (lf 33539064422427)) (lf 9076798001593970114710) (lf 8523817079)) (node (node (lf 4228046863) (lf 15033172022) (lf 4228046863) (lf 4228046863)) (node (lf 14161600707) (lf 114358605185036) (lf 14161600707) (lf 14161600707)) (lf 69825364451407) (lf 3211529))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 8486466138791496826924) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 8560145016600784257046) (lf 44535523106831) (lf 44535523106831)) (lf 16175145161)) (node (node (lf 918828891447050372) (lf 12482723847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568007182266614972436) (lf 1135009369000984634) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1744981) (lf 122056931524646) (lf 1744981) (lf 1744981)) (lf 132507191877809)) (node (node (lf 117657878806662) (lf 1117009263874179079) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224218816401005428890) (lf 10067140630) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123709622509781) (lf 66527500640313)) (node (node (lf 11476983971) (lf 113263388508236) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 7010483402019495477262) (lf 56630687899719) (lf 56630687899719)) (lf 1843297) (lf 3293461))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 12819243151) (lf 8855274923874838855732) (lf 12819243151) (lf 12819243151)) (node (lf 122609439694991) (lf 96767358402586) (lf 122609439694991) (lf 122609439694991)) (lf 1958125)) (node (node (lf 3288604689) (lf 17046683653) (lf 3288604689) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 1080977167783510094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070630109332) (lf 114361557975096) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 811059)) (node (node (lf 10805780629) (lf 11543167020) (lf 10805780629) (lf 10805780629)) (node (lf 1135011022429913260) (lf 12348842040) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 9150593986187843240136) (lf 1024123)) (node (node (lf 10846928731713944436742) (lf 138552290541646) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4899528773) (lf 5682272796012252938260) (lf 4899528773) (lf 4899528773)) (lf 1013431976446263456) (lf 3260721))) (node (node (node (lf 1646725) (lf 3473785) (lf 1646725) (lf 1646725)) (node (lf 1369121227708629008) (lf 9372080995515052818484) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 62127843418129) (lf 7674638256163890004000) (lf 62127843418129) (lf 62127843418129)) (lf 1974509)) (node (node (lf 1812127763) (lf 1080962875541815348) (lf 1812127763) (lf 1812127763)) (node (lf 66524279119913) (lf 1135023662652145748) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110881991) (lf 122058944790596) (lf 122610110881991) (lf 122610110881991)) (lf 8121131093)) (node (node (lf 2214813719) (lf 113261777895476) (lf 2214813719) (lf 2214813719)) (node (lf 12685090993) (lf 82472767504396) (lf 12685090993) (lf 12685090993)) (lf 8389402701) (lf 14093884496544902529086)) (node (node (lf 11342766245) (lf 15033172058) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 8191210134026410508308) (lf 14564335817) (lf 14564335817)) (lf 134156257886372) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 810742494550982700) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323589) (lf 6789194535126662774806) (lf 130306155323589) (lf 130306155323589)) (lf 66527500754985)) (node (node (lf 11476885643) (lf 11543814188) (lf 11476885643) (lf 11476885643)) (node (lf 12148170899) (lf 927843783860142138) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906933904) (lf 104464611000356) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17114718439)) (node (node (lf 954846693886673028) (lf 963882479369502796) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178115550791936065562) (lf 1135033558256894042) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 66526963769431) (lf 8523800679)) (node (node (lf 10551960982613844508694) (lf 17046683702) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 11953868501719538221060) (lf 5682263785514463297550) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 6376054863) (lf 3326217))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 6936768500368374268044) (lf 9298167914032467279916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 108861718052886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905372803273)) (node (node (lf 9731956875) (lf 13825531982) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740181) (lf 9372080998813587701818) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385237) (lf 104465416306736) (lf 5973385237) (lf 5973385237)) (lf 132506789224625)) (node (node (lf 3825410071) (lf 117656670388310) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860085) (lf 1130522264061280282) (lf 68723570860085) (lf 68723570860085)) (lf 123709622509769) (lf 136905775456473)) (node (node (lf 88253503491431971867082756) (lf 123158993305676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 91268994875406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 53332690018337) (lf 3408159))) (node (node (node (lf 335879) (lf 3441009) (lf 335879) (lf 335879)) (node (lf 12819193999) (lf 7896161325630509187124) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 103364428267546) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056431)) (node (node (lf 10805715087) (lf 837764097616855084) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930791) (lf 8855446074954330406990) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 107764756545596) (lf 1761367) (lf 1761367)) (lf 2056437)) (node (node (lf 14563942553) (lf 116559775957036) (lf 14563942553) (lf 14563942553)) (node (lf 8523341883) (lf 12751495230) (lf 8523341883) (lf 8523341883)) (lf 9150593986187843141784) (lf 2072827)) (node (node (lf 15503515811) (lf 126458065109076) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 8191048004439824875540) (lf 5436416069) (lf 5436416069)) (lf 811043) (lf 3473717))) (node (node (node (lf 1384601) (lf 3391869) (lf 1384601) (lf 1384601)) (node (lf 16174686381) (lf 113255738097718) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573325) (lf 7674701306558673305632) (lf 123709085573325) (lf 123709085573325)) (lf 2072813)) (node (node (lf 14161191059) (lf 116557158711350) (lf 14161191059) (lf 14161191059)) (node (lf 94300641405253634983526424) (lf 9298239993616737894484) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415255) (lf 122059750096976) (lf 135804250415255) (lf 135804250415255)) (lf 7852433461)) (node (node (lf 2214780943) (lf 123157382692916) (lf 2214780943) (lf 2214780943)) (node (lf 855787295642878112) (lf 87970325725196) (lf 855787295642878112) (lf 855787295642878112)) (lf 53332690034767) (lf 140204310257855)) (node (node (lf 12416524453) (lf 16912449626) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 118757188632596) (lf 5302231115) (lf 5302231115)) (lf 65427854647335) (lf 3277117)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 8855247897879028072492) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 6936804516513626652694) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16175145191)) (node (node (lf 9887652990688889487364) (lf 12080021511) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 954865381624414266) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 96768163708966) (lf 6107603027) (lf 6107603027)) (lf 2089199)) (node (node (lf 1237015) (lf 1135019265209892940) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 1144052852273938522) (lf 103916399648923) (lf 103916399648923)) (lf 66526963769429) (lf 7986667575)) (node (node (lf 1297089471455625232) (lf 117660227125306) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14295802051) (lf 5903633721598635327502) (lf 14295802051) (lf 14295802051)) (lf 140202833862871) (lf 3293453))) (node (node (node (lf 1220741) (lf 3408231) (lf 1220741) (lf 1220741)) (node (lf 8707709974640019669132) (lf 954862082686631988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945543) (lf 127553416003606) (lf 122609573945543) (lf 122609573945543)) (lf 892971)) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 1008918473160212556) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 118759067680816) (lf 119311307530437) (lf 119311307530437)) (lf 1085498367650955440)) (node (node (lf 5972893717) (lf 131950321729626) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 10738425888) (lf 12685107381) (lf 12685107381)) (lf 136903762043033) (lf 136905641238713)) (node (node (lf 11611185315) (lf 138552156323916) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 8191210130727875624974) (lf 127008023044291) (lf 127008023044291)) (lf 53332287299617) (lf 3277089))) (node (node (node (lf 598057) (lf 3424627) (lf 598057) (lf 598057)) (node (lf 1071961176731369638) (lf 9298113875234985246772) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092016033906830) (lf 104463939911706) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1663147)) (node (node (lf 11879456909) (lf 1135001673023848492) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 9372081009808703979598) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775720983) (lf 122058407919676) (lf 52232775720983) (lf 52232775720983)) (lf 2023635)) (node (node (lf 50031738707987) (lf 126455380754476) (lf 50031738707987) (lf 50031738707987)) (node (lf 2089151) (lf 13959454800) (lf 2089151) (lf 2089151)) (lf 6510305365) (lf 14020088513050675347516)) (node (node (lf 3288670247) (lf 139652204838996) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 7010501419716539875348) (lf 7047159881) (lf 7047159881)) (lf 16443580581) (lf 3178809))) (node (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 11879686313) (lf 117653784674358) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353743) (lf 107762877497376) (lf 132506252353743) (lf 132506252353743)) (lf 16980484269)) (node (node (lf 12013756563) (lf 131950321729590) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 1117010363385856086) (lf 16711622837) (lf 16711622837)) (lf 122609976533143) (lf 16712114357)) (node (node (lf 6375612431) (lf 138550545711156) (lf 6375612431) (lf 6375612431)) (node (lf 104465954111648) (lf 90169349013516) (lf 104465954111648) (lf 104465954111648)) (lf 69825498701911) (lf 1148555359906676926)) (node (node (lf 15637881001) (lf 136354475212896) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 6493947550754970746902) (lf 13758980291) (lf 13758980291)) (lf 131407277777095) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p24593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d863ab8760887b013421e4e1d8e9e38726fbc66f1bed2dfe10e821916fd38be1ae81668f071e0c00a4e2d87fa109204ac0950cc138ae6258c6d02e22eda714c5171875389e25484ab0061389663a8cdb0b7e3372446c6890bf520563a8868d086e1dd44468814887b036c21e8e209c4710ec1c683c49c43025405e4e1f809a01441304e1d8ea61d545574e1b8df618b43a24b118b0e164c5884df38e4a1bf429987488e9b1bf46f9474b8e961b543a64e198ba237be2a58dee9c27384c4df4e178d260ff422d4e15803e00840b24e1393ba15944fb4e118d2611e435e4e0f8dfa151c3a24e0d808637da3b7c74f0edd382e48385711215381601f80431c091d7e3a7875e9c131c846c647c990b61f22703cc9317da0a9c6634e058a861332701c69308fe11726b7c69308fe1af23b7c75f1ade1dba409c85b102538062c5876c9beb00fc0208df49bff196c35e4de987b637a2693cd270da537a66f480609bfb01846f480a49bf71a443bd4df98e4a14e43a248418d2a09f435d4811908221b44084df78df618b42f34df585fe0b3a6f9c54309a137c634485f88f2321943c880608f6721c43d94def8a9a01f242ec87910ba1b4a6f6c8270f5321cc3d44a2994420cdc5144deb87b214b26f4c7990f1d20a6414886515871ef40cf4abb8ac62aea55fcae70ae22afa55dc5690ace2aea2b5c56b15862b142b28af09587157c2b08abc8ad72c44561856b15dd1f8e0a681288f9b1f8c3e64de7891a01f23eec86d0fb9217e436885f0da51f4e43c87d29bcb219441447a390e21e8a6f1c7170d12142c284857307561dd46c385f89bbf205c3ccc8730f311b5e0ab80e300f9008e6f186dd0cae1b5c6ef862d0d761ae42f387470bd207ec073804300fa008c0fd82ff0506072a6f1c6dd0cae1b5c31b86b907de1d126f0c0e500f9377e31686dd0dae1d140ac87468faf210c3eb4ddd8a5a1e4e03087931055376e41488651031376606d807c850f056403e416984fa0dfa0b3c169004a059a142c287050a01f213bc2771baf1a5413147f5862a1fd42ae44d583ca06da266c4cd0db213526eac38f070e132a6e9c29b05320ffa6c6c7590d3e36323fac7f50ff620d26e8c7590e4e1a5c3bd4daf8eaa0d5441c4d718eae35c2426cdaf0ef5208e43688228c9b1a1c232864d109a10d26e7c83b1029212e342858b0e32212a6e6c7fb0fe9372e13a825e9b9309d4131484390b6210a6b9c75506aa35ca441c755051e0d4c18847eb878218323b7c8830fd61d443b786cd0621371e69088749b8b1aa4134825e9b871c5c344876c9b83036405e4dbf876217e26dec09102c91d8e33887629b7711e422c4db987fa107a6dbc3ed00f936d63c980609b671ef43f1c8650fc536c60fc863a909b213443c880e8fcf20dc3f34d9f8a5e367a6d7c6e1065136b6342876c9b571a5435e484f909e19326d4c1231879369e394877890ef0ec467a47878f0e21da6d2c75b041a0d6c1964da3841a19826d0c3a7083d367e25185089b3b1b6c37384ce9b37144426747738ea21dca6ccc07500f206926cbc6910efd36560918c2c90731c6c3b847898f1220e26b4c0611ad20be26c9c0f902c9154e07c812e8a9f153c03c85528a1b129425380308a0f1d6c394835d0ef9101628686df0a0d100e2028403006136463a887170d121dba2fec5d30bf9363e34c83c10e5618426c6c3610ef5340e0f981ef0bd1212e681876c8f171e2c425864c90671e244194d8b90f220ba1ffc40107fe00c224ac495105d362601681649b0f35d44444d858e3216543b64d8390ee21e442a4d8199fe214a6adc6811ab535fe3428d7d8ea21dba6bdc7010cee17a26bcc20d04c535de6b788829aeb21b44204d019a0219326b9c28f0621139624e84e48edb1d443b64d718e061d826b7c88510e935b634d81d89ad71a6c69b4d698fca1e4e428879285a70e1c1e242c985921b6c16940f781ee03d43744d6785260ca26b2c03f0dfa1bfc08e4d6387c611042494d6189d613c437444ad820212fc2564d5f807e054403e4d5d8c0e0f9c6a5444b88960e341e14d5b8eb6081c3304d598d32355e1fe86608003003400084bb0729352e0288d4a9aab01440f8807c9aa703cc08a4d5183d20bca6a7c00b0002079c0db4d4d81e6054408a4d4b83b200bc1e34d4987c610fc24b4d4780a60f9c03e4d45990e1a946404d4386d231c26a0c7590e4e1ba269fc235015534f607982c3022934ee05580ad0d0208e2055c03d015534e61b58375196d1f0643987c09a6b014469a4d3783de01440d481d89a6b076400d807c900f21c44034d338eb21c846974d31890601f23f6c31903321fb443c87b69a5f1a7c1af877a9a5b1d5c33b87010ec534ae182830700f934a61f8807c9a4f217c43687ee9a4b03c408d4d2380e21542690c8850fd5347e3a8828f0e360c64686876e892b1e1c443448f891e01d424a4d1d85260b4268dc2ff059934660ae83189a2f1be43b2c7570ec9345609181969a270724688c3a70bdd343e37a866d06761d7a684c7511a1d341e3a88d090f1621d468387ed0f0e221c687c7710ee61b0c31e875e9a0f0c4c3638d069a1b221c685c8790fd934263a887eb11060c4c36687708ed31d5c3b445c183361702683c3150c7e1d7a682c3ed0c75340e32688871a0321e44264cff910a220a446c7891119) (q (ReplayFast.packedGroup 6 0x212278cc6e10dce1422438c3e110e13c5e40f88889e2b054c7184f13840e0cb2788c0dd01613c3e0a4812c9e1b0dac6634f0b81160592784c183175d3c1e198829b025d1e562e987949e0b0d841068d8d0dc20cc2273c49d09cd3c0e3ce87ac9e0308341984eff8e1e1dc275bc3611d6d3bf607c812a9df70a2c1724ef98e161ba277bc071022d1fae34c872b0fd53bd61ac88389de70a2c42f4e9f8c960c62426c3411d3d1da6382876886870d741a18eb9109a1da2778c71110bd3bbe07181a49ddb1c141a487689dd70cdc4bd4ee98406098a773c2030cc13b962a187449dc70c7c3744e558e12395269dc5330dfa128c3928df30a121ba41838d3a9db714e476d4ee187fa3a4634c8e909dbf1c242f34edd8e421df2767c35b1d9d3b6e39286fe9db31c8437f44e78246145427346ff8dfe0bfc3a44ed782460ec42744ed5828e04a2769c1c90bd13b46149832a9a271c1c6894ecf841a3a3a766c2010672220a765c1230a2e30aa57ac6ed0de62bd2764c38709a1346e37f8d1a8f07175c3c14ec78cbe08f2762c3531d870a3c1894ec1829a04b275fc35302ba317a75ec07300ee069275dc6130bd12136327865510993ae636a86db0ef6196c1944eb78d3e08344264eb58e0e133a759c4a3099d3ac61cd84ca9d5f01c424c4ead85260b32755c31d02cd3aa60a481289d4f1ea43c64ea5839219ec2f74ea380e21562750c6a10cc13a7e10383289d3b0a4c3744e9b840e3a3a74cc2111d2f084c2864e95811a02aa749c1bd04713a1e3918e869d230f0422a4e8f867e359a71cc6211c711de639386970ef13a361ad8e5c8def1bdc42f4e8b8c261d12743c6211d0d3a2666684e118493a1e34d860c9d0b14443984d779aee1d7a741c1ad03953a061c383c2904b1d7c6e383128f2b20943ca4e7f8946132a73ec16f186102de10780b704c539ee094850a9cf30d7c6e84e7781ee0adc08a4e7587561152739c3950ff20182738c85b1cdf1cc4736c83710cd39ae33c83a30bcd39a63a88357051a1dd442e88869ccf1e1c4344e6581f2398e0a581288b9f12042e74dcf834634aa422c1ff0c7510e61fd84a1107e21146c58dcf104a157421c818309d1398613182650416076272fc1510229397610683289cb70a341894e398cf238e272cc3a709a2395e07b81148fa31e3c3e882709cab07241654e53874e132a728c1250f661e12727c7250a7e1bec3a44e4d874e128c29787070995392e23b8e4987fa368633c8da09c8f024405e4e4588ee0ff422a4e438a861d2a720c27b04f201f271fc69f1b4d21de1e488769c7b0d7c3bfc69f0efd38ee33c87071c730e9c2f34e378e5234ba71ac3431a5938ce34e8da69bfb19f43b04df181ca06926f1c4ef0aad36fe38086770ec1350e5d98179174934f60cd837e84ff0a0413f807c9a7703ec0944d1f805a04a268cc0f9025134062028505095604a2446c6f90ec1221628b873090f307f431d48738e421a743bc44578cb2115a438c387078d21b6680883e90d7145439848658ea2378a431c0351bf91fd63aa87f490971d44425464d87ee19323f6c7550fd9218601e8d3a90b71c746df484d8eb2213242cc7551a3121461aa8d1e909f174c44648498ba637c226ac03909a920e63a88838823b00f408e44ad89d612b241ec1511a7920ee1b58d42862b1d5418a4107806e041a2fcc5d30bf106e601c81b8837700e40dd41b7807206da1cac03b07290e5e01d8396814700d4051409f806a027a050c0350141029601a80a4824b011c092410b806e042a05ac0450169074602481d0839f01240e7410d806e04321ccc03b0731074e02481d2821300dc08443b580960ed21d9c04b07650ede02583b68ee31d443b845fb8ba617ea41bc88510791ed644287b4802b214400a480390a2200a3e1c8510f851e76428879c9037214442447cf90a21f3a405c8511035200643288008f5721943d547fb90ca202a3ecc7fb0fb1209641d8824905f216c427482d90b6216240fc86d10d51f5643687d4900b21b440f47f98ff2201240ec7f9105920363fc881c8fff1fe440647d1906e1f423e2c8370f891f1e43987fe8f0721c43c1479790e21f1a369c8630da51e5643086d280c31e5c030478f8f2a01823c6c78f00c11e163c68060802b1e1400a46d18b260d5c0ae83130da21d4418a864b0d9a19143ba888710f220bc2ae43118eaa0c4218cc75506310c4e3aa8312862f1d5418b47758ea21dd22aec7530ab9388e0298e229c43013471047e3809e1f8a6fdc7591bf537d637f8df49b8301346e04e1788f2385a708c6731c2109de10182769b2f1d646cb47638eae1d8a6d3c7591b4d35b60288d6c85a7014c1694553809e154a6c2c68d1b09359e3ad8d668897014c2254d4d807e35326aec1f31ab9354e01f8d529a5f1d6469741d980a207621e3c053078d0f2e02983ca878b014c1e243c380a60f0a1e4c05307911df63ac877c8ef71d643bd477f8eb21dfa3bcc7590ef11e063ac878086631d6c19840af807a02ba056c03d0159046e01f811a822f00fc08b4115807e0452692c03f1a4904ae027812a825f013c097412d809e04b205ec04d017902c601e80b0823300fc08c4129809e04a2718c03f0239072e02081ca8753010c1d443298eb60ca2195c75b06550cb63ad832c865f1d6c1974d0f8e9e343a3b3c7570ecd) (ReplayFast.packedGroup 6 0xeee0248bb700962f1459583bb03b200ac0d885e509f6352c09545e58e0e1792281c14d1e810eee0248bb71a6e2ed40258bc500f601dc1dd8bc909ea0f1c016812a877701245db81f1177607cc5e68077000a1444397874b11e20a9c5cd805581e20452002c04b178a2cac2f280050e16140c7c4812900922edc595804b178a1794385800509f606c427a807712420762002c049176e012c5e280050776052c0a68d4b17762f24303872f179900162f2829f095e001402a83bb022618245cd88270f52042a1ddc3bb0bca1c2c0248bb700962f145958fe48c131794257805500b205240a68bb31792182429648958bca12bc0258bc500aa016426b84f50a522f221ddc3bb00962f141f283e100f2179438584d10946129c09543bb80f21794385804b178a2cac07883bb17760adc44a43bb8bca012c5e283e500f601e403a870b0775224e1f285548bcb252c0258bc5125e13d45e48feb1736224c5e186fb0e1217742f28bcc91273fac5cd8fed00962f1449784f5179213fc5e584d7129601245db84b9112624cc4748fe9009e16dc2da8bb3178e0524072807d1aaa07bc5dd82a7176924ce25c84d7000e001402a8059053e1c1408589330f5a1ec4401881d072a15bc2934feb9fd6252a7f6c04b178a24bc27a8bc909fe2f2c26b894b07c60f845e38bc30b6a3fa425c8b9b1fd71c246924fe9800e015402c8527072e3576401882a925f3fa45e4804b178a01245db8d5d179a3fac095814702962e6c5dd874b0e5e12dc4974feb929603c45cd86fb0e1217964a58049176e3dd45dd872f125e23c425c82a7178617945da4fe980962f144a5814d07ca1bec2aa494b80922edc0258bc51656252c0a684f507ca3f96095802d1f12182c1e34fd59f1204a21ddc049176e012c5e28b2b0776076401581b1112b13ec09543bb979201245db804b178a013c59586070c163f545e68f890e5e04ac44a83bb00f913ee27d85030dd1252e0248bb700962f145958fe509f6140c3748f89036224840ec8077025124860258bc509fe2f2c59585031f122f240248bb70782181c7ea8779179a24843978e63177524864a5859b12413f960248bb700962f147f2860b16563f9e7c4812e9fcb01245db804b178a21c469b8d5d0bd9352e03c80771a953f8e0f881d89fc303c40a3812a9fab181c30587448c1301245db804b178a2cac2d785bf0b6e2f1c5e583e3087e3ce427f844b079200b43038609025601c46a484910ce61aec1218fd49fbf06a40e54fdd8e0637f27edc0df01550ca614c821106513f662f781f90bcd08fe340823e9f671c847d94fd781be039c2114fd58d6a1abc3304fd3894215726cbc35d1b2d3f4635f83750e953f3e695807d0c721d2a7e6c12908093f2e38d8d7c9d230ff423c8e909ca714bc7294fc98e563be27e3c6911f653be62518ef89f8b35dc3b646c1850a1afe360864f0d7d3f0e33984850d71216e2e9885a9ca71c1c7294fc186ba3742738c6870ba618547384fbf829604b241bc83710e93ef643e882d0d4d3b761ae8edc9f770f0439585049c031c647004fb98f0e1d7a561c79115853ede13483809f6b19ec11e4fb386ba1dea7d8c15d180d3cce444881f0e61082610282091e6534466e6888f1af91f2e3838d1084df032c137809f0f321f2a7d7cd7d0c8a0c42259c7d5103e217c15684b30e69215e399881f10ad3eb630f868f0d713eae3488da69f533c5c6be4fa78b421de2439c5a110e53e961d88d850b2a222c40984349ddb0804188467d8cfa3bb27d1c61304d21aa27d0c3a71bed3e7e38187649d2f1b9c7bf8e97065d3e7623b8db89a271a046894f9b8dc20b2a7ccc2931a3a0b2c0a881169f2f072433d82389e4b3c944444f958946155a7c9c241047a06f410480309f231bd419b875e9f1f36043b645c188c217027c6c3a709a53b4e33d8ed29e3b360435347378e7a1cdc3744127805600940938f1c9f17052c3a0873b02563e2607e80fb0dd13e1e04480d5015602b47978f8587fa1a847734f839d9e058a7c0c0eb021510a6327865908451086214865308413dfe14c8211065d3df608382f31ef71f9c3d74f79879e0e140848f5707293dde0a7811683a317cc0e84f75829607c41844d57875219e46ab4f738f1a3dc63d481089edf195432f84249edb00ac013816a9ed7055406b8db69ed31c242f7445d87ce181c33c8d570789115e22b845c9ecf1a5c3c04f65872a1fe43d04f6380ee155a7b0c0710aad3d7e0708496839f3d2c24c400f801e073a7aec3e707913d6e36a86df099d3d66327865908493b9e3408ee69eaf1fe43d84f5582ae155a67ec6a519f93d4e3a1863a9ea303e43f14f4f87aa1e427a6c1231e1e30ea3b4c67f0ed13d2e209841b0cc113160f38039008e04dc6da44bf897e13143744f4981fe022c18f816a9e8f03fc3744f4581d604223cfc2bd02290176263811680b7017402d805f036e1f143d7879f1e87041c004809e9e8313d40954f3f81e6045a79ecf0302113cee07681089e7310fc27f83c29e6f022c0564f35812e0592799c29700613cc6394877a816b020405a4f2f8112035405e46c98d921b3c796cd7d1e5734341884f29811a03840564f278ad226da6dbc0431b6d3c9640f87329e471c2c28684d08d9b1b341884f21896e042278fc66d0de61d7a78ece270a113c6e38b8d911b0e))) (q (ReplayFast.packedGroup 6 0x385e1fe86731c2e022421250a7811602ba3c5c78b10a5429614186750d79428e64b821f17153e6e36a8f9a9d2708147494fa38d36097c7d1860ea14308346b3509f9f7e04b40a382cc9d870a3c0ae84a11a4e3b0a84ec59f1c7d34c62438d3091071d7c6e38882a1370ce44ab5099840e08e284bcf250c114256390877a9e5b21d43228f2c8feb080c33a86608d97164c0ae87730ee2191432186cb0fe9424e1f383c2a123009c015816490af215c3544d779aee35f26f3c48b1bcd3bb614683351dd9423e17687150e65073e07081ce9cb31c1c72c48658ba62192843c665210d400e06690029ff705447fd4f7d827a3df221cc59108711936333864c9a231c6c688508d80e23cfa294c3d30a51414e3879052a0170324805412780d6049a76ac0f11da93e963468fa48d93190436444e78e3e139a844c28f21113f2e3428fcaa0eb0f7c83a4de1809e3782300c1f30c013dae0ff8f6a83a3078c0e84f5383fe3d4a815c5871de93c9e2b18f2688830f9c2204f2382223c8a02ec15300b93fb60f9902a90b71a2c42d4fad81f61f8a79cc66f1f5938e61f18f38816b030405a484f8df638e2424c717109d12b638b8848823b053c08e438b871612b241ec03f107902260448feca117053c79f4005808a00127b3c7271ecd3a963848ea49d030f847404e2387c6388a011c65100450b4e1f082d29a230d546888d72a11308041aa8310852b0a5c14a50879aee3f2a6f6c13f1bd93cb669083108c7b18f431f8f2ca10b0fcc2ac428783f60a1a6aec1f5039514a609c838509c20e5c6ae8528858b054471882c5200940be2dc902ea08b41141d4508381c202c2840c7070bd941fe3508f2ea0fb011c09c87909dbf3b7c0e5507b8df617a212dc20f04b6025283cc0db088e391a83bc65308b53c86076813f1e410a760a287908387045c7188025053a070c0555075828a1cbc2964395807620043c88007800e0e52839c0df209541c63cc9046a0df101c248506d8c9e196c11c4d2983fa34a204cc099012e1982835c0e5093111062ff8441078940e60709038852b0a54018506981b61242833c6730cc137860a48de0a05f0f5c25a8409205e0e5274ec75b1d39419614a829708051be637c8dfca0c71b6436f874895ab0f8c1e24acb95aa2b2c2c88b0295ab165c2c68ad49ec31334265870b1aa535c63388d7084cb01d47b0425d84ca196c12e5061911e1dca828d051083d413682690589d730d7475c505f8672268a82ec679084941662af89eea09b157c8269058a0b7035c72350598abe274a6ebc27d1bad415e06e904b811602aa2afd04b0abe158c4ee4e718e3a145473846b78ce607f435b8db7083d41563328f90a0a71bb47e250518d0202ac210504f8dbe1b643a2504d8ada27da825ca010ace27527a2c1331e89402627f812aa007400c2169008905736d4415852a87130ea4812838908a93d1e0808f46a0931034823c081208d1f2e33c87caa08f030405050458cf217a2821c3e500f9410606b829ca07f0f8c22183c2a07b1144797503b8ffe018281cc419015940de22380db017940d67b9879b095e028420383a884830fcc8194237846e19541204f23804a008400c802b1e4540ce0ab8e328c03180434a863aa06317c40ec502f9aba149a816c1d91ada1832815c60703b140a606e80aca04f03740555025870e0f841d450238d3e37447f1825ea043033420580a0a03f1034050501d810602823c0c7290b461e02804c819102e1fec3cc900920370f441d9501983fe01f280bc04307d601f280ac62d0cde1aea809c7bb033d40462048394a01f022406a80aca01b07e46a3500b8f321f1c2078395201300340504861811621827a7c04b1e9d0a7600c802100f906b60d6829ca00f005c00f807ca00b03dc08b500387a210b42394f7b9ef60432800c40f01413ffe03880750aae128c2ac4ffd822a359407b4ffb82320adc16286e89ff31a643074ff782763cea7fac08d011e19827f8c4f31fe13f7e0f78fde9ee700dc7b94ff3806e04fc1ed8f7280bb03cc02e4ff1829a3bf27f6c0d5015538ce01e80dd00f92afe1ca87c710111e0634e878095770ff455cc6a108a91da62d18e32869b0d343b4456b957615ac55f856d0ade2ae255dcabb0ad5384e7098fed1fde15c44da4fef93a63fb62b385691361091e12382530cc13fae0768fe989763de27f2c07700f2181c31d47e7829a13cc095478f8f1e1f9c1794f8b81da04fc25b8ded821237b42934f7589f203f40954d2388a20f0a0eec0751a4506ee0ee81a703753d0e0ff81f70bd13d062288e469da7128c29986fd09a135561f084511d0134a60738d289aa300ec1ec8db49a97032405242f582820bd24a5c2a5027a041a499cdb50e5e1f9417c492192421e32497c7910f1a1e6c3d48f4292431ea408648f1829e38c202ac14700a9227601280ac912b111c797481b913a228403e479387d2038420c84988c17076412f46098d0a1c3c6be45e58e123b4a002c047000a2e92281c7930a4d0eee3c787e71aa10166327865504c50016595804b00922f145db83bb0c0e182c2f280050e8a1d1c27a8f8a800b2cac0248bb700962f141dd860b0bca3e240028503179100160028049176e3dd45dd8b2b00962f141dd860b0bca3e243038bcd0be2016402b872f0c3a206c41588950c1204aa474c67b0bcd) (q (ReplayFast.packedGroup 6 0x4146cd480586660d541478715221e207c3ea82ed211e0aac30981b51af51fbe199871506aa0a3c369910f103e1f743ea86c905da423c156873505ca03ac1ef84db1bd91b3e6b8834912e1143e1e0850e8d930ccc377916106aa1c5414786d3093e1b2436787ef068e2012367c6c90d9e442438a86ef0a3e0ccc1aa828f221e207c39886130da6127424f9161143a0d1c88b8a35160208043f58d110d122c5a88bc7150dde0d5414786d3093e458451a8ad304021a346884a1d8d921b3c88487150dde147c1998355051e443c40f87310c26457c33a88408d931b3c88487150dde147c1998355051e443c40f87310c261b4c24e849f0d920d2c1a48b19222e45744438d0b211228728aec6091b22298c3f58a04a22f1b241aa8715222e221c68590891299445e3048d7d0d1a295258cc67110811b3e19986ef22c20d5438a828f1b7e1b3c3f78347222e201651a8b19040245723f7cdbf06661bbc1aa8715051e445c37791610d9229a2367cdbf06661bbc8b083550e2a0a3c3aa86cf13ee25948b1849f2112221c3f7885f1102190450387751e72163c23f89ce8d9f0ccc141867513ee35bc24f89cf0d9e1a342c78804a2c70d541478d0b0d9e422424f895aa2c31c543b2515f86160d3a3b2c28f06aa18f43af87651ae545763428d10a2a31cac34d860ea19b1cb450690cd212d44e60398071061108be339886a8447088c11786609c3f080c86986750d2a21ac42082391c3e44e272ace5522b544e60fc8de69f2f0e04124837a9cab3e5c72a89f6a243121435f4f97a2123e5c4fb828f06aa44e4874895b0cea15c44da848510d53ede13e83809f2f0d5414787510e2a442437784af0c1222244fb91390cca4484304888b105a1a1445e895b1c2627c42f2867b0c4a188c30986a70d523e5c2308269034238cc7b7823c9f2f1824445882d0d0a425c35482eb1f6d39568a889748413425c35482eb04d239541048f96a2a70bac8a9515ba2b6159c4d5515b955e45662b389a0877f389c1ff83bf0061455e1038fb4a2ab1cac2844efb85da3bea6b9c63d1aed1d9643a86451a4235ca382c3490e0a1d92897c0fb025d1aee33a86ba8ecf1a3c897467f8cfe1d9a8a9c1cd05c5421e3429086a19f1a5c39390cea2a30cdc3644dc98d3e37228a7c29305a203cc7cc448985fa0bec142807d09121af28a6c155034944c613a913aa21336fc88450eba2621822364c2ed06aa0a3c3878755221e1b24875503ba076406a8a5c2011a21452630a87151aea207c87382d70e65451e3378840a28b19bc30f8840a287210412e81f31cc1450619d8d76a25f19bc897513f8962217a89ecd3704bd44ee1018f96a273080419c8f1f1b8e0c42693c59306a60a3c3aa849f02ba43542ae864b8c96191c6938858a26f0bb466550d586a60a3c0ae90d4a26b1c3c6d64495892a3802899c27d1c2143ce1e08404a053022c8144eed86ae3bb2435c27d1b5520164438774897b145424e86ef100a207c25e90f310d544c64438d0b1dd944be30f86baa25b1dec3be869d0b4d44ae32d823ca25319d411d43bf877e0e741c84faf99fe34847d75127910e1e1c68751258d1a166c3b6512384ea08f47978ee88bfb1a242fe43bb83d20eea890c81f0dde1c4430a888109621cc278fc3391e3d447e06b80bca23b3cbc11e511b99ba33843978cc6a2331ca437442b985721ba257dc59915f5445e24f86d2a22b207c87146d38ea21b4a367c7551a161b3a889ccff0c11444634286651aed443e3f7910e8da71b24369885f1b9a443e4448fae95b3364486b88868d9319243644acd95b2166c2c98acc95b32c4c2c88ad8a21b1a148294da38d2a368a885ccdd19ae12e45f640a38102030405147f58d2a1fd2884c4af20b112a6284840509520f12883ccdf177a44160c88c289c2f11e470b46cf8d9e2172881c47922030ff4211416d813205b272ec3611cb93bc602180410bdd22062e98ef08fb31f6444044fb80a6389c27d8102a1ff1eac40c50d98de61d3c24e90d88d9f19243678310a1fb05744fc50fb8cf2108a87cc6fb215143de1ee8790a1eb159c4fc50f38c260e4c2f350f18e461832877c42d0bf143b602880530c21432e34190caa1d71c5414584b2a1d3159c4f94ddf9bbe11ca873c6830c2a1c442fd50e59c8e098a871c6150e221cca870c6870d5143662e990d8a1bf00bc1ce90a890d71bbc43550bf8dde42fa86bc6ef21ad4376012811690d71c4c43550db83e2097286cc71d10bd435e2e98711215943563aa8831106a217c6e68649063112ce37784b288730ec421c885aa1930ff486450d3808200f411b50d182ba27da867c1cd0c1d05b67a3816c9de71c547794345840e0a4c1a2832ea19b28345088615140d432e30a86a8a19311dc22d441d841a0cb220ac415083a1982780c3611e01431e7fa80aca18b037c05850c38c9e196420f50c18e46183a6c4c0291b113a1e030880d08e50ea637d86211d0e17a42f683e1070e19e41d450bf8e26145439a411982a604621dfc053077e00c285ec07b0aa942ee12f825d0d42391a85ccf4702c942de56e8b1b0b122c2a85ac25f1b82099a859c029017942c614c9091066142be7ec863b0bcd39b638886830c2a17ec7368732844319a41105003881a400a856c753093e2172855c5e91a0a17ba738c6ef1ce142a62f78fd90395) (ReplayFast.packedGroup 6 0xc5e418883510be373432483168cef0fac2aa44e792da15944ba446f8cee11bc37784af0e2a1cb414787550da6127428a84e705da42fc434885d169e2d840ac90bd0611139e27386770e1736fc4bf46d389ce11bc368cdbf13d519f619a8a3a8cef19dc25787051c2519de33b84e78ace11bc00a90f513c2139c71e467788de19f44f5867709cf15cc27346779c7a005433e8a1489cf145424e846f0dde1c5414787550246139c410885d16c23b0459745d580f2175230cc691214917ee33b8ef08bcf01d475145d580e2124a287c35f1bf511be23784af213a136e6df904c88df00544fc8567002a0e7e6df8a14869305347ea430f8b3e3eaa17ec01513f10826395850e8373342c6c589b0802b28d400a85af04121b441aa8a350412221c0dc8d0b069227da174c46d0cce1aaa172c4611b410abe34286a6855715844df41b9841228d40dc913112fe19ec0dc820304ea08e40da8209002a16bc51a8715051e0bb415588890da10aae378881f0e6a147c28b89dd13d61c1c25187d5103e2874157420994d20824155895a841300542b78209002a16bc51a82e51a264132172c56313690aae2b1801484131fbc19b801502c3158c4ba415f8e0e38ec1d386131d0a132a00aca3506aa1c54147875505fa1a8c3048889110e1f543ee881f0f0e057c00a910902c20bb437890eb211e0b9439a86130c36186409c905515e228dc33d87071c7617a42f38ac5036a0e9415780eb1ee637b405f846f09b612645af8ef282c3005451a8a0102c20054534895c82c328d400a8a01002a27bc00a91090ad225dc4db8d1313a9057e024804705d10056104815d02be1bb417e8355051e1c5410485690cca182444387871f220e7c00a8d0b111206e43aa83190c92217c89884a1093625b4729897282bf0e7c104801505fa28d40dc85fb0da6057c0b088c7119612bc1aa86091112207c3ee87d50e2a0a3c17686f1211e0b9439a86130c321c1c33d8e3b0bd226fc0da866707f20abc1558ded1e8a0c3c42587a70baa1e0a2fdca35037217ec369d13112fd17ee14783550c12221c68583190c92222440f87dd0d461c543aa82ed0de2423c77982e3219a184c25081cd0ecd175e38584cb099e0e84419439f841200541aa82fd0c12221c3c38889103e222c41686850e2a0e7c3768a690cca3e442b48897113225344a98679074e38ec3e5861303821a9c39884610a22107c79183fe873f08241aa82fd0c12221c6858a3506930a3c4b2833d84022162104c01506aa0bf430488870f0e222c416868503721c542fd86ed0cca3e4419e8975117a22ec2f28ea50c260e7c104433d94d2256a00ac35505fa1824443878703720d2455e80150ace19947c8913112e1005651a80150dde277200aca3510820a7c10a89dd06aa18244438685146a1c54147849f215a1b4c46588c7067a19242ea85d70fee21440b0815f002921064bf86f10e2a349c4ee4767a2a227aa1a4c2fd146a06e438a830b06921bbc6938e5486930d544ee86ed2136421a17ec2fd10820d243f78a6912c23bac4f985691a2626ea17ec34910821d9c17e85690fde0cdc534895d12ee344c4db49b19d3e157217ec5690fde0cdc53481b913620a0c33a886b1c3e12140d082fd12d926c611789528ecf21044f78a6903721a5413e895b0cea080c6b78239047a3cbc13087671a6d21064208a351419210651a8a010bf628d40dc87151082259433a828306aa0a3c34a82031c3e21ac588823d03421214444900f1f6e1f748a98260908317ec1aa828f04022c444438d0b10b117ee51a89f686932b644ec8ad906922c044ea8a3503721c542fd8569136117ee3378a2d16220a0c445876710862bcc3448b170bf6184c4204b17850635bc0e68695040644741304b118b2636ba56cc349146a159c506910906920d54147856715b228d45888a07137e121479c4349946a06e41858e5515ce0d244d8c9d9162e1a544d84b17946a29a44ee4349880e28d40dc89d90cde2bbc3f78337213625c40e48348957b28d40dc830b1caa274a4d8ca35157a1fbc84d8b1713612af65168abd162f12148524b01960229a451a89dd0e2a1bbc6934b11880e28d47094b0194d228d40dc830b1caa2bba534c3390fdd297632c842694b71bc48474a35837234b250cc3eb09a520ce089807c85fb0bf47db47f38226133a3e2c52f0f5f16742e54349850608dc83683488ec71c0c3b146c9840608e21a4c2391e5242920dcc3330f8a1fbc1a48833037228642bc87f31b5d06e61998355051e1c54887881f0fba1f5436482ed0de2423c15682ab05ca0b8c0f181b90f5e3d120dcc1a703711b465888dae8d971b2c36847c586661fbc3e28349106628640ae83490f8a0ccc3f7883314320a3c1aa83130d97373444786ca943329a41a38a3490670ccc3f7834906aa42246e6888f0d9627da3f9c8871a1628644bf46439b9a223c3f988330942162c3ba86430ab928661999089068e2592117c485045d2016284872b05a51fbe38a86ed0ec91f1637887ee8d9f185442d41b98f8a06e21a4c3330d920d2c1a486cf0de2201450c82011a221a143448a5d228a296a367c34906960ccc1aa828f0e2a443c40f87d50da6126c3678703100a0bb450e82ac900b35c44a682011a221a144bd46cf86660d241a586c9100a28641008d110d0a1b3c52e4a1d8e6a)))) (q (q (ReplayFast.packedGroup 6 0x3b3c7b486791c15206e46489170dda08ec336875f00d601a4036806f1035137645288c9122e08ec38788bb0ea221ec26e88d58ba6010402186130c2a17ac2f6866f0e1223fc49588ef0676440a26ec87b103e21f442188a51192245c6c88dc30ae601ac376870f00321ccc39884ad109214441d584dd05ae3f3447c423b84763c2444b423b807a010446a823b11ad23564528917007a010400a88d50477080c13a867b0475245e4a088c91176159c49648d184061a0487748bb9192234445d4017841a006400b8165065d23262fd88c891a315a446848dd8ad22372468c04111a21f2c48e48d191a2229402080431f2a17ec8408fb1123e184c48d86ed0d0a1c3c01f8043099a46c428889170e6228ec48c4e51808e394273dc06b00320f0473d48d18e0e23427cac0410f95249e19d905291a301ac01f804300de13347ca84d2914b229449388d09f63010402187070cde17ba784c34121a5249e4938d2e9293062c0c18c0a928f2ec40c38b9e926b1b9c2694927807e010c492c6d50dbe134a48ac6e709a124166208f09181122964528d3311a1229648a8905122a229400c801702c5229648a88a512162494493806b00de156447b8353126a38dc491493580d6006409488f7125a145c091835f1855249647b806b00324274095892302463ec449248a5914a17ec4a3856712812296456846f114913961d884e4920717ec481491591a23c14036869f06c2083400d891504ce37440ec4915803236f2482c905126a25242378914a1a709d486951b1807e010c29784cc8bf71c042fd4ddfa08e10bc6ef4c0f8436303a3e8c6a507ba1f428d7cd6d1dd1401678a8709200946b626084c90dd1275688489d4a3573bc450851a99346469e2b189a0a34b45644ce515ba2b61c1c4ce515b8e02456a8d1c3471c61468600a8a4686331c6c147831887670e141d94ff781923fdc8cfcf03203946761ea8db4821b04343d49012a3370364723519983fe36da8cbca0713ae159c4f84ddb87b611cc6ed8526a32b262c00a899e95cf2b9c4f5519383fe357a8c8c5c922f9463e06e917aa31b25a400a896aa31722c44628015115145ce2e39172a3131e7404f48418266210214ec3d30539461e2b189c6a30b15a44e351838d123f128c0c1491df945fe2e1917d81ca45ee0ab81a4a2f303740d25177829e06928bac15307de155a8b9c14f1be1437686e80aa85573c9c1558a00a2e300947bb516f93ee15bc4da516d81ae069217bc5271e2e14aa0e8c0830196027a009c1d10be6004c1da41b785ee3a7c0db516b8d52360c7d54ab783e60762537c9811453285419b89ac8cfb28a455b867d14dd45a687e89aca2cf277c50a856d140545964b39163935a0ce450a5007a00e02aa514ca2906760ce45295161868e0e028afc561163d45762f3915387de125a3bec59f0ef928265048a130c2a283a6ecc3ef1bb1454664d8cc104362e422fecdc31b0e17f283bc64f20ed206e19d881a8c7314cc3a246378c6e18e403e4cf188ee115a219cbc7086633c28a2ccf719ea10bc5e54dbb8d26014c02683fd1b753e961fb8fa4957b1a3455e51418d2e1c9c876513186be44762d0877ea22f189c878500d80824032887c02d0785440e14582ed096543be13a823a9f3b1a047ce50df89ba138461e4d63815a02c433a8ff488770f8c6b1849308761982821c05320850dde89c83769bf70a4c6fd47ed851e1fb2866c14b1df942f607f8164a163379429650ad8cda45023bac171177d190e787837e8633162c250864303720c6444386450ee9426e6c88d871091423e1af8168a0ab1b1c3af50198e2e1dd2795c66d1cdd1bde24f86f69b6736cc0cf476f857a134a361c76f0d861b1c79546c39afa1b0c3b74fcb867242227dbc3551f953eae332875e9ed71844307838d212519fe101867e9ea707fc1844f2d853208441984dcb985205dc5de467f8d3e372a1a5c34b0cfd35ce31e8d731e5a1d7a559c709008200fc16742c58e120b2c16282d095532eec612817718e52a065548a8095232a442378ab2955311bc5544f45894205742ae48858e26221279cc33f02cd3ca600a898c95cf159c4f0455f8abe2b9a792c56713193c7624285d09e2f147c8844ef38282067c6d982f29de300544ca4eeb8ace256a752c33913393a8e38c89e89d430ce43b246cd8ee61dc432286cc9d3f1f0c3f24e858d0a1dca737c2010672220a3f6c1230fd910e638e84389cab43bc3534e538e361d9270fc56d22111ace35986609bf70cfc195477b8d3e1dea6d6c7111cde21226d1c68d0b1e1db26cdc70f1e4a44d26c5c9a108de26326bdc5431a4f1bf43a44b618d0a166438c876c96bf0f941e34b4f8d0a3c746d64b2f9e063d1258bc707074e10847ec8d30962312142104b0187e24062578cbcb02ee30f256cc57f158b1c646d64abd8e1e1db22f4c7070bd129a625185330a1128ee78b8e00946f04b409487251f1128d665f8be5097232e2516cc7f190612e45ee4a1d829e354a4d8c29b0661232e3d6810a918f0ff423c841e90bb21ec3af4859841a3a82425c10509a519263398648908303ac7b946cb86ae1b2a41ac75b1b4520ce33c90de90630844858412780c6049a410c347226117f638b85fc8fef19cc88147ef809a3daa3c1c3f31ea51b2613a86c88ecf187c71d46d382763dca324c4850d79) (q (ReplayFast.packedGroup 6 0x4cc08348ef81da252a313c0db0c4d0ece1e783b28efb1ca43be467f86be19fa36bc35f0dad23b63848eac91d71c2474e42cb8e120b2a168c70905a10b3638482cc91cf1d5476148e58406448a471c709213d238626b8f4c91bf1c248a748dd8e1e425a46dc7091f311b5e1018dc8872b005c1f981fd0dad041e07581068007102c1ca879b0142000c006806c91b303cc6de48d7829e3e0c6a948d591aa31f464281951765235646a8ce902fa2f2a46ac18102fe2f02468c33b130123263c38d0b051a3e4431f8310909719ec38383a70f9606d40df82b1109622ee00b83a7094e14341ff80a7084d22b625185330981229625d80eb02663de244bc123076230d2448c453089e1982167c709059d217e2798ec09093052c094812d0a023e220e8c21d03a1210600b8d2a812710f405e84970922024c34a90669037005c58048119b32155a3eac153235a40123b2ca110e9b26f4347c56913e90e5e1c283cf072d190601a80c10f0918e681c84cc8c4f110c05e461f827216c42814521a10602b41198ff48a27012c2908513207517ee3ad82931f9117b603a80730c7515c638986870762185421ac5f9102210d226ec6ed0de62bb2260c6fd099d12ce064901c8937054c260900488db129c0b243bb8776457c59143bb8ade280a1d4c7250dfa18e2156c2751dd209746b5906c8477083412f406f8cde18b483d406d8076102c1eb8e7280d7193c52e40439cce296a020ccb51706087c645403f8e12347201ec7190afe3f12019c68f222d007619c86c2802f007400b8897008600f402088d0802f229400b871b00d9005e46480430066005c01f88c90cda01bc19d80170de622943428d7700d60d6447d406f919208ec00b406b802e159c46440439192005c2b388c9002e15c448c403f8ace24fa019c04300650076036804100660bfc01f82c9068e0ccc767801711921bcc452871b003a1d9446b401d802e232437988a5003a01aa036c8c9055a005a035cecf115901a66908cff0b0e0d5c36640438ce6383200ec71b1d41006e34286a8803319c44464017875200642fd80168033010448187cb11ea15a447d401780d600640218033007e0ea4769812b0dfa2294034801d008201b40378017127642046fb85ef0c2618844a2864f0caa198c33d8d35078e1a1446f801b12260d6c12f82690d52214c67f8e011285006e3428fb72296222c41685ed0d51005e1d4801700661bf402180410f9617bc33d88dd11b1005e01983a9008600fc76988a5002e006c443846d1b5e38141dd446d914a1374320871b008600cc01f8ed30ea211b4687828b0dea21ec42f849b0e9a12ca26ec8a50e360d646be446d8066010c6fb89111d9e23ba00dc033114a010c68587871f9637dc26e40178cda01ac00c8043006600fc1d48ed30256229400e804100de1a1400d846d06660ce484086210c260f1c2f686a910a633fc259874d0dce005c45645ed807e00f4020804304d609b410c821d16f22db45b48b7b079e17ae023884088db2294342866d00661bf403580690082010c036806f229642043e586210bde184c69a864f0caa17ac35386a904d2097c1ad890711c611b46fa82ff121e1b846bd45eb808600cc01f8ed310a633fc70284b28037229433682150086010414f8d0f06761bd443e9087105a0d4400d9081114a1a1430986a904d217aa00dc0330036010c32a90f88bd700cc00d804321f200cc00d806d0c9e097c31081d8875300cc452806b00d20104021806d00de23dc2fd8df70df60ea4498892b0bda17bc69a86650d0a184c32786550cf6236c2f588e71a1e0cec37a887d210e20b41a88dc48bd72294767890b1d4a452a2bcc7230c4e1d1226ec911128a3b3c68788ee8967229425983bb877624e42bc893689673bd445243bb8afe162c49e42d58dfa3b92156c56711f508ee2b388ea806700cc26e88751a4208ec4528917055a005477688e0855b00cc26e887519fe21ec40f87dd05aa229446489170dda22ec0208043077617b42f586d50db2193c33786790c3e0ab4472856511d50ab626e887b103e229446489170dda1c3c156873505da12ca156c8c904760cec036806b00660c2426e887b114a245c376870f0ea2010c15684b38ae223d2156c7d505da0a2c25982ad09722d3230fc70f11ee24a4473892b0c1e0bb41459135039a1cd42b982e70a22047c26f850912450eee01984dd10f6207c45288c9122e1bb438788bb0c261cc41dd851511ee296c47343bb89ba21ec40f88c9122e1bb4452870f0c261cc4288873310ea33fc43e882d05aa08ec336806b00360eec17688f311fa23e4106835b0c3e1cac47f8685226a3e8c2b98fed1a010eee26e8917114a00cc43a8cff05aa2384476861f11de0d64304403389ba21ec40f887d105a232411d866d114a245c376870f11760104021806d00de0a7c3848ecf1ed217b433786790c2618ec399873105d6144455986e10dce00cc4858911120e145434286a7121a119473d890880670514019801511ee224447f85230d0a1aa413683ba89bb232411d866d122e1bb445d80410086206a16ac8c9047619b445289170dda1c3c45d8751007e01042e984dd111622244438843103e1e1c687875f0666235442487330e620bac16488e111ce0b5489f44dd919208ec33689170dda22ec020804309ba206e3af83391036) (ReplayFast.packedGroup 6 0x308637a8faa96eb0fcc6d84b7396e62dd260cc4ef04ca35225ffcbff02e605bc60c4bff989a05e45ff4c17984204d40a08c170d4a308a5b9c0cf16e52dd65b980d301962dd26f1c15903ee0c225c0c3e51bc524165c08904926b1b6c49a4c21826a050461041b1836200c25cfc69f1cc124164828b9f174e063c5fe4fcd82de05e40bd8c5a9f9707a45cbc2a5172d190632087a301693ec65dc8c4f0306307277ecefd189d33b66388bb902ee3072637cc7102de307247dc8fb178231f40bb8c3097a3102c810879b172b20041cc420b8caa082c1018ede84c32e541304921806e2482499c1ed12652e660688fb096f70f5c5bd4b13809a2c4a5cacb9902e205bc5ca4b9997a2060c5cc4b81973e33b40be817917392dce5b980c901a22e025b9cb73019a31ba009c3d500253ede6228bb3030630327d8c0c3178d3e6e2de8ce4821b04ec08648e78e3e239a7ccc3f30aad3e562de8cbc9ef71994376916a8c43061c66043c587da0e1c31083c497ab194432e8424979f0b6c3c74b97827a3dec17c4261972e2f540bb8bce812b083c04a82609f27014c1f0807c988f311c69b82d0814b087405244d381d604921c7c38f09a53e4661f817717991f96025919c800f00ec17c87e10fca1f1c0038db492670f7c4994f7981c212627b5c4ff025d3da62b189f8918f19cc4634f6587ca13d40a685569eaf10247f54f4d87ae0e145bd42bd8e120af43744f419946077c6594c8d854a0aa46464f099eae0e5a77bd1ab13553b960a6893a9daf07b487b42e385da0b8a676cc01188205dc5d44b9f99da06240b98185173d33b6482817102de2e824a4c947129205bc0ba8ba2928f33b44a4894699db2e9c5fe819118852cbe597809e971b33b42068409171933b6676840f171d3b0e5dc842f19753abe8a28431085a2f125bfc1e703d2322a001c3d700050106020890396fe240a756c015141d1dbe149876f1d4336fc4d5476f8526469475086e70db61f2c1d3876e9d430a4c4cc82931d3b15a44d04e99873600c274bc3e705a642ba73dce27132939ce2b18d469ccf26544c78e278ac6263270cce191c4e0d5c720c353132d389e1a886e10ef5386614986e113060d6469789ac9c1f22c419c88cc9c1b0ce4100866d20aa0c426adc3ff1ab50c660ae83189c1717342e5881b82aa039440d4e05840619ec330401d8402007215cc7090571344610083391a213806251853109a120ae0798f0a8a5704e4270852a802f013400b410b826e03ac152810a902f0f7c0f6872f1055000620483d7019a11cc40c881710021e640009000835706ac0e54df78db61b9c2654df5870a404204bc091012e098a497c037125d37be06b8d2308a242ca009c797100e004a6f3c1570aa125260b88948920f241c4ac4de1893a1c7c76b4c518aca2682623c1b103b1306e61e82d919a5303e6078c1a97af31445eb82a7188d2e1683184d096fb0f6c2964b1381b201f2583c5a90b4e1a7484a4b03934605744f74afb96062bec583858d16252dae5b58b85054e2df2274c59d09d137666868e849ba701440f9807c9b9f3a2c1574dc985360592240c48108fa01f257dc59315f537162c98db38b36271a6d7c58b0b1e27126c3cdb305f10cf6147833c9aef0bfc7cd82c911f21bfa546c3571519351e4fc89a106aa2632510c359144129a63928a6898c7313c63186a518d12a366a38a8c9607161c2c0857b160535d60c98c069a8f0d4c55842e38e360b8a648c257087a19825f5c6f5066e394a491c5871d091b066488cc5054e2faa31bc1a30342248c31b854b0b921b02491c1a30342248c31b848b1fa117e661c8f0f190113663898d75103e22042fc84d90e61350e17687150e6934d685a809104cd34c603c8eae9a5707e40ff82ce943328642674d298a6614bc4ff4d1d81ae3d0261ac0cd2039232619b88c896f740842058f6496f31bec37447d183d61f42143c28721b52db6106835b04c52da639186210df61d1a5a6c3e3088641a2591c7230c52383a344c68920312c5e0a2878e9603181469b4aed822a00ac0e54ab3815e02c40128ef694bb19e43ad86611ab6084c41980309477056c1ad833092971c9429c8e1a928b06fc45d84ca92871bf42a189418e421d22489c62d0bc9173e42d8d871b0913a637d85390e4a1d143a486330c6a0c1c2e7805309d2242a2e7c7250a723402274c9130b9d0b7e411849d21b20b7c274493f860e0c1448989370ba124f60798162802f005c6ec4637802e18da49dc017208524e600b8b168d83005c36045d7802e175a1dfc017077d122600b848889f7005c27d4937802e34c2498c0171bcd24b600b8de09257005c8324295802e0a52143c017050d24a600b8d289247005c7e7491f802e3e4a48ec0171d31246e00b8e969233005c7134917802e3902489c0171b9d09fe00b827e9223005c70c490f802e37ba486c0171ba50a1600b82848807005c20143ff802e0ffa286c0170a19242e00b8d468063005c018407d802e01f2484c75b02cd241e4aa895f0872256a481cb890436324a47fc759223123f636f86e30db23f9a47dcd43031e05f460648d7827213842178dda8fdb0d4c3f6475381e6235a37bc7530ded20460ab881091f3054c802429d80960a7247bd0f51429126e371849a90b31d6c42c48f582920692479c6591ed510e63458438820f))) (q (q (ReplayFast.packedGroup 6 0x3c2a4a4c9491ba6363a7c7cf8f1406164c4f74f8f8af6161c4fc4f8d898e3ef43958948985f30bc3ea4003819a000a6efc3d11bbd30be36d8c2e86330d5418c452b87a614aa19ec35306793e060998f80913b037444e44d38266134a7a4c14f22f1126e36f849a8c3f011c30f44fb805613ea244c673091110d6345843480db03340364ddf819a377a3e8c0d30fa106de0f381b69dcb32dc627818d19810c7618e837e9bb30d5c6ec4ee39b7e14cc8264b13962633926bfcd7f02cd08a67fa82289bb337641894eb9877a4042757cdbf1cfb233c8084e478cae197422f4e2f8ca219742134dcb92c6254400a894e9b83039424b4d4597f235146694db3884240426d7c34b2099360606d91529aff1d6c7714acd959a35fc2c389d09aff15dc2c189f89a8b0a9c64d4d41819a467a114c229015533f667b8cfd198130be3728fbc919f1c1c7c648a3919e228c00a88aa9833462c4694acb959636bc6d94c179afe360400d46258c4a21c2602d00f1f3a0222327c64f0caa097a5ffc66520a52e7e4c6801513410ef67de86510cba107a0d8c0531ff20ef40d84b819f1e1aaa130cb8104c205bc0ba8c3c9703311460681871909227644e8f76927b022c49e494987e642ba4a3c17f02f62e92219ceaf086645122f7c1bf0bdd223606380d3177104060808e3c8e83059c81d45dd981a32140c88bb2857f01cc89c82bf21550e7606580cd19790e2e09d814117d10d0e4a3894904c3301c0bd8c66835723ac0b341659b9631d2080c75902023e1c1a1411783561982080c101022e1a8c0b28343073a09846e8826120f210843a0838b064a17746a0439d822e0d0c83c81651eb21d640808f6f08420fac71d839d1fd6355c723474184c21c9c34b8759084219e42ee816c8687040408b816706863fc444646779f22321a0b2c16502ce045a1a1c5c5102105960b285c506ba168408b8ff121220d0c47d460b983a05e465b43439ba2391c8cd80730d3e0834305416586864042080c11702ce045c33b808b0e421d6408087412171040608b867701161c843ac81010e7a42e2080c1170cee04043908eb90e8d040604587210eb23d240b2810116f122361ae88fa8cef19dc2e18b810c9e22347ac85431c252e0608b8fb302cd24d606180c916cd24ae14c80308cef045c3908e2f225915566398c0d05b631b2200c4c70ced09861f98fd10c7607e43e541cf9ba22e7a08bcec1039e171408b85a11809045e08b81cf0b8610841f585a104c234cc2008feb017a15540a681cf0b8a40ea130c3a7084108a63408228840b04cc09e8c24839f136c08b85a70d3a1d645ff87771a6642d40e7815322ea131c2648b8112563e1c21041cf9a6642d413281170b4e0ff434e87590d4608141f78c190aae05341308793083624d40e784a70205098669981170b4e081422383ef0aae053440884af080e09847db904302de3fdc5b74205840a34cc08b85a707fa1a747b18c1708b2099477288112075305e3ac8f86840b045c2d383fd074e43ea0e7c1cf1fea3a541028390845308a43304bffa25a1c84760881109652e4e09a814118491a9661f8c1d0d4a30e2589c6a519d52ace17082db199524166188c1505ae3092118c18318ad045e08b8d2d1c26045c11885c50a8a15045598ec106be0dec589890496e711948c24ab386be0df2160c1531f3108c608b8f9f2021045e6a2909702a60b04118854f0b4217147f08117004a37048594231846215042e290971fc20b040a9836520ca2412259ce7d188a30340c28c7c8463425c6a281530aae36647cc8fe1098e0b043ac8365225a1b842d38f011b7e24142278231069e0b1c84042c1a12e054c3518d45210e1d6416085af0b42171425983f30aaa41b426490d289673f840a98b730aaa0fac25991a315652dce7f084c7180a12ce6178c6316e612cc3cc87bb033e2ffc1b18c1689672e4c5c684b2a1b313247de50d38eee3ef2160d0971a8a0b025c9cb8317261a945c742c18a9e13247b181530eb23ef4408877706fe0b041844e7d9cfa317c0bc8c069cfb05cc73e50b580ce018c2ab50979b7e384c62e85410a8a425c7609065212e0dcc859c3651209113e2278246a12f425c84fcdbf1c25425e3518d45210e34bc36a86df0eee286484b8ec120da2ffe5ff8c2ea12f17147aa508787de170c6988556a0db3744422837ea0d305c45e04c059e5e40ea5ffcc6317fe30140b986a519c92c4e0fd8b129a8b36fc6a2506797ca12ec65c506584f22c4a81dcfb72076410a6a2cd451c2541561f78498a0a307e47415043975a05dc603503b82e205bc5d24c6f98de313a81cc62b00f935162a18c5d9b7e4042617cd4518e124ae22c892b0fa930166028c5d02de30ba200c40120b923ce3e588f31b4140867b18fce91e73f7c4794e9987fe3a641c85019842600c2808c2ab22de27ba802c29505993cfe0a98f3e9fd701d403885549fa30fcc31d80770aa93f3e0ac83089ec701ec7b1492b925632827dec7d5057632827b3c1fd16253b1e4bb8a01066e268a72bca1113520cdc4be4c0582e605e4602446d811611b26b4c1411ad108ce11282330cc11e7e0a980f70f3e1f52056d051015936c63298ec6998b193c89543c987ca0f22650c1531cad31367b3869f2279307e60f8cc505c232821c8c0310a1a0e42560c5630ade2b02611c6651f7a) (ReplayFast.packedGroup 6 0x37fe03c8aec9b3f3cc42d34d798d0211ec7164d6b81ba4532652c70f1f521cd25f9c5391dc500ee01b803b17e5309e6658c1f85c2328a16bc2d7183e309c16d8ca4926b24d48308b769a87128c57b8ec90809323624b811494cf04dc5334c138caa37fa2dac5b5197d0b5e60f82d905ae304a55fc4f119410ed61c283cf157e0ed25f3caf71d65142e251850a97bf12ac14d810297b710848618c0521912bde36a86d90a11299e16c8e50948329045334ae99fca181c2f6411b9b3e046a570c13d02822f6a29fcd6b1af114f629f853d00f918a6314903885033cdc14090a6952332345ef82a317cd29660fc81ca94972a4457b412787b6140a08dce3102363c5409341178cf2045a272c71d09c9290652c8a4b08de2902541cae908de2a0a1e4c3c915c129863788d42948b29842378a449cd716bc8084e558df618cc735449589421252586cb0d0b1e162c5644b0d959e165457e4aff804e009480a811a95c337541e54ad18d0e185472a4a818cde1af2212c4850ce610924a2c6fd0a861f2c1d3894486ef1a6c131428185020dda53fca7f15c211bc57f4a7795a211bc53b462b961a2a0457243b98d320ee431490f083ab075431590c0a1571bb439850a9921e1d1284bc61308c2308a843c7cb02be06fc45d4a6d94860054536508382021732840c269219522ee34088baa02b19e480a491d9d1e2474475506d8dc21d22758c4a51d6140561d3870721513c0e66e8c2909be337a21ac3b108690c5e3aa83169b571a5413e9014999318547bd4415816202ac7ea84150ce6023c20f4ad78d2a42922c4c58915ad32a606f822d200d1ae666486b9185919063738f02808b011432046b985b632a205bcd6d016d196632986590d71195e32b865d08b5302e38482cd0dc21d1a5afc0591b552c4e5898cb6871f2d7c438838e8e7f302c39f8c7a97fb3024620819317f93a9e01b8ea711dd41960f081e9193d418649a80c117651aee14186ba9fcb0f9c7f28dd29e072474198409b8426026a62dc1f70395125e03c8071092d2e8e62d8bbf030a2e8a137c1e904dd18be318862f00f91c0e3818c8486473dfc1918213020600c20e8c1d118cd1ad621e86b5048d07460e88cc098b706245df41d197222fe466f8cd311de3c0c0e8486381a607a44314c0b8e7e302a5dfcbbf18b6060c616504387da374a81fc627005240fa3bad04302e61dd2821cc5b02fa2eaa39fd0431f9a300c0c08c008e731cfc39c86e89813061c0c68c08a0bf31145d9818918f9410e0b9816f18594066674817918793fe62868eb1006138161d384cc9b631d6c13a8cc59b6233147024d9586b23652558cd13202117be33d85ee951b280482f895c94e32a34558835914e13fae15887d98fb21d7a073c0e71fd53f560708fd52105386670c82cc9fd714841198fd59d2a3d2a605cc43030a302a7e8c6df09953ef64d5897f066a25927dbc9a7141a0ce44b04f9d86b20d5c4c14f91a32a27a27c6c95106aa253a7bcc6650cd22592468ca1511a2259a7b3c97b141a0cdc4d34c79944e0cec5274c7798f216e42dd8c769baf021c042882e926705144994d1b841a0d6c6eb4ce38dfe1b8468d4c7999c616f463c4a8f88de2a3a7b2c3391b953abe19c833b12d515764d58eaf1421125634284950ab93ce668587871c190c061818300992b325479c42c5837a0b1279ccc850b7633e264ac5b10b66320a5f7cbef19920a9c64a4d7f9afe284a778c6530cb21af222cc69308f211647084ead9d5a282a214c41b085205b2756c9a71d5a264275cc0a71d313abe7788a149cfb263c00a89a29aff35fc4ef4e2f82063cb480c83309aff26b423789968127036c0494be98d2a450a5d7c68d20a52bc60a983eb098e156255cc3f307de1afa4e6c6f10dde297a22cc24708b1261e6e6906092930134029845686030c0403e42299b7e08a24a3ce21048d1e4e16c8be88eaf0944124861084534044114904d0a6a14c43ab8f671c751d5e114836506e61d5c27988fa8eaf08a41b2837311a91c0e0b98ce88ca3062c5d744eb832606545d24423884613ac0c28189174913ae5d6818f180d108e5e08c310306317a20dc6510cba108a201c9d1139a266c00a8986877b0e141e783b48627100c55c428985121dbc70c831284531a8c7718f91045245f41f98dbf02ae15641de8f911dc608a41f98dbf02ae15642518e7c84533e4477186a3045235fc8428159128d08a67718f910452106c275853515e21d5c27b8f650e0640447248f2f086627248c389ce8eaf08a413043bda022132426383bd0dba19e47c644eba10a0534130441b95e23e441f98ee30d4603843c98f5f1ef2106c3ab84ea928f3aac1bf475787e614d4383894889d73b8c7c88af1210a05643ab837e84531a8c7c883f315e208a427884db1b7e13ac26384c91d7113ae27584da845313cc0708f5f1ef2106c7ce83fd088a08a45a08b3102ee2caa2eec9470bb935fe2518eab1afe0dfc39587829aff1c1c6bf44eb89d639f2578c4db09462bc476a8eae95e338bc26d853509463abc57882609c5f36fc27584f109b638bc7574af19e72354a4a3c94715e13e762238d809f2336fc7c884da9c5f131c86c8e2f20213e4671d90108eaf1a8c8ae8eab07de15640a681570bce098435183ef0932106c1fe844504521d5c82647038eae1c0c7ea4f0b81f2)) (q (ReplayFast.packedGroup 6 0x21463841e39daa30720bec43f1d0104be3838eb2810f372c4b34085833604bc6378ced08a630740bd8cc120f232f40be8091153e011c3058871168e2d147ca8ac3098a067c0f18b830f761efc20687991016352c050847308ea19a4043808521c21a1c3c541e383c6096464f44c5825e066c2628cec88a72d2401a82579f0e2e0a0bec3db07a20f5c65f8cbb197205ce22884ef1d0104be0978cc102fe05d45dc8c4f01f2398c048819b063a058a097c8cb197e05cc0cd8257189e04bc2df8cbd20f22ee40be8cb71cc63aac1c043259242147c6b4412f919632fc09784d709fe32ec76a8be5006e114c1e9804b10e20c9425b850288a7034406480c3197a2e0c44a8bb8864b232c09784f90a02095c62781731692114c6598e5103da2dfc66185df02521ba43a480790c0234f419285db02d9114e0b98e6284af232c09784ff1976135c3d78cbf07a616ec7c5412f825e05ce4658cbf005a009407480f101f2313c0b88173177232dc54f8ca908a6111c2288cbd197616fc0258d3f1f7e04b45f28cbf169201e412c82571ca23fcc2578d57146934fe65f83db01e22f9407484d70b3a44246f64ca981f2313c0b88bb901e22f9401288cb197e02f403880db197a16fc1ed8b7d825a135c7c548cb90be232a54fc0bf01a202f42238cbc9197053466081751a32313a438c135027630743d7ced517c913165a48f8680ef052460e8bb900ee32f42e3810b8322330203bc0770b5e052460e8157197e053c5f28155026203745dc810b19763ec481484070f5d042e65f8be5096e0f6c44680371966307400284c51916042c46584071e6e3ec2085cf8102160a7c65a8d3f046a21c2465c3db19661eb43d8880b1b6a207423a8e5103da2df43518cc30e5a2ba2262c0eb098a0a9c4654a9d977220ac5f29029080e037460e888d034a16bc2e28cbf096e0f6c46b8cbb152b04cc07585eb0212076c3d68f9310060e6465c4817828a205a3d7c4b711ad1a4e0d181a100f9196623f87ae803300640318e12846719cc1fe86931c223fd41198fda884b013c81d40638c5a018a037c7210a1d019e4d28a9d153e10e454a406380de18dc89084850cb21094339907b00c601940338ca880df44842428659084a17442a6854b1f520194654806e9f53448424285d10cb2109433980df121e07d483d4f83896e149a7a0cbb705b62e92794c59f0b993c760918efa9dbb15142a082849ceb36fc4ca4e458ed21684841477598da32bc0bf8775176d37f60918e28897703ac25d8108812f3694746827506b6025c85e44ad9b8612b42b98e749b77040476c4d1f8e4a2fcc3a44d0182ba127c2c981b8974f1bb43879110906b346c435843d10692c1e1ae8b071db901a62c38357066e01a44648875110e342258ec7250dfa128c37447018e0237f235ec931050a1af2575c9bd0aca27d256bc01512d12b5630a8438955f19b43af4aab93e6283c36589a6816f02dc4f687131425249e34289268d6f0ff421283fd0ce61a4c6dd8d6f1f86037c35b854503423c7254bc9511f79104620b84110cc11c0e3818c6695131a8472247f583e242ea3bac37b049e0e0239fcce918fa05ec61844ab8e7e1dd45d3431395122c742378aae83af12ac0eb831284ef2b5c3fa843d04ed2a165758aab141611bc5424a7794ee2a5a254cd0107c62b5468f84a89df71c5477d4ee990921d22720ce411331214e17689888e3b444c42944358e3a10d2141c28322c13abe0128e629d473e944f84d3b81f234647318e4e863b0c741c042af8cca0aba570c75b1a752b463888ad0954b277c57089da94ff29fc552466b8cca19ac4dd4e779e5227d2720c985002a26f26d8c59313e131ee387871b1325310e097812d004a01c405e428186820a046d24a4b9496282a167c5e1059d310619f88ec92a33abc4a88337129930262a988fa97fb0d7c34f827501663ba20a8c1511cee1ce25d8c94713da16344fc49478b2616644f040d981b2251a570c989002a2672058c0911f0502be05890c500e602ba140c35b1d9e0d041408ae0974f1cfc6048bfd1f9a300205bc70f1d4502be80780af0162097401380b68eeb06045fe46518ca21dd40c68181032a2e9a3bac6510eea310c0c48bb08ca331ec6d88651188136c60ba817f175131ee3ba8c7a984f39044d64bdb8db641b25d1c351184d162e23b8bda892b162c24a49458d0225124a4c15b17450c4e4a48312850f01ec14348e3a25e238a222c5c7088935e60548d78981305d46044ae1868236c24e6c14515c11a6e37689cc83ab1a6c0ea48f39c9223ca5e8c3d717a1144e1e8851285bf1c7c16f461f89be187a143c065050d235e06388d6927319e449c48e786a6239a0d8c6e103610076336801c9bc3165c6f04b858dfa2e1273ece7d13fd3cc623f85ac9e2b26944af8339140d3b8e2b188bc962f07a458b4deb8e3a460a577c4ff02592b9625a8dea958f2bbc5638af308722b926b3c1f90595307e0b38f351acd2fa602c8be884372e2c64b821b196d1ace6328c3b030a339a356c6ad0d65241648282d9183d3b2609b814118192a063488a808f9b07a413887cd05e539468328f40984f417c0be81731759299e5338c271ca12ace6558ab3186138c666e85b919b523a636d88e89c5b179c8bd4445888a3702438c02703951fde071917688b31fdc1fe887108b1) (ReplayFast.packedGroup 6 0x26dc7288f6f1eb211720d9c00d036606ee25784da8367021463880fd183a04cc0068109094a1eb465e879d01ca0f8c21f906f208d06ae5f98ec08277003426d413181e2398a095c447012503f60a480fd197a00346f8410b854a32d207ec149001a069407e8367196e01dc62780d703122ee207ec077189e3b545f281490336003465a80fd107632cc09e88ef0f4e201c0948f0f0056135c09584ff09e632ec65f804b07a63af40d28d99017e035c0858ea7076e40c4728412b829201dc627800d1982062c8b68bb881fb0de465b8cb500ee313c0a4800d169204a478780fb01fa0cac09586e911fe212427b8a710b6a3302095ccb7061a456a085cbb9085610c47618cc1201213fc8874099818200d46f49048801b02640068cbf027e06cc5f2400d8132003460e8b49035631c40a0813b19662f94078810b013206ac638800d183a04ec5f280f1026204aa0d5c1ab0b8a3b940cd8099001a30747d681bb1fc23efc5f2813d196506ee04c800d183a2d2429784f709da1ba43848d2517ca04f441d8cb2821714bc27b84ed1ff50266262810b197e003460e80991ea2313a04cc00d183a042c65f809909ea32ec276853709ee14bc26b85c51982172465e85af1692062c7d68bb90dd21c246928be51eae32e48018b831e5e41fc55d8388836700340f1410b801a307408587ae82d70fc46e9410b898a042c288800d183a013c2d7816b1c16330c1ef81b309ae3e2c7328c4e836700347df8c1c82d7003460e810b029616bc2e38cbd07b605ac5be8c4e82d7171c65e800d183a042c25b90cd02d616740d9410b82163c8462781ab835613120d9d05b111906ae0068077183905ae0068c1d2302135c0a480f90b5e171c804859d197a416c7618ddb080e10340b5411f8f7a0bbc858410b898a32cc0858b83096e16bc3d8881d20ea330c3d687c3001a30740a480dd03560fc408f41ab801a30740a485af0f62207465e83db1f06135c096410b896e16bc3d8881d20ea1eb43e1810b19860fc40068c1d010a31c40a480e5023f24b46e981f9193e322c15381ba82171ec440e87ad0f3a14440068c1d0b5e32f42e883db081a05247c18c3509ae3bf2077c1ed0fc902660068f0f183901de07c8ea8801b131404c8cbd16920034446839d04ad00362d78099021606cc65f85cb00ee2f94077800d197232f41ed814f189e06ac65d811f095e13e41c6834d170600d40418ddf01422ee43cd87a1009a035c6f2907d101a14ac0ed84750c3636dc661434d895e053c06e811d21ba0d34573438d880e103444e8b82823f04e408f8b491f620e342068256871b0f6c29388270f32376c2158f2f223e2e0c03f80a08357026408581b30b9632f408f81ab1f62114481e911f170601fc80f41ab8b5e026408581b3197e172c03b8be501de003465c8cbd07b604e4627879b1bca149c27c83ca801b32f41ed8139023e12d48178527001a0e147d88827197640f43cc8b83073a4002077ccbd189e135c2708cbb01de2e0c04183cb197212d45e840ef89c232ec08f903d1f6102b6014838d015901de0858c4f00ee12dc0d58cbe80ef042c627813301de026465e85af02121eb43ce81b3197e172c1ed8ded09ae138465d83cb1972102461a8b8301ba40f4446807715290f2e6aa8183177106ce0858c4f03571714310410b813232f408f83cb089a2ee40d5810b17c906ae1f0844d17720f2c0d98cb9013232f42d7908b00ba130c65f85cb10562e0c20688d719763a0427e81aa87c3026465e844d111a2ee41e581b31972011c2d7842b0a062f9402e8cbf1056385409c83db170600d420688d71d0e32ec0ed83e10d25140e04c8cbd089a2ee41e5811f021704cc07584a5170601dc54e810a889b0f2c04c8cbd0b5e2d247c3905b01222e0c2158753073a2f9409980eb089a32ec1e88453881a11cc87f8108889b035c048875317ca03ac099809916923e1c5c1905b08a60f2c0d98cb9008e11442268503073a32f42e587c502ae24ec08481db0c4a1eb46da83dd1985140e0d98cb90132417481243cb836632e404c8b49095e422c5f284b7197e17141f583cb1f0e416c350838907fa41721e5c4af21162f9425b8cbf0b8a140c66041b387260f2c83383cb17ca03ac0998099197a047c2d78b490a3e06cc7c38001170506ce08f8099197a0f2c5f2813301d6147c0d983d70b5e22342df451f8856416c5dc8431198212945c180771539129679e90488797026465e81b3072616bc0a7908b01e6287425787090a3e33042e28f61197e39fc0b384a51b7a2ee444688d71976182c21583cb1f8216b2305c3d70b7f11cc5ca88188a3f2364281c191177106ce203840b02d502662d785c70b92330465f809919720f6428f416ba0522e0a04cc5c71982172465f85af169216fc1c3816b17ca061c2818c4f07be330c2ec8441013206443138bb882d7171c660816b11b2061c627416b977205ac0c18c4e82d716fc072814f1f26076c1c380530b9232fc2e38cc11692422c0798a1d095e18045c180350182187c1ef8cc31c161764806904308820264018829503660b2c190816a8c03106481445bf8b8e33042e48cbf0b5e32ec1e9851f8a062f9405dc191030e2ee4627905b01761d4a281c4df096e03ac6f644f9895e078c0428c712116313c08f81871f6233042ce9171223d06ae0d58a1c898b))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c4fa8dbf0ace284229dcaeb00c90d2e032834b1d4211bc73a45379b7e26fa1a5c06522b201942378f2480cb14bc032909d13bd019629c852f13b61c3c288873d06962774376863112ae14ec39887350c260bac29b89d90d0a2e9c30a8753003a0ccc75289d712e21dbc3ad872b00c914ee4348d0b0f0e343c70689711d9e267229bc53b0a6e0a14297834b0c8e2772318c5390a5e276c1a589dd0dda1cf4387853b0a6e144413f863113b219d46b789c30d1a35f4444881f0e62184c323c6bf090a3fba318c6ed0d0a082465286130bca214c4b8434b8a5e18c41a589568c6314bc29c89db0e7a14ec29b870513b21a543388b190c62191a382c70512e243ac71a899c8ea71bc438790ac8e7b14bc1ac8988802f0f0400b434586b609d411fc2ad1f0e331201fc207068a00fc415823e8e73150c3918b230db3147c6bd40ff8e4a03fc1d446bd851e0c4207fc4a30dfa37cc0a888ac803f007c07f43b7803e0eda05dc01f01751ac600f8edc8d27007c8434653803e1a4a323c01f0d79190600f881a8c53007c314453d803e14f231bc01f215118be00f89448c4f007c48e4323803e0c8a312c01f0c81188600f862e8c3f007c7fc460b803e3ae2180c01f060117ae00f8e2e8baf007c8024391803e0e422dfc01f1d3116d600f8d5a8903007c240452b803e18da28fc01f127d143600f8a5c8a07007c45d44fd803e212a27cc01f20650e5600f8394898b007c8c944c3803e24e21dfc01f077d122600f848888db007c49b445f803e24c214ac01f0529117600f8e328483007c1204459803e24a222ac01f123d114e00f891a889b007c6db4431803e2462217c01f122d09fe00f827e884b007c4884409803e243a202c01f12190a1600f828487ff007c1ff43f9803e14321f0c01f1abd00c600f803080fb007c03e4267803e2102119c23308b1058e7cd8c7c824b063c60140658faa0b32029c72517e61bfa028c6851701013e67c90df19e901363878d728067329c16d8cc6801f1ecc3cb800f02490086667842f1999007e00f8dbf1199007e029835b0042007c0b1804d009e40ec029835100a2234c01988c30d0a22c400e889900ca1dcc44388c911420d1c1b6913a80cb014446985931179014e026804f1c2a108a019c2671152014c02680651c0622dc02888d30b36013c1f080331296230444b88b887c301440268d1b1831019645e80650ad222d433982670b8e21aa133cee3117d019670a804d0849014602888c30d224504026806504fa0d7c73040519a6623148a088c10d061d74028804d06be19fc34f825d04ce2264134820d1c1e33221e5c7391ea503fe07f892b02c509562cd8591163d08263878f330c1107ce63e8c5f02ea33a200bc3e10fd60fcc6c781f30e561a6487682550412053403e83cb04aa08240a687eb07f242146c781f3002e391c383812087f31a643f58d8f03e60954104814d0e7a0fe400b8e4702410fe622a865d146d09563f584a304aa2fcc842425589461b6434c825508aa3b8432983f884ab128c36c87eb04aa3a4435883f98ec215aa12ac6e31b1e1a6469883fd0cf2117c12a866087c31fac1f98d8f03e61cac34c90ed0a76120403e83cb8172115a1dbc709052a1ba21c6c76f1df10e2633c90ae869b26342b489848693285c19c8a42861b1fc444586cc84731d6434f835f0dae080c13a88e51122313411c42ef880a2bdc25188051cfd095e2c08da8846f1a845b641e398e6314c0ba8cd2839331f48348c5e8367035c8bb413b9d523c3c3948f8882430d2427b8ec0821714cc08040fd8c8e3f4a077c3f9092902ee37e854714321334827919920c502760a480999daa04a414b82cc810b1b547e840819e12042202ec1c9046d00466e289f90b222742006c44706be16aa004c08518e203f460e800d00123ec46278185196e0dac6598137030e330406b8047169236641b3917722f63e1c0958cb517ca32fc5c18cbd073a0f6c75382591ca100260428c7101fa30740048cc103222ee405d8be501d6064c65b836b1966096464f82db1ca20d9c0858f7c8013021463880fd183a2d240048cbb002204ec257805d1772013406b8f8720b641e40488b83085632f41ce875307a210345f2813308a63fa42f585b91972076c65f8157202d017609d84af001232ec0428c71001a02045f28f4922e62e0c65e83d1081a41246ef879b0b72200465f8df500ba32e2040c08518e203f460e818f1a7232cc09b8cb706ce04ec2578011001232ec006810502121eb40409029013203748bd8407197a32fc2dc88d68133022c8bf863881031e7401b808518e203f460e8137170602040608b2f200203bc0208cb90bc2330a008c0091976021463880fd183a003400880eb02422f947a4917722e62e0c06b8cbd17723b0c80d87fb0f4a02d2004c08518e203f460e800d1a3a2ee404e8009002203ac5f28f4922ee45cc8468b83197a12bc04c8b7b197102760428c7101fa307468e8bb9031e32dc029800d013a2e0c06e8f492052415c045836b22f63af41b38be5069632cc65f8cb5054a413423686390bae32f42dc8976813b021463880fd183a34745dc818f196e003404e836703662f948bb9173211a3e7c6d98099806a021463880fd183a011c0c7800d1a7232cc09b8cbd018241243cd8ed71986103404e8b49098e0e1c65f85b90132) (q (ReplayFast.packedGroup 6 0x11321a2c02d1a450bbe75e8d990292410475442a7977e0a26144818b030e2e82144cba90322300211cc3c50ae21c241a289a3054e36fc11c895d151a0a2443a8f1f155e157c37684a31a52132c1d39010847336fc17789fd0ae20a9c11c828910ea3eac3798ab10abd0a262bc83c508ca1ca43ac85711a420a2477c89d4847315e41e282ef13fa0ccc3b4823900b21a044db43c5878a0ccc17789fd0af204042b8834513460a9c3328ed9068e27fc4ae86ed040215921e2c2ef13fa15e40808571068a268c15386650b2e257476c83c48b2f27bc2cb85790eb20a9c2b48f85136d165e17789fd00b226dc34082390af3263c17789fd14061a142b8834513460a9c688882112b915c64bb82a705de27f41a28dbf1d8e308443a8d211346263c2328ec48acb220c4c7446596060d1614082ef13fa0d1402c89b708ca10d426d453f8e4a128c45688eb00a911961408dbf08ca23f47608fe109824132232c3451392278c2cb898f02460a042d38465160e280a232c98f06b20d6c61643458502263c3ad8dbf2022413437e8345086a278c57d85a90e0236a221ac6fd0a660e9c73f434585021a747d9428185022574173c3410eb60d12140c98f13fe1c5415386ed05de27f4767897705da343c145887b10ea1f7440f8cff14b6438c30989fb050201643f589e302462d8417390cf14050fde41b8aae878b27fc3768e6f131d0bbe1e289a305de280c3ac8dbf054e34cc71b835f04ee2a3407e43c58cde20d2177c3c505de268a1e2c30b1cfa136c3968357054e0f144f185990e321dc44438d0b0f0e23247068977122625721e2c9ff0e4a008c37e84a31a5237cc1d48579060e184c4fd8a3710c90bbe15389ef106a19cc79341318d0e1d7402c813113820bbc468898118461f542b389de85df04c44b3805913821a1c37686650eba159c4ef87d50d4e21543c38fab1d9e458a098c05902620bbc30a85671cf2184c4dc8e3b13ad0bbe1fd86870dda19943ae86a710aa1e1c7d5856305de2754546835d0c4e1c9c394843485df1d741af8ecf213a37443f284391e2904c634386ed0cca04c435388550f0e3eac1998eb712a104c602c8e7902610a064db8e3b13a904c630a86130eba26e471d919680b311942e08dbf0ae204c402c8407078a15a44fa898d002a26843ad82ef12b60d0414082751b4a40a466242ef8b8211946df8571026201641e2856913ea263400a89a10ade27bc3438667080e384c76789750676414c2b98acb05ba0bba1e2c4650b8236fc2b881310ede016650a89f70cce28441fb856513ba3bdc4ca870f0d0e44942cd83591116014440a835b105a09a405986a70e0e097402c853f1d750abe16e85cc826319d46df85710f161aec2a186fd055e22b473f87250a861bf46fc8df3078a04c428542af8d76150c37e8dbf0b82119433382af13d636147d2888b140e20b43918dce855f17042b486bb08ca0abc3918ea313c10abe2b489e10a861bf46c2888b105a3a2c15745719a6615c221ac9e313f6165c21a45718ae236fc3478a108ae338f46df85c108ca1f4c2b983f7080e39e4503857113d6167c73582a68fa711942e087d30d7736fc35d47d38ae6167c1fb856913c215c473c89f08d77101c80846759b7e101c70942d39cfe0b4c28545c1a30a1532232cb7308ca15366df89ce89fb19e433a42a79b7e280202dc68310ad002e02381e7054e24bc083805b0f5a002c8c4431796de2d9c0bb8b7684ff1d1c3a481f90a9a194c13f838081fb1f942e087f10e261bb427e898f051e27bc581858d0942239c18b80fc89fb1bb438986910d76184c28b85630e6215bc2b688690fa626344e989b5051e344c27e89748b8317043f8c9ff0f13158c4fa45c18dda1704557895d0e6b158c4ad45c190ea34842e0898f1d9a25722e0c87f0f1221ec40f86ed0e26145c44287350c260bac13e8e3d211e1afc2b985c08fcb1f944f6899f06be262c4f081671d7d1f963f289e7228e18b47c847e58d0a267c3f28dbf104227ac4ac8d1113151f964b9899f1b7e27ac5f5898a8fab184c71d47c393c2278c2b189ea8f4b36fc3d247af86ae00723d2c9eb0ac627823c5c76f14291dce4e0876f8ad227e2177c2ef00aa04ba3b0c9df1b7e23da04bc341012d1cf62c68f448c6316743188fba8e031c047f347059c962b2a380cec11daa3d6a377c4a705361ba233ac3fd10b1161e2c98587161d19c67768357130d160e23487170b062d3a1c6c96b133e0e344ce453b9b7e26842b489aa8a0f3f8476088fd1d6911562bd8c668237015408d40a7814e1152256c35712450d2e35d83f12149086e7ef821a85bb01941a5867105ba23dc2cf850685bb0b74338852f045e384a16ec2dd0ce214ec38780650dde0d2c3ad852f0a2227cc25686750e6a1cc4175861513e21cac47c8c4112ea29844c6467593e61dac4338cff002244d2256c70f00ca1bbc29785110b3a005c4f886150e62384c437886708ee0ff44218cff0d4212b216ec6710a761c3c03286ef0a2219d450687010b3a005c503861504121cc46d6886921ae0b744ca470180ca14ec38786ef0ce20d2c3ad852f0a22273c6d18889103e1cd439882eb0c2a281c39588f9188225fc53089948ceb159c03246719c6a0d2a323c5671b1627d2318c59d002d14ee29c853b0a7201944fa85670e0228421a5c0650a72) (ReplayFast.packedGroup 6 0xc614804719ba38c409c83db11ae33646ea83c7078610ac09e8e8680db04d466f80f3143a000c614819101622ef2030c13500c201b409f8a1d03da422a09fc0031852315c09f81e482eb16c466f413f98ae018466b806d19ba0f640018c290272135c09a82530b5e12d42938175104e2e243cc823080db018466b82c309de33641c2813f09922d446b084f10a5e12bc0018c29157e1e7c15b8c93198e04dc0f38135000630a402391731e92336c0368b88858704fc29781350586028c5de42c399be000c882424d8006061c614413f96a223e409a908b18ae000c61484f103c9018609a8003185201842a88c57027e17140f2c18719bd04fe5a8813500c2131c1f5814f027d0186001806119be30a40f2818718ad0796001806111b2441a030c0031852337409c84d7026a011c0ba8b89006a093403085af0b8e336c1ed80cd024e149c0a1882706ea1e64004823103ca315c41e8c9280c309340ba8b8909ae33740018c2905ee0b0c62b8183030a2ef40308cd4858700d40018c29027204d40238a1d22e6336c3fb80cd024e00240a181e50586324a17bc13522e638c2126c4af049a16bc09a908b04a7315c09a80031852060c8bb80d71779093609a84af2116315c0ba8b89006a000c6148cdd0272135c0238183030a2ef466a824d00c2171c1188cdb049e1e6c06682590012015c3c84061826a093401a8003185204e402382f706da0dac40e800d073a050c030424d96a20f341ed855f19b508c604185c719b6103406680a082eb000c6148b511f0e2ef44158230827b07ac0ef8ce10c0e329a09acc75026a094c09a813d18ea000c5a881750b7a336c1f7812b02c905d611c8135849a12bc09e8003185231d409a85af019e0d145c48175098e170c66b8cdb07ae402c809417598ea000c61485d1072e41e40ba417d82fa335a1cbc00302c90d1663a8003185220ac0ba424d800630a463a824d02e9094e1a28cdc849b093466e8c7504a60d162dd823884a7000c09e824d0ba241e40b2424d98ea000c6148f3f02eb05bc62b413f88ca23e209ec003185231d40bd8cde809712dc5f640038006337c0258c75027a33742db813f0471033e06480cf171104fe02580030b9a04f67a8804b18ea000c66f817518ad012e09f80031e1e337c0258cdd027a3b545f641ed8e1239fa09ec55b020a12dc09789d280af077c653404b9d820b740a48df10006337c76084f519b2336c21683d100ee012c27684f709ae05245a887e31daa03ec5f6803703da0db400480d3049a335c1d987ff06d6331c02b813d00c109361f584bf16f215620f6ccdf18ae063466a40e983f2381a051c0d722f5000e42f800280af331c0f081e903da079c0a18ca7196a338464980a319ad000e001805701d22e2406080cd01962ef466d8cb5088e094c2e3836d1b3e16aa074c057000605245a883451f0e171c5de80c719b5015e66e80e917123b545f684b70732315c5f680ed00ae331c0a2824d19b2012c1e98f730286020466b424d8732315c076800301ba015c6638145029240f41cb80051ee6076c0f6890b19c103a602b8cc719ba05141cc8c57000605241de8cd909fe0e5c8048fe1005a03a45f68e3919b611342cb840b19ae09340a18f72889b00d46638cdd028a12bc885824d1aaa050c8128bbd0f1a101c83843bd8732315c01a8057198e33740a2804b07a60ef46da87ad1daa3c845f643bd8732315c0418057198e000c0a481e903da3b540a18cb519c2047c22c8cda873301dc0014345847237c4718418990921c2436d86d51eea07c47318aef079600ac816405780ae2ef4001836b19aa062409fc07718ad015e0018b5101ae3e1c47a8ed51712171c2e28bed19b63374206813f096e015c2cb859d2302315a08fccd722163d3202bc0031d5e447a001cc750006217c2dd8cdc800711347df839919b2113463a83bd198e05041a28cdd072e14a42288d55207e3cbc7f08cd72216336c5c4811f00ae000a294c39919b20d1466e839718ea11341de80051fc2047a1a2c39919b23fc462b83e5089a31d40b887e7068a2ef21ccc85f089a3f8466e83d318ea012c22683bd1f7e047a0a1ccc703ce0e6208fccdd17da12dc63a803702862b0c6638c750286067c08f810c87330e64649444d9daa13cc66e84ff19b231d41de85bb17da33741e98c750286135c22643bd81a203240618cdb171222545de439787b6085471c8cda848f04e42708cd719c20f5401a8047048e32d41cb85290ffa1fe440383bd0be6185c6538061049603045de424787aa00d406581eb0f1a1f1c1cb40cf96a2034406780c319b632d45de900f01121a042098246887b0ffc87d4399998e07b42f08ce0849b012c0028d5519b108b60958bbc84470a5c165421587a60f6466c838719ad028e10a80a306ea331a10ac0f101e6092c124842281470e5466e814505d60f64012802d049a0e4c5a885d722163f7c10a822d04462e242e08cdb081e0e64400879b014610f45de45c197122fb42ef8b510816165c62b8b011e8d165e6a08f3a88f70fc423d807c80e301c40898aff015515c633c8707074e3f6471d83fd084e36e446380e101560fc480380270c76152487c8113099915961f785c91bcd157e2e3812a8aa3131c84544658aa21c942ac41af870e11042ec8fed0c0e06bc7118660889b20a47c141fd83fa))) (q (q (ReplayFast.packedGroup 6 0x2ef406380c1018a336c5c48cb5003e171c01480331b321112019cfd50a4208947a540298d5e358c20980e6803f0184001cb511f0e00045c480cb196a033466d800318522d4400f8cdf06da01b200fc4470b8e36640494001800200cc718801f000605940148cd907c6012c01985af01ca1244203803f003e2ef400080031852001c5f680eb026604240c187ad18ae1e748238b890116415c31c8dae8053007c0008cdd000630a40038bed01d604cc02383d3007e3dcc1cb80e50052335c0018c29000e2fb407581330101012e0008cdd000e2fb425b801f0006000466e8c2900ae3364270842b000e2fb4025816501ca03ac09980471ee600a466b83b31ee2202202bc0330002337421f81748097007c0008cdd00060f4c66c843f220d007e0008cdd0066007c0ba402987d2041a00fc0330b5e000466e8b51003e0f341ed812b19b5007e019800100ae33640518cdb1c4a00a404881671b12007c746402981ae000466e8003185213845a88c57005210ac7c38b89009602c40258033000233740038bed000630a408380eb026600dc02380831ee603a41c185128053035c0008cdd000630a4270800717da447c797802900fe2e2408f80b101d2041e0ed814302aa01f2074c0eb026600dc023907d206902c60018c29000e2fb40758133006e011c1f68ce10fa232d41ba824f0496050c5338cd48147000466e8003185216bc0038b51088e3cbc0958b8907d20fc4885824680af00cc2d78b5100ae0f8c095405780660004718404b8002000c614800717da04cc66b910b0816165a019c00119ba001c5f68033096e000466e80031852001c5f680eb02662d446f6810907b60f641ef83d3042a1e9c66d8cd719c233642ec87b30882134c0d78ca705c20b6c66a8cc7192219040b24033800233740018c29000e2fb40758133008e135c78184e119b200fc08487ad00663fcc6a8817d19b500ce0018c29000e2fb40758133007e04243d8881d000233742708cd91e06135c5a8805f0a5a1cb40258c750066331c88d81e903c20f9c65a8ca708962ba412186ac8067076c0198ce103d60dd465a403382aa000c614800717da03ac099864107ce336c6f7845d0065012e0cd8003185205940bc805719a900fe0008cdd000e012a000c00d000231d406785af000630a40038bed026600dc023816502f23354127800901462b0c0008c75000630a40b78c57007e336c0bd8cdf02ca0f441eb8cd902e6335a051c1df04b2329a000c00d0b5e000c614800717da04cc01b804716a2055c2e485c519b6337c88381870326035c62b8cd51f0e416c1278259171210ac0048ca7019a103400081df1d0e335c1e883dd19b233843f7900d198e324c020800a801b003466f80031852028c0bd8c748147028c00680618006441a019cbbd094a2e22006c003185200cc0ab800d18ae060c030400d8066055c8bc8b89000630a40038bed01d604cc0dd81090f5a200c0068cdb019a055c02384a5177a035c68e8cd907a237d47b98cd703b60fac03e4061a2da2ef2019c1bb001a336c0018165000630a40038bed18ea03440758133008e04243d687a902f21f3c3dd8cd5033e093c12c8009194e077c369847104e100361f7800d18ae000c6148b51030e060c1168cde801b00fc0308cd70c022e24696800d0066101c20b83ef01ca055c03e81db000630a40038bed026600dc0588bbd220e03040c7904709de33543cd8cd906d61eac7a7810701d23382058c00318522d4483c905b0892337c648806d83263352019cb8907de03940ab807d03b6135c0018c29000e2fb4075813320d61a8c2b584af02121e9c3d687b30f9e134c1428009019609cc48181f703de00ca030c03f001a001c5f68003185201b45c48061081e229466c84ef169a441a030c00d007e01b4203839309ae000c614800717da04cc03584bb114a1e9c66c880709de337c6d3910700c22b32036c00316a245fc7c3910680c310ac22183b319b100fe63a8003185205940bd907919bd0036006803f0a9e09947ee876320a900fe68b800d801a41e4001917f02c9003666f80031852003466c84e30f850036003800d18ea16cc1e2400d87de055c7aa80e50aca01f437e81d5071d001e09a800719b6003462b917300d9003609a800719b6000c61481870306061466f8bbd19aa171c0064007826a000c614800718ae018406b803e80c3018409a814f016217140d240b199be001c1268c5680c333741ed8003185204e40038c5708c204d40a780471c6201845c48035081a033480e879b0f4237943c8880d03b611d403e80b1095e149c29684e10c3633641f38ce0816333741ed8b89019a10342308e31000e315c80e87a1101a11cc21580b118ad015e127825900ae0022058c135000630a47bb80250306447c5de4061800e315c0018c2916a23e1c01fc1831779001e09a8a1d211603cc384806d000e45dc2e280611712022c8149057127a187c0de803e80c3001c079813500da28740588bbd018e45dc2e28cdd07b6000c61481390b5e422c2578709053e01840a78047006a103446b8cd91baa04f41f38ce1183e24cc786413d80fa0f0c0ed842b1d0d001e09a806d211612bc50e8709053e01840018c2900ea02fc07180d701ba00245de8b89006a103409e84c70b8a335c40883d70e5a0bfc663813703d2001a09ec4af08c2) (ReplayFast.packedGroup 6 0x1a143878fdd13ee1bb400e817b128e128c76781611a1e21ec40f815e82f71bb4342870f0cd23f1419d81759d9e058200ec9f70ed6256c4d08d470039042e01189f312b6042c4fc819902e9042e01189f30e42042c693810b0e421d6476c83071ffa38120bac9c70d0e3f744fb817504721ce42a189f1131a34444d0817b13c21f542e7417b8dfa1c9429f82d282eb19a44278e3b13e2184c2c14023804611e47244023804635c44fb402392b619b44e3817513f21a34257817b02c20cec687887519fe36144f0802313ea414c2b98acd090a01942e5402389461bf44568725075237cc011815082f7271c0ba89f90d1a256c4fc8ecf134234444c6417592b61a440ba8239090a192435880030ba105d603789f51b7e27dc2d781750dda26342d38f2b1b2e26820bacdbf13ee01bc4fa86ed131a1ca47e3816f9e5626820b0c16f130205844b7868d034e25ac0b9817b12e236fc4bf819712da05d44be89691a2218bc4a6417b92ea159c273897f034e25ac0b789810df205ea0bac175034f069c031c1b912fa06bc4ba85630ace08e44b8854300c60e9c6fb406392ea018c4bd816f130205844b7856712e206e44be820d0eb60fec58e897314761252031c1b912fa06bc4ba806302f106e60d789751c6a25fc0dc897b045e05e20dcc16112de05bc4c0870f12ea38d44bf856712e21bb46d188870f0e222440f81af1f560ccc74686e702bd06be4b689750ad2069a0ccc84f0ae105860cc896b02c2069e71a897e82c3058411c89750ad2159c4b68e4b12e105860cc896b1c6a05820ccc19712da0c2c0b7898112ea36fc4bf81670d96057459d8f8512a1065e385856912e905ee56b897c82f3158c11c417582de46344c040bb9af60c1c28f8ffd017505be4b4897502de25ac1a9828f02ea25cc09184a10b1a05740b381b90f6e065c0cc819b01660d7c0e4416f82f225ec3b58e0902dd05e64ba81750eb205e44b7817b02fa25b46df856912fd05f6339823282f705e44b78fa7047236fc2b1897e82f305d44b981791cf225e20bcc4390c26451a0bad09d02e708e46df816182c225fa0b7c97d130205bc30a817282df26040b781739f8225e20b7c969130225f471a897f0dda19941ae86831136227c6c686e10e5238f475b8f0502de21344b981010ae60ccc0ad894d19ce3dec7d5826d0a32145c28d826b10ea2b0c3da8d1482df3adc4b48333229221720b2c9bf00b228320a1c1a10346000c31086be827f1844849860e819b0d3c06640bb80ea02ea09ec3571a01047e18d811e82771d6409d413980e60a1a09ac75b0ddd04ae1bc800306f5047e193832281db0ffc28640e9804a13ea071cf41177502b62a3854900f9023e056875d011e0cec19b8a22815b289453983351485023e1a48a3c800702b4001808f1ccd033e4c189950672253a060c98312d20cdc4ca4093983633a2001c003029e023c777400b920a2aca001c11f06e60dd41b681350126310405f8003199608146188ab30486092c095832d04ea2f0464b90571716428c060800a817f01dc074409384ea09f409a811f011e0dcc071837506da06946cc917b0292033c05680930e5a21e46e8800316b2332c6738a8d017e0a9428b8f170c0a028c1c6409384ea0dcc04981390199024e067808f1b3209d413e836d10f2374409e8092819f038c04781a5029245ec13a813506e60dd41b6874b01da34b406782cd01261b843bd813d814626a2067c37306ea0db44be8a97019e04ac16b413986e60dd4605839519c504d61b9800106e60dd470c8275026a047c1ba81390552323c0958d5d194600ac1708ea9184904e61ba8373027230941708ca30496063c5dd4135823e0dcc1ba836d05b209d404982a5027204d462083291b4a3adc6ae90571442304410f8b6e826b0dd41b9811f01260a9409c827d05b2023c09a8e371a6634bc37082cd12fa0d4c5268a4f1492040471441358126047c152813506ea0dcc70c413980ee3c3c04e8da51c6e04d61ac835314a5047e08f808f01c623d2095c2751fbd047e1b68bf117a60dd43c941099d2a1052083cd2d019902fe05f8c3081db332c673872f19d503ae36d891481d30cac14d8ea8819f2a4436040cd952e0002062cd9d059902fe16d8caa814715747b29164811f06842178275011e02b41b683730146428413e80cd04ea03140018fb722ca068421780bf0a82033c2e5847d01cf016472040cf84ea3c44056836d06e6028c85080cd018a000c8b281a1085e02fc2e383a5171a3902066c1a1085e02fc2a080a30e120db43bd86df074a132a062c1a1085e02fc2a080e306ea35ec3a581fd010902c62a580b0817f09d40d0842f011e02b4709408f890619e41d1841f0842023c81340b18c661d2a056c3731a59028e1b98d2d012602b41ca827506e60dd41b68a9706523a346d28eb71aba2f6c82b80a2815b09d413c837301c60dd41b68093152e0ca47468da51d6e357436d86e120ae18dc051c8d1014602b44a7894d12c60d6489b40ad8676428c1ac8968814725944ca83592145024e1b9800081030e9c6d086791fb211b203fc1d50c5210243a5406d86d61d22030c295076e3be4162843080af0e1c056404b82a6100201fc6dd0dc61422019c3f31ba500a60768f7c803f07840d382a309aa3a7c17940018002000c0678c748007000405f8b510006)) (q (ReplayFast.packedGroup 6 0x12c0018fe100ae10845c680090a6e26cc4de88b30dda1c4c1c3866b1376040402e89c104b2334c3428cef19ee2e4461e8fc507ae087409b8862870f012c8bb85c900ae2e3421080030b8a053c55c86bf18260e1c03e81f9176245448948952870f000c8bb85c91501015e8bb8fe1009617242e2882b00ae0e1c7978433138a271c2c6818398ce30f40c18bca80af0f9402b83c70786162c602865720ee1a648634387980a115a16acf69073d09be2108c5c835306a458785891609020e10e808304dd043603d8075084a0fc416a405f80be0a945cb85250219065e11c819709b505661f9815900f90e163a486410e8909566df8254819b36fc06643839b7e4592051cdbf0145033e6df80ce811f36fc047437b9b7e292a060cdbf018105966df816486f336fc73d43779b7e15721bacdbf152d0c4e6df831286e736fc468436d9b7e29ba1b0cdbf1ded0d566df8ac6869f36fc31543499b7e3d9a1a2cdbf1f6d0cd66df8f78865b36fc72b432b9b7e1d92193cdbf07750aae6df82aa864736fc514431b9b7e19f2181cdbf22cd0bde6df90d085cb36fc70e42e19b7e240216ccdbf15350b5e6df8a1085a736fc55a42cf9b7e2592162cdbf13b90b0e6df8a06856f36fc50642b59b7e2a2a154cdbf15250a9e6df8b28852b36fc1a742899b7e2be20f9cdbf15e5035615680d503b506060f987030302063462242878b3e1da43bc82dd0e52068425485ca8067055c01942859b7e25f41428a41050e11bc2b38a42850f36fc2b38a50850b36fc4be8287050a0a2414a909d20b10a566df8a5f0ac62902144c97d14ae36fc34d8a5f0e9e28fc52387150462274a143c97d050e468451f42879b7e0a241438a50851336fc53682878ace2902142ca4514a509fe83c905b0ba109ce2788c2e83af18c46c783c10b3a075a138cdbf164e2a3c4d240238e0e008a136c047026e2f3a135c3030a92044c135874b059e2e120d6c57f04c9025634f809481ef037c4a9406181ee06b4374402f805e009c030426b856a2f6a0f2cf2d03ca0cc20d8c1b10c1909961aa90891a1a20e2011c7cb1066008a02dc71100b5098e3908a8484b71a1438e86a6844b1ad4112903680b7185402d425584aa2b4c2c98ade84b327042cc89b284a711dc3e2424d86be0dbc81142478f2a37820c9c19304874064642419383260604606424187e2039403e423f8c261792118c28f06a608c2119c8c90fb63bea118c4a10c961cf425090d4824b25241538125175508b60ac87431f3104ce009878481cf04cc3e840df81be255a044c0e701123ab2112c6950129085609f847b1b41084e03d80731a5601f42628d6684233cc42d441e5842600c20e2c65f042608441c840e781ce3ab20d7c01d1381041e22f848108da283c044c059138101761b881a306d6017410290a106d60dc40018155083a08340fe81e5038a0c2202ec37100020dac0018b5900ba0ca48508161035e2fc41548c9718b608548ab405d86e20004001800906d6041c17f805d010e08745c5902720ae02240128e6308450176001837106d6041c5ac821500b9041e5ac823f020d08567c382ac840b3e7461341fd883a083485d41c9974607220c4c14b031107be76a8eb2812b083c04a825b04c507b61448193032a06345ce41eb84ba41fc12f41e580e61fd20edc2031f6907566b68b6c838b000c1b5832903b208346d2837720b6035c1dc807c8377455c10381b90376071406e902903aa04ac72a826683ab455c10381b9037607141b5882b20c613048ab8207037206ec0e280dd10c20dac3a581f91b7e18cc329904c838b0cb4197836b17b506ee6d2915701ba081c43081bb037b0d6c09541bb82aa0dac0fb8e9b061106e68ab80dd040e06e40dd836b1e263a6c6f18860837706ec33d90988377369409591570eb63e1c81481b902ae0d748bc81bb05ba1c14565889319e106ee8ab902902ae45e40dd9121232201dc67e899105ba36a44f341bb83f209020dcc15722ae037410381b9065e21848bc81c5081106e68ab80dd03721d0c13383eb11d106e637086db1b7e06e42a1854b04fe42643408e128373463c8ab4119a35a04620d7cd4d1cbe03d419541a983522b3c2ba8ac8835315f42bb8afc82f739044e0416f854a05820afc52b0ba212342458266803314ac0af80190a861744246848b0dfa19bc70d8f4307c23d6a0afc0190c5a390a098c5430ba1042606980cb171d02ee37f80ba81bf057c4b3801d026225846b88965074e05e434887591622192406f8108827f38ec1d386791b42109c1f88f5e826304c40bd801c826304c4725895482633f744b2842b1c9a38ec30989070e0e057c4b38101074e132c25380851d621f2c215801d0d2e213c09f8963035204c41ff82e482bf00742c9816f12c200747ee89651ef238ec309807112c60664427895512be158c2e782391c9a2562038ce3b0c261f2c1d386850e1e44d4376888b111220b440f86a70e62057c2308511094e368421084cd07fe01c40e08114832f158c00e416f82de0e9c46389551f42258c387876712be38ec309801d032e1bb455e85cf1112256440f84a302bd065e2b9858f1c2e25520bdc2390ac605be7ee8964803b0074085cdbf13ed008e7ef813e803b00744fc802306c220c476790148047042c4fa86ed12b605bc4c6401d804627cc4ad810b13ea) (ReplayFast.packedGroup 6 0x1c439288770fc901c6032899b000e087411c915b1af61d244ce85110a7213943f24065843a08e40038ea100ca150c8d24065843a08e400381df0fca0194439842b0e5a22bc45585d103360684001805d130604b40918c250bf20024470814503d2034c1ed8e8718a23772032c21d04723a8423b8202800f3a844d486ed043a08e411289a70276266c0388fab10fa21d44218cff000e1f946c286cf135a39e44d240079d4208944d389a90dda087411c813b00e23eac43a8cff1336456c4d085670b2226740328abd094626b475988ff0e52167c08d82bb000d04ee09d87e503bf268410e82391d42159c2b4899d04a6266209dc225134e04ec4d6868513521c3c75086650dda087411c85991f8a077c72591a4827708944d3821d0472456c2d087691c8a260c3f2813b024630f42c689a0844b3a8410e8239134215a41178998843b469c750406780ce08e2104c0a900f901c6104899b00e2019c4d64071934219940ef805b02c2159c2c7899d1a2601c2104c72d00ce100c45181df0672087402d8161040a344c6bf8015114e08fc104421d929e11bc06f42098e1e1bb4332825b11ba305c104846b08ce2c5a0efc1df0e5a1a8c044806718b9077e0ef872d043a05ec2b4898d05fa268210ec21d069a077a10ec05b02c20ccc1af800b0f0208e43f2810111c6048c28b8c2b06a614ec4cc41df9d4239d435181650e5a0ddc1a9805b02c20ccc73a835f22621da411c86d10202238c765405b83be0cdc02d82039d3a266202dc1df066e016c4d28e790406266c8d289a10ac6392c2bc4203853e0dd434081df066e016c4d28e7906461c3c8ad86f1234e15e410187e51b0a222440f8693133a42fc15284bc840726842b38e4d1339077e14f837506661cb41bb875904ea076c7c386d6824f1c1c1d385ef0a06132a02dc29f03be0a7c2f8805b012e0c8c1ba86f11cda073433f405b866e049c02d800b2351016e09383370cca0a7c1ba86f10646077c02d8269040608720efc2ed0181049e19b88af115619943a787110c2a1a0c378835106be0c8c304909b182e096c46e8209044a22240ef85b901a60bc415084d9024d08963a786150de2182446e8209111212c41508880843b185473690e31b360734437825f108620b43508ad11335025e1618615044a08747508ecf012e05842a6859b1b360bb473a4097843a025c7504247908620b487390cb039a09a411d40978e1e1a1408585930eda222c421882d21ce07341ad86a1012e08ec19a9080844b1cb437881610ed63b3c1bb421d802a39d2107c8c9110e0cdc0f9c6cd1b8e342209cc95b059e159c2b480f6817b0784136409593fe1e2416b40758e120482033c35f0017002c3bf8dd10eb209f45f48a810b8e089481b908f0c9e009c7f1400b80ce1dfc00585c50a82151412c842f00ea04e40e740758efe002c2e280670a821514217837d04b21dec36a87590efa1c0403a80950caa09347b684b2812b1dfc00585c500ce15042a2842f06fa374412c877b0daa44743ac869f212a025415f80bc8017091c4c8877b0daa1d643be80670e021b7c34f90951ba2132c10781f31a0a0fb442285d91a06002a107c21d0ef507ce033877b0dbe1dfc36a84cb0d3e44743ac81f307d240dc06d8493041e10420f9d11d0efe09fc033877b048e1a7c84a8a0b0daa1df46e883c90eb21c042e8911f000607cc013820f20461acc4f3872f1d11091e3bd86d50efe1df488e80670eb21c0436f869f0202132c10e827f0966171c06b911f1c42083c33085d900062c4c63181850d4907ce6758c3f030a31a2033c77b00ea1c343bf869f212a37443be911d043a098c080827f00ce0d3c123827106aa07cc30a828884e309c415482d31ce20b62154c15d18be31941a985150551091e18989d280cf0b9403389d314fe137453b849d06020dec5438b15051e091a1bdc9d31ce22a0a180c9a51ce22ab2033c30100ce159c5514067934a18542b380668603057462f83530ace29ec53e8a7515aa29e2131c2e50e1a282c4c8837b15ea098c180846f04622b8a180c56715410966217837e843b1df408e807502cd07764f982b70ad226ea0e3ce651362398a0e1c2871e51065e1ae807481cb30240e44075832e010c88e87270d3e083403a883101c9065e3708f00823b0724787842280c7332c7df8c308087018c1bc86e1023a010c0bec19718b904de2b78d0f0ada03da021c72105ae04dc3bb80430e52145c0e1817d038e3efc15b81011bf905f639481370b4e1c9c3ac817d0a6e158408541c78e52334408082b683870bac176812b067e05ca09bcd9700861c8439482b705ae040428b858119f104761ae884c81cb076469a407580e609e487240638e420a02021c0750e4e1c8439486e106ba21340728063129e28cc5178a310dda199430a8e5d1d9e0ccc50d80430ebd018e390872913d21c9c39489e500ea039437687290dc239747678333155e262c03189e710f60bb488a40e58dc2365c7808d1b04fa41e454040758e521b4202bc2d50471012e2bd8b20805b00b403a814f0096068c2ab404b805a012c2a184c701ca0374137404b805a068c0ee402d829e45dc02585430a9600b408e90dd1eee070c1808347044500b68bb804b0a863ddc01685c90a9610240a78d6511e203d484f849b08422f540e387372089012e8bb85c90b8a)))) (q (q (ReplayFast.packedGroup 6 0x341b3802d0006042408381a30b8a1724003803b06422ec47878041006642ea020c6bf19fa26445078d9513cd00ee7878c4102c2041c0018f2d176204e401d8fdf14b2050c67e8991141e0d6435c403b97de2f5c5b58185181d00be0068367000604243ad81a320963e1c08e400d837a001e003836b00160172003d17d000e00b40ab8eef005e0dac0068dd10ef61b843908f551ec640841f581cf06e2311c03d400d86e2001c40882ff001a055c7778009000e00b4017836b05d601cc12e864f01ae0c1403e81fd07d600ec02080630d920c6c1ac808e80e71cec0ab8eef005e0dac03981f106523694746829b1fc635b40ea80910362447a031c06319ca33ac5f8804701cd01ee02082d080e735ac0ed80cc800f001c1b881571dde0dac03d807301ae035412e80cd0652075203dc007005e055c777836b01ba01ec0fb81f1060a156432785e881bb14f47e7400782ae45b400340418c9e082c12f81eb047a1a8476f8027223d001e0ab81a506d60dc415681571dde097471b802f0d7e0bfc0008ecf05f603742f38007068a0e0c69b8b1300823e32017c1ff02b2035c1f981570e861564116839506d6048c3c183710612001e0008dd10e5617ec003825d040a028c8d78b59005d048e0ff8159072a0dac06b8b5e821b23b41b58ed082130d042e281b8817309ec05c8236820f0d7400540fd83261cfa077c0911b25025e2319046803b00743f24067803a1f940338057003a1f946d58edb00da208404b80ef129e08041ab8e751322199434286c281df00743f28edb1042033c04bc23900da40ac04b88871a16066c19c833d0215025e11c902b110e342c84486cb12b5019e5f98ed880af00743f2806714263b6c02b4067873e01b4376882112ce0e0c1008aaf10ea34844cb82050d79007604b8067003a135c4cb8d7f0a0e03ba00ec067012e015c04b806709ae00744cb8f0f01df048c033809722d2059c603401d8032019c04b801d141e03f402c89c10c5e03ba07ec4d701de150c09885cd088e141c3a040ef812e019c3b040a78ba62da41614097812e042c036809701f900c63408e93014e00c2058c12b00ba0df204bc01d00da3e742cc820f1042058204ac09705ad0076036813b003a041c0778109067219b41178095110e1e1c3af86ed0655025600e80b1012a041c0338d850805042600e810700ce021a04ac0ef021a12bc0d6813b021a007435b847f01de033414f86a301621c64036833904fa025400486bf002a1bb43098aaf10f6207c85587330a22146c2e887cd1e220422077c01d020e019c1bb401d821a02c403681af01de14dc07e801c81df06bc15b806d0162042c0ae80ee835f04340d781c300da0ce40338aaa838702c403686850f5d06be25782cf035b03dc2b4895a821b04340d682b701621a1403682cf0402077a0d6c10d016201b40d6895713b21a146888988835b0434058871900ce135c03686f30ace27cc4ad86850cca0ce45d88fc4821b04ec117909e820f006409d40b180ce0e0c4b3839f027601b40d680cd00020bfc0868f1f13be390c31a80b10ca609ac0838130821b019c1c1896710ea34844cb806d0402043435e41ad80da019c0afc967073e284c3768f2b132d04ee0338057035e06b40af823900da080c0e186ed0de6276c2b1813a8407019c1bb81af80da06b4100815f00ce06bc1cf82b70d0a077e73a82f710a106be0af806700da06b40d781c304020ce455788751a4208e44cb8e730d79070e19c8aaf10ea33fc11c8e5315b226420d7c15f02fa0adc19a806d0eaa1b140d6820100ce0e7c342823915b2222c41784db02160fec15581990a9906b611c819b8e6a0b3a0afc15f033636ac4b1419b82be08e4033806d0336019c0368dab132606b4509419b9b56028a0afc23900ce01b4396837700ae0054713413b803a2b02086c067184d040611c839f0ac60c9c0d7830281fb0c6473a4095a26636ac3a6406780ce0de408681230e3e01b41a984d701fa04043aa8d3306be002c11c80950dda08cc28b82311e560584615895b068e238a08dc34701ed0436091806d06a6135c07e81011a660d7c16b800b0472145c615855305ee316207ec06d01fa0adc73a875906be09f413b8e3d1ba20b3c2b98be9040202cc17b87ec81fb135c03687551a6603f41a9871f0246043450589f30dda08c207ec4d713220d7c0058d330eb201b407e8277019d04361af800b1a6601b407e8c3106660cdc471816080e314e40e1406d843a08e4003801900cb001c08689ad043a08e4038806d00ca456c4d38059020226644a085d10906147a086c06d00ca001c10e8239021a046c39d85d102be0c1418389a708da01644cc411b80e21f94003810d0e462694032899b0762260c2ca821d04723a8411289a7158a173c2fe88890c260b7c721899c821b0194086899900b208944d3410d843a08e40038ea100da4694069c5431af6043428f40719d42087411c800700ca456c29c894b0e4a269c4d080591332159c4ce8e7f07421b62036c007043a08e48ad852b134e01c44d6800b0e420a1c080806c80e30194003821d047214ac4d380591332068c0d0899b22b61dac2cd805d023626946e1888901a6208c2e280710e961c9430985cf0fc9034e003821d0472034c2a584830b95046e39186290e8d034e032899b000e26946e188891046) (q (ReplayFast.packedGroup 6 0x135c5fa875707a6393c31d8bfb0be61cbc00988470c3900de001800f1daa00844e68365008209f413a8251008a00e40fa836906b6001412480370092320c656817102fe07846328cf91a32154c27f850100f2135c67987571c9e18ec67d83d50265012600082a5006e3b544e680051266012402f81e11c561dd465885530a02176c2ef816c80bf0a94031805f0a4614746c34063806e0c945614049806e2734636806303c2178463f8a2d07b22482022c0c3018e24d47ea8c80808300e4007824900420d94000836900062ecc5958275176e05040f0835b1daa2e6c15280451792010449a8093173101160a6812101321c1c37d8284808700ac6ae4041806e00144998bcd0bc22f0c1ec84b91241003e13a804900060084764803906ca00041b4827b04fa0d6c12882450492093c49a80650082011459e8b3f00862ddc6368bb31322023c4a7803503c20a7c0c8821705e602f43ef87e10f46003c3cc80b5208e0eb43264045926a3b240bb8b6701c62edc01a808f03c20a7c2ee82f31de602f43ef85af0f2e003c6a481d3075e2f12020c935000a3b246068ba516de2cc460a803503c2177402280970b5e170c0cf8c3b0f7a1efc14e8d51186e30cc2f18040812f0f345988d49093230dc20883cf1865011601a878d158601143cc85af0856411c203848e80cb000c024824f126a001412480211d9200e40328c0d174a2dbc60a8c39006a078404f878d158601143cc8096813f0f741eb86770bc230ca032c0030092093c49a824906b609f40108ec906ca00041b480650086033a032c00502ee2d9c0718bb7178e00d44c8808f03c20a7c3c784711de50126001824f013d010e124855480730d94001803906d2010c1648f9700923b542aa404986ca0da402182cb0526000413a80ce80870084001803918d60d9400082a302c100e6010836500020124151816104fa010c1b2836905960a4c16480a1009200840008003049e028c2178ed5127a0f3401c404386ca0da41648113008500e600281e7007205043c68065062d028e127836506d2000c1648ed5207502861278003126a09d45cc80c30125027e839903a81272cac1288fd480cb1f043cc82a3043e353c04f404980420d94000836904923224024827d049e01945da81770142304403c8147029a2f840498c99006e0a9407c855302fe24cc64d8c9d0a023dac3ab8e4f10f1024e0498bb4814305dc6088d19012705c462440658186093c5da404386ca0da416586e506be35dc021402186d2000c639824f177605c462983690006024c0108f0b170d00861b4800318e60084049806510be16ec668406598e6334c0bf806480430da400180210127093c554402186d2000c63980c90126067c3dd87990f721e8c127827d177602d4823817102fe10ac2038c5319a603e468c8f6b0baa0082049c38b1daa2e4a032c24f1775010e0218065000209d405140658086019203dcaa50c8e0dda021c8db11be088c1b48dfa8083104421d401b8256006c1bf403d9f7e190a00bcafb159a005c879403b852a000200dc01b008600ec1a08100807700ec00d8043135a09d40af403b8036010c020836f060637cc2d4401b803600ec001836506de05a4032403b84fa0d0419f80410ae60d940018269066600ec14081a7007a0d644c88685066a39d4039d053132500f601e8a0b056e25848938efe807b248c3428335111620b401e86aa80770d0419f80410ae60dbc1b2800304d2069c11c803b06b21c6c41c88870f0e04dc15b833500a200f6230816280770ccc4c88e750d0a199437a807b007a1e9200dc041007600541ab857306de0d9400182690666332c63e830d1dfe20b44438d0b01261a145d380a100e60724673815b0e5e0c5431f801a8143332c0a08b5904d2092c0668cab0cc601240f086ab0d52432c06883dd03a61e5c170878481270ccc2b9836500060d5c77f88870f0e2d6405086c70126341c3af815b0cc60724066c44f01b1028677f88871a161c3c199863d06221914829809384fa0ada01dc09305ae0d5c1b783651996000c63e8141012601040b4803b04720adc050828d05220a3c0db8c9704560b3a050c57306660d5c186882d04d212b43428dd9110e056c68584b3062218fc3558461035631da01dc00306ca0dbc0b480410ae60ccc1ab830d16ae31f46658093008609a4100826500760ad40ce80a080770d5c77686711b9a1a14447803a814320b43e4875106660bd43f08799056e1a1433482e90442375c050403b96d200ea049c09306ae01042b9820f019a27fc4be8e1f0ade046a066c0410ae60d5c107830b00ce05ca049c357008215cc1998f39110e07ca03dc66506662fcc68f874b0dd6184c7d58d830035010e1b28e370ef6010c00e407391f63fc40e4406398e6320c4998c868083000c1b2818106ca000c02080ef11a901061b2800301f9001e006800302ae0d9c6f881a501ae2d7c006803302ae069406b8df10452018c00384f508ae10cc4e5400780c60034003803306ce38dc11489910082024a031c00d00660d9c0ab81a501ae2fcc7ff8e2d045213cc11c82b7084615bc48489bb04e6233a025c185187901062c3804b163500ee5028689054d00ce00e835b001a055c0d280d71d7a000c00e883103aa0972017cce91796063c61e400d801a0b7400e402d832a2eb2006c2dd005e) (ReplayFast.packedGroup 6 0x1b40b08071016608e42bd80c7018616ac1ba84db18ba22b46bc917681671c94143800d0346068402e839f1be61d243a580a70d0a164c16286eb0c52127c16187171cd101c6059801d019214e40b0806d0b9a01c4392828d0ae6167402c80cd06ae083c742810b015a221c069813d058903361cf89f91382159c06989de819302cc00e80c90b3e003a064c0b3055e0072007c06d02c20a34007820506ee1bd43328c21104a21d487e8c7b1f5d02ce11c816100da007405980c700d2158c71f89f8818f01b40b3823905ee115408540b382ce08e40368161003a00ec0008375066e016c17b82d71a6616ac62e84db1f0a14cc59b85bb166500ee2b9823900da058400e8333052a030c2d180b305ee1534085803b101e342c72d83531ce900ee1fd868717fa00ea059c0590eb2308443e88130dae1a7c2b180b3138e26d43438ee707ea00ea061c2d5051a01a417b8dd88183001400440bd8d42091a011cdab0045006600c8022816b084401140898d460222037c06f004502b6351816481570d2c01140a9906a008a051c659004502864a58022813f0a0c011409b84fa008a04ccc130045025e3518dc081273bc4011408f8d4617b2046c6190045022e3518a08810b143c0114081861e008a03ec22f004501e6435802280d7122401140658d4618ea031c69500450186348802280bf19cc01140558cde008a027c4850045012623f8022808b1bb437a897c80830bb416b403b88d2161421b401f8432007a01cc5af02f9009e69d85528047009c01181dc804f009c4ec401380260e02013d0e9056d008e01180270f9606fc28188ce804f008c02080390f9638ec0fc83a7004e249426685430a8a2dd423688f2804f05f415b40238f9638ec0fc8023004e06646bc80ad024d009e0118e3b0f9607e4013863b0d320ff40208049056e045c3ad8045007501260118e3b0f9607e40138d7900fa054c0934027804601041d38e3b0f9619e403c83f10c4644042b88235044e04546a980f50091008e71d8023004e0fcc0934049865e0d2400040278f96008c0df8e3b03f20e9c38380270a06132c0a982090985009e71d87cb03f2012431d8023037e00e402087070352009c02f80550bfe16d400e40279c761f2c0fc863b0be20e9c20384af0e4e180c7f085a500aa33d4677810f076a155c02740238072012402087cb1c7607e41d38707080e12bc4199093004e06a4030863b0be2008c2d28cf519de0ed47f082c1009d008e3938697004501863e58e3b03f201046ff40278f9638ec0fc8041009200e46ff87cb1c7607e41d3863b004e02140a98aec804f1f2c71d81f90396009c1d3802311e601ac24380aa8093010401c87cb1c7607e40248b0d035218bc0e5802b1cbe250c85b4049807238ec4278f5d1caa01043e581f9074e1c1c024862f00aa03c408780f300fa02a402f87210842169412080db0685017e09a801c80ab1f2c0df83a70c16323421e4049808212bc15b804900aa037c19d81a680ab04e40248041034e0adc33680490f9638ec0fc8041039600ac7ef9051109e041401c81b50e0e1bd402a805f05d61f64159405f9eba184c03085a5140a0adc37a866d1a1e32bc67a887d10ea17dc2fa884319fe3f1402f8b0a80c31d6c0cb81191281015615b86f5109e010401c8e3b0c26015441f88871cbe250c02f8b0b1b862c2202fc2b700be2b746f58ada80bf216c6c28b2480ab1bd47dc4049909e010401c8e3b0c260adc0228049134a293c5538a271532216c37a83f68093213c0828041007238ec30987cb036a0adc3a780490cda080402a8a6314ca29ac52a85d30d16216c1fd886c80ab19b408287cb036a1bd41468fea80930adc50f8a39145628c437a828d05621f5c42d404598f20cdc19c8a1e80871f2c0e083a70cf21c1c214843d08360a5c2538f89020501063e581c11c7607e41d386790082233c26686e3094e0fe41f983ff1b42109c070808d015a01f45ba85451ab2125a020c7cb038238ec0fc87070222044c1ff8081042900e63e58e3b03f20e9c33c870700721d6c02082931a2607042fd8b1d0ae218ec5ba8e971c020fc479181c50b7e0b1c21e808b065d010601c875b094638ec1d3870700821c947698ffd02a2393a020c03909461f2c71d81f9074e1c1c02084d100861b84395863b00f22bb46a9820706820cba021c3a709461c1c02084d100aa1d6c71d8e59026a1ba4285807905320e242ff80ec80831d6c72684a30f9638ec0fc83a70cf21c1c298853516ea01f439581350dd20a642028e83077e03b47eb80a90d323d648ab8d81063e026a01cc4351d5a10d471d87cb0e0e0e9c020804316ea1cac3ac80388087128c2688ead0eb21ca4030404189460e9c3e5804100861c9415e8ed28087011468987cb1c7607e41d387070c7638041638042808b01043e58d1309461cac15c8043868a0002020cd131c9a197409f84d7074e101c2578571078217c45ae83b516b500e625183a70e0e233c6508e7e806f084c1204021832e3632009c0050255003e036836d018200541964005849e01040028039001e0924010836500020da400182751daa00dc4e6801316822d0c5968b630186078402f4037829a1f8c04c8042802700e40fa8369001e3b5413e804104920084001803717ba2f8c5fb817102fe07845ec8bf91a32154c27f850100f2))) (q (q (ReplayFast.packedGroup 6 0x27c2017cecf0037003c036801f00ae39dc01a802f02f2167400d402f805e05e401a402f801e007c02b868500da00d416e87af005d00d600f8037006a00ee029800e806b1d6c01b803501fe136a01bc39f006e0dda01ac39f006a0d8401bc2d70216164c89a88890fba222c41680950e561a141738335041a3b3c1ad81611f4639d414581cd06b20b8a01ac5390e4a0e7c0858edb09d2019c0b08e75015a09543ad871b1dea0a2c05d8889058a1bdc0538e550a3d00c677580f6805f1c2403d80870112128c2678eb10222016c13a8030805b003c0108161001620c42b3901513bd00ae3f5909703ad009e4cb8993221a39d2005c33513f2042c4fa892712b50026133831c800b059c484800504d241e42e3831d06b609740c488fa800b002400590790b8e001401388fa8017002c76a90790b8e030447d400b8182002c0b390790b8e11842b99091005623ec07c8f351d1e00b41998084805b0b9c01689f9073e1d842b49015138100b6173833500a21c3c38d807105ad00ae2e18017009e02d4097909e80030cd40288000805301143af400186e60002012c02f09d62f040c88c30803f38dc010801c8037059c00340178042020400e4007804a001c71e8010800f006c00b8007001a01242e5401b802e00ac007802900be005c014836706d6000c00f8025030e062c00d8ba5001230940008f8701062dba014c02b002e007c012818d030e001c618800b001e0a7c0018ed500122fc4036805d0162015c0ae8ccb00b61a144ad810b03d23444014402b86b6005c00f8025031a061c01a8c30804b005c0168ed5000600ac1b5803706ce00ec7548025204e074201bc02b005a005c02f800e805733a4003800b002e00b400f8035005601b2016c01f009633a400b83670002060c00b836b19a6005c0018009003e020c00d8f871721007e633801f005a35d462f402d803e00dc62f802d18cd00de00f8017006a003c384801b1daa000c003800d007a3aa4759802501f603a488f8a89213d00d61068096803f005c1b3836b0006001c0d0800d003616bc00f86e118ca314c0048c670b9600fc76a8c07008e064426f8bad1f0e0d6c5b8800f006a032c01b881718d100fe0008c53059a05bc5ec401f802e0d9c1b58003000e068c0d0800d0b96319462980090002051401f80410e5e31a40b5824103f2312c62482a3003e0b6c603805f02c101060f481450b5e0cac203835b001e0a7c17c87e10fd21e6440e8ae518c210645b880cb014900fe0008c650e5a0e146b28bd9096e3f2a00dc7590dc61b743ad8017000e007402e800d00ce006c28283ab007e00443188041040a2cd2020c75b00da1d640c6916902ba2d4c5a58db113ea1cbc78d403f800e005c00d875b00da1d645aa8b3900570d5c8b4401b8eb60074007875900ba00341b3809d007d005e00b82af000d005e009800f041a005c1ad800e802f3c1c25540139d9e0072003c013000e006a009c013001e1c2400b80430241004e003801700263b0400dcc950471004e26d8ae100260cfc02d8021000e08e47c78161003619441b1817d06f201040f1401b89b612bc003801700863b547c38c67190a2e445fc86bb1fed004e26d8453002e010c76a80131cc6052c07d801b11d601d47ad401b865e195417384531efe0f2c62d85e88027004c003c0171daa3af40018d9902920bbc496845d0056008403280071efe455c0e58129017e03ec1b5832f0cb6197c22d8acd1a8a0582003c01709b6001c1b8836700361c1c0f74065867e0432015c0170086136c0a482ef1d7a003c001812d025200ac07d8fc903b2097402fc36b06ce0272021cb650eb23e3a019c7091be246443f9401784c200cc00784db011e005c6f89191022605540624017811e09846cc80031d7a136c02f8073008606cc00b8a6900de01e200bc06503061de400b407995f6060a021c4db0066003c1308ebd1b3202641b5800300e601e416686e10086317203cc4f91e920b3416485e101d5017e03c805f18b9026613080b30256035c8a6408f84c200cc26d800706ce02cc0d98be7003900ce13080330186136c53482e71d7a36641b583671efe023c8c884f90132310480a8c5c81332bc4137408f8066030c1b3800509b629a425191551e320cbc063814f22ee37c404c808f00e5031e2518d43023d030e26d84ab0166035c0d9917b17be350c78c81e48067030c26d835b095602cc01981b31b3a13342f5839b18b9030e26d835b0c4901be0378dbb0042003a00dcf0f003502ce0f68124812f01dc4d88ea8812337240488085804202c40958003038e23ea039ccfd18c6061c35240718d0a1994039406993d21b445ff89ec80b70d1c02d406780ce003a02dc341001d00ee1a081bb0025003e0368161051a003c011805b00d21bd419b803b00e205e201dc9f5007627e2038c06d02c201a419b805b001e15a4365807d138101a602d800f0099016e007801d0e520212026c02306ed00ee1ab804c801f01c40b0806d003a059c059800f05ee042c16b805b0d960e7c14382391b32031c01d85a30a9a025c2348c54801f0584036801d001e08e403485631c6e27e2007c0b300e20074143800e81670074036816100e202cc0618287066e1c9461088750346068402e8cff00fe35ec3b08357041e36446d840c3866e08e46998f8f018502ce699810b003a) (ReplayFast.packedGroup 4 0x154c12b4001800a0074005801106b60834000802110620034004800301c9002678384b280071a8405c835b01de000c11d837f00120ee47f1400d801a006a001c00304f2090c223842480170044002801d06b608340058da501223a32008c005003a00845d8400b86660004002801d05ce0cd4010800b073e13f43b9400b800a007401080b71d9e00940b04001800a0074010800b016e0b9c19a8acb00220584000833306b6004c012c6850eda01a444488870fba1e1c01482d7004e0d6478e4013800a00740108acb05ce0164015839e80030044002801d00422b2c00582e7016e004c058812b04d2000c0fd800108c23f3c2e84013800a0d6c00e4011800a004a005c005003a0084565835b00160034418801a8017039462185ad04850016005803b006a0b9c0be835b1062002c10680210eb61c9416e84e90022006c2e8800509660cc436d8ee880370d6c10681a1000601740d1874b17b601fc1988ab72175004600385cd20b601dc012400b8022002c01a85930ad21a1400d82e718f600c43b688870f0e343c0ba40118016006c1738021006a284c4b3802f02c2343c43d881f06b6265c52d861301161fac2b48011005700b44e0400b803600844fc868505ce256c4fa80350cca00bc0b0800b0ea6343c19d8f8f00220d4443e802b017a)) (q (ReplayFast.packedGroup 3 0x74002c00100aa02a2001c00702f2000c00380050002008c3b5807d0ad205ea001c2e7000e00142c9800102f215a4001813905ba028c336800500023b3c03e8161065626bc19d8bae800f00140008007047202844fa8b9f000a0004003823905ce256c4c683590136018c03e8ecf06b608ec057821a800f2634003806d05ce00e2003c0050002005401189f4800b0004002801700c208e4003800f004601b400e817913ea26342b786ed1b163cac4da80f713a6023405584a3006601ac04f4007804200164fc8001013605e42b487611382013c0498da0800700640bc4001800208e400287a5003a00841bc85a9000e) (ReplayFast.packedGroup 0 0x28003003e000402640038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24593 : (runProg 6 (evenMask 217) (s24593,get4 s24593 0) p24593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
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
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h91 h96 h109 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s24593 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1032 53),(R (R Z4887 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z7179,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2646⟩,⟨⟨(R u1 Z176 1),Z3879,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1222 96),(R Z5479 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2065,(R (R Z7478 u64 64) u128 128),Z2065,Z2065⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z431 65),(R Z4361 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1435,(R Z5794 u109 109),Z1435,Z1435⟩,Z2234,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u15 Z715 15),(R (R Z4798 u14 14) u78 78),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6823,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u15 Z2408 15),Z3263⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,Z5087,Z1100,Z1100⟩,⟨(R Z1972 u110 110),Z7242,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u114 Z2694 114)⟩,⟨⟨(R Z250 u14 14),(R (R Z3988 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1289,Z5547,Z1289,Z1289⟩,⟨(R u57 Z2095 57),Z7578,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u15 Z506 15),Z4543,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1481,Z5849,Z1481,Z1481⟩,Z2255,(R u121 Z3026 121)⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1749,Z6908,Z1749,Z1749⟩,Z2435,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1128,(R (R Z5319 u91 91) u109 109),Z1128,Z1128⟩,⟨Z2009,Z7298,Z2009,Z2009⟩,(R u53 Z2726 53)⟩,⟨⟨(R u4 Z335 4),(R (R Z4032 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1326,(R Z5684 u109 109),Z1326,Z1326⟩,⟨Z2166,(R (R Z7686 u64 64) u128 128),Z2166,Z2166⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z563 4),(R Z4638 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1528 96),(R (R Z6348 u64 64) u128 128),(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2279,Z3094⟩,⟨⟨(R u114 Z899 114),(R (R Z4848 u14 14) u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1808,(R (R Z7008 u64 64) u128 128),Z1808,Z1808⟩,(R Z2479 u64 64),Z3489⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3840,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1178 87),Z5381,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2030,(R (R Z7376 u64 64) u128 128),Z2030,Z2030⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R u68 Z373 68),(R Z4254 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,(R Z5753 u109 109),Z1358,Z1358⟩,⟨Z2198,(R (R Z7768 u64 64) u128 128),Z2198,Z2198⟩,(R u121 Z2938 121)⟩,⟨⟨Z619,(R (R Z4764 u14 14) u78 78),Z619,Z619⟩,⟨(R u87 Z1594 87),(R (R Z6685 u64 64) u128 128),(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u46 Z2350 46),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R (R Z7094 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u114 Z2602 114),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),(R (R Z4897 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u46 Z1935 46),Z7193,(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z2658⟩,⟨⟨(R u65 Z202 65),Z3883,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,(R (R Z5486 u91 91) u109 109),Z1235,Z1235⟩,⟨Z2072,(R (R Z7500 u64 64) u128 128),Z2072,Z2072⟩,(R u53 Z2817 53)⟩,⟨⟨(R Z462 u14 14),Z4378,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1444 u91 91),Z5807,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2238,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1692 65),(R (R Z6847 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2412,Z3337⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z5114,Z1110,Z1110⟩,⟨(R Z1976 u110 110),(R (R Z7256 u64 64) u128 128),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2700⟩,⟨⟨Z270,(R (R (R Z3992 u14 14) u78 78) u91 91),Z270,Z270⟩,⟨Z1305,Z5557,Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z7602,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2881 u64 64)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4570,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1495,Z5871,Z1495,Z1495⟩,Z2266,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z840 65),(R (R Z4823 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,Z6923,Z1760,Z1760⟩,(R (R Z2450 u79 79) u109 109),Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3797,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1160 87),Z5331,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2013,(R (R Z7319 u64 64) u128 128),Z2013,Z2013⟩,(R u53 Z2732 53)⟩,⟨⟨(R u4 Z345 4),(R (R Z4042 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1335,Z5721,Z1335,Z1335⟩,⟨Z2178,Z7702,Z2178,Z2178⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z577 68),Z4726,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1539 96),(R (R Z6492 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2284,(R Z3101 u128 128)⟩,⟨⟨(R u114 Z908 114),(R (R Z4852 u14 14) u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1816,(R (R Z7030 u64 64) u128 128),Z1816,Z1816⟩,Z2498,Z3531⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3859,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,(R Z5395 u109 109),Z1182,Z1182⟩,⟨Z2038,(R (R Z7397 u64 64) u128 128),Z2038,Z2038⟩,(R u53 Z2757 53)⟩,⟨⟨Z387,Z4275,Z387,Z387⟩,⟨Z1367,(R Z5763 u109 109),Z1367,Z1367⟩,⟨Z2215,(R (R Z7795 u64 64) u128 128),Z2215,Z2215⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z4784 u14 14) u78 78) u91 91),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1637 96),Z6734,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u46 Z2356 46),(R Z3209 u110 110)⟩,⟨⟨(R u4 Z987 4),(R (R Z4873 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R (R Z7127 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u114 (R Z2608 u113 113) 114),Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3683,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R (R Z4901 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,(R (R Z7214 u64 64) u128 128),Z1951,Z1951⟩,(R Z2665 u113 113)⟩,⟨⟨(R u65 Z212 65),(R Z3915 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1253 57),(R Z5504 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2078,Z7522,Z2078,Z2078⟩,(R u117 Z2834 117)⟩,⟨⟨Z476,Z4406,Z476,Z476⟩,⟨Z1469,(R Z5821 u109 109),Z1469,Z1469⟩,Z2242,(R u57 Z3001 57)⟩,⟨⟨(R u15 Z723 15),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1706 u113 113),(R (R Z6882 u64 64) u128 128),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u15 Z2416 15),Z3353⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1117,Z5161,Z1117,Z1117⟩,⟨Z1986,(R (R Z7264 u64 64) u128 128),Z1986,Z1986⟩,(R u114 Z2705 114)⟩,⟨⟨(R Z280 u78 78),(R (R Z3996 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1313,Z5571,Z1313,Z1313⟩,⟨(R u46 Z2137 46),(R (R Z7632 u64 64) u128 128),(R u46 Z2137 46),(R u46 Z2137 46)⟩,Z2897⟩,⟨⟨Z546,Z4582,Z546,Z546⟩,⟨Z1499,(R (R Z6232 u64 64) u128 128),Z1499,Z1499⟩,Z2270,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z851 65),(R (R Z4839 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z6943,Z1782,Z1782⟩,(R u46 Z2455 46),Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1164 87),Z5338,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2021,Z7350,Z2021,Z2021⟩,(R u117 Z2739 117)⟩,⟨⟨(R u4 Z352 4),(R (R Z4046 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1339,(R Z5729 u109 109),Z1339,Z1339⟩,⟨Z2186,(R (R Z7726 u64 64) u128 128),Z2186,Z2186⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z586 68),(R (R Z4754 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,(R (R Z6568 u64 64) u128 128),Z1553,Z1553⟩,Z2290,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z940 u23 23),(R (R Z4858 u14 14) u78 78),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1825 4),Z7038,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R Z2506 u110 110) u128 128),Z3550⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3866,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5424 u91 91),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2047,(R (R Z7433 u64 64) u128 128),Z2047,Z2047⟩,(R u117 Z2781 117)⟩,⟨⟨(R u65 Z415 65),Z4303,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1410,Z5772,Z1410,Z1410⟩,⟨Z2221,(R (R Z7822 u64 64) u128 128),Z2221,Z2221⟩,(R u57 Z2950 57)⟩,⟨⟨(R u15 Z707 15),(R (R Z4789 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1644 96),(R (R Z6778 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u46 Z2365 46),(R Z3234 u64 64)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),(R (R Z7144 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2613,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,Z5078,Z1087,Z1087⟩,⟨Z1963,Z7229,Z1963,Z1963⟩,Z2683⟩,⟨⟨(R u65 Z219 65),(R (R Z3980 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),Z5538,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2082,(R (R Z7560 u64 64) u128 128),Z2082,Z2082⟩,(R u117 Z2844 117)⟩,⟨⟨Z490,(R Z4482 u109 109),Z490,Z490⟩,⟨Z1473,(R Z5833 u109 109),Z1473,Z1473⟩,Z2250,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z731 15),(R (R Z4814 u14 14) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1738 u50 50),Z6886,(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u15 Z2420 15),Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3762,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1124,Z5183,Z1124,Z1124⟩,⟨Z2003,(R (R Z7282 u64 64) u128 128),Z2003,Z2003⟩,Z2710⟩,⟨⟨(R u87 Z317 87),(R (R Z4016 u14 14) u78 78),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1319,(R Z5664 u109 109),Z1319,Z1319⟩,⟨Z2151,(R (R Z7666 u64 64) u128 128),Z2151,Z2151⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z555 4),Z4594,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,Z6284,Z1509,Z1509⟩,Z2274,Z3087⟩,⟨⟨(R Z887 u50 50),(R (R Z4844 u14 14) u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1797,(R (R Z6981 u64 64) u128 128),Z1797,Z1797⟩,(R u46 Z2465 46),Z3469⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3829,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1172 87),(R Z5374 u109 109),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2026,Z7365,Z2026,Z2026⟩,(R u117 Z2744 117)⟩,⟨⟨(R u68 Z366 68),Z4142,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1347,Z5737,Z1347,Z1347⟩,⟨Z2191,(R (R Z7753 u64 64) u128 128),Z2191,Z2191⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z592 68),(R (R Z4759 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1572 15),(R (R Z6600 u64 64) u128 128),(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2294,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z967 u91 91),(R (R Z4864 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R (R Z7067 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u114 Z2598 114),Z3570⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3875,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5464 u91 91),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2059,Z7456,Z2059,Z2059⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u65 Z424 65),(R Z4334 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),Z5786,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2228,(R (R Z7847 u64 64) u128 128),Z2228,Z2228⟩,(R u121 Z2973 121)⟩,⟨⟨(R u15 Z711 15),(R (R Z4794 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6798,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2404,(R Z3258 u128 128)⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R (R Z7171 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2634,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4888 u14 14) u78 78),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1909 117),Z7185,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2647⟩,⟨⟨(R u1 Z180 1),Z3880,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1223 96),(R (R Z5483 u91 91) u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2067,(R (R Z7482 u64 64) u128 128),Z2067,Z2067⟩,(R u53 Z2807 53)⟩,⟨⟨Z436,(R Z4362 u91 91),Z436,Z436⟩,⟨Z1436,(R Z5795 u109 109),Z1436,Z1436⟩,Z2235,(R u121 Z2978 121)⟩,⟨⟨(R u15 Z716 15),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1659,(R (R Z6828 u64 64) u128 128),Z1659,Z1659⟩,Z2409,Z3317⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R Z5088 u91 91),Z1103,Z1103⟩,⟨Z1973,Z7246,Z1973,Z1973⟩,(R u114 Z2695 114)⟩,⟨⟨Z251,(R (R (R Z3989 u14 14) u78 78) u91 91),Z251,Z251⟩,⟨Z1299,Z5548,Z1299,Z1299⟩,⟨(R u121 Z2112 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2859⟩,⟨⟨(R u15 Z512 15),Z4554,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1484,Z5852,Z1484,Z1484⟩,Z2256,(R u121 Z3027 121)⟩,⟨⟨(R u96 Z804 96),(R (R Z4819 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u114 Z1750 114),Z6914,(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2444,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1156 87),(R Z5325 u91 91),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2010,Z7304,Z2010,Z2010⟩,(R u53 Z2728 53)⟩,⟨⟨(R u4 Z339 4),(R (R Z4036 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1328,(R Z5685 u109 109),Z1328,Z1328⟩,⟨Z2171,(R (R Z7687 u64 64) u128 128),Z2171,Z2171⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z564 4),(R Z4642 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1530 96),(R (R Z6448 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2280,Z3098⟩,⟨⟨Z901,(R (R Z4849 u14 14) u78 78),Z901,Z901⟩,⟨Z1813,(R (R Z7015 u64 64) u128 128),Z1813,Z1813⟩,Z2485,Z3493⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1179 87),Z5386,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2032,(R (R Z7387 u64 64) u128 128),Z2032,Z2032⟩,Z2753⟩,⟨⟨(R u68 Z377 68),Z4258,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1363,Z5757,Z1363,Z1363⟩,⟨Z2207,Z7782,Z2207,Z2207⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4765 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1633 96),(R (R Z6688 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u46 Z2351 46),(R Z3206 u128 128)⟩,⟨⟨(R u4 Z980 4),(R (R Z4869 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R (R Z7106 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u114 Z2605 114),Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4898 u14 14) u78 78),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1937,Z7199,Z1937,Z1937⟩,Z2659⟩,⟨⟨(R u65 Z206 65),Z3884,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R Z5492 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2073,(R (R Z7511 u64 64) u128 128),Z2073,Z2073⟩,(R u53 Z2818 53)⟩,⟨⟨Z464,Z4382,Z464,Z464⟩,⟨Z1447,Z5813,Z1447,Z1447⟩,Z2239,(R u121 Z2982 121)⟩,⟨⟨(R u15 Z720 15),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1694 65),(R (R Z6855 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2413,Z3341⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,Z5144,Z1113,Z1113⟩,⟨Z1977,Z7260,Z1977,Z1977⟩,Z2701⟩,⟨⟨(R Z275 u78 78),(R (R Z3993 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1310,(R Z5562 u109 109),Z1310,Z1310⟩,⟨(R u121 Z2125 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z543 u91 91),Z4574,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1496,(R (R Z6100 u64 64) u128 128),Z1496,Z1496⟩,Z2267,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z843 65),(R (R Z4824 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6929,Z1765,Z1765⟩,(R (R Z2451 u79 79) u109 109),Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1161 87),(R Z5332 u109 109),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2014,(R (R Z7331 u64 64) u128 128),Z2014,Z2014⟩,(R u53 Z2735 53)⟩,⟨⟨(R u4 Z346 4),(R (R Z4043 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1336,Z5724,Z1336,Z1336⟩,⟨(R Z2183 u110 110),(R (R Z7704 u64 64) u128 128),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z580 68),Z4727,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1541 96),Z6500,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2285,(R Z3103 u128 128)⟩,⟨⟨Z911,(R (R Z4855 u14 14) u78 78),Z911,Z911⟩,⟨Z1817,(R (R Z7035 u64 64) u128 128),Z1817,Z1817⟩,(R (R Z2501 u110 110) u128 128),Z3546⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1195,Z5408,Z1195,Z1195⟩,⟨Z2040,(R (R Z7410 u64 64) u128 128),Z2040,Z2040⟩,(R u53 Z2761 53)⟩,⟨⟨(R u1 Z389 1),(R Z4282 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z5764 u109 109),Z1394,Z1394⟩,⟨Z2216,(R (R Z7796 u64 64) u128 128),Z2216,Z2216⟩,Z2946⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4785 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1638 96),Z6745,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u46 Z2359 46),Z3211⟩,⟨⟨(R u4 Z989 4),(R (R Z4874 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),Z7128,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u114 (R Z2609 u113 113) 114),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3684,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1069 117),(R (R Z4902 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,Z7217,Z1954,Z1954⟩,Z2666⟩,⟨⟨(R u65 Z213 65),Z3935,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R Z5506 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2079,(R (R Z7530 u64 64) u128 128),Z2079,Z2079⟩,(R u117 Z2835 117)⟩,⟨⟨Z482,Z4414,Z482,Z482⟩,⟨Z1470,(R Z5822 u109 109),Z1470,Z1470⟩,Z2243,(R u57 Z3002 57)⟩,⟨⟨(R u15 Z724 15),(R (R (R Z4810 u14 14) u78 78) u91 91),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1712,(R (R Z6883 u64 64) u128 128),Z1712,Z1712⟩,(R u15 Z2417 15),Z3355⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z1118,Z5162,Z1118,Z1118⟩,⟨Z1995,(R (R Z7271 u64 64) u128 128),Z1995,Z1995⟩,(R u114 Z2706 114)⟩,⟨⟨Z281,(R (R Z4003 u14 14) u78 78),Z281,Z281⟩,⟨Z1314,Z5582,Z1314,Z1314⟩,⟨Z2140,(R (R Z7642 u64 64) u128 128),Z2140,Z2140⟩,Z2898⟩,⟨⟨(R u4 Z548 4),Z4583,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,Z6236,Z1500,Z1500⟩,Z2271,(R Z3074 u64 64)⟩,⟨⟨(R Z859 u113 113),(R (R Z4840 u14 14) u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1787,(R (R Z6945 u64 64) u128 128),Z1787,Z1787⟩,(R u46 Z2458 46),Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1165 87),Z5339,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2023,(R (R Z7352 u64 64) u128 128),Z2023,Z2023⟩,(R u117 Z2740 117)⟩,⟨⟨(R u4 Z353 4),(R (R Z4048 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1340,(R Z5730 u109 109),Z1340,Z1340⟩,⟨(R Z2187 u110 110),(R (R Z7731 u64 64) u128 128),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z4756 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1565 15),Z6584,(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2291,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z942 u23 23),(R (R (R Z4860 u14 14) u78 78) u109 109),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1827 4),(R (R Z7052 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 (R u53 Z2518 53) 57),Z3564⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3868,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1208 u32 32),(R Z5429 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2052,(R (R Z7443 u64 64) u128 128),Z2052,Z2052⟩,(R u117 Z2782 117)⟩,⟨⟨(R u65 Z418 65),(R Z4314 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1415 u32 32),Z5781,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2222,(R (R Z7826 u64 64) u128 128),Z2222,Z2222⟩,(R u57 Z2952 57)⟩,⟨⟨(R u15 Z708 15),(R (R Z4790 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1646 96),Z6781,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2401,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4879 u14 14) u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R (R Z7151 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2623,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z5079,Z1088,Z1088⟩,⟨Z1966,Z7235,Z1966,Z1966⟩,Z2684⟩,⟨⟨Z225,(R (R Z3985 u14 14) u78 78),Z225,Z225⟩,⟨(R u121 Z1280 121),Z5540,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R (R Z7565 u64 64) u128 128),Z2083,Z2083⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R Z491 u78 78),Z4498,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1475,(R Z5834 u109 109),Z1475,Z1475⟩,Z2252,(R u57 Z3012 57)⟩,⟨⟨Z758,(R (R Z4815 u14 14) u78 78),Z758,Z758⟩,⟨Z1743,(R (R Z6900 u64 64) u128 128),Z1743,Z1743⟩,(R u15 Z2421 15),Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3763,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1125,Z5192,Z1125,Z1125⟩,⟨Z2004,(R (R Z7286 u64 64) u128 128),Z2004,Z2004⟩,Z2717⟩,⟨⟨(R u87 Z323 87),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1320,Z5665,Z1320,Z1320⟩,⟨(R u46 Z2154 46),(R (R Z7672 u64 64) u128 128),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z557 4),Z4614,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1518,(R (R Z6292 u64 64) u128 128),Z1518,Z1518⟩,Z2275,Z3088⟩,⟨⟨(R Z888 u50 50),(R (R Z4845 u14 14) u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1799,(R (R Z6991 u64 64) u128 128),Z1799,Z1799⟩,(R u46 Z2467 46),Z3470⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1174 87),Z5377,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2027,Z7367,Z2027,Z2027⟩,(R u117 Z2745 117)⟩,⟨⟨(R u68 Z367 68),Z4150,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,Z5743,Z1349,Z1349⟩,⟨Z2193,(R (R Z7758 u64 64) u128 128),Z2193,Z2193⟩,(R u121 Z2934 121)⟩,⟨⟨Z599,(R (R (R Z4760 u14 14) u78 78) u109 109),Z599,Z599⟩,⟨(R u96 (R u87 Z1581 87) 96),(R (R Z6628 u64 64) u128 128),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,(R u46 Z2299 46),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z970,(R (R Z4865 u14 14) u78 78),Z970,Z970⟩,⟨(R u4 Z1836 4),Z7077,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u114 Z2599 114),Z3574⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3876,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5468 u91 91),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2060,Z7458,Z2060,Z2060⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u65 Z427 65),(R (R Z4338 u91 91) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1431 96),(R Z5789 u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2230,(R (R Z7848 u64 64) u128 128),Z2230,Z2230⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u15 Z712 15),(R (R Z4795 u14 14) u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6799,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u15 Z2405 15),(R Z3259 u128 128)⟩,⟨⟨(R u68 Z1013 68),(R (R Z4884 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R (R Z7172 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2635,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1056 117),(R (R Z4894 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z7186,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2648⟩,⟨⟨(R u1 Z181 1),Z3881,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1226 96),(R (R Z5484 u91 91) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2070,(R (R Z7487 u64 64) u128 128),Z2070,Z2070⟩,(R u53 Z2808 53)⟩,⟨⟨Z440,(R Z4366 u91 91),Z440,Z440⟩,⟨(R u96 Z1438 96),Z5798,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2236,(R u121 Z2979 121)⟩,⟨⟨(R u15 Z717 15),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u1 Z1663 1),Z6836,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u15 Z2410 15),Z3323⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R Z5100 u91 91),Z1105,Z1105⟩,⟨(R Z1974 u110 110),(R (R Z7247 u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u114 Z2696 114)⟩,⟨⟨(R Z254 u14 14),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1300,(R Z5551 u109 109),Z1300,Z1300⟩,⟨(R u121 Z2117 121),Z7588,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2878⟩,⟨⟨Z517,(R Z4558 u109 109),Z517,Z517⟩,⟨Z1485,Z5865,Z1485,Z1485⟩,Z2259,(R u121 Z3028 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4821 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u114 Z1752 114),(R (R Z6916 u64 64) u128 128),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R Z2448 u109 109),Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3791,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1157 87),(R Z5326 u91 91),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2011,(R (R Z7306 u64 64) u128 128),Z2011,Z2011⟩,(R u53 Z2729 53)⟩,⟨⟨(R u4 Z340 4),(R (R Z4040 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1330,Z5691,Z1330,Z1330⟩,⟨Z2176,Z7688,Z2176,Z2176⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z566 4),Z4714,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1531,(R (R Z6489 u64 64) u128 128),Z1531,Z1531⟩,Z2281,(R Z3099 u128 128)⟩,⟨⟨(R u114 Z903 114),(R (R Z4850 u14 14) u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1814,(R (R Z7021 u64 64) u128 128),Z1814,Z1814⟩,Z2487,Z3495⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1180 87),(R Z5393 u109 109),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2033,(R (R Z7391 u64 64) u128 128),Z2033,Z2033⟩,(R u53 Z2755 53)⟩,⟨⟨(R u68 Z378 68),Z4266,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1364,Z5759,Z1364,Z1364⟩,⟨Z2210,(R (R Z7786 u64 64) u128 128),Z2210,Z2210⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4766 u14 14) u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1634 96),(R (R Z6708 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u46 Z2353 46),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u4 Z982 4),(R (R Z4871 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R (R Z7117 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u114 Z2606 114),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4899 u14 14) u78 78),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u46 Z1939 46),(R (R Z7201 u64 64) u128 128),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R Z2660 u113 113)⟩,⟨⟨(R u65 Z207 65),Z3885,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R Z5493 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2076,Z7513,Z2076,Z2076⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z466 u14 14),Z4386,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1450,Z5814,Z1450,Z1450⟩,Z2240,Z2999⟩,⟨⟨(R u15 Z721 15),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1698 65),(R (R Z6862 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u15 Z2414 15),Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5155,Z1114,Z1114⟩,⟨Z1982,Z7262,Z1982,Z1982⟩,(R u114 Z2703 114)⟩,⟨⟨(R Z276 u78 78),(R (R Z3994 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1311,(R Z5563 u109 109),Z1311,Z1311⟩,⟨(R Z2131 u109 109),(R (R Z7626 u64 64) u128 128),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z2892⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4578,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1497,(R (R Z6168 u64 64) u128 128),Z1497,Z1497⟩,Z2268,Z3052⟩,⟨⟨(R u65 Z845 65),(R (R Z4825 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R (R Z6931 u64 64) u128 128),Z1770,Z1770⟩,(R (R Z2453 u79 79) u109 109),Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3803,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1162 87),Z5333,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2016,Z7334,Z2016,Z2016⟩,(R u53 Z2736 53)⟩,⟨⟨(R u4 Z347 4),(R (R Z4044 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1337,(R Z5725 u109 109),Z1337,Z1337⟩,⟨(R Z2184 u110 110),(R (R Z7717 u64 64) u128 128),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z4752 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1544,Z6501,Z1544,Z1544⟩,Z2287,(R Z3104 u128 128)⟩,⟨⟨Z917,(R (R Z4856 u14 14) u78 78),Z917,Z917⟩,⟨Z1818,(R (R Z7036 u64 64) u128 128),Z1818,Z1818⟩,(R (R Z2503 u110 110) u128 128),Z3547⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1198,Z5415,Z1198,Z1198⟩,⟨Z2044,(R (R Z7422 u64 64) u128 128),Z2044,Z2044⟩,(R u53 Z2762 53)⟩,⟨⟨(R u1 Z392 1),Z4294,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1398,(R Z5765 u109 109),Z1398,Z1398⟩,⟨Z2219,(R (R Z7807 u64 64) u128 128),Z2219,Z2219⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4787 u14 14) u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1640 96),Z6750,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u46 Z2360 46),(R Z3232 u64 64)⟩,⟨⟨(R u4 Z990 4),(R (R Z4875 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R (R Z7136 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u114 (R Z2610 u113 113) 114),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z4903 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1957,(R (R Z7226 u64 64) u128 128),Z1957,Z1957⟩,Z2671⟩,⟨⟨(R u65 Z214 65),Z3963,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),Z5532,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2080,Z7536,Z2080,Z2080⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R Z487 u78 78),Z4418,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1471,(R Z5829 u109 109),Z1471,Z1471⟩,Z2245,(R u57 Z3003 57)⟩,⟨⟨(R u15 Z725 15),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1734,Z6884,Z1734,Z1734⟩,Z2418,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3741,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1119,(R Z5170 u109 109),Z1119,Z1119⟩,⟨Z1998,Z7275,Z1998,Z1998⟩,(R u114 Z2707 114)⟩,⟨⟨(R Z304 u23 23),(R (R Z4004 u14 14) u78 78),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1315,Z5584,Z1315,Z1315⟩,⟨(R u46 Z2147 46),(R (R Z7651 u64 64) u128 128),(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z2901⟩,⟨⟨(R u4 Z551 4),Z4586,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1505,Z6260,Z1505,Z1505⟩,Z2272,(R Z3075 u64 64)⟩,⟨⟨Z864,(R (R (R Z4841 u14 14) u78 78) u109 109),Z864,Z864⟩,⟨Z1789,(R (R Z6958 u64 64) u128 128),Z1789,Z1789⟩,Z2459,Z3460⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3827,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u87 Z1167 87),Z5369,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2024,Z7356,Z2024,Z2024⟩,(R u117 Z2741 117)⟩,⟨⟨(R u68 Z361 68),(R Z4130 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1343,(R Z5731 u109 109),Z1343,Z1343⟩,⟨(R Z2188 u110 110),(R (R Z7740 u64 64) u128 128),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z589 68),(R (R Z4757 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1566,Z6592,Z1566,Z1566⟩,Z2292,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u87 Z950 87),(R (R Z4861 u14 14) u78 78),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1828 4),Z7053,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 (R u53 Z2524 53) 57),Z3566⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3873,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5454 u91 91),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2056,(R (R Z7452 u64 64) u128 128),Z2056,Z2056⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z421 65),(R Z4322 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1417 u32 32),Z5783,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2224,(R (R Z7831 u64 64) u128 128),Z2224,Z2224⟩,(R u57 Z2953 57)⟩,⟨⟨(R u15 Z709 15),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1649 96),Z6787,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2402,Z3237⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4880 u14 14) u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R (R Z7157 u64 64) u128 128),Z1871,Z1871⟩,Z2632,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1090,(R Z5080 u109 109),Z1090,Z1090⟩,⟨Z1969,(R (R Z7237 u64 64) u128 128),Z1969,Z1969⟩,(R Z2690 u50 50)⟩,⟨⟨Z228,(R (R Z3986 u14 14) u78 78),Z228,Z228⟩,⟨(R Z1282 u91 91),Z5542,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2086 57),(R (R Z7566 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z492 u78 78),Z4502,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1476,(R Z5835 u109 109),Z1476,Z1476⟩,Z2253,(R u57 Z3013 57)⟩,⟨⟨(R u15 Z767 15),(R (R Z4816 u14 14) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u114 Z1744 114),Z6901,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2432,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1126,(R Z5313 u91 91),Z1126,Z1126⟩,⟨Z2007,(R (R Z7291 u64 64) u128 128),Z2007,Z2007⟩,(R u53 Z2721 53)⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4020 u14 14) u78 78) u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1322,Z5670,Z1322,Z1322⟩,⟨Z2160,(R (R Z7677 u64 64) u128 128),Z2160,Z2160⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z560 4),(R Z4622 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z6345 u64 64) u128 128),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,Z2276,Z3092⟩,⟨⟨Z895,(R (R Z4846 u14 14) u78 78),Z895,Z895⟩,⟨Z1803,(R (R Z7000 u64 64) u128 128),Z1803,Z1803⟩,(R u46 Z2469 46),Z3471⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1176 87),Z5378,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2028,Z7368,Z2028,Z2028⟩,(R u117 Z2749 117)⟩,⟨⟨(R u68 Z371 68),(R Z4158 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1352,Z5749,Z1352,Z1352⟩,⟨Z2194,(R (R Z7762 u64 64) u128 128),Z2194,Z2194⟩,(R u121 Z2935 121)⟩,⟨⟨(R u15 Z615 15),(R (R Z4761 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1583 96),(R (R Z6652 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2321,Z3158⟩,⟨⟨(R u4 Z973 4),(R (R Z4866 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R (R Z7081 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u114 Z2600 114),Z3575⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3877,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5470 u91 91),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2061,(R (R Z7460 u64 64) u128 128),Z2061,Z2061⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z428 65),(R Z4350 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1432 96),(R Z5792 u109 109),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2232,(R (R Z7852 u64 64) u128 128),Z2232,Z2232⟩,(R u121 Z2975 121)⟩,⟨⟨(R u15 Z713 15),(R (R Z4796 u14 14) u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6803,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2406,(R Z3260 u128 128)⟩,⟨⟨(R u68 Z1015 68),(R (R Z4885 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),Z7173,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2639,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1058 117),(R (R Z4896 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,(R (R Z7187 u64 64) u128 128),Z1924,Z1924⟩,Z2649⟩,⟨⟨(R u1 Z182 1),Z3882,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1228 96),(R (R Z5485 u91 91) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2071,(R (R Z7488 u64 64) u128 128),Z2071,Z2071⟩,(R u53 Z2809 53)⟩,⟨⟨(R Z461 u14 14),Z4374,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1439 96),Z5801,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2237,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u15 Z718 15),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1689 65),(R (R Z6838 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u15 Z2411 15),Z3331⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5111,Z1108,Z1108⟩,⟨(R Z1975 u110 110),Z7248,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2697⟩,⟨⟨Z264,(R (R (R Z3991 u14 14) u78 78) u91 91),Z264,Z264⟩,⟨Z1302,Z5555,Z1302,Z1302⟩,⟨(R u121 Z2119 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2880 u64 64)⟩,⟨⟨Z523,Z4562,Z523,Z523⟩,⟨Z1487,Z5866,Z1487,Z1487⟩,Z2264,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z814 1),(R (R Z4822 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1755 114),Z6917,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R (R Z2449 u79 79) u109 109),Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3793,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1158 87),Z5330,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2012,Z7317,Z2012,Z2012⟩,(R u53 Z2731 53)⟩,⟨⟨(R u4 Z341 4),(R (R Z4041 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,Z5715,Z1331,Z1331⟩,⟨Z2177,(R (R Z7696 u64 64) u128 128),Z2177,Z2177⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z574 68),Z4722,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1537 96),(R (R Z6491 u64 64) u128 128),(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2282,(R Z3100 u128 128)⟩,⟨⟨(R u114 Z905 114),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1815,(R (R Z7026 u64 64) u128 128),Z1815,Z1815⟩,Z2489,Z3498⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3858,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1181 87),(R Z5394 u109 109),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2036,(R (R Z7396 u64 64) u128 128),Z2036,Z2036⟩,(R u53 Z2756 53)⟩,⟨⟨(R u68 Z379 68),Z4274,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1365,(R Z5761 u109 109),Z1365,Z1365⟩,⟨Z2212,(R (R Z7790 u64 64) u128 128),Z2212,Z2212⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4767 u14 14) u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1635 96),(R (R Z6730 u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u46 Z2354 46),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u4 Z984 4),(R (R Z4872 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z7119,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u114 (R Z2607 u113 113) 114),Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3682,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4900 u14 14) u78 78),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u46 Z1942 46),Z7212,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R Z2661 u113 113)⟩,⟨⟨(R u65 Z208 65),Z3886,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R Z5501 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2077,(R (R Z7521 u64 64) u128 128),Z2077,Z2077⟩,(R u117 Z2833 117)⟩,⟨⟨Z470,Z4394,Z470,Z470⟩,⟨Z1455,(R Z5819 u109 109),Z1455,Z1455⟩,Z2241,(R u57 Z3000 57)⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1700 65),(R (R Z6873 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2415,Z3352⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,Z5160,Z1115,Z1115⟩,⟨Z1984,Z7263,Z1984,Z1984⟩,(R u114 Z2704 114)⟩,⟨⟨(R Z279 u78 78),(R (R Z3995 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1312,(R Z5564 u109 109),Z1312,Z1312⟩,⟨Z2136,(R (R Z7631 u64 64) u128 128),Z2136,Z2136⟩,Z2895⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4579,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1498,(R (R Z6229 u64 64) u128 128),Z1498,Z1498⟩,Z2269,Z3072⟩,⟨⟨(R u65 Z849 65),(R (R Z4838 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6937,Z1773,Z1773⟩,Z2454,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1163 87),Z5336,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2018,(R (R Z7342 u64 64) u128 128),Z2018,Z2018⟩,(R u117 Z2737 117)⟩,⟨⟨(R u4 Z351 4),(R (R Z4045 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1338,(R Z5728 u109 109),Z1338,Z1338⟩,⟨(R Z2185 u110 110),(R (R Z7722 u64 64) u128 128),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1551 u78 78),(R (R Z6529 u64 64) u128 128),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2289,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z938 u23 23),(R (R Z4857 u14 14) u78 78),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1822 4),Z7037,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2505 u128 128),Z3548⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3862,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5417,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2046,Z7428,Z2046,Z2046⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u1 Z398 1),Z4298,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1409,(R Z5766 u109 109),Z1409,Z1409⟩,⟨Z2220,(R (R Z7816 u64 64) u128 128),Z2220,Z2220⟩,(R u57 Z2949 57)⟩,⟨⟨(R u15 Z706 15),(R (R Z4788 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1643 96),(R (R Z6763 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u46 Z2362 46),(R Z3233 u64 64)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4876 u14 14) u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z7142,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u114 (R Z2611 u113 113) 114),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1084,(R Z5073 u91 91),Z1084,Z1084⟩,⟨Z1962,Z7227,Z1962,Z1962⟩,Z2675⟩,⟨⟨(R u65 Z218 65),(R (R Z3978 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1271 121),(R Z5534 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2081,(R (R Z7538 u64 64) u128 128),Z2081,Z2081⟩,(R u117 Z2843 117)⟩,⟨⟨(R Z488 u78 78),Z4478,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1472,(R Z5830 u109 109),Z1472,Z1472⟩,Z2248,(R u57 Z3010 57)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u50 50),Z6885,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u15 Z2419 15),Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1123,Z5176,Z1123,Z1123⟩,⟨Z2001,(R (R Z7277 u64 64) u128 128),Z2001,Z2001⟩,Z2709⟩,⟨⟨(R u87 Z310 87),(R (R Z4008 u14 14) u78 78),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1317,Z5586,Z1317,Z1317⟩,⟨(R u46 Z2149 46),(R (R Z7659 u64 64) u128 128),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z2904⟩,⟨⟨(R u4 Z554 4),(R Z4590 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1507,Z6276,Z1507,Z1507⟩,Z2273,Z3086⟩,⟨⟨Z885,(R (R Z4842 u14 14) u78 78),Z885,Z885⟩,⟨Z1790,(R (R Z6970 u64 64) u128 128),Z1790,Z1790⟩,Z2461,Z3462⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3828,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1169 87),Z5373,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2025,(R (R Z7361 u64 64) u128 128),Z2025,Z2025⟩,(R u117 Z2743 117)⟩,⟨⟨(R u68 Z365 68),Z4134,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1346,Z5734,Z1346,Z1346⟩,⟨Z2189,(R (R Z7747 u64 64) u128 128),Z2189,Z2189⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z590 68),(R (R Z4758 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1569 15),(R (R Z6597 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2293,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u87 Z956 87),(R (R Z4863 u14 14) u78 78),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1831 4),Z7065,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 (R u53 Z2525 53) 57),Z3568⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3874,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1212 87),(R (R Z5456 u91 91) u109 109),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2058,Z7455,Z2058,Z2058⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u65 Z422 65),(R Z4330 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1418,Z5784,Z1418,Z1418⟩,⟨Z2225,(R (R Z7841 u64 64) u128 128),Z2225,Z2225⟩,(R u57 Z2956 57)⟩,⟨⟨(R u15 Z710 15),(R (R Z4792 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1653 96),(R (R Z6792 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2403,Z3256⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),(R (R Z7166 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2633,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,Z5084,Z1093,Z1093⟩,⟨(R Z1971 u110 110),Z7238,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u114 Z2693 114)⟩,⟨⟨(R Z249 u14 14),(R (R Z3987 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1288,(R Z5543 u109 109),Z1288,Z1288⟩,⟨(R u57 Z2089 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨Z493,Z4506,Z493,Z493⟩,⟨Z1479,(R Z5837 u109 109),Z1479,Z1479⟩,Z2254,(R u57 Z3015 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4817 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u114 Z1746 114),Z6902,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2433,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1127,(R Z5317 u91 91),Z1127,Z1127⟩,⟨Z2008,(R (R Z7292 u64 64) u128 128),Z2008,Z2008⟩,(R u53 Z2725 53)⟩,⟨⟨Z334,(R (R Z4024 u14 14) u78 78),Z334,Z334⟩,⟨Z1325,(R Z5680 u109 109),Z1325,Z1325⟩,⟨Z2164,(R (R Z7681 u64 64) u128 128),Z2164,Z2164⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z561 4),(R Z4634 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1527 96),(R (R Z6347 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2278,Z3093⟩,⟨⟨(R u114 Z897 114),(R (R Z4847 u14 14) u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1805,Z7006,Z1805,Z1805⟩,Z2472,Z3472⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1177 87),Z5380,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2029,(R (R Z7369 u64 64) u128 128),Z2029,Z2029⟩,(R u117 Z2751 117)⟩,⟨⟨(R u68 Z372 68),Z4182,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1355,Z5752,Z1355,Z1355⟩,⟨Z2196,(R (R Z7767 u64 64) u128 128),Z2196,Z2196⟩,(R u121 Z2937 121)⟩,⟨⟨Z618,(R (R Z4763 u14 14) u78 78),Z618,Z618⟩,⟨(R u96 (R u87 Z1588 87) 96),(R (R Z6669 u64 64) u128 128),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,(R u46 Z2349 46),(R Z3180 u64 64)⟩,⟨⟨(R u4 Z976 4),(R (R Z4867 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z7086,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u114 Z2601 114),Z3581⟩⟩,⟨⟨⟨Z175,Z3878,Z175,Z175⟩,⟨(R u96 Z1219 96),(R (R Z5473 u91 91) u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2064,(R (R Z7467 u64 64) u128 128),Z2064,Z2064⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z430 65),(R Z4354 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1433 96),(R Z5793 u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2233,(R u121 Z2976 121)⟩,⟨⟨(R u15 Z714 15),(R (R Z4797 u14 14) u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z6805 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2407,(R Z3261 u128 128)⟩,⟨⟨(R u68 Z1016 68),(R (R Z4886 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z7176,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2645,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24593 ok24593)
