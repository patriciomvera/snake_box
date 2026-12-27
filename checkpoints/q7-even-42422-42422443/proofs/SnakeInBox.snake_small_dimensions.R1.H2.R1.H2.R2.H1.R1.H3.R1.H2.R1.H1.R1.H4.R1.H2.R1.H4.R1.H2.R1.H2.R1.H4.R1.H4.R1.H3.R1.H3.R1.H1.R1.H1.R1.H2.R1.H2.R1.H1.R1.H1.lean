import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s37100 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244321) (lf 6789194534027151147028) (lf 90117)) (node (lf 88253503491431971867082756) (lf 139646903238740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 927843784531230778) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1022425978070679588) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7379454317793767374980) (lf 3457357) (lf 7010510430214329516058) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 13825064988) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 131956428636256) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 140752723607612) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570207763) (lf 3424633) (lf 1153012775078117412) (lf 5570207763)) (node (lf 132503030849705) (lf 837764096744439852) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308436063486623764) (lf 1035945570093285462) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 6493947545257412608012) (lf 1859763) (lf 1859763))) (node (node (lf 10404224881745549475850) (lf 6711312391) (lf 1044956071641022512) (lf 10404224881745549475850)) (node (lf 105016045559963) (lf 16912449588) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603727) (lf 846758100450377748) (lf 17114603727) (lf 17114603727)) (node (lf 1720444884832075838) (lf 7674566188674247294990) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1138823) (lf 3457325) (lf 990895282047123476) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 131948912345095) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 102262635266106) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404873) (lf 124809335062566) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957921293) (lf 3473751) (lf 1153030366593335322) (lf 24740957921293)) (node (lf 130304007577741) (lf 112158239719452) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 16912449656) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 1022435875957178438) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 3473791) (lf 990895283120865316) (lf 29139004497941)) (node (lf 12550824099) (lf 8855473077860397006892) (lf 12550824099) (lf 12550824099)) (node (lf 16577650887) (lf 124805308178464) (lf 16577650887) (lf 16577650887)) (node (lf 8121147495) (lf 6493992581253686394892) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537051025421) (lf 139646903238710) (lf 1153040264211398712) (lf 33537051025421)) (node (lf 68723570860061) (lf 131949449314356) (lf 68723570860061) (lf 68723570860061)) (node (lf 193520556769360) (lf 846759199962005526) (lf 193520556769360) (lf 193520556769360)) (node (lf 1157564759124345056) (lf 7010609502809062080526) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1220741) (lf 3424567) (lf 1153006177068728342) (lf 1220741)) (node (lf 7046832169) (lf 95661001654300) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 123159127523406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811083) (lf 140754334122032) (lf 811083) (lf 811083))) (node (node (lf 9961448974183116652550) (lf 3408225) (lf 6936768493214165762080) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 1008923970718318620) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 1035940072535146572) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347121) (lf 127558584336488) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893331) (lf 9060515868) (lf 7969840207837843128358) (lf 10268893331)) (node (lf 34638441930775) (lf 119858445107246) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048137830297449857048) (lf 1022424876948422668) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496543863466164312) (lf 7674692288364302270476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319055) (lf 15033171973) (lf 990910678028714046) (lf 1319055)) (node (lf 69823216672815) (lf 112158239719478) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345474257) (lf 1022421579353014298) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326217) (lf 1153049057485979662) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598057) (lf 3350935) (lf 7969840199041750106134) (lf 598057)) (node (lf 11745468587) (lf 102258474139676) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 123159664394326) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 140749837197368) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 3391851) (lf 990896382364074016) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 131949449314332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609906933904) (lf 119854821228628) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974931) (lf 5903624713299868942348) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 11677319175) (lf 7969840213335401267248) (lf 10268893333)) (node (lf 11511308765289750265880) (lf 126450682740788) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709890977997) (lf 1022424877082640398) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020088513050675347516) (lf 6789068429939049660430) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297054836503805968) (lf 112159112200268) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 46734412161093) (lf 12482936890) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 1022424878290599968) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 7010483405318030360596) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3195173) (lf 990888684977258516) (lf 155655)) (node (lf 774711505958748292) (lf 1080981567239487574) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023044291) (lf 963872580610719802) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 124809335046180) (lf 1908841) (lf 1908841))) (node (node (lf 1812062219) (lf 3211601) (lf 1153018271965249562) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 15033171996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629901) (lf 15435874404) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 1022431477373730878) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 3187075) (lf 990888686051000356) (lf 10403094675)) (node (lf 797232803100295312) (lf 11543412780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587159) (lf 1035951066443448416) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389599349) (lf 990876589812301836) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698111123) (lf 102263507337270) (lf 7674692312553558081592) (lf 14698111123)) (node (lf 102816351084699) (lf 117653516222516) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114554583) (lf 1022425976996937748) (lf 17114554583) (lf 17114554583)) (node (lf 17249067247) (lf 6936714440123032567822) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1335435) (lf 3211569) (lf 7969876226739257507860) (lf 1335435)) (node (lf 1035920284480454790) (lf 1080990363466727526) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 13690896460) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110232232) (lf 846773493613166640) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 81000834017446539126980612) (lf 3227993) (lf 1044956070164627482) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 113257751363612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 963882476215369804) (lf 16040730831) (lf 16040730831)) (node (lf 16040714415) (lf 972891875365814352) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980732527781374738436) (lf 95666437472284) (lf 1044956070835716132) (lf 83418980732527781374738436)) (node (lf 31339638579237) (lf 95665565106222) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 1022398488668962828) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 990882087370522636) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537050976269) (lf 1080966174076698682) (lf 990896384243122236) (lf 33537050976269)) (node (lf 68723570745373) (lf 1135009369000722486) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305041) (lf 1022431474689376278) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 8560136005003482988558) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3277113) (lf 990879889018322966) (lf 188423)) (node (lf 12416524455) (lf 102258474123292) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 138552290541646) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 1022421581366280248) (lf 1958125) (lf 1958125))) (node (node (lf 11745222795) (lf 3375461) (lf 6936804522011184791584) (lf 11745222795)) (node (lf 97318524510351) (lf 119854821228572) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 963883576666538062) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789224625) (lf 140753059471464) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 963853893275631750) (lf 8053293063) (lf 990906278371524646) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 11677925422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311374549144) (lf 124809334849548) (lf 119311374549144) (lf 119311374549144)) (node (lf 1040507) (lf 1153024868095590412) (lf 1040507) (lf 1040507))) (node (node (lf 1269911) (lf 1089636) (lf 8560262135479863541828) (lf 1269911)) (node (lf 17114325179) (lf 126450682986550) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 1022435873004388378) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260685) (lf 7969669061156398088212) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384583) (lf 3227973) (lf 990906277297782806) (lf 1384583)) (node (lf 11745452195) (lf 119852807667740) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 14362280022) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 1022424880169648188) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 3408241) (lf 7674737335355692335136) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 95669054717996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 126450683117652) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 6936642381429482881036) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 1080959577006932014) (lf 990896383437815856) (lf 10805780629)) (node (lf 1515672) (lf 1008908577555300404) (lf 1515672) (lf 1515672)) (node (lf 123160135155916) (lf 124809334865934) (lf 123160135155916) (lf 123160135155916)) (node (lf 141304224522429) (lf 6124994650483552600078) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10625756950164750401552) (lf 112159112495180) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926090784102505085681668) (lf 12483067962) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 1022435873407041568) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 990879888884105236) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3326245) (lf 7231952420594004721684) (lf 548875)) (node (lf 94569275629700) (lf 119855693889626) (lf 94569275629700) (lf 94569275629700)) (node (lf 8486466154191170060422) (lf 8043744288718243676218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 1022418281623388198) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3391829) (lf 7010609509406131847194) (lf 13624254603)) (node (lf 103915728511147) (lf 983068) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 17046683748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 1044959920871243838) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 3416479) (lf 7674674287159932289060) (lf 12013723795)) (node (lf 1080961229026295952) (lf 11543543852) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511405016791359471638) (lf 9298194964217533874272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566565) (lf 6789122472035066576908) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073868947) (lf 113258623778870) (lf 1153024871048380472) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 117655797940276) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089179) (lf 124809334915092) (lf 2089179) (lf 2089179)) (node (lf 9445881521099734106302) (lf 1153012773601722382) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3375413) (lf 990906277163565076) (lf 1597603)) (node (lf 2751782949) (lf 11543085084) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 13691027532) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 1022424879364341808) (lf 909421) (lf 909421))) (node (node (lf 112711552868493) (lf 3359067) (lf 6936714450018637217824) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 123151745450012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197967) (lf 112158239785036) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992464) (lf 1044959922079203408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83572884127876) (lf 9060122652) (lf 1153018272770555942) (lf 83572884127876)) (node (lf 33538930286613) (lf 95665565122606) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769431) (lf 1022407284762116108) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 7231916387398939181068) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797015) (lf 1089620) (lf 1153029269363392572) (lf 10805797015)) (node (lf 16912982202) (lf 14630469686) (lf 16912982202) (lf 16912982202)) (node (lf 17248821465) (lf 140752723296278) (lf 17248821465) (lf 17248821465)) (node (lf 3449251) (lf 1153029266276384782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 3440955) (lf 1153012774138593302) (lf 1237127)) (node (lf 15637749925) (lf 5637570588) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 15033172052) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 1022431476971077688) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 3506533) (lf 7010609512704666730528) (lf 1140973581)) (node (lf 105015240155279) (lf 1135030259721961500) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178595533) (lf 1035941172046774350) (lf 132505178595533) (lf 132505178595533)) (node (lf 8892402629997261095088) (lf 6124958620587021942796) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410071) (lf 11543814188) (lf 7231952435987167510576) (lf 3825410071)) (node (lf 31339772813353) (lf 8855473078959908634670) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558312547387064394) (lf 1022399588314824718) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2089211) (lf 990906276626694156) (lf 2089211) (lf 2089211))) (node (node (lf 12819030159) (lf 16107044871) (lf 1044956073788506192) (lf 12819030159)) (node (lf 4765294659) (lf 1144037459110920246) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1022407286104293408) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 6936669407425293664276) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384581) (lf 3162439) (lf 1153049058022850582) (lf 1384581)) (node (lf 12550758539) (lf 12482723868) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 14630551642) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 1022431477239513148) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 3359091) (lf 990906277968871456) (lf 14026940557)) (node (lf 62125695672337) (lf 837764092583657516) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134467) (lf 126451891093588) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 7969660049559096819724) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 425989) (lf 8560172052492199690288) (lf 14563942553)) (node (lf 1531963) (lf 688180) (lf 1531963) (lf 1531963)) (node (lf 138553499295948) (lf 1022399588717477908) (lf 138553499295948) (lf 138553499295948)) (node (lf 9445872513900345131196) (lf 6789095451536813932558) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11208532131) (lf 123151745449989) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 138550948364346) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 140748226584608) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162395) (lf 6936714443421567451156) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 1153022669609173012) (lf 1138821)) (node (lf 56628540203047) (lf 1080987063388209159) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 981886981401952314) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 1022424878693253158) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476885643) (lf 3539285) (lf 8560136011600552755226) (lf 11476885643)) (node (lf 103915728511141) (lf 963882476215304220) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 139653412798566) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734831) (lf 124809335308356) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 1153022670682914852) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 138550008840236) (lf 3959857203) (lf 3959857203)) (node (lf 14564384919) (lf 138546787582052) (lf 14564384919) (lf 14564384919)) (node (lf 7852564533) (lf 7674566187574735667212) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236557) (lf 8926298166) (lf 1153029269094957112) (lf 18143888236557)) (node (lf 33539064504349) (lf 131948912345140) (lf 33539064504349) (lf 33539064504349)) (node (lf 2089167) (lf 1022405086409916438) (lf 2089167) (lf 2089167)) (node (lf 141304224686305) (lf 6936804512115580141582) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 172037) (lf 3506485) (lf 1044956069761974292) (lf 172037)) (node (lf 3288670245) (lf 1035922479140667420) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 139651667968076) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 1044959919931719728) (lf 909411) (lf 909411))) (node (node (lf 918828891447050372) (lf 3490139) (lf 6936723457217891975200) (lf 918828891447050372)) (node (lf 34637904994343) (lf 8053751836) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 1035940071327170636) (lf 1712209) (lf 1712209)) (node (lf 141303419363537) (lf 1044959922616074328) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10256632912558071889926) (lf 117656670355484) (lf 8560118003799113007142) (lf 10256632912558071889926)) (node (lf 93091568025198314593337364) (lf 112161863598126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769369) (lf 1022418279878557708) (lf 66526963769369) (lf 66526963769369)) (node (lf 139654554501334) (lf 7231952416195958210572) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10805764239) (lf 14362402902) (lf 1153040264479834172) (lf 10805764239)) (node (lf 1564735) (lf 16107044918) (lf 1564735) (lf 1564735)) (node (lf 17248821409) (lf 1022413882771505178) (lf 17248821409) (lf 17248821409)) (node (lf 3211529) (lf 1153035863346249742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3195197) (lf 990893083158052886) (lf 204817)) (node (lf 1400875) (lf 126450682724380) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 983124) (lf 14698537163) (lf 14698537163)) (node (lf 1859787) (lf 120958627897400) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 3178857) (lf 7969840204539308245024) (lf 2214731789)) (node (lf 96218744414351) (lf 138546787418140) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353741) (lf 1035945568885194836) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 7674485122781442850828) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 95666437521454) (lf 7010609521500759752752) (lf 5972893717)) (node (lf 66524279119897) (lf 5637586996) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853147) (lf 1022408384407977998) (lf 14832853147) (lf 14832853147)) (node (lf 1711436586065756268) (lf 140752253452300) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 855771900466610318) (lf 16912449541) (lf 140752254074968) (lf 855771900466610318)) (node (lf 13624729795) (lf 1135039055815114806) (lf 13624729795) (lf 13624729795)) (node (lf 811043) (lf 1022418281220735008) (lf 811043) (lf 811043)) (node (lf 3178773) (lf 6051252713483388846100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646737) (lf 3293511) (lf 7674566195271317061658) (lf 1646737)) (node (lf 33538393350181) (lf 1080966172666970140) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849541) (lf 138553095848026) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 124809335242812) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 3539315) (lf 8560262115688654241824) (lf 1204243)) (node (lf 11216124826914660876304) (lf 7527109346167288709164) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369429) (lf 1035945568885309526) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 6936651388628737638412) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 8926167092) (lf 8560226095687728234544) (lf 50029725442067)) (node (lf 94905178124558541550600218) (lf 819252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843419) (lf 1022408384810631188) (lf 1843419) (lf 1843419)) (node (lf 2089087) (lf 6125039686479826386958) (lf 2089087) (lf 2089087))) (node (node (lf 12013854883) (lf 131950321729620) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 918836586618650682) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 1022418281489170468) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473693) (lf 990882087907393556) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 6936768486617095995412) (lf 155653)) (node (lf 88255274378863047984037892) (lf 981902375437156438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 8855364999165921312826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 1022431475628900388) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1138699) (lf 3490125) (lf 6936768489915630878746) (lf 1138699)) (node (lf 59927477723173) (lf 688156) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510062301325) (lf 15033368672) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 140750105829436) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 3449251) (lf 6789194542823244169252) (lf 1812127763)) (node (lf 132503030849681) (lf 9371783753541599313964) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308434414017740820) (lf 1035947767908565082) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 6789095450437302304780) (lf 1728691) (lf 1728691))) (node (node (lf 10404368996933625331722) (lf 131950321729588) (lf 140752253747248) (lf 10404368996933625331722)) (node (lf 103916399648923) (lf 17046683700) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843407) (lf 1022420479438716948) (lf 1843407) (lf 1843407)) (node (lf 14093884496544902529086) (lf 990879888481452046) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204359) (lf 3408175) (lf 8560136008302017871892) (lf 1204359)) (node (lf 127005338427555) (lf 131950455947364) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 1144016568390025274) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 1044959919260631078) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3490135) (lf 990906277566218266) (lf 42334217805837)) (node (lf 103915460010125) (lf 113255335444508) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 17046683768) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 124809335324742) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 3506559) (lf 1153024869706203172) (lf 46731190542357)) (node (lf 12550824083) (lf 1035922480349102124) (lf 12550824083) (lf 12550824083)) (node (lf 14430036119) (lf 138001326563388) (lf 14430036119) (lf 14430036119)) (node (lf 8121147479) (lf 6789140486433576091660) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 12483338298) (lf 1044956072177893432) (lf 18143888187405)) (node (lf 33538661785629) (lf 12482723894) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556769312) (lf 1022420479572934678) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304291786976) (lf 7674692289463813898254) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1351813) (lf 3473719) (lf 6789122477532624715798) (lf 1351813)) (node (lf 7046897705) (lf 11677319196) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 13825245262) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 846777891659677752) (lf 811051) (lf 811051))) (node (node (lf 9961593089371192508422) (lf 3440993) (lf 7674638256163890004000) (lf 9961593089371192508422)) (node (lf 91277957943850287122169894) (lf 117654455762972) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 1144026463994839116) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057660081) (lf 17181671523) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118207768879251) (lf 126452897726492) (lf 1153024869840420902) (lf 118207768879251)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687688) (lf 1022425976460066828) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872496543863466164280) (lf 7969840193544191967244) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1564833) (lf 15033475168) (lf 1153040264614051902) (lf 1564833)) (node (lf 1432179320012849198) (lf 113257751363638) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123709890896033) (lf 1022424877887946778) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178765) (lf 5903633724897170210836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869320014184452) (lf 3547567) (lf 1153024868766679062) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 442396) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 14362116182) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 140752723574840) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 3457387) (lf 7305793446681575456800) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 1135039055815114780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609772716176) (lf 123152013983828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 918829990421299246) (lf 990895283926171696) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 8053506100) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103322218715) (lf 1022425976594284558) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 7010429358823966933006) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10625756950164750401552) (lf 963882479369502796) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55530505183301) (lf 117660227125306) (lf 55530505183301) (lf 55530505183301)) (node (lf 64328208785445) (lf 1022425977802244128) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326229) (lf 7231844334202947633172) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548871) (lf 3227941) (lf 1153018271562596372) (lf 548871)) (node (lf 774711505958748292) (lf 1080981567373705302) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023109831) (lf 1008908577555513402) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243941) (lf 1044959919126413348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3244369) (lf 6936804518712649908250) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 819228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 16107044964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735143) (lf 972881979761164350) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 3219847) (lf 8560081973902582349860) (lf 12013707411)) (node (lf 1080961229026328744) (lf 117659287601196) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106488855) (lf 1080987063388242016) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 1153006176397639692) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627467) (lf 442373) (lf 7969840217733447778360) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 6711574580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794263) (lf 1022431474555158548) (lf 1794263) (lf 1794263)) (node (lf 141304358887615) (lf 990882087504740366) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597579) (lf 3244337) (lf 8560172037099036901396) (lf 1597579)) (node (lf 1035923583082487942) (lf 138547391594616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 117661435084876) (lf 7047159881) (lf 7047159881)) (node (lf 128108541313192) (lf 1022420481317765168) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 81000834017453136398098436) (lf 3277145) (lf 140752253567002) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 1144027563506122780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448463) (lf 1008918473160163404) (lf 14027448463) (lf 14027448463)) (node (lf 1974385) (lf 1022435876628267088) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 95666571690012) (lf 6789194543922755797030) (lf 83418980840614172431630340)) (node (lf 31339638579221) (lf 837765192095285294) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 1022399588180606988) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 7010510422517748121612) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478020867438799962132) (lf 13691297868) (lf 8560145037491505184828) (lf 10478020867438799962132)) (node (lf 11658900734476825231388) (lf 13825065014) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 17248821469) (lf 1022435872735952918) (lf 17248821469) (lf 17248821469)) (node (lf 3260675) (lf 1153024868229808142) (lf 3260675) (lf 3260675)))) (node (node (node (lf 319495) (lf 3309881) (lf 1153009475603660822) (lf 319495)) (node (lf 15637749927) (lf 426012) (lf 15637749927) (lf 15637749927)) (node (lf 6107521091) (lf 139651802185806) (lf 6107521091) (lf 6107521091)) (node (lf 1941731) (lf 882806688678707256) (lf 1941731) (lf 1941731))) (node (node (lf 13892968591) (lf 3391845) (lf 7969822190140798730272) (lf 13892968591)) (node (lf 105015240155303) (lf 123152013983772) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298454544) (lf 8486466157483194499150) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419117745) (lf 5460875833932270125068) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253401) (lf 9060679708) (lf 990910676418101286) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 138550143057966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 1044959917515800588) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 990896381021896716) (lf 1007707) (lf 1007707))) (node (node (lf 12819062927) (lf 15435874309) (lf 1153049061109858372) (lf 12819062927)) (node (lf 17114325167) (lf 1035945568885194806) (lf 17114325167) (lf 17114325167)) (node (lf 141302345441441) (lf 124809334964250) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326221) (lf 1153003977911222292) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3260741) (lf 1153035863883120662) (lf 1646727)) (node (lf 12550791339) (lf 126450682740764) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 138552827412566) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 891816086956720188) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 3441009) (lf 990900780410650656) (lf 14026940559)) (node (lf 1450033) (lf 11543150636) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 131948912345172) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 7010429357724455305228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393365) (lf 95666438078510) (lf 1153025970023153712) (lf 12416393365)) (node (lf 12416516248) (lf 1144016568389681204) (lf 12416516248) (lf 12416516248)) (node (lf 138553499295962) (lf 1044959917650018318) (lf 138553499295962) (lf 138553499295962)) (node (lf 139104664395965) (lf 7305586271203111387150) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123156108083344) (lf 963883579015348302) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681079912863791333380) (lf 126456320278586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 120957017284640) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 8560009907512451268628) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 7674674278363839266836) (lf 286739)) (node (lf 1368103) (lf 123152013983751) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 963872582892437562) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243913) (lf 846767996055027750) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403045515) (lf 3424597) (lf 7674692296060883664922) (lf 10403045515)) (node (lf 97318390292621) (lf 16912449564) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 131956831289446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 1022425980218163268) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 3441021) (lf 7969822192339821985828) (lf 14161207443)) (node (lf 1080961228892078224) (lf 126455380754476) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564384979) (lf 126451891093604) (lf 14564384979) (lf 14564384979)) (node (lf 8389566549) (lf 6936696424625011425292) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868939) (lf 8926167094) (lf 990896383974686776) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 119853479051316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114521807) (lf 1044959918052671508) (lf 17114521807) (lf 17114521807)) (node (lf 141304359002353) (lf 6936768483318561112078) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 1153035863748902932) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 918828887084204060) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 131955086458956) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 1022431476434206768) (lf 893027) (lf 893027))) (node (node (lf 774698310208405636) (lf 3391835) (lf 8560027928508030550048) (lf 774698310208405636)) (node (lf 1433647) (lf 6711574556) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1135019264605585484) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992432) (lf 140752723771472) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10000416900) (lf 1089564) (lf 6936804525309719674918) (lf 10000416900)) (node (lf 31339638464533) (lf 102266258800686) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 1022408384273760268) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783975) (lf 990888684440387596) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797007) (lf 688135) (lf 1153030368875036732) (lf 10805797007)) (node (lf 138551150198956) (lf 15033172022) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101272225) (lf 1022405086678351898) (lf 15101272225) (lf 15101272225)) (node (lf 3514795) (lf 990900779202691086) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3473723) (lf 6936768487716607623190) (lf 1368199)) (node (lf 12416589993) (lf 119852807651356) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 819284) (lf 14698520779) (lf 14698520779)) (node (lf 2056431) (lf 972878681226281016) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 3359079) (lf 7231970441589584003104) (lf 2214731791)) (node (lf 131404458762415) (lf 126450683117596) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353743) (lf 981902372551442516) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107209818288) (lf 6493893502061884063756) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5972893719) (lf 1080958477495304236) (lf 990893084902883376) (lf 5972893719)) (node (lf 66524279136309) (lf 1144009971320422446) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558312547387064346) (lf 1022401787338113038) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2056411) (lf 1153035863212032012) (lf 2056411) (lf 2056411))) (node (node (lf 1237135) (lf 983045) (lf 140752254009424) (lf 1237135)) (node (lf 5033730115) (lf 126450683117622) (lf 5033730115) (lf 5033730115)) (node (lf 827491) (lf 1022408385615937568) (lf 827491) (lf 827491)) (node (lf 3260687) (lf 7674539170375017906196) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646725) (lf 3211591) (lf 6493974574551758274586) (lf 1646725)) (node (lf 1417261) (lf 927843783054671900) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 126458467762266) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 972880880249536572) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 3391859) (lf 8560226086891635212320) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 11543167020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 131949449314388) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 990873291277369356) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 1089588) (lf 1153029268558086192) (lf 14564139161)) (node (lf 34638710399003) (lf 14362001460) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101288663) (lf 1022401787740766228) (lf 15101288663) (lf 15101288663)) (node (lf 9445872513900345000124) (lf 7010456380421731205134) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11476967587) (lf 123151745449991) (lf 11476967587) (lf 11476967587)) (node (lf 109964384813188) (lf 139650460008506) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563297027211302) (lf 140752723378208) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195163) (lf 7231862348601457147924) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 7010609506107596963860) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 123153356161031) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 9371927876426256826426) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738601) (lf 1022425978204897318) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624369291) (lf 3359063) (lf 1153024869035114522) (lf 13624369291)) (node (lf 97318390243469) (lf 112156897542172) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551566) (lf 16107110512) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194319) (lf 1044959921273897028) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 3383707) (lf 7010609514903689986084) (lf 1220629)) (node (lf 3557187619) (lf 139649520484396) (lf 3557187619) (lf 3557187619)) (node (lf 119311441649815) (lf 9298240003512342544486) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 990879888347234316) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477275) (lf 126452763508790) (lf 990906279579484216) (lf 33537319477275)) (node (lf 68723570860085) (lf 8053882932) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465285902542) (lf 1022407285433204758) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 1157564759124345056) (lf 7010591488410552565774) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 303109) (lf 3522869) (lf 140752253517844) (lf 303109)) (node (lf 3825541157) (lf 1080958476085461020) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 13825114190) (lf 14564335817) (lf 14564335817)) (node (lf 1007727) (lf 140749300326448) (lf 1007727) (lf 1007727))) (node (node (lf 918828891648401540) (lf 3539291) (lf 990883188224344096) (lf 918828891648401540)) (node (lf 26941189316623) (lf 138546787287068) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1080976068271964236) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363505) (lf 140751984681048) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256777027746147745798) (lf 117656804573212) (lf 1153022670817132582) (lf 10256777027746147745798)) (node (lf 93091568007182266614972436) (lf 113261375242286) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103971162662587912732344344) (lf 846753702403866636) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66528440164409) (lf 990893082486964236) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12819112087) (lf 14630469637) (lf 140752253845564) (lf 12819112087)) (node (lf 34638576148527) (lf 983094) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890961617) (lf 1022418280818081818) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227913) (lf 990910674807488526) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3244349) (lf 1153022669743390742) (lf 335889)) (node (lf 3154485291) (lf 131948911951900) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 16912449620) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 124809335210040) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 3309929) (lf 990895282852429856) (lf 3288473613)) (node (lf 105015105872015) (lf 1080990361923141660) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579089) (lf 117655797940308) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 990869992742436876) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 95666571755566) (lf 7231970450385677025328) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 119852807667764) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733439131) (lf 1022413881966198798) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050675347516) (lf 1153049057351761932) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1318945) (lf 16912523388) (lf 140753059414120) (lf 1318945)) (node (lf 14161600707) (lf 139646433427510) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 846764697520144416) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 6493974571253223391252) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384601) (lf 3342663) (lf 990879889286758426) (lf 1384601)) (node (lf 26941055082509) (lf 102262634922012) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 139652607492186) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 1044938474623098940) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 3252619) (lf 1044956070567280672) (lf 1543675923)) (node (lf 97318524526761) (lf 837764094328520748) (lf 97318524526761) (lf 97318524526761)) (node (lf 46734814781461) (lf 1080981565830103126) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 990874390789013516) (lf 2056419) (lf 2056419))) (node (node (lf 50029725442059) (lf 117656670355508) (lf 1153035865627951152) (lf 50029725442059)) (node (lf 94905178115550791936065562) (lf 15435874356) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101255887) (lf 1022413882368851988) (lf 15101255887) (lf 15101255887)) (node (lf 1720444884832141422) (lf 6493974567954688507918) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013887651) (lf 8926462036) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 927843783457488954) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 846766896543399972) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522845) (lf 1153011674492731412) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548869) (lf 3326241) (lf 7674638249566820237332) (lf 548869)) (node (lf 88255274414891845003001860) (lf 117654455762951) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 927843785873408058) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 1022435873675477028) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1006739467) (lf 3457359) (lf 7969786158045244817434) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 14362001436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323533) (lf 138553498501216) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 140754334220348) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570256915) (lf 3506553) (lf 6936768495413189017636) (lf 5570256915)) (node (lf 132503030833321) (lf 112161729380396) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308436063486509076) (lf 119854821310554) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9224480056518695862450) (lf 6936669403027247153164) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404369013426299748362) (lf 8926462004) (lf 1153049059767681072) (lf 10404369013426299748362)) (node (lf 103916399583387) (lf 963883575726948404) (lf 103916399583387) (lf 103916399583387)) (node (lf 2089185) (lf 1022421578950361108) (lf 2089185) (lf 2089185)) (node (lf 17249067255) (lf 8560009904213916385294) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1335431) (lf 3457327) (lf 1153024868632461332) (lf 1335431)) (node (lf 783718705347707014) (lf 8053882887) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 1144016568390189114) (lf 7047028805) (lf 7047028805)) (node (lf 131957033582792) (lf 140752723427366) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 80999653353768227677749252) (lf 3178841) (lf 1153035864151556122) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 113256409186332) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967751) (lf 139654889193596) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 1044959921408114758) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801187861) (lf 3539327) (lf 990896382632509476) (lf 46732801187861)) (node (lf 102266595197074) (lf 11677368366) (lf 102266595197074) (lf 102266595197074)) (node (lf 16577650839) (lf 124807724097604) (lf 16577650839) (lf 16577650839)) (node (lf 8121147447) (lf 6936714439023520940044) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477269) (lf 927843783054671877) (lf 140752253812792) (lf 33537319477269)) (node (lf 68723570810925) (lf 1008908577555300406) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556703776) (lf 1022424877619511318) (lf 193520556703776) (lf 193520556703776)) (node (lf 141304157569248) (lf 7969840194643703595022) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1613957) (lf 3178809) (lf 6936696430122569564182) (lf 1613957)) (node (lf 11342766245) (lf 95665565057052) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 131955220676686) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 1022420481854636088) (lf 614443) (lf 614443))) (node (node (lf 81605370723237347941498886) (lf 3490145) (lf 990888685782564896) (lf 81605370723237347941498886)) (node (lf 97318524510375) (lf 1035945568885194780) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192781) (lf 963883575726997582) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314385) (lf 17181728988) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429659287) (lf 131950321729564) (lf 990896382766727206) (lf 14429659287)) (node (lf 34638307680279) (lf 11677761582) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008925627905540248) (lf 1022431474018287628) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466033208) (lf 990895281510252556) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403111055) (lf 15033171975) (lf 7969930296323065118788) (lf 10403111055)) (node (lf 12819325103) (lf 123151745450038) (lf 12819325103) (lf 12819325103)) (node (lf 141302345474209) (lf 1022425977399590938) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195149) (lf 6789077440436839301140) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 3178821) (lf 990896381692985366) (lf 1187975)) (node (lf 12550774955) (lf 113254932594716) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921925) (lf 126458199326806) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389533805) (lf 855787289937690684) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 3285391) (lf 7969876233336327274528) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 138546787581980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1135030259721961556) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 6493920523659648335884) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 95666437783598) (lf 8560136023695180660784) (lf 12416393367)) (node (lf 12416516248) (lf 12482723892) (lf 12416516248) (lf 12416516248)) (node (lf 139103053766861) (lf 1022431474152505358) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719037) (lf 990873291411587086) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1297089471455658008) (lf 963882479503720524) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 55531042054213) (lf 119859250413626) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 1022431475360464928) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 7674566191972782178324) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 6936804515414115024916) (lf 155659)) (node (lf 92370051022980) (lf 117655797940229) (lf 92370051022980) (lf 92370051022980)) (node (lf 7896134315035445444742) (lf 102262635135034) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 140752723410980) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3342673) (lf 990893083426488346) (lf 10403029131)) (node (lf 90673421238059478307602444) (lf 15435874332) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 983140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927759) (lf 1022435875420307518) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 3375485) (lf 1153018272636338212) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 119858310889516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104419557713788998) (lf 123153356193888) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131093) (lf 6125039685380314759180) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698111115) (lf 1089590) (lf 990895284463042616) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 131948912214068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114554575) (lf 1022435872601735188) (lf 17114554575) (lf 17114554575)) (node (lf 17249067199) (lf 1153011674090078222) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1335443) (lf 3260721) (lf 1153029266679037972) (lf 1335443)) (node (lf 1035923583015338118) (lf 139646903238776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 119860458373196) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110232232) (lf 846773495223779376) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 95117487743115) (lf 3293529) (lf 1153049058291286042) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 117653516222492) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 112156897607756) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695761) (lf 120960238510160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980840616371656237060) (lf 8925904924) (lf 6936768496512700645414) (lf 83418980840616371656237060)) (node (lf 33538661834773) (lf 11677384750) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882133) (lf 1022401787203895308) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 990883186882166796) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478020865789331144716) (lf 13825515598) (lf 1153025970828460092) (lf 10478020865789331144716)) (node (lf 139100906021037) (lf 688182) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 124809334931478) (lf 15101304993) (lf 15101304993)) (node (lf 3326211) (lf 990896381156114446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 581639) (lf 3359035) (lf 6936723451720333836310) (lf 581639)) (node (lf 11879653541) (lf 112155286732828) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 14362001492) (lf 6107521035) (lf 6107521035)) (node (lf 1941707) (lf 1022424879901212728) (lf 1941707) (lf 1941707))) (node (node (lf 7600842263877932630150) (lf 3424613) (lf 990893083829141536) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 1035951066443415580) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 963883578008715342) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445818464107210014928) (lf 5903597691702104670220) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1677910037) (lf 138547391594524) (lf 6936804530807277813808) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 139649654702126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159866572952) (lf 140752723214348) (lf 123159866572952) (lf 123159866572952)) (node (lf 1007675) (lf 990900779068473356) (lf 1007675) (lf 1007675))) (node (node (lf 1269903) (lf 15436128358) (lf 140752253927494) (lf 1269903)) (node (lf 139650796044462) (lf 117655797940278) (lf 139650796044462) (lf 139650796044462)) (node (lf 141302345375905) (lf 1044959918455324698) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162383) (lf 5903651739295679725588) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187973) (lf 3293509) (lf 990910675344359446) (lf 1187973)) (node (lf 11745452171) (lf 8053506076) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 139652339056726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 1022425979681292348) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 3457393) (lf 8560181050895361425440) (lf 10805715085)) (node (lf 26941189365801) (lf 94563637559340) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107619411) (lf 8053882964) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 7231790286609372577804) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 1144009971790233646) (lf 7674728336952530599984) (lf 14563877013)) (node (lf 12416516248) (lf 13690830900) (lf 12416516248) (lf 12416516248)) (node (lf 1135030266232520908) (lf 140752723230734) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139104127525053) (lf 1153003977508569102) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1335331) (lf 117656804573268) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 131953878499386) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 124809335013408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 1153009475469443092) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 7969822183543728963604) (lf 548899)) (node (lf 30239724216359) (lf 1035951066443415559) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 9371909862027747311674) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 1022420480646676518) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3473749) (lf 7969840201240773361690) (lf 11476787339)) (node (lf 95119232770189) (lf 17046683676) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 15436021862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449731119) (lf 1022431477776384068) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 3473789) (lf 990893084097576996) (lf 12013756563)) (node (lf 1466419) (lf 131952938975276) (lf 1466419) (lf 1466419)) (node (lf 14564384967) (lf 1135033558256894052) (lf 14564384967) (lf 14564384967)) (node (lf 8389566517) (lf 7010483400919983849484) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983751221386) (lf 117656670355510) (lf 1153025970560024632) (lf 981886983751221386)) (node (lf 1548349) (lf 1144037459110920244) (lf 1548349) (lf 1548349)) (node (lf 1761487) (lf 140752723279892) (lf 1761487) (lf 1761487)) (node (lf 141304359002337) (lf 7674638246268285353998) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1089541) (lf 3424565) (lf 990910675210141716) (lf 1089541)) (node (lf 3825541159) (lf 94563637493788) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 13691191372) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 1022435874480783408) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 3440987) (lf 1153011675298037792) (lf 918813498284261508)) (node (lf 26941189349415) (lf 126450682986524) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893165199) (lf 8486466156383682871372) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510795824) (lf 120960775381080) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10201768068) (lf 1105948) (lf 7010591501604692099110) (lf 10201768068)) (node (lf 33538661720085) (lf 8264979110216524578862) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769429) (lf 1022413881831981068) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783959) (lf 1153018271025725452) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819112091) (lf 1106004) (lf 7969930291925018607676) (lf 12819112091)) (node (lf 138551150198956) (lf 819254) (lf 138551150198956) (lf 138551150198956)) (node (lf 17248821457) (lf 1022407285701640218) (lf 17248821457) (lf 17248821457)) (node (lf 3383707) (lf 1153030365788028942) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3506491) (lf 1153018271696814102) (lf 1630343)) (node (lf 15637815465) (lf 123151745187868) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 15435874388) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 1022435875017654328) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 3424615) (lf 7305757417884556427296) (lf 3288473615)) (node (lf 131403519221903) (lf 131948912345116) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595473) (lf 1008923970718318676) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464106941382832) (lf 6936615359831718608908) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214797333) (lf 1080958476085460999) (lf 8560118009296671146032) (lf 2214797333)) (node (lf 66524279136297) (lf 102258474139700) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558312547386998810) (lf 1022405085873045518) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2056379) (lf 990910674673270796) (lf 2056379) (lf 2056379))) (node (node (lf 1564823) (lf 1089656) (lf 1153049061915164752) (lf 1564823)) (node (lf 13356277955) (lf 131948912345142) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1022413883174158368) (lf 843875) (lf 843875)) (node (lf 3293455) (lf 990876590349172756) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253521) (lf 3227975) (lf 6789122479731647971354) (lf 1253521)) (node (lf 26941055131685) (lf 1008908577555300380) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 131956025983066) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 1022435875286089788) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 3424627) (lf 1153035864554209312) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 1008900880973873196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 138546787582036) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 8559955859918876213260) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576596) (lf 425991) (lf 1153030368069730352) (lf 7969822190145161576596)) (node (lf 94905178124558541550665770) (lf 14630469684) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101288655) (lf 1022405086275698708) (lf 15101288655) (lf 15101288655)) (node (lf 9445872513899808129212) (lf 990876589946519566) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013838499) (lf 8926298196) (lf 12013838499) (lf 12013838499)) (node (lf 112163408068740) (lf 7600977394952135344186) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777095) (lf 1022408385884373028) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244315) (lf 7674584206371291693076) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 7674692292762348781588) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 126452763508836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 9298167921729048674362) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 1022431475763118118) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 990896381961420826) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 1035940071326973980) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920480632667160590) (lf 138554572243056) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194287) (lf 140752723673156) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004465171) (lf 3408255) (lf 7674692301558441803812) (lf 29139004465171)) (node (lf 3557187603) (lf 918828890037256236) (lf 3557187603) (lf 3557187603)) (node (lf 14430134471) (lf 1135033558257041510) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 8560009903114404757516) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 131950321729590) (lf 1153035866164822072) (lf 15944730714125)) (node (lf 33539064438813) (lf 1080990361923141684) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1022408384944848918) (lf 1843297) (lf 1843297)) (node (lf 141304291885296) (lf 990893082621181966) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 565253) (lf 3359031) (lf 1153049057888632852) (lf 565253)) (node (lf 7046766629) (lf 94566053412892) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 117661569302606) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 140752723509296) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 3318163) (lf 1153012774809681952) (lf 1171471)) (node (lf 61026184060967) (lf 139646433132572) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434573) (lf 112158239916108) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 140752723837016) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546404981246148614) (lf 119855693643804) (lf 7010609516003201613862) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 11677630510) (lf 31339772796951) (lf 31339772796951)) (node (lf 103972048106303450790821912) (lf 1022420478901846028) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66528306077753) (lf 1153022669072302092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319063) (lf 14630821978) (lf 1153049060572987452) (lf 1319063)) (node (lf 69823216705591) (lf 16912449590) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345474265) (lf 846761398985261082) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260681) (lf 1153040261392826382) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3309885) (lf 7010609507207108591638) (lf 598033)) (node (lf 3959791659) (lf 8053489692) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 17046683732) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 120958628094008) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 3342697) (lf 8560136014899087638560) (lf 5435957261)) (node (lf 131403384938639) (lf 126451891093532) (lf 131403384938639) (lf 131403384938639)) (node (lf 8265082710607389065360) (lf 1135024762163740756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958547) (lf 1152999579327774732) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 11677319173) (lf 7305757426680649449520) (lf 5972959257)) (node (lf 11511308765289750364184) (lf 123151745204276) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 121510733373595) (lf 1022418280012775438) (lf 121510733373595) (lf 121510733373595)) (node (lf 1711436586065756220) (lf 6051198666989325418510) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 53328528777241) (lf 16912449543) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 112162668904506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 1022420480244023328) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 6789122476433113088020) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646745) (lf 3375437) (lf 1153009475872096282) (lf 1646745)) (node (lf 33538393350157) (lf 1144016568389681180) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301381) (lf 15033204832) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484301) (lf 1044959920737026108) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 3375481) (lf 140752253616160) (lf 1812111379)) (node (lf 97318524526737) (lf 8043618180232095678508) (lf 97318524526737) (lf 97318524526737)) (node (lf 48933972254741) (lf 117655798054998) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 1153003977374351372) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 119855693643828) (lf 990910677089189936) (lf 50031738724379)) (node (lf 94905178124557991190806554) (lf 16107044916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603735) (lf 828743701940862996) (lf 17114603735) (lf 17114603735)) (node (lf 14093884496544902529086) (lf 6936696425724523053070) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 8053751815) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 7896134307331279798330) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 1022420480512458788) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178785) (lf 7010510426915794632724) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 7969786154746709934100) (lf 90119)) (node (lf 88255274414894044227608580) (lf 117656804687958) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023060679) (lf 9371873833230728282170) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 120957285720100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 3178833) (lf 990888685379911706) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 14630469660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 139653010145376) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 1022424880303865918) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 3539321) (lf 7231916400593078714404) (lf 10134659219)) (node (lf 132503030833297) (lf 113261241024556) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1035947769116541018) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 7674539165976971395084) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 138547391594548) (lf 7010609525898806263864) (lf 12550627475)) (node (lf 105015911276715) (lf 1080977167783411764) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698602703) (lf 1022424877485293588) (lf 14698602703) (lf 14698602703)) (node (lf 141304358953151) (lf 1153009475066789902) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1204363) (lf 3178801) (lf 990896381558767636) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1080990361923141637) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 113263388508236) (lf 5973352521) (lf 5973352521)) (node (lf 131957033582760) (lf 1022418282294476848) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 81000833945388945089052676) (lf 3211609) (lf 990910675612794906) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 1035941170838618140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 8855365009061525962828) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 140752723689542) (lf 17114718383) (lf 17114718383))) (node (node (lf 83417800140907063963435012) (lf 8925921287) (lf 1153040262869221412) (lf 83417800140907063963435012)) (node (lf 33538930286643) (lf 95663149187118) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076770979996205891734) (lf 1022395190134030348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 7231862344203410636812) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477261) (lf 927843783054671879) (lf 7969849227131725791292) (lf 33537319477261)) (node (lf 68723570810909) (lf 102262634922038) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305049) (lf 1022425977131155478) (lf 15101305049) (lf 15101305049)) (node (lf 3162371) (lf 990895281644470286) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122887) (lf 3227961) (lf 7969714098252183502870) (lf 122887)) (node (lf 11879653543) (lf 3624304668) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 13825409102) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 855785090914435128) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961593105863934074886) (lf 3514795) (lf 1153018272367902752) (lf 9961593105863934074886)) (node (lf 105015240155307) (lf 117655797940252) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553310987325458780586000) (lf 8043744299713359953998) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419314353) (lf 17181925596) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14429642899) (lf 8926461980) (lf 1153025969352065062) (lf 14429642899)) (node (lf 34638307581975) (lf 131953073193006) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687640) (lf 1022435872064864268) (lf 123159866687640) (lf 123159866687640)) (node (lf 1024123) (lf 8560136003903971360780) (lf 1024123) (lf 1024123))) (node (node (lf 12819062935) (lf 15033491552) (lf 8560226106682844512324) (lf 12819062935)) (node (lf 140200551866543) (lf 6711574582) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345441489) (lf 1022431474957811738) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244301) (lf 6936651393026784149524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 3195205) (lf 1153030366324899862) (lf 1253511)) (node (lf 11611234443) (lf 117653515976732) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 131955757547606) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 882808887701962812) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 3375473) (lf 8560172043696106668064) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 139646433427484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1144037459110920276) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 6789068428839538032652) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 981880385204600878) (lf 1153024870511509552) (lf 14563877015)) (node (lf 1515688) (lf 927843783054671924) (lf 1515688) (lf 1515688)) (node (lf 139103322218701) (lf 1022435872199081998) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224653501) (lf 1153002877996924942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1297089471455625232) (lf 1080976069681348684) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55531042086981) (lf 123157785346106) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 972865487086747680) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 7969714097152671875092) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3309861) (lf 7010591491709087449108) (lf 286731)) (node (lf 94569074278532) (lf 117655797940231) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 1144016568389894202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 1022413883576811558) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 3375445) (lf 1153022670011826202) (lf 11476770955)) (node (lf 97318390292645) (lf 16107044892) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 16912449636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 124809335259198) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 3391869) (lf 7231952429390097743908) (lf 10403111059)) (node (lf 1080961229026328720) (lf 123156845821996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419557713788950) (lf 8855473106447699329120) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131061) (lf 6493974566855176880140) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698373275) (lf 112159112134710) (lf 8560136028093227171896) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 8053751860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794255) (lf 120956211978260) (lf 1794255) (lf 1794255)) (node (lf 17114783935) (lf 6936723447322287325198) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1597587) (lf 3309873) (lf 1153030366190682132) (lf 1597587)) (node (lf 1384489) (lf 94561490010140) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 123158993305676) (lf 14027399367) (lf 14027399367)) (node (lf 131957033337000) (lf 1130506872374657072) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 112711552835723) (lf 3342681) (lf 6789140497428692369440) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 119852807913500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 1035940071327039564) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 124809335406672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83572884127876) (lf 3489890311) (lf 8560081975002093977638) (lf 83572884127876)) (node (lf 33538930286629) (lf 1008901980485500974) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348809) (lf 1022405085738827788) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798647) (lf 6936768482219049484300) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478020867438799912972) (lf 688133) (lf 8560172059089269456956) (lf 10478020867438799912972)) (node (lf 12685099180) (lf 14362001462) (lf 12685099180) (lf 12685099180)) (node (lf 15101272273) (lf 1044959918186889238) (lf 15101272273) (lf 15101272273)) (node (lf 3416479) (lf 1153025967741452302) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171591) (lf 3391803) (lf 7305658333195195957270) (lf 1171591)) (node (lf 12416524453) (lf 113254932578332) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 14630469716) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 1022425979412856888) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 3457381) (lf 1153022670414479392) (lf 1187857)) (node (lf 131403519221927) (lf 123153356161052) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573325) (lf 113257751543886) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445818464107210014896) (lf 6051171644292049518604) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214797335) (lf 783720902088310828) (lf 7010591507102250238000) (lf 2214797335)) (node (lf 1515577) (lf 9371954891426951331886) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1022398488803180558) (lf 1794139) (lf 1794139)) (node (lf 2072827) (lf 1153030365653811212) (lf 2072827) (lf 2072827))) (node (node (lf 1564827) (lf 16107217008) (lf 8560262142076933308496) (lf 1564827)) (node (lf 1597507) (lf 1008926169741606966) (lf 1597507) (lf 1597507)) (node (lf 9445746396616225063072) (lf 140752723329050) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211535) (lf 6789095454835348815892) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253509) (lf 3342661) (lf 140752253534230) (lf 1253509)) (node (lf 12550758563) (lf 139646432886812) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 123159932829786) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 936852083230507068) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 3482023) (lf 7969930276531855818784) (lf 11879456909)) (node (lf 62125695688749) (lf 1144008871808237612) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 1080990361923141716) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 7674512144379207122956) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 8925921332) (lf 990899681972748336) (lf 12416458905)) (node (lf 12416516248) (lf 13825065012) (lf 12416516248) (lf 12416516248)) (node (lf 138553297944780) (lf 140754333843470) (lf 138553297944780) (lf 138553297944780)) (node (lf 9445872513900345131228) (lf 6125012664882062114830) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2617548835) (lf 119855693643860) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 12483231802) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798918) (lf 1044959918857977888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 6493992585651732906004) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 990893083023835156) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 1080987063388209157) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 981886980059775034) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1022421580158320678) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624270987) (lf 3490133) (lf 990895282449776666) (lf 13624270987)) (node (lf 103915460059277) (lf 112155823800348) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 138553901154406) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1022435875822960708) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 3506557) (lf 8560118002699601379364) (lf 14161240211)) (node (lf 3691421747) (lf 11543707692) (lf 3691421747) (lf 3691421747)) (node (lf 16577667287) (lf 1135039055815114852) (lf 16577667287) (lf 16577667287)) (node (lf 7852564565) (lf 7305631306099873546252) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236565) (lf 119855693643830) (lf 990899682509619256) (lf 18143888236565)) (node (lf 33539064504365) (lf 126450683117620) (lf 33539064504365) (lf 33539064504365)) (node (lf 2089175) (lf 1022401787874983958) (lf 2089175) (lf 2089175)) (node (lf 141304358904033) (lf 1153018271159943182) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 106501) (lf 3473717) (lf 8560262109091584475156) (lf 106501)) (node (lf 7046766631) (lf 1008900880973791260) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 138552156323916) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 124809335144496) (lf 892971) (lf 892971))) (node (node (lf 7527046280383705464964) (lf 3473755) (lf 6789149504627947126816) (lf 7527046280383705464964)) (node (lf 26941189349391) (lf 131948912214044) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781587041621250719886) (lf 963882478497087564) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419363561) (lf 124809335472216) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237015) (lf 112159112134684) (lf 990893084231794726) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 837765196256067630) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426865689) (lf 828739303894351884) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 6936804511016068513804) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319067) (lf 14362386518) (lf 1153035866433257532) (lf 1319067)) (node (lf 16912982188) (lf 15435874358) (lf 16912982188) (lf 16912982188)) (node (lf 15101206689) (lf 1022408385213284378) (lf 15101206689) (lf 15101206689)) (node (lf 3178761) (lf 990906276760911886) (lf 3178761) (lf 3178761)))) (node (node (node (lf 139271) (lf 3522875) (lf 6936804516513626652694) (lf 139271)) (node (lf 15637881001) (lf 6711312412) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 16107044948) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 972878682836893752) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 3457383) (lf 7674692299359418548256) (lf 5435957263)) (node (lf 105015105904807) (lf 8053882908) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178579145) (lf 117654455763028) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818463007429755056) (lf 7010402336126691033100) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3825410069) (lf 94566926450732) (lf 1153022671488221232) (lf 3825410069)) (node (lf 66524279136281) (lf 442420) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388194831515674) (lf 1022407284896333838) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072701) (lf 1044956069225103372) (lf 2072701) (lf 2072701))) (node (node (lf 1564815) (lf 1106040) (lf 1044956074325377112) (lf 1564815)) (node (lf 13624713411) (lf 126451891093558) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 1130500274231050272) (lf 811075) (lf 811075)) (node (lf 3326223) (lf 1153006176934510612) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384593) (lf 3260743) (lf 6936696432321592819738) (lf 1384593)) (node (lf 26941055131661) (lf 102261292744732) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 14630715482) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 120958896332860) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202705) (lf 3506547) (lf 990910676015448096) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 102266124582956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369477) (lf 8486484176279750525014) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 1153002877862707212) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 112159112134708) (lf 990906279042613296) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 15033172020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114603739) (lf 1022407285298987028) (lf 17114603739) (lf 17114603739)) (node (lf 9335178535360133824700) (lf 6051252710184853962766) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11476983971) (lf 6711574535) (lf 11476983971) (lf 11476983971)) (node (lf 112163609419908) (lf 8043699252721969889338) (lf 112163609419908) (lf 112163609419908)) (node (lf 131407277777063) (lf 1022413883442593828) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277083) (lf 7969732111551181389844) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 7969840197942238478356) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 126452897726564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 9371954898024021098554) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 1022435873809694758) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3424599) (lf 7969876230037792391194) (lf 1155085)) (node (lf 103915728511117) (lf 1080976068271767580) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 139654083887216) (lf 14027448523) (lf 14027448523)) (node (lf 17114718439) (lf 1022431477910601798) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190509587) (lf 3441023) (lf 7969840206738331500580) (lf 46731190509587)) (node (lf 3959873587) (lf 9298167914032467279916) (lf 3959873587) (lf 3959873587)) (node (lf 14430134423) (lf 1135039055815180400) (lf 14430134423) (lf 14430134423)) (node (lf 8523817079) (lf 1153009474932572172) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025429) (lf 138547391594550) (lf 990910677626060856) (lf 33537051025429)) (node (lf 68723570860077) (lf 126451891093556) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287299617) (lf 1022418280549646358) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304291885280) (lf 1153022669206519822) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1155205) (lf 3408183) (lf 990876590483390486) (lf 1155205)) (node (lf 3825606697) (lf 1135001672419213340) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 119860592590926) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 140749300523056) (lf 909355) (lf 909355))) (node (node (lf 43433863553039) (lf 3375457) (lf 6789194540624220913696) (lf 43433863553039)) (node (lf 34637904994319) (lf 981902372551442460) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 8855473095452583051340) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347153) (lf 140751984877656) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10256777044238889312262) (lf 6711115783) (lf 7674692302657953431590) (lf 10256777044238889312262)) (node (lf 34638441930791) (lf 117659421818926) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 1022421578413490188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 7010609501709550452748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819112079) (lf 14630469639) (lf 990906279982137406) (lf 12819112079)) (node (lf 69823216705583) (lf 17046683702) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 1022420479841370138) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 140752253468686) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598041) (lf 3309887) (lf 7674692293861860409366) (lf 598041)) (node (lf 3959808043) (lf 138546787024924) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 119861129461846) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 1044959920468590648) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288604689) (lf 3359083) (lf 1153024869437767712) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 1135033558256893980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855378520966094717072) (lf 1008926169741606996) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 11678031918) (lf 7674692308155511570480) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 6711328820) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224362949183415074970) (lf 846754801915494414) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1711436586065690684) (lf 6124985643284297842702) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 53328528777233) (lf 17046741118) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 1022421579755667488) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 6936696429023057936404) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646761) (lf 3440973) (lf 6936714446720102334490) (lf 1646761)) (node (lf 59926672416781) (lf 13690830876) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 126458870415456) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484269) (lf 140750105632828) (lf 16980484269) (lf 16980484269))) (node (node (lf 3422724115) (lf 3408249) (lf 1153049058693939232) (lf 3422724115)) (node (lf 132503030849709) (lf 8264979109117012951084) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486623812) (lf 8855473100950141190230) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859795) (lf 5903651734897633214476) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707979) (lf 8926298164) (lf 1153040263674527792) (lf 50031738707979)) (node (lf 105016045559979) (lf 983092) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843415) (lf 1022418280415428628) (lf 1843415) (lf 1843415)) (node (lf 1720444884832141374) (lf 7231844330904412749838) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 55528894341157) (lf 138547391594580) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 8043708259921224646714) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 1022424878559035428) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211553) (lf 1153012774004375572) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p37100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fc2d0530f91de233a2f7c68b0bdd1eee47d87bb00c5201644681e310c22012265c4cb25c34b8403152e580c64b94100530d919a240c489530b82ca0202984c2cb044d22a60f388a90a7d4c1e45287e592121f92479c91111e61baa4f5c4990a1627aa982d30515ee0e6c5755305873e0e945b2530380c61eec47d882b05ed4c060f192f3a5e61fa297fc34705722cb2453c8a70fb7242c3ed52fda5de1ee297dc80103d14be617b80c10fab20bc45e87d4a49b03ec09d47c5a49a1f12420c903108123d648188f50dd520ce4888832a5ef1ff43e6c9090f994bd60f188a991524bce47d8800a5e3235c42948a18e5a143445085eea5df242c3e252ed81ea0202975c7c512161f9a974c88f0a014b9e031820325cb20243dc52e38eaa0ec22a0c5410f7b018c3de88aaa5c31eec47d888aa5bf05cc1b252dd809e0ba2405c8fb10154b6e0758080917305cc04047838e5213b42a988b9118e215449183790c7e1e0a96cc2ff25af1a7417252d582a2057c28752d3a3c61c4c31a8758a5a30c8c190927ea51f1d44353928ea59f215c43188baa59b1d44399869f0f214b2e3a683bd11894b262d2920ba41622c244fc903113d4b1e07b8080a58b218c42b48d791de235a92ec74d077a4972961c4ed0aa14b0603f8312a57f1d543b886f3071517ce2ea85f2a57b1c9c345877aa577196437f855ea57319d40519206a56f189c95ac25306dd4ace05183e708e14ac626884b6a55f113c24552ad8cee1e8a3f8c9090fe14aae40192a98f7a018a423c8fb108d212e45e884aa54f13b428752a58bf618aa3dac7b50ef5497e343877a9233238c323490f8cf6116422d47af8f5e243a3dac74b123224743da87af121a22cc92f86350ebd49ae3a584470ce249aa951c26b0cbd4a8648d88b08f031d243c0529f8eaa09c40c98390a53b1a443c052018eaa4802462c72b0efd1ece3d988c4a5271a1c395877a8a8f14ac28745438ce64a4c3bd430f8a8601f42a3430b861e01dc185529b8cf60eda3bec6930e921cac1e0877c88b71a6c32f445788b6115c01952998e921c9c345877ca52f09543155295889e49ba949d2590ebd4a463c98790a51f0f1c3c8528d8bb6177c11348df8f6a237c32347618ec24a2e323890d1236237a944c67b21ce0aa417f8226a50f1ecc45c52858e924a0c3ac91fb921a1ed4458891923f54a0e22486910e921b6436e877b24121542940c911116549fe22a84510065482690488b2a4fb0eb433f82a8a4f70b2c18848d591aa247a93cc5dd0bbe00ca93bc7290ef522064778880a4eb159c33e8774a4e719a425e8445014611ba938c6b3121e2444474526f8d024912936c4470e9249ae48e87af116624643da890d0eb21b742a852698d0e499e3a4877ca4cb032c13583c505c9498e13582e4a4b3496448c48d592062352930c25f05850da61b486468be70ff42f948a191ae23bc4505203a4061e0a902c17d2409497e3a585510dba1d7292ec31f06e90ade31b86450d6a0adc24d477b8e921dea43ec55108de22c448d887ca4b722c492cc91b121920964778824a4af089435182288f7b23943de45f787aa103a167c0530bee0b3c1135255808609140f8820ca4a703cc0f5525180a6091c1658224816700fc14f80b2a49f1f6c926c90b0ffd43e606c81e0821b04340858704826b010409a50f38a26145c38250efa1e643e421490eea1e710ac21390f2a1d3107421390e8a49701040b58080a46717ec2199232841707c410550ed80aa0f64227840ca1cf091c12282a8a1c7438c876841921cd438e20f842521c512be25783d908194926216842f0915477625791dca48f090411e90bf053642ba922c75504ca197a921c173087e48ea920c6a1089e197a91fc011000213f41f4523d807e0a9424280b6a467014c919523b80a609240405239847e0d6a097c10902d604ba91bc2610d0248d6229865ea46708a401884108a3b148428e8704a46310bc25184e0a45f01542198080a1ff43fc35790f4a45b0a7c189522b821204ba914d227016a1a041545227807e02ca414c8291013242c404522380a6488a912c24500a607c4114522185964882911c229003a0202910c053048e08aa90fc011000e000403183ff0f6e21c64848870a43b1ed44868760a4371d1c42688550f6a1ecc48688b90aa6155436e86350ec11ec60ff83a30f61486621e8080a42f485c3b0890d0f6a213447883750c861baa90bc6330c6e1bac1ba921591ea240c428487f820e04ca3d8c3e70e2e028c2e985e9119a1ec440f887f23de1914238521380ea1512908c4e70a561432907c91b109948368fb85a0a417246c45f52098f5e2472903c4bb088a11ba427c749109e21543d787b3123a22e43bd863d0aa947be33a91eea40b1d241df869304be1e04901d1f306f147ae2e987190cde47aa900c38d071e1bcc3278776a3ff1fa447d87d0a3fb1d4c229855ea3f71d2434884490ef61b842a851f98e9e19f422987770de2157a8fbd1df117d47d638a8673074a1d6a8f9c91d23e3244442751ef81460a2a8f6c31906e947ae0ff85e8a3d312ec2d051e78e9222c445987b50f5e243448e87590c621dea470c647123a0da648888e086cf0da403d8366a3cb0c7c1bd51e38e9613a42a851e187aa10b41f951df923624628eec3d90829189e03a807b06251896312807f0c4d) (ReplayFast.packedGroup 6 0x1d829bfc1730a994df6385860d0e854dee17282e704d208a29bcc50d113e22d29bbc82f0f714dd60b58130a6e709ac1c5537181be4c0a9b7c60d251319b494452fda5fa48b29b6c91d250248b29b5d25b0eb54da6339875aa3cb4a043d791e4a6cf1ea43e75365827a4d8e3f287aca6c319f43b7535f8ce21d629aec67126a64d6e92d8758a6b3221445b53578a6a16829aac7b30b414d4e2769341888e154224dc88509351d863a3825f07421d8298ac24d04214c262248550a5fb13fc97cc86f11694b4e38685350e814b0e3dc882f05f14a460738080a5130f9c2f2526d8a621d02316c2550c59493612d88eca48f0f54208523f8a5a1d02916c44723c548a606a92f8a42f00dc97e42b78d2a0ada43ec74b10f947b63a392169143175445045438e8e150a3c1c74d0f0547963a392d29e0b014c944420b8086082a48dc03f24512466332926c9223090c923449f88ea127a485c5d5268124263aa931490a7069442949038e9a47b2480c049249917be2ea85ee91f7014c98448f98e923c1247bc74b258523c60b2836491df1d4494848c58e922312472c423247d234e077922c86f31d341bc45e58ba61792093c039024d080e01d8202840b00ec1024201807608021f5c03d07d50fa601e83e887db00f41f640a9806e02a2052c0370149029e01b80a6815700dc055413d809204f209dc049027504fe024813e8273012409c412b807204aa060c0470181031602380c48187011c06140c7808e031a10ec04b0439087e025821e8437012c10d412d807204b21f7c03d07dd081e01d82068443012c1104129807204a2465c74d23c9100602684008807013420143ff809a0ffa202c04d08091dfe3a4877e8be317542f8489192222242463c91111951efe48d87be9137246c46948779236226a41ec91b10791eae47287aa90d72394435481991ca2062406c8e510191f2647287c8905b239441647d391ca1f4a43ac8e510ed21a647d8868902f23ec40b47e991f61fa23eec8fb0fb9218e47d88749077218c41d47fb90c61fea451c8c71145225e46388969107231c44148ed91de246246ec8ef11d9224e4818900906b240c41a486f9206224a430c86110dd236e43088dc915f2184457488d90c2223243dc86110f522f645e88da90bf22f442f485d917a2172417c8bd105d206e45e881a901f22f440747a992161ea2433c90b10cd216648588588fe7242c3f947a792121e9a409c90910251bae47c86ea8f8323dc37547bf91e21baa031c7c100c51ee63df80628f6f1ee403147ad8f6e018a00bc7ad002d1eae3d580168f531ea400b5203877e1a4c3a4817d04be480a42bc85710c6249493348b3922222cc2ab529d8e924a721bac74d06e90df63a6837c86ef1d341bb437b8e9a0dea3acc7470eb11d7e3a3875e8aab1d2c2aa45518e9615422a9c74b0aa5155e3a585568bcf174c2f345e98ba617a23d8c6750f61135633d84d4a6271d4498953118bb64c42998c67926614ca633c9328a5b3098496c42cf848e0b3a92bc05324ad02ce07780b28bef01542fb527d84ca49f2932c6a924c949d63a79274a6a31a4493b51dd80aa4772257c055095d04be020812ea467092c919522b808248aa91ec0f1247908960298224844f014c113422980a608a2116c0530459104602a8410882b015420a440f80aa103a206c0550819104e02a84128f231d443c8422b80a608aa1c9c7550725157e3a9855ea3f315948fc47738e9e1dca05cc03f017102d601f80b487bb17741ee4133808204ca066c04f0199181e2ed860690ff010443f414980a2052205bc03f016d02ee01f80ba8263010409846058bb61812301c5db0c0518062ed86008413010c104421180860842106c0430419083e021820e87e301141f843f5808a0fd21f9c04507e50fde02283f687171d541c5438d8eaa0e321c7c755071d0e463aa8390a3eb1d1c8fa47778e9e1dda3bac74f0ee91dc63a787708edf1d3c3b7402580860092466c67b11994aee3a992baa51b014c94651e1808a47823d3c7a7002d025e04b865ea69f32745a582ef16310f6e20885dd07b61c129a6c70502324d1a9a5c65b04e209bc38284f189e213cc0195349a1be46dc2cf91b8a68f196c32c809d24f14d16896914d0686414a9a1c02f004e118224fc49f0b5213729a0c68b0be14cfe33781ff050d4cf62ef865b041a0aaa26ac30709a93ebe7d782bb228d4cee84481991e694ce680c8197211d4cde0b881eaa66b065c0d18f08804b01a4012820ca66706dc2e753318d36134436944d58d361354369484d8e8e2132997c5d50d1e1cbc10c85f0a65b1c44335875b8e8e1d6a911d223039a0ba2410c8ef10414cae891902506664642994c03f008a136424a53278892478a992c19d1b651d763a3875ca3db097c8f653239fda4c8678f819d20f9487634d84d30da53c162768552910b23bc44248e390a63c4c0ce907690a7065c0d18f04909b48744264647892626aa232c66d0e32174c3a6825f06320dd44268853123623bc46488e30bca191c23484651a894c7e3a6825f07760dd298ec337119f233c4778836919b00fc02182ff04c20aaa40fc8cd1206207a98dc82510a5485690a86eaa63307fc6fe53178462388a98ac2c905a20e4a97ec06325fa02aa8e5c04523952536092894ca6271a643c853118d2e180a458c8b11236)) (q (ReplayFast.packedGroup 6 0x23f2a99c1cf072154c647e8744a3cf1ca427691e6aa5f4a1c4919350aa5b4e743bd46d789da496a36ac6d70c921b52a95c67909b21b3292dc75924b64c22905d20b26ad54a639185312a4f1d649c08740aa4b0c5c39887beaa4700b41124613847a184a44dc89b121954863dd92faaa3f18543a0551d865e179a920c5db248120ce41988feaa37499c31f837489f320d444988f5067213e43a248eb912623aaa8cc7370c0111b623684b90d99234698788b69107220c468551784a20842a8ac43907ed544e18b87beaa234c24a87d287122e1d7aa86c6870cce1314358550b84ba0dd2957c25706d923a626792ae918f231c4745463a8c6247aa84c6150bc9541e46388feaa0b477c3bd5503a3ee1deaa80c7130eb15286a5083f0a9ff0434a7654fd8582086aa7dc0d303c1044e19982008223044c0888704a97f113c35494be8faf21ec3eb54f981ae029c3e3886309320ffaa7bd4e10f5953d627e80fb025512563248655091d123624a864d091953ce244847b0cbd20160708805098d53c6190826f072153be20c83d1025252f41f454ed82d204c2a75c4230666534410094e9901e21b2a73c5ed043953960b294e384920daaa70c7e50271537e01b80dd0f59537606c8037009203ec3db87db29b1536e327865d0921239647280a6a9b3068c09454d781fa065c09454d58b7a16ec36954d390f61fbaa68c4fd07a20fa230bc7b9105e0bd2309c04b007607bc309821d1026201c3d686170405533e03d854aa9230214a4880c0a99b03dc27154cb8906138aa04c07b2811532609c80130435531e0b781eaa98b10cc20954c380f207aaa60c6490caa1242a5fc68127d952f643087e2a5cf05c42a546138076184c30592e6a9771f9448054b980fe01dc27054b781e60c44a5ac07b03d552ce0769336a4e3199493854b1883e1eeaa57c07f062152b6326865d055152ae23b84850cbd52a611d803b0092054495454a782b203ec285813ca94b045404683830329528e3ee87d0a9431514267840ca93f0454382549d81f604a2a4dc1f504195266016820ca92f091411254958a360522a49c5070a895246a4080a8a91f128ca46c5230819522e04680b4a913204c4035487901e1f82a42c34303de087aa41c0850186029ca40d2ef0f9d51fe130820890530174030820710520be2062c085018951f6081818302761fa43fa547b8a2a1032a3cc6df0dce51de93391f306e951d6047947381e202d2a38c24d041949c69388758a8df093c104546d829e515c08187d10fd204eaa35c1ef043e17ac3155469884e167c07084caa8cf2e0458c839717e1519606583cca8c7224c3a14d0d9a1a14ac67654618e2e1c643858b8ea8bf1c8c298850ca8bb4854481545b8f7e23f28f6c31f23d951660818138a187035406990c2a8af0224061545581c2035c7bd545389fa29427f9c039007a00ec7f9545180ea489aa27c4271d6151367508e1f0bda3ae2a25c80f0f71512603e807f06d9511603b9444a2fb43148be859f22ed511e9c0875ca88b01d41b6544380fa0db2923c42d248d5106449891ea87f07bc100543d85360822a1dcd93066a382aa1cc39d149550dea1b8397073228c2a1bcaf7074629c2a1ac76328670fcc245543185a203a4184542f874e28c2a16d259279d4ffe132942527fd50ae0998265284150a60b68134a84f09941c754258de60e42a11d2590ebd50861918390a83f106c961541d8a560494a0dc4e70a014a4694882e4a83303b405d54178fb61f9aa0ac0e50175504e3499266a7bb049419c45478a56139c2a3871b024a4f72a08c23d25514a3e1e3826b251e1be41c9540f8e121d729b4c71326d1503633693e8a8171f243ef540980ea0c42a03c44708e1500e9549402a80b1c7c3bf5403915614f2a00d34b07154ffe33f83ad0ee14ff633f8770a7f704940d646a180ea04c2205c6a10e6e102c30053f983fe1c642f353f7862e23d29fac5d311e94fce3498780a7e3098415653ef84c20b929f6c2610cbd4fae2748552a7d30f9c2f453e787061c129f2d2090aa9115e22b865ea7c7224448e53e1a6960e429efc6410aa14f7628093db912222729ecc08b00654f5e3398758971b1c543898b8c96a31a4c5a8478382fa1e0a9c5c71527154f56296850ea7a714b427f53d18e6e180a397c5d50e5e23d2926c6952499329e2248447194d4f3e1d387150eb9216e42d87dd024d4f363df890ca5574aac0f053cb8f761f429e4c07f278f01ec2a6454789ce151a9e2c65d05594f0e18f8376a437486c1bb53c181da123a9dfd25b0aa94ef60b7836ca70f139c9c353bb8fb61eda9dcc6a90cbd4ede27384fea76b09941c553b390de224c47a850106561d12970c4290486132697084c8a7631c7c38491e6a75f24743d78758a75b19ac3888758a757023c91353a589d24e928f3d1e70aa218d431e875924b21dea9d2c71323ca479c2a8891d27494ea646088bf0f5e477c3ac86310ef54e9e8ef8551274b18f43bd53a387f214329d0c60907f218029cfd2870aa54e7692c875aa73707d41045399912e245a9cbc3d508194e5645187c0a7071c2c276852d27054d862b3936090e721cc43383eaa727092c112539182d60d929c7c1f904494e369408550a7170e9c3ad538987d2218403153878a5a14329c2d2870f814e0e1f392fca7031ebc47f4761888a) (q (ReplayFast.packedGroup 6 0x22c6f68e371b9636b46b480df28d920a6a0f818d105201f403f843d06de565271ac027026120a6acc941f031a176c2ee827307e6566c29a8de91d2e00f4ace86252afa18ac12b824b04aa1aac702807b045e395470f8e35026a056c02580df1b1a4b0c19983e51051567629a8eb92b2256743658ebcab3b194433f959cab37507c0c6959b2b3e5684ad1873f0ca219fcac883050d9e1da41b38e5aab473b043b48ec8ab4301ec09a95990cfe507c99e865b0bb61bbc31286c52afa095c12a876f1b2a0aac5418b71090602d4952808d032e373aacfc07b026a06346c6959f1d7255f412b8e051caa0ccc5b8559f8ca219fc3049591060a567636787691d6d2ace55a860d1565566e2ee83f30bb6177c106862b2b363a5c7028eb90bc2314aacdc5db0c5614c4acd87692b0a0dbc0b2959719b23b22acdc5310bb618ac760873f1cb633641b781652b2d33662ed8cd90c1a335aaccc67f283e4cf40c685db0bbe285499b81eb00fa01ec0b18169041a18acac287692b2e3adc298853519b22e2466b860d2ac9565e37a86ff0bb6177429384a3081d507e0c685db0cfe507c50a95631f624cdc0f5807d00f618acacad5950ed25612acacec12b273adc39f8e5aab0b3b2475e873f1cc5507e0c6867f2b0a507cac985db0c4a564476455938ca2176c36686d3060a10fc315541fab0a063432885db0cfe09cc3b48ded283e3b04ac886d1053e3f04ac7d58f15195646ac685db19261834645558f8c1a2a2a56dc5db15b6183456a558d8bb6184430a8c88ab17176c2ef8228a83f176c31286c72afa10fc31586ab00f608bc12b824b0a96396c283815b283e38cc70e80df05f214644158da90fd20d0c09f541f81c2382471b8e212ada00ec025941f1d4556263578b7cab0f1e343d155859c2e1da4ac1cded2b033abc2cf8eb6aaff19142ab557d8bbe55ee128820caaf34be428055779d3a13f475e55759bc213f46f45573824a0f9c6c3557189da154aab7c5dd07e54cf6036807701e203dc99e556d8bb6177428a841092630aec30b492da5de0292495c92d12620202494c929125602020c6c18d152155a634784649c2f3af4759859f1be5370632885dd0d9a1b3c76482991c1a178474e8d8588fa34fe21a83f0831b55a43b485db031a189464a8c8d1936182c764418d8cfe0eb4ab487690319275e18282570d9d06361ca86f50ca2176c64a8c8d16fe2fbc38c874d063206344eb8ca30f2234fc42885970b2231a45dd8c7709da1cba69fc3b912060f2c5a449d796fe176c64a83950e4e1a2c4eb83b924ce24748f8890316920bfc2ed8c950e4e194432d86cf0da610f43158077049609441558483016a1374045858f05c655b24ebc5db192a194432d89d71a7e1b3c369843d0c56092c1708bbb1c2e2d2269fc29f05fe2d241df8ddf1b82066469f49d793aa19442ed8fb103d601f403d81690c561b3c5dd829f077a34fc6e0819d1b0906364eb818d194555b663b92031691275e37a8651039e1e420c6cbef0bb6325439389d513ae063463b92031692073c0e692d8aad30eb4377867f0ede28643c99569152155ae1a18d98aad30e545dd86590dfe176c64a8ca317de0ef494c891d23e24f0c0bb817d0abe31da7dac0411f69559e2ed862519e633b45c78cf10c1655967058d930666397aab1c06d00de07aaab0c5db15c32b5c570860b15b928662ed8625192a323450c8c9aaabf05ac09a555d8bb62adc55a860b1565556e2ed8a5b14b2182c52b5559886a03c424084e2aaaf35240d18d90aaab37e42f08e4c9f8337b46a481a303323644aa08dca9433182c7604a159f8205bc03681ea9427176c5098a150c162862a65c0f12995554e3dd94e4a6ef4ddc1794e17877e086470b554781e213720c6c18d031249e2a4ac24f04194a966ec8dd1066635d27e0cfb1298d3ef617f86ce9f6b042404692789f6301dc07980ed26793e3603b81ea9adf22ec9628376944b11242aa4a1b887a1b24507c0f709c12816343871f24cd17f621985fc822301240888f6c8f7b1ef429d49fd8f72212c91c49f78c92193c17245ff82ce52522fec24b254904460268fb50a4604420b0c86b11550446088804b1f2201347da92331f8217fc7de816100fa01fc0a4802d020e17f411441618bfe3ef40268fb500963e449198fc113ee05240b081651ece3e7c39f89fd141e13f42958fb11436160c9cb49f7822201347da802f005a041c20885fd9ece01347da804b1f2217f437691e12a8e3ec47c684fd0bc227da2ffc04d1f6a059c21885488223012c7c8804d1f6a35bc6b68a0502ce146c2188149005e04442ff8410940b281402685231f6928167de804b1f2201347da8a050bf617fc5128fc0a9cb20040f34a259ada35bc088804b1f2201347da94e51f3e1cfc4fe814900fa05847b384fd1f620f541f94a059f7a012c7c8804d1f6a491c7d8922524663e347e085e113ee28142968a24aaa30924114554f820e05840a4554d81de489aaa4d549057e0b048965549aa920ae4aa5c1cd1f2555260e68f8ea8bf13b4a2f5547841a49541288602aa8b0c84137838aaa87181c9c98600a0ff41fc792819d1fe155060b6922aaa131c2ca84553f81de03dc24753c181ea4f02a9ec0ed0921540e29a871f2a06168aa9dc6c30d7a197aa9cc0f3266d54de12b93bcaa6b1cac9335505aa0a) (ReplayFast.packedGroup 6 0x1aac4e286d11bca18ac0718433258601346f149c58d8a120c6f7873f138957366ec8de90bb618946f795cd0e7e120c4e2c9c5186a0f9c64655d18b8a05a4ae7c0ed03d557362ed86251bb237a46ea8def1bca1abc39f8c9aab9701ec09a55758cfe196c0c682a906ce1bbc3b887770bbe083403b807b0b5607ac6ec8ddd1aea55d41988b70ab931704a6555c79ce2167c73a55c5890602d2acdc5db2b362972ae1c23d046e37d2a25d44b040d570601e803b1bfd56fe21484251d294b960f792e4ab1f563c0d2819b1ae5563e6c181971b7d514e2ed958f152143be2ee83f49ae335c43db4d7b81b203846a24d718fb604b267dc5db1bba37bc6978d751bca37840d4846b15422a7654e860d15352e2624383f488cb1bd437f8527171235ec6c48d931ae2361c6c68d770a1617842328cfd0c2233ea6bdc6ff0dea149c6bd8e7d1cda368c7348e750a1613f466cccd919b535ee0d295611d363ae4a1d945297131bfc37a85271bba35d46f18dd11b3255d46f4850b066a2e22567c039007a361a560d561061e383c5588ac1159e14b475c4d0f944e34f40d18d82944f0694877482b9426176cada95b3009620ac6c48d931af617b420d95610d5e289c687885d83ba5652415c04b01c200e40aa882b2ac210a40d28e2b0d5e4b0a415c15500720384752882b083621743dc55bd82d64ad2addceb10b3e3ae2ad9ce151c4656cc6bc55b981160332adbc5ab0ad156c68738228a1df069c6944e0fab5e56d42cf8e752b663ae250bd0ef2b6a10a42138eb892631abc4984a13942638e41198e229427090411b8e0e905756c473e42f981c236346c98d7b05f2057450986af1056285c3dd556d886255b217cc0e11b2635ec35782f8ab6b39c47588d8b2b670694ab055b1834a0eaaad7cd8d0b3e362aad6cde1032e370aac4cd890a1635c2ab9d5611d9133fe3578e3688cb176c67c8d010c2a33fa0c6c36708ca0634377867f2ae616b43b74fb180da3ec2606cab919c205f4606557388ca16e40c6556382d204d2a6ac60b193552562ed8cf319e333b43058cf095b732c4657860d1959270609d93070a75119623289c11cc52866084813293a3182c64a49c58bb63164629860d18a927063b48e5a88cb063433f827308ca558c12194d5292a056c4e2873f14322b6cab9876913820a8c14f95891aee35ec6c6803b0b8e362c21486af13a25652ac4d5931c1238dc2e383332b123abaab9c9c52ac619fc0c6846514322b6ca4a94d50bba1bbc9b08d9507ea068c74e8d4d2ad20a8c1998e0c9433194437787990d9a1dbc2dd9584938b5254a6a8465031a194433f8a190f321b3c4e28d95053e55cc56b4a19a9aa28640c655738346353250cc6ef14324d84ab94a198ed22862ad5cb9f17362e863058ba0973b18345ce54d5aac60634a6a8df30ed21e6450c873f285237a2ad4c0d125515356ab1818d02b653543b48799143250a4ac9556195b65582a6ac18d0b3a1bbc1399361026a04cc03a8027021202d46e78d4d03325352ad3c5e1173555ce2ee83f5152232345bf8c352ae63162ab1c4652ac63b22ad1ca7f15060f9c545556996e22de41f38b6caac711943b48ec0a9d71f3406054d581b2021c0528ff38f8a078a50ad4e10ff920a61a98a6288cb06342ed84650f321892232c4652afa063432885db0bba1bbc33f82730ede55bc312862b0d5601ec1178255026a4874a6a8ff31be6103c0ad8e9d1d7a3a9c71e8423009a5652232c439086610f421f807f00fa55f40c686510bb6177c33f82730c4a1e64369829f05fe04d41138e9d1c1a353475e8ea71d663654712823b08d607bca75418d8cfe20a42328a15031a510ca4acdf30ed237b2a21c5db0bbe558c7d881eb00fa01ec0b4820d0c5655945bb418d905206342ed8dc19b8231fa50ac8290bb6285463f4fc1886a55ba50ac4650cfe28540c68d0b1bde20a46e0c60d18f9342e2ed8257288618aa684c5df29292716377867f1b821dba4e0c1db1f82564a3c8c7911a12185468747918c1a1844685446588ca20a40c685db18fa31fc30695a288cb20a41d683950dea194432c85db0cfe182431289c10c5610f421c89c50ed21b4c14f82ff091e11943c883b918fa2ddc63f8be7185e55a45a155a19ca239342358d3888cb176c63e8b7718fe2f9c6438c2f16861a2c1df8464938b19642458c7d185e31441f38e989383270433f865b2afa0954155807b00fe176c31288290ca21da4ab786d309062a2463e8b7718a204d4ab98c2e9383095412b822f283e06342ed86250d5620a4377867f04e61dbc36289c1138a2ddcad095a586a62ecaad0ce551ca2389c0ae84272b29507e2ed843f2b414cf601380b49053176ca0f882908764cf4ad0d3c70c5548a602582bb2451567e253840eab3729643068a56ab3317846f04adb8bb62b6cac8c611151956360a7813aa67b507c414843b2b3206342ef867f0a9a50a403d8173041a4cf43b48df31d921944ac886cf053e398c6ca8e0d1b82353419981a314ad4cf62ef941f105210ec0c6854d00f60834187850702e6059c0a594292b321bbc33f876f1d82396c2ee83f31fe619642ed827304864cf4249829f1bda5634ac884d1081e566c212959d2b2a38daacec04d0092369aacdc2431d2638c4026841f2b2b037c961533da67a196c27184dd0d96125c15580b5011a)))) (q (q (ReplayFast.packedGroup 6 0x1cf6adf8e9b08423ac21e9d5c3262e382a1d5c335287d0c1e363862485f305740aa8d8c831b4aa43ef8128823f19fc0c6865b04e61d5c1b3811f07a64a9417c882b10b60aa4183873d02b62444a298e391b9a037c4c08daf138a0eac42c8a178ffe07824e2c33110fe364a4c0c15b0bb6040c0f087fd0fca04e41a192251c450c1e33f818d0bba1bbc3bb83f30ee209ccac793c710fe27140cd8e7d1cd2368c4c08425009257243558306938b37346e18d971b72109402483070d561abcae48dc6930339f47158da31ce256fc3578049060d216e41587010cb6063417c83910bba19fc3778777254a0fcc1e9811f06ce0a6c42d958f278e52d4a148e7d1b7e37f47348e750bc21cfc610817d1a0a158c2c58d0d19f9216e0c6836710560a6c1e9873d252e0c14ab08d211cf920ae33f818d0b27196c1579471055911966df81991a790be60c6865b0cfe216c17c82af049a0ab217cc67f0cb6063442d90e7045e01ec03b80690bba1bbc3bb92a507e60f4c08f81db06ce512c3b886f50ca21bfc2ed82730eae0234a458fb524f2118c2b38483159e043c2a68465049a1b44ada95b3142e383c070804b05f205543dd888b098e125c207852710562b044e281a516523912232c65b0bb6177415483050f4611942088593081d216e33f86ef031a1ddc32d870110b6008401180652b4e522c2b28195039e0e2a42dc67f031a196c2ef8b2b10b603bcacd485b8cfe06341b38b2b0bba1bbc3bb92a507e60f4c08f81db0cb6512c13987570102052cad3829b011a522c7da92790ace120c07c810f02ea0c3c28389812aea559cadf8e5f10b6364a4c0d48b09060a6cae08fb5130257347224981a916120c7da81a51302364c2148d8aab9b39f46c18e691b4639c4121842500920384ad5d4bb0f59569e33f818d0cb6177cacd544b808600fc15752a587a6047c1b3867f0dde06343bb865b0bbe1d5c035807300f201f403f8417254a2caca2595752b370834157557584e60a6c0468fb524f203e4ab3898110b6397c6fc83352b35216e0aa8b8f10b60eaaab3ce7d1c8a2e3cacd544b965609ccab38e7d1c8a090c0ad957505360234a458fb51bfa49e42438483159e2e3c0878e691ce2368c2f080e10092512aabad22b1a1d559e59581a5130248ac513498184e60a6ca458fb51aee121c2418acf1b2635fc6c58d8704760cbc2f0815b01c22604a254b2b8cb62caaa74c07d1c694a960c6811f254a563ca61c07d026952d69e3958f0bba069c0cd8d2d1b9a0a6c5c48db51b8650a419785e11b921cfc5cd53c79c8a066c6dd52a580fe0f4c1b3873d252f06341e994530bbe39f41068d219c160cbc5254cfb81b22e4e04380a49657177ca744911a8a639f239ed4531cbd0f4e33f86ef031a1dc432d85db0c4a1b1cabe82a8860f0c1c11f8e2b033636e2183c15b07a6066c71583071cd10f4e0ad8db91b860c1e01e9594823f176c67d93c7252e0d9c33f86ef031a1dc418387770b7a4f1c32d8cfb288651c415780ef266e37646ba8157254a37442ee8b2b1bc234842ed82731bde2444ab39575298610940bb873d0bc2118c2b2959b040e2e5c5c58b93296a0c3c2a68807023e13ec1e9850702ce1f942ab8d99027a22d419e872ea8e3177ca3853c78cfe1bbc0c68777060e1dc42de8cfb0cb6177c15493c70419559e6ec8ddd1bde36cc6ba819f0662566aa21c16d0a9933ee2ee867f0dde06343bb830716560d9c3b8865b0bbe01fca218cfb29d308341544cfb887610c421f841700fe01f403c85bd0bbe09cca4a8dd91bba37846f78de51bc6090c02694c3287a33ec69780dd08d621fc0988d99021205446d981a1242d530e6ee8dd90cb60abc6e8948b28520cbc6d98d75033e566aa21c307087610c421f841700fe177433f86ef031a1ddc59587710b7a0d9c32c85df08c6123ca21820d292a37846f192a51ba20f446f794b584e624442f0820729d20faaa4ac07d2985510ea1483069f63038c06a8d64965710dc1f943078cfe06343778777060e2cac32d85df1f6251c41574fb1831a19fc3778777060e35e62ee8b889657196c2ee8b8905590f2e380865b071639f471c8e911c46373415c833f07952ca62ed8625066239f4734873f09fa52524e2ce551cea0cc46c643cb86e62caa183c3670cfe1bbc0c687710eee271418383cb1bd22ca46f04ba181e62e7e0b481ea9653177c59483cb1bb23774198832f1aea3744ae5820c8797194432d85c5296e1e8c17d83cb2b162d8e0e082e896532d8c2e28b291f6252d2594cb632ac6196c2ef820d055e03bcac58b2896c7176c3128dd916c637ba594c5db0c4a2ca45b18def1b2617140f584fd02c635e4ab34b638bb61cfcad54b5f97422e7a594cd7f1cbe13f4aaa8b8a860f27141b3867f0dde06343b885db0bbe1e643638305060e0bfc11395a703d6058c0b4820d1652391472a8e4d1afe397c6fc84fd2aaa0cd45c54b29971e2ca47028eb91d2e387c6d585e106862d7a594cd7916522d8c70c83431b4935e639f94430a6a388c6d7834316b12e3e5c78d83065e35da5c7c331066637f2594c5db171e2d8c5cf8b2909fa08646bc55a78bbe37646f48de11bde1cfc10695759bba37646e8832f2b4d27161b3867f0dde06343b887770ca2196c2ed8273055a55d4ae595d11bb237a46f08dd502be00f4ae68423047e) (ReplayFast.packedGroup 6 0x17c0c6841922ba53e628d964280bf043c8418087003610fc01181670102017c0aa815721824534b39966f01ce591c8af8f930a0e146c8ae83d129f14abe06c80d121820f8e0e08f928563118c20b83e32c45048e801802f0246458427e964a82470284a4c91052006458c21f812320a6059ca6c4123829a10fc01c80f92d0e430406c8123024e0ccc8a68173255d048e024843f2cc200bc3ec87df0fca4aa4091967122ba106420d82b08247169c2a640a1a932400c05081232cf23cbc0ce908322c6043c82995e12d064584b43c5bf2d0b05c42a65683abc200bc27e968187e6456ab3cc027004603b405a960d22c213f48ad9631890e458ab06c43f2cbd048e09180392cc203e4013802f2182065c0d190831e5e458c087961120a60124af0947322c257d48ad947522be108495488030fd65634283830f0b3a079aa3ac0f1090651d448d547389fa5894243915a814352648829003004e58c4b3d9053014243040cb81a321063cbc8b1960d22c25844b3c84270846457c8ad847d28e559e60a680490072598407c92a90fbe04ac19983672299584606780e12916120c8af560da182053402480392cc203e4013802f2bea456cb06915d083259e405a8075019e4aa4b0887eb0a96141cac656798832118c24195f301c2457ab06c14d01f25834b3881730fce45343ed83330255583601795f522b60534b00854d019e03c42ce915f08425832050d0032c6259ec8299499220a458c05096012d0259e48b0568181ea457c067814d009200e4b3080f9084e4aa43ef812b2cff0cccb3ed3bd2299028680194992c6259ec829967d1e5e458c0a68049220a00e4b3080f9005a05c40b79161229a0ccc09587df101a0284a1f912d2cd259648ae40a1acc200bc05092a92ace109c158d15b2aba457a153c2a70c9e0ac2b3ec14d220a598407c8027004600b4af280ed244e05bc48d8273229a0984199812b0fbe2034a1f9652acf7008c0879083032e06748608f2f02c65792b18c079082e10cc21e843f087245748af916122b60564af09053021e59ecb189082abc310fc8b081590866457420b80f92cce5782b3dc0392cc2009c0879083033a3cbc0dc80b51f26118c06b95f2acf316fc2a65677805a59da0a0c141010159de026804b22ba5964896567581c2065c0aa80f909fa167cad354d98a3215221f0c0850346017497787db014e0f84a6c567382e203d4b00567182e659b6219813701f200bc28a966d082159be03a95e501ea3cbc235915eacdb17ec9a28138acd703748af566981f21f64b33c7e52bbd584e09b8023003600b4067808102e605c48a6934521820d0411280d32c2559962419162acc7534c20155e1829a0124b308027087a10e48af915b29be5784797566186ce453411d9105005a08bc106565f82e25792b2ec5eb045105860b0853aacb7458c2438f2eacb317ec1145657841a4412b2ac59f22be10bc251840caca7089489656518ab215aab27c4871e5e59360ce961aac9757bc8ad564988661042b23c1732c8b10fcb21d6110a9559060ce8f2f2c7f03b4b1ec487016958d6b1a8f2eac7705cc21f8548942b28540f0563991e24532b1bc023003610d4976563588c658ce07680b4ac63065c860562f824e493e92781e0ac27584c7c9562d81da489ab15c46308d658a605a8f2eac4f08a4896562589fa588e1f8915aac430f5421683f0ac3f120426e561d81ba11ac053561b810e029ab0cc41b07fd4c060a793010275585e0a8824302720d84ad9c84b0fd926060a695b31301585604280d10185584e16d9158ac2316c48b3560d81f6012401c90c100ee583409581e70ffa20043f287bb13020d44b07c36b229958363ed87ff03cd582e04580e50169582608385feac0f172c8b35605887617242a55603811a246aa58c04d2961580600d8023010157fe0fa8324abfb01d4afdc0790a9957e602492aa87af0f5c1f8547b8876128ca3d55f7801a029aafac48707e157ce02683d1271157c631382612811535e12b862a81230554a6b408f811e024432f52a58876059c95255ef88720fcaaf6c2c10181082e122820aabd71264061418d8072063256cc03902b2109c0c64a7794ee295c1cd8ad8abd30f442f68400abcf039491355e5807e03b404044ad894212b432f55e385920b5432f55e1882e01e443294d108c602d2aefc50b0275577607e8333024d0a3613d80a8850b0a1431b828cabb71ee4425835aabb300c410655d78076054c024842b2821575609488a70a75574e2e295cd8ed21e7aae4c23b06820d6aae1c16d026156fe25a840ca42701e490955b5846207bc10255b3a82e04a2aa9c0df2aa5025604a82c90199569e0f1959ba49e04a2abac42d096a4e5a90cc0f72431559e01e84232551557623e83f09dbf0224060485390a63b7c0cd8ee888cb11940d3819b1a5952d615482af01de02d2a29c5590ad14c5e2858daea54b14642a2529784a623c2746ce8d0b3e3a22873ce0f0336571a722c09324f1383e6e4859f1b8d368e73e819b1b9934865f383bd176534362cf8e54971f2e3c6fc8e45066a35fa674c0d31ac933061978b7898431abc6f24b9989fa55725cbc87f1b312cae6ba81591bd12ca63088ce895830cc40ab8126938b05344c0c0fb027124462ed8c8d1916216e3088c8890b3182c660482b8bb62e5c5cd86111731)) (q (ReplayFast.packedGroup 6 0x457c070859f2a41584e8b1842b00725984017962528e6118c23e8f2f22be03642cf94df29624aa443887c7111622ac05384cd0a7e00443088402a94f012401c966101f200bc283850b22ba10b420695e1092e128c3dd818d22be222c295962508c6131a56cd63d22c50b6e16d88a7a2ba10b401783f28a7b11f48b143658252229c29e42db818a414c024805f22ca38b48b0842b255e400cb3080f9004e00bc56c82db294e1f9c3f287db0252458cb1e8f2f29be457c21a847d2c490b6e801805f22ca4abc716916120a601240628ad9085600e4b30802d29320d9479782db1f2653448af849901ae1014b08c87b00c55346013961085b7414c16d912d068e06fc8ac42dba0a600b411282db22b20d04b3e4365805a017c8b290531c5a4584957900306ca0894a6880dd01a2457c7c9963705b605bca6ed15906824532a68c049085600e4b3095aa86cb4d14a6e8364a93317ac2f6962695b310ac01c966101f200bc03c80cf01da039ca58818d1e5e3e4c3e39625010a110623180a6818b414c024805f22ca38b48b0842b255e400c01c9661005a2b648ae850b08824304a4c915b29a2033c07680e701ea52c43d68f2f1f26457c3e888710932031420282b30bda594aa4cce2d22c24abc80194992cd24414b3f94f4a9a300bca68915f2abb10d4aae9162ac23120405a54d180be45947169161255e400c024842b2cc2009c8b1963d1e5e52eca6f4441a2ca458421580270346591cb088f2f22c6110403c963c95b3414c01394d100f210bc216915f22b658ac56c95c981c20f8c8604ad99c5a458480184fd0092017c8b2842b255e00e4b30802d07df1edc4338ad907dd0f8e06b83e2a9a3414c024805f22ca38b48b0842b255e400ca6885072c225724860561180725984013802f032e068cb2390831e5e458c8af961128e6167c3de55c9a9a2141c829804900be4594716916108564abc80180392cc203e40138023003604ec3f587ef255222bc067808102de453439f853d09fa456c8b196412b91534682994d1005e012402f91651c5a458421592af200600e4b3087eb2552578620684a32b7e457c06b8f92a9a300bc206849720a6012402f91651c5a458421592af200600e4b3080f9005a04e425195bf22be3e4c06b87ad0f9a515c0639083056608948968347247b073c8ac4e2da55e017c8b290030072598407c802d005e5344860923d22ba10c4af0915f01c210a4716967b20a601243d687cd0fca04ec09c8507081a125cb0982250566031c0658f92ac274d140b996429c5b017c8b295e122be10a4a6890c101c248f48ae84310a524abc80180392cc200bc28a840d092e38b4829810f210612d49cacf93008e4f2ca2b4e2d81c200e4b3080f91c5a38a402487ad255206343f287df024e1c6c09d813909ce1cc428683172729578691e915d2a9300bca3d523da55e017c8b2900300725984aa4915f087648f482981672c02033ca5888012bc24a9291ec02720065344860954922be591c21d92af00be4594b3080f90046006c0168e2b1c5e588c06780d92c26034c0408f2f02723e4c0b987ed0fce453440d87db024e0ccc882923d04120a5425695b90566595c16e9630acaf10eca5584df09ba171c3675623a9a24304aa4915f004e400cb11964783463cbc8b195c581e25712b18d12d0bda0882aa4c05f22ca400c01c92af2cc2534486080e129621f440169623032e420c0e681cf1f26456424c80c705660894aa45623809a598402f9165083e4abc801803929a24aac860560d832e078aaf0c59d29a2430495790032cf607a2a68d2af00be459480180392cc248bc8af946b29a24572ae4c1b7210553460db81c121063e4c06b8089093252c43e880c2a8d710c40b885150b661512050c10f210600e4b3080a103723e4c06b94b10fa2515a957d0030296055cb07522f887659ca56cc5e12cad028624c81d31f25017e801802300be02840aa8159218258348b040a180be59dc0509499220a400c01c96610046006c56c9161087e5834860922f0102590c06780e501e2141c7c9915f255e2404829810f0a36420c8ae808908364f2caf552af8fca1ff40f1859d0a9948be21f96770072598407c802d02ce05cc829914d0666049c3ec87df0fc21f343f28813109659b4ae4915d22b248bc9579613044a4aa415982db1f26031c1fd8900a55f03e409394e10fb148be896934528d52b6602f96770142400cb3080f9003600bc09181290fb21f7c409886b15b24abc231963122b6108cab394d107d2457400a8433245e17f4315912d0bd6087410f82b329ba430406980e11f26457c25395b8a9bb058c0b79344a55f400c050967700be00bc091933d15b3598407c80cf01e22b648af412389fa456c8b184392be9017e80180a12cee3cbc091805f22c20564af080f902521f7cb30802f29ba4abc0c68ad92ace10748af915b22ba103431784d107e15786b3080f9082e10f4b35818ca9bb141c7978123014203e4801805f22c2056409487d90fca5374b0081430276414aa6ec0f902b204a43ef96772cc200bc0678ad92ace457c8ad862f09b60fc202fd6772cc203e4011801b005e10fc1f9915b00be414c0a681290fb21f94a6e80812c86033c0c684190a2a4572a6ec14d2cc205c4b3890c122ba1064a6e405f887e59dcb3080f90046006c0b38081019e) (q (ReplayFast.packedGroup 6 0x1064aae915aa45f141c2d792129fe700148af81432a9245820a1d22f018a43040118f9301a600148af805f020e414c0a7810921060124b3080f9005e3fcc8ae91631b0a456c01e84232ace1eb43f587cd02854bee24b840c9fe7031486080231f26034c02f810720a6053c024966101f2577c3f595671fe6456a917c0c52182008c7c980d3000a457c02f810720a6053c024966101f210bc21d843522ba45848ad95df2ace1faa011c00522be03ac0118f2f2cca582a011c05f000a457c00d91611fe6456c0839053018a43040a7810921060124b3080f9005e03640cc922f03c6559c3f5813b2bbe141cb2a915c8037008c00d816d08760202917cff322b600f402f810720a60314860814f0092598440088030f76559c20b916102da58027f9c00522be00bcaae44899fe6029a002c0c52182017c08390530212420cb308027005e0fbc1f18f2f091200f48ad800501ca2b62002c489000a48bc8b2802f00be0fbc06290c101c20424841802d1f264bec8ae92af09321f44431949908014bee244803d22b600bc21683f1091200f48ad966100be0424841810720a60314860802f07de0f8cb2d4489805e017c1f780c5218203840839053029e042484180492cc203e43d687cd0fca04ec28392fb22ba12247c99457092e530c2064e2f88620202244c0f92cc2017c0849083020e414c06290c1005e0fbc1f18f2f01ca053c02480e10f5a4bec8ae87e50276141c0138e2b1c5e12d405a922722c61054adc848904c211ec351865ea5f7017c083905301f20314860814f0212420c3f281390f9a0384aef916102da4abc7c981d722b20d04b0752af811257aa917c02f00be0fbc06290c101c2041c829814f0092598407c92af0f5a1f94917813b22ba141caef916102da5912957c02f007a592a917c43301f2598402f81092106041c82980c5218200bc1f783e31e5e03840a78023005a1f343f281390276141cb2c840d268a125c925945701ca3e4a1f7c41707dd0f8e0cc803701c205060a795f8818b017c011802f02d205048af80c52c02579479783e307df1084b4043e38212420c083905301ce3e4c0438037019e0124b3083e322ba57ac3e887bb02a2557c8a643e38212420c0839053006e0124b3080f9005e51ac8b081530f5a1f343f28143a8ae04ec24b8507081903160628079173e017a062c0c52c0e4582062c4170282457c02f810720a6012408490832cc200b40178153018a4574216915b007a050c28388a70f5a1f340e081c31f26456476f82b3044a0224af6912c828700f4083905302a60124b3080f902761fac1f192a8818b017c083905302a605048af80f9018a0014b33810720a6054c20b8142818b017c0a0915f07de456c21c9165020e414c2858153082e01e40249661004e0314a6f8e2d95b23cba1f7c10720a6054c20b80f92cce00f4083905302a6050e024966107c61eb20a0c05f02d2041c82980f90046006c016922f01ea58dc8b0808122b6054c20b843d085e45948ae850b07a2577c3f588752c4d031601688712c4d017eb3080f9004e008c00d90030072017c8b292af1c5a458421580c5021e420cb11814102c6050c8af80f52c6e02048ad842f09fa457402695f3031a118c0ce9628828703140a081631c5a4584801814309fa456c1f7804d008e45747c9842d01ce58021f7c027200603140879083028238b48b0814309fa456c8b196412c46017c8b2842b255e00e4b30802f0f6e4bbc1f7807901da5894797844188c6586a1f7d00301f2009c062810f210605047169161028613f48ad91632c824abc02f916508565984b11803925521f7c09387b725de00b4b1e8f2f010e02941398209220a0cccb1c41438282588c062810f2106017c8b28e2d22c210ac957900300725984013802d028659ec0ce80791e5e458cb1981b92c7a118c7c9915b008e0fba0a1c0c50282058cb11805f22ca38b48b0842b255e400cb3080f9004e008c00d818d02520134023800700161f7c8ae8f930f9221ac0738081085a456cb0e963507d10506b1180c5021e420c02f91651c5a45849579003218205048af81432cea456a0a1c10f2106065c215966101f2050c0c6804d008e45747c985232ae9050e2cf810f2106065c01c9661028610b48ae94b125f5050e8b1859f021e420c0cb842b00725984017962528e6118c7978087014e1f1c3e594b1111a457426384972919050680180c5021e420c86081972c46017c8b28e2d22c210ac95780392cc203e401781411e5e021ca47843502861edc0c692ef088258920a1c023003600bc026804722ba3e4c25380eb081a050c040548fac46031402f91651c5a458421592af2006598407c802f22b613f40c6804d22ba10bca474141a006031408790832182065cb11805f22ca38b48b0842b255e598407c8023003603c4a68915b09fa0634026915d085e0502a68c0f129a1589ea4c8402ac470314b09c1d31f26578606995c9837a4302a5dc4fd22b6458c216962128e611f4b358f2ea94f10bc253840c85b7148c45340c580be4594716916108564abc801966101f200bc8298049018a0b6c8ad84fd031a52ec283850b22ba229eaf0842f2b92457a16dc0c520a6017c8b28e2d22c210ac957900301f2529c16d90c1114e52ee09494bb0fb1229e2159623294e0124b0988a6ac47012401c9661086a) (ReplayFast.packedGroup 6 0x523e03f807906121a74189548d846e17840f78202812f03a40668095012d17e612585f90c5551d6121947382be1eeaa36c67b0da151ae01e88690f76002c1f4539581de1f72096c33302594d1607a81eaa5f703c4241948aa5db192432b82a8a47b20b4401522f81ea4cda90cc0eb0199457612a92188133026c04c865e894b17d4252840ea2b70f54a3d512d83e2525a7f9c3d51b0938b62558ad981d6137253ac69b089e19e432f498182c64bb20b0c16107d122ae9c5831727990b9e217840e85bf0b9c32b82de8a7b14f424548a7873e29d2450c915261e17a23eec08d244d1f2e384952c8a7b1a04913848c88831a5c30043ef836e157a16dc3fd0c1a2282158c0fb130102860a6949c80374aa4455853e800b001403f807b0142141c00d88a682470384a90401b8142141c220801b20a6041c8018039021e420c002807f2cc200bc15881230a7a5894295915f08c6458ca398f2f01ba59343e387cb0f76223402684c725f64572158c41d05624572091c4410036414c08390032cc203e4091915d009a0b6cb09818c85b7006c82981072006043c84181972b91048e05085070882006c8298107200600e40879083000a01fcb30802f081a125c0919395005e001403f80a10a0e56fa091c02f00360b6c82940a18882006c8298107200600e4002966101f200bc050915d05620fbc8b2824b04a2095c8969105229a012c1998123025648bc3ef4123800a0fbc8b2824b225a012c050915d15b2458415884410036414c08390030072043c841807f2cc200bca5d81232c4a1edc797846325de59321f7c0a122ba0ac4220801b20a6041c8018039021e420c002807f2cc203e401783ef22c23fcc8ad8e2d0fba093c122914d225a1cfc0258365297658943db846322c64bbcb2747dd9fe6456c71683ef22c202848ae82b10882006c8298107200600e40879083000a01fcb30802f220a48f4a5d962508c6458c2438f2f2c9a1f1c3ee87bb2bba012c8a68249225948f67f9915b1c5a0fbc8b080a122ba0ac4220801b20a6041c8018039000a598407c802f02520d943ef873f229a0924896804b245f0b6c9544e2d8036414c0839003021e420c0028077004e06747164ff38142457400d90530a460fbc8b0801b20a6041c80184fd000a336c39f914d049e44142f08cd69f1b1cfc1998b9087df028456c915c8563006c829800500f601fc01783ef22be0ac48b2842b084a45848ad851b29410ac6017801b20a60fbc8af805d0882041c801810f2106001403b966101f2009c125825104ae44b4882914d06662b648b0853d02561f7c3e4880d287e56d413982b12c9a108c797915b090202da56cc01b20a6001403d807f29f10286002807f005e028420c96808143110400d9053020e400c0879083000a009c56c912d048a092c8b28f8d032e067486091631e5e51d4050915e9f1b006c8298107200600e4b30804d0882001456c912d048a4414124914d021e420caee87df2c264aa256ccad91f26006c0e9905295b3006c82995e10036414c0879083011201342208107200600e4b3087bb0fa257b40ea91588883006c82981072006001403d807f02b2458428c96428037001403d807f0036141c2208153114d110600d800500fe141c03d8441114f590c8b04117822e527a220c3670881050e04281428883453400d850b22ba00bc002807f0a0e1034251915f084e598402488a70882420c084900300724aa43f580f902720d0491e44418036142c8ae802f000a01fc283840d0946457c21395bf1f26125c4538049026e598407c94570fa21fa43dd81390076441412782452689008e2e681ea8037008c00d90c1088217348b3453d800a01fc01784fd2c4a14f48ad4441800a079603d8f8c828703440534023803643048af802302a64584002807f00f6581c2a64023800a008cae59002818b0a5432f4015802a080a02fc3d12c31008e01c80492cc200bc062802301ae3e4c00d81c12181006e0249661005e053c00d90830212400c01c805f22be03841f795aa818b1fac480405f8036420c0849003029e001403f80f9004e00bcb23958d0fce4bbc3ed812900be456c1f8846309023cbc06c80a7010a552a02fc00500f601fc27e916122c616ec2a6401b829e012407c958d0fd61f943fe801b1f26017c062915f028612ac06c8f2f029e11040f2462383de086a220c59d000a01dc03f966509b9050e062915f0092053c07c958d0fd6017c00d8f930fce4bbc002807f2cc200bc980859d0286456c01e92a9083210948ae9165094e103c31194b882871674002807700fe12ac26e84630902586c79740c58092053c07c958d0fd6017c3f392ef000a01fcb30802f01c2458c062915b2bea3cbc22083f0818b00f421092a880bf001403b9661004e00bc0cc8f2f22c62b6405a915b090600f48af80e10045006e07c958d0fd6053c024800500ee5984013802f01a6006c0cc8f2f22c62b6405a915b090600f48af802387de4aa200dc0d328da125c07c958d0fd61f4c3f392ef029e0124002807700fe598401793010b3a006c8ae840d0a2a45842cf956722be456c8b1847d09b9006e2ce808900ee01fc957915f09ba118c05396651e5d0016b3080f9005e017c083905300920314860814f000a457c0118f9301a6050c8b0801b01e23cbc01b8ff322ba48bcac687eb2552))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3445a88bb250e21bc41a92c50a020ce41bd873b0c861f02b8ac3a10eb94e86391852d09ce227c449850d274248fab89c70d09ce14b43918e7311e94da61cf9368ae23198c476570fa37246f439f9190ae1b527cb3286d2ae1701140209196a7c321fc29352ad8e6e4f823b9c773255a1dda9f4c66d2cce4fa2236c66d07ce111c34c8677245a22dc987888125121824236570981da531ab83d1950ed2464ab82c5070a5a0c3c8d05703831e589ab80c5db25454f7e47a928127bd5bfe34d84d10da11bae3a486ea95972b449d68acaa46f1d4c34e9236adfb3fec3b48ff8adf74824984551b90a2546a375d4790dd623d4962951b923e546ab7cd2992d2e2472a3cc64328f14a8e34e92a2adef46e48d884fd2049581634e9604adeb10dc2a64751848e0c220c9c7510d4e4a8a0c8c193032249e2a57c079295d5bce3a886a7246d5bc627e9198addf43f481d81a31eb15bb627c8912add74d6c99356d1ada20e4ab74c73326215b9e268844f091d5b9621a83f6a6c74d8c09d56e3a88a07aab6bc52d2dad5a9604c96a49dff06a477f564bac96550aafdd33702e257eab51c3ad2769482e260920b264d53e6a7c843f2d455b861e39372aa271c94a8956df8d3e18029f6c67f023e4fb2b6ec43707ed5b6ea24937e9cb30c5c72c56d980ca00cab49c4e72d255b5e1fe850cadab139c9ea56d3811e02e2b68c265076d5b3e32186e706e95b361db838ead9717841f556c988521eeab62d6c521c15b1e0ce8f1aad8b0e0486d56c384d60f141c747618ce21a543b0568f8d2a23b2a2ac17d2d1d13de3a084f728a95b060cb8500ad7f014c02a8606ad7b086c40cc8190fd547b639291ecad771fcc0c056b98e4a0c5c27c56b783e2089a2f8c6850c221c842f84489810e03640cc8488ad6b00e401e8502ad331754b4c56b3821a04ca441c883280d5ac627f96af912e1f0291fc70d247d59563869654a7a7139c9e956978e1a5a5ab56c6a908b2197ab55c3e728a95aa60468194ad4f0fcc246523f8e4648fab52c11703295a8e03d862ead43198c30a86b090bf217c3f6569f897a1ac2463d455118e1ac2b38d5492ce142360cb908cad3b4234b4dca19202d5a6639688f4ad2f17543909630ad2b1a7c3998602ad2714b428056918e9a22d445d88f5258a190c1be44f98e1a13e2b47c4e91a3d5a36021803f054d4f5639193d4a46b19e491a568b8672396441853f78e4a4fdab44c73726215a0e03d807506115a0607780b6acff40847a281a321b559f633a88ecacf7094c18456798352436a68fc4490aad346e1e3826b071d345e68f8d170c1a346ab3bc6151a3959d68049087033a3ccab38c4e92ce159ce84690cd03323cea77ac1a5034e3bd2b38c4470aad59be04780b4acdb06940d38ee6acd71f34a5056698cc61854a2a88c70d65599e3df88c8accb03bc05d56618c92195424548e98cfa23a2468c7170cc6185427483e7088e17944688556acb35964860565ba0e6068478756599e5e0664841565780c6223426356558e4614b43a25653a18a40240cb9086ac9f405c846819d1e75592e02a84090065591e29691d6ac8b03c43ee562b84160b84174824d2c55397612a83129cb3397472c87bea32f467c80b84fd232d590e2748556ac8301d4066563981ee0c4ab1bc48d0922011493f56359ca623fcb18c74b09d223cab15c0e9062558a617f926499b71c7c3948cdaac4f09ac1e28392ac4b49dc9c6c4ed271a2472b11d2870aa9586604680b8a93b159ca4e48438cf61b4a412c3490586209442156138cd61c442f3560f88a649ba9dfc447277e4eb2b06c2650551581e385871119e947be33685d303fe096c1d188df103a47ba997c60d265d5816130867b0cbd580638c86152bf1542e33787190c2a57e4a8393f8a57f19fc13292bea73b4e74933439786320e5ca854b298c2a2ca2afcc3530e4a1d0a9f0c75527c150063aa9400a75f19949d74161884605821f0c15507c1569e0aa95a686cb05641b255f3883257caa1ac67d286951a60ae9468a6971d549a543db80aa0f6a43ec44710f9215e3958856a8eb10aca3a53b78e264eda980c10326011f2e38f87caabeb053cb0654fb82b653eaa3cc63928f14bf627492fcab570c7cad555358d3e54d2096c157025926060288980abbb055caee52af81ae4aba146c0db051957ae06b95eaabd31094af455df82a6577a1d5c2310755275e33d89d6a9070344a4154f582a653d2a73c23729cd044e11d8112a8730e5ca1c542f874a50ba9bec72126f9129621984a4abcf05c4b0252a58b5e4a92af0c43907e154261259658a9d710dcafa543f846250faa2ac6632a11164e325859299f7066467d53ff875a4ffaa1ec24d2879430e06b90c29217038ca2a49018e4e242a47dc14d120117be39385ee91df091c47d48d38d3223ba413c25311a50bde06a82f729d6209aaeac08b2bcd57260b4922a812b03a404a4111808e0442adcc0e52b7156fe21b956ea72f10b49cb45f7885a17da42bc3bd10ae4972ad5c25d077a0dd2a9ac7332a854ebe9d79534aabb068c806554b82b257529f8c2ff27e15526967837aaa5b482493346318c6218dca3b54f9887e153245cc253117153461268208a9770954317483f91e620fc1a454a1884e038c3d6549f81e202eaa4ec67d0eed526621784a30825525e02481530f75) (ReplayFast.packedGroup 6 0x1d3c1ca83bd0ef20c7c1b8879927ea047c9b7869b243a0bfc14883cd14ea197c22c967106a6391cb6788512786240c521817d16815b3e3868725063e1d3441a88f5273a13a4543567196ea292c5928b6d02fa097cb3856b18e1a1c9418f874d2d614dbeb4783bd0e4a5b3c9b7939d1062477c907925d2df318fc933536f950e4dbc54056cf96ea4dbc5b7568f8ae61c341de8725063e1d34b47925d2d9e18fc933891f2d6320d447a84e72d315a3e38683bd0e4a0c7c3a68851258a20d4492968f2d332a149ce8b72a7eb0dc41d74b8796ea2de427493f4940b28149338691170d5a463929298ad1f139c47a863924cd59f63489266a73b1c3418f9738a5330c7c1de86310eb65cf49ce4c6184c20b8a41ed60b05c51e1e147829d0cbd18860d08f1e880f188439b8697080e180229bc5d307ce5ac21cbc3bd2c6a0e5c52f437d97660d161a2837d07925c4c64387490f0e1c941a283b90a6e0e545bb836706a60c5c730970509f2318448f85872d32499a29bc53706fa2a243c3858b061e318429691b9031e4ffcb478b0e8f1709941844537868a0df429b83c9190d14de642837d0e4a0d143868537185e4d7c48691df2d220f145a1453786fa1c941a283b90e1a4e946378453151214dc64086790f16247c41a96f916ed1e2e3aa969125322d0cb808c7e8f0f0df4392834507721c34b3e839515122ddc1a98317024a0ce4418883b23be20f448383492bf25954109860918c25cfc1e3878b0f0e2d0c301821918fd5cfe64387a325325a2463f567dacfa0d141e4837cacfb59f4b89cc6f09d21d2c1be8725068a1c3464383c516865a4448f8c7d16ee174c9fb567d868a1e341be8a890e4a0d143868c870e9259f41e28b432d22070c2c5891f123a0c3c630886f09ce14b4b89969311e606946f3568b8f1a1e7a1becbe7063e1d34392834507721c3463e85d315125a2c63784e906f95a2e2c8968a89ef224c38685d309ed5a2e5f38c8715125a2c5bb539d8c624e72b9ec90d0c7e483c92e56f98e1a5be2b9dc6a927d913de27b88f4aa331a8ca8c573986a604941cc8338ae4b1d541c8870114e95c8621e9546918f18544635707906a0cdab49c70d2d255c0e3328758ac8719049509642a79b174c9e693acadf30d4c18b83a727b95b5e028804f03b15a5e022803f09255a461e09412ad170e64a3cc353077a0c7c38f874d2a3651e4b5c5635873a56aa44ec3bd063e157c0bb889d0efd55feb928a04a7ab097442b53af923e499a9b7c3bd26dd143e392852d2caa0d0428748cbad82232a912d2250551403e16f824b26f5271ea899530907f10f426e45378d0e4eba1bec17d11ea5a44428957f06f913de386861509ed0d165d983450e9e14dc41f8a8916ee0d9c1a98125201e271c64383c11686162cb81830f18c21bcc37c87010a5a5acc80a500f868a2ecc8078b7706ce0d4cb83500f8a6e2a245d98b7706ce0d4c092900f1d17286409983230719271e2c8883f8a6e0d145d9870d18de13a441f8b7706ce0d4c18b8a89024a271c4188339072a0e8c95f8b0e938f0d4c3a58e612a2520fe63784e90e962ecc392870d2c6a321c4e3883f061e31842968e8b118a247c44f889311ea4f5419e9654938f31bcb1a87a3190e13a429b834517661c944e389c30e1a0f045a18a892cfa5a5c1ca876916ee0d9c1a981252d155a5e33b874f26e61bcc380877325464b442b4483f98de2eccb3e96350f46321c274874b17661c9438696f918fe1cdc5bb836706a6391c41f9631042623fc98886092bf158d61a28bb30f26165c1878c610a5a58d4b4b876916ee0d9c1a9919ead2f14dc2968a8919025b841c58b4304ca2c3c18582ef22c25a3e1d18b76acfb0c5c5bb563598c214b41878bb30e4a1c3418a8b7706ce0d4cb1a9654a3e71d3412e8445888a59f229bc53723e631bc5f38bb3190e0ef418f874d0e4a1c34965891f0b160c3c63084e70a5a3a2c47a51f397ce14dc8f9536f8d22499c48e9281264d47ce2748bb3190e1c94386831f0e9a4b2c48f88f50c724f7a8f2c70d26dd22768f9837c8a6f2f9c29b859118dd1e26125822a8be308642f8453789d22ecc18f8537259a31fcb4b889d17661c942cb859918c25b5c620453789d22ecc18f874d0f0a165c2cc878918c23104b478449116a155c0be8a88868b32148f28c870f3e1d1c5d987250e1a4e94637858b0b1e0c3c63085371882139c296973926a23aec287891f068a23d28f2c59718c22ecc642859118de479444e87250a5a4a9c47f830f2caa0d04b90573990ee23f45d9965506a62ddab9bc71f24bd5cd647c920924ed5cce3439276a7bf1d2c3bd891f27be2472b98c5db0c4a3b2240fc66305de4fe440f933eac670234b19572f8e465caaa3bc3bf0d26097ca3b572d8d261deab95c70d09ce14b43df92e886531854331871f0e1a248448f9725261e224c2f383290e855ca63499624ae4f23d445a8550a5f3140497c8550ae4b18542e9871f0e921c34490891f261e224c27b88f4ad331a44620568f89ce1c349d0969918fd4856224968e8e7713a4092870d063205f41cc873b0aae1914320921506f55c8e979813eae4315ac8e0571f8cae0ab28e1c67b055514de187879f18c214b48e143598e1a14dc1ac8744ae3b1a443bd571b8c1a4fe2b8cc63f06f55c5e48b93ce93fb08fc4fe473b8632)) (q (ReplayFast.packedGroup 6 0x1c94944831718ba0e9c3a393dd09d220c441a87bf122618cc9c552bf82fa2892951c29102463172944c57918f520f634e826105fe20f415643578cf20d5a91ac66f2e35483e3aa92a2a3db1094b6551e3834659e2893c75324693b0e0cd94fa9d5b1ca4b3e4ea98e2e50326f8c71326bd37ae33c96e69bcf1d3c9f64cf78e2e4a22577c7172c0d2afe33793f891eb0eb495f48cb8b9654e2455c04b29ed227638793b290a31c54455483380ee18ba237c44708dd190e33793f903fe4c7230ec399073a2bba2f8c63125e217c229bc3991705144639996de89d71364248848d29821144af7952a86af13643694355916a22ec47a92c50c860dea1a2c1f70459048e997812309ce13a49b1859118bd048e997870d0e4a0c7c3a684eb0eae4f340918345061e14d442883550e1a1d3447a89132e2a292a091c4eb26c61c34392831f0e9a1444489890d10de227c44988f50e5e483c32186330c82048c76183570a5a48fc4288ebb0c1216fc9d18df111962962288d7150eba143e1cd8a4a86ab175431985d71d6a3aec3ac85711226118c437889309fe4b4c3a2842506aa0fac43688bd0c3a1aac3d243578e1a13ac3ac890d25424d8c9978725063e0d5c98f83a123da0ee4966857719ed0d5e2bb91e3157d048e38684eb0c661d64489886f2d6a224c44f87250a6e14b42889655247e13fc1ab8355084a048c1d0850f23d914de2759363265e1c34392831f150a4c7c6f344eba65e13ac2e983670a6e0d1418785351ca60d4c5bc45378ba64d8c9978c630a5a14dc3ca8a9310662e0229bcebb0b4e3b0a275c70d0e4a0c7c3a688f30f7e23fc4188deb0e8a0d4c5bc874d0e4a0c7c38688f311fe4d8c3df88311bd61d04304874506a6223c27f932f09d618342f08ea90a6e0c3c893889d16f64954b7445378e1a14dc3048b7d16da1a64a954ea98e9a1c9418f870d26c623d445a87bf106237ac2758ead0f263aa2756c74d0e4a0c7c38688f5116a2a4c9ce859118f13aa6547939d0b2231d26f5d32f0a5a5a626f3c57718bd048e2ce8deb0b7a17042e28ea90246379a6f5c59d1d6a171c2e58ead024637aa9d1c733274522763868725063e1d3447988ff11394e8e9d196dea73b05f49f5536fa50223da465c3a11195144602680490a214db61a98b82a6c70a449978c6d0a5a2a544198b8291d723ac9d6535580ea1372965c60d23ca541c96948eb8c1a4b2a358c615243a23ac358532f8b16165c99748338e1a1c941a9939d10661d12358c68909821ac2997c29118f60a44392874d152a1cec5c1531f82fa13a43a6971512262434b2188f4a5974e04969489ba75a226c997520796fa2c941778aea970f0d4c592489d8e4a1d141a98b7d243a2de2428c72506a60e6ca2387448c630c7c98f44eb8ba6516c90e43979922185464f434b8d121304b504291a5960a4448e91f106961c34541963516110d2e148891d23e20e5c518834b15d50e5ea1c95aa85230a441a6c70d10a10a469aa83970cfe247c14883bd063e0d341be84eb0ac61dd43cc863106a62272318c91f26aa13ac1a6837d112620d4b2a85732d3113ae41a8725063e1d345c3939d2d9e174c545434da6aa0c7c39283bd123e210431888930e9a4b4c29a86090e8a0d5c1aa8353149625c45bc85d32afe183430c88f52d622df45bd84eb09ce5a24205821316de0d3490381df26c54d561398a8316e20d2e48f889310820ef4392831f06a60d2a44ecb792afe2df21cbc397113a0e6c1d08a4a8a13098c1124397923a47c41cb891f112621041de8725063e2e0454983530e1e0d2eafc834b069208dc284529986a62e025b1c1c316c53ef633d869d1f79497626286670d6948f634386b0888b1a4422249c1a47a078222bc69b08ad1bae0a989c08c63012c024834c8a13247c4498745106a0e64a3b83370dd60ce431885090fda23ea91bc70f2bf14876385951ea41b1d3cb9d52078d22540a723d36d24cd316eb7d967c94eb47fc76f490392062a4a318c1ef0c61281629885a0924b10ac3dd490382fa31e222cc2610d3a0bfc170429188b20a441ca8c5b113b1c94384929888b30a4422c88518e1e2dc222cc395077a0c7c392951b1126210441a9477113a0d4cafc8339066e240c3a2834b069208dc0f7853108b2249447d87ed0c63206c407821d26fa080a22cc3950e4a0a4422c86310c7e214492e4631877a499c48e91f127862a0c0be8c4e88b30e54148889d06a60ef418f87252a3620d4481867706721bac272874f06e20ebc08f86310c7e1a0c502876908b118c618f83bd0c6251dc42b926704b2248448e888123e24f0c59e92372d5a2a0c61d8c29033a481a502c677072a0ef418f87252a36224c44e95f90c1251dc14886cf05fe2cf2492c3950522097442b868718ad22761488b7088b30e5442b869105221c9444e84591875240e1ca8725077a0c7c375951b1126210441a829106a657e419c8745069603ec0a6842b0a122702428d2c5124a4b2a148c291072a1c34b48947917010a46428858f052221463868395077a1c9418f86eb28f213a45ba429185220e541de87252d1e0d1429a9479140a2df45b7892309824d52148c74f0e1a0e541de8725063e0a441a285350dd651dca8d947909d2224c3a08b75164a182434e93f5023e581417f845928da2dbc25c8691241a499a148c3670cee) (q (ReplayFast.packedGroup 6 0x5d72992d325034606646b9575f84ae5b2abaec2551d515d6e2ef94d0aeb3380c698846b1bfd5d5e6ea82791bb955de69e8e6908d639c29c0d5771b294df69c0937caeab34bc6ea827b1ba15b662ef85dd00da5b62ba9c2bb1ba55d461258226ae9f37446ec832f1bb94c969928d74ae9b10fc754574b848e4a32ba4c07100da0c22ba3c07900ee3aa2ba2ce371c1209ec6a45743847608fc6fb574189020fc2b9fc5db0bba146c2084df59bea178470c5319874a4c62accd5991ba15cf6ae38ddcae77196c32582ab05fe0c149465739896a17dab95c3331c0933fe67f8ec0ae37383471e827b1a995c567068e6306663652b89c5db00f201dc31446858d0a1c449385711969a0bbc58d57078d5e38f2b82c5df05325342610cdef18423752b80ce090bc23a62b7dc6590c96177421a96e989220fd2b73ce011d4a17847494e45821e3912948c6510cb64a44946512186620ccc89056df862e0d22b68d5fd2d9f10ec2704ce799ce320a40fc25b103d5b2e21e8ea8ad7303640aa81a303c1339e1be8ce6ad6b111c2248c26a5b710ec96d52858cca4a12b58c37d19055ab65a082ef16195aaeb68838c92570e941d4892aaa631c7c3869479274e54c2b50d4790e895a7e13880cd03b15a7627693b0ad3743f40d18199207648ac8554af795ee028c53852b18d360154027844f25615a66348936ca5970e9c98d47218e424b2ab4bd367018526d63b487a4936326c44da8080ad2302d405d867b011d5a3e1a1821e9c5f015471756798cba193cb4b56718cfe1ddab21d1a91e9606a4813468fa88a531a161c68f058550961b39194a6b319fc1d68265284a1dda24ec44925a64d6424e563583463cfab17c71526b9347e2768d1eac2710bc20845f38e5a17ca986c5d32e214a2e2e9866b25164cb2426c84d06f53aa62ed862a9be337c49868ea8a63719943ad42c3877618c410c931b0585581e128820884df0c841378392abf3023c059468dad0604d22f9c68d0be550860998a19284156ae04680328a1b00c403f83f2867b14349538401067a534c09c42db8d1a0b6aabfc6150c1a324a30cc04b1cb10f961f286190bc955e62c88c4ea4db1c8c93654fb8d1253eaa20c5d328814fc633d93f091d71c84475550784f6565267bd50719ed54b61d08a94aa4f1b3436780f709b9547e8b985e122194e1e39193868ea303a41668750a76f0cec5df451187f214422f7c60d0bdd302e1df8c0aa73314b41f38df127324edaa7bd4f706b5546eb559507a61a37c2605c3c117452f166058291178953ee30a969e8517063c8fe42878516036c14354f78c3608ecb0953a7a5424e9aa64d327296b4824b8e54798a6a0df2a20c66f2499506e38f9737288248729b5c52b28352cde2d6855e96632cc41de8b3691834dac993489191222302a31c4e728c5140e27483e70a054bb633d92ed0da5518e29584fe8ff322043fc545b8e562eeaa15c72927495036295917ea7f303f49fac1552c5d4fb62478570a7bb19e490753cd8a320c3a9e1c7210cca1844a93539daa5a23e2679c449273933c638f94632e6d33be63b861518e133ae6758cf30c1a33ba594cb2919e14ee662b8c530c2a316268cc6110c1634629d9c82105150ca61949736a6b74c0c11f82410e851b6633886e10db24d6c9a053a381e60c4a9cec6912c4921f633a80a310f94db638f877aa05b0f9c81652e5a64e0494274957891e70c5c38d88f2a57300a40168194a53f1b4436a86770f3d47e691f944124ed396611892e49afb1fa440b94c8993302140604907853e4e522adc705022e156c0ca48cf88c65882441c437008a013c07488b8907745fc80584fd22e520de3ef812a8c67065c80c4505817202ecb0c96652832009c03a81312ca51406077831289df33dc1f38882872f113c268848a86774a8c3928bf30c66329454a8c5d09de14041b3936d17060c5c092833b187247e42b2969a86772a543868397024a118c28286f3253e32443d88b1b04ca52d40fe833b119e3aa2282c7770a0a158c29a8c86872f19dc33f83971636190c64845058e1a1d1447f8891106e1412280c501152a317427792a317e60d9c9b68b83231a04941d1969d202e2c6c0bb942a8a032a5462e8c7b0e961c942808c6d0a5a0d9c9b68b83062e0494b958d7d2852394a41cc52d11fe241494088910f664facb4981970b45140662e8a950a0204945c1450198f6140444792a118ba31ec99385951895140662e84e90e1a18cc65285010a0614d46438567187220de1f38c9089df31743868a950c6632949518bf30eaa1c941ca836726da2e0c18b812527ba20c441c889709de31ec3a584e90f7e5a4c72c85d50ba235f4636876b19321cdcb5944ef872a31749518bf30c6632945c1870d152a4db418b93dd1072225c41b8881024a0eb458d84ef18725a4c636858718964ae42b98c8689df0e5462e8633194a2e0c3868a9526da0c5c9ee883b120e15949ce91fd09de5954636539d8c6632942b28c5d17062a549b6812506ce5a6a9c5c0b92c3209c41c853638e964d4c2769384a65f1aec04746438746190a98fc6792c4e1c04968920e9cb31c941b3936d1cb22e0a319c63315294c76b838912a5e309ac9dc52d389da4c22962d613261a4eb2319c7090e8e1d5c1b3936d17060e9c319879f1cc21d7448996b918b918ce5c1936d0e12) (ReplayFast.packedGroup 6 0x71471880231d2a3964012805106ce39340ab8039066657740938dc30012004c72287b7007e20246a0827b040107161b38e4d28e237fcaee81c51b8503fe0118e95101a03fc1b1c0e301ae4ef47188d611c32040612382cd251903fe01c80231d2a00941b38e4d02ae4aa40258e1906ce393492a8dff066624ba012c417084e106cb9f8e968047008c6e180fd06ce39340ab8025024e1f6c3ff80ff1bc20404718820781be0782080c36728e2008c6e180fd1c9a055c01281270fc2212c3ef880d0202176c1b197c72f3a3a7474d977d0d9604b630a8b9c81ff0d9c72680ff108a5e7470c40ff81fe37fc0118dc301fa0d9c7268157004a049c3ef87c91c6204b46a0827b014904b6096949f09063a62096c0ff1bfe008c6e180fd06ce39340ab8025024e1f8442587df101a04042ed8273040e50fc70c8a59025a5e5c74d412d86ce39340ab860d06c503fe0118dc301fa0d9c7268157004a049c3f0884b28e249547188e192f8a48e2052c08701b60292012c0231b860d9c726810102ae046c01c86f50dfe1c0437d85db0bbe17743778333066237fc734804328e20834abe8025041e49541518e3100fe3a6c1398e191a82036c0258b930f8e1eeca5897cb1d26567c9a6402386ce39342ef80ff1bc203d409683331bfe51c4106957d00f6008cbe84629850228ba096c0ff1bc25efc6a0812d06ce39340ab81cd1ac206d474397ad159d04b606897ba81ff03fc06997b881ff0d9c726815701fe0782080c5db045e090c11f8e9b1c621b2421e862881ff0d9c7268d250ba22004401882d01fe37fc1b38e4d28e238c411f81570072176c2ef85dd2afa083c92a820d1d3609cc70c807f29620bcc74982bb081e129c6b040ff9002211c3ff88090fb6055c01c823b066604b4093836306b60024009810101fe1c9438687bb040208143df866f11920f92be8c6510c963a6c3679560af9f1da474e57c9810a0292bdfd2fb1d315eee0d98d60af7307346b057b78096554470c57af8b5a3a62a51c0c30976078a9e5c0fd2f6d4ef674a85df01c6035c06e8e311ac23504bde943d2f7e39a46ff82730755397612993bc9933034464c4e5981c2035c6f081b91ac12ede02582370f6d2b3e6b097af1932528c09341c79b0e5e7470c85db038e51c410c8dff06662962422c1c7108a0d0c5678da4908b2eecbe38e9b1d3a1cfc4224acf837606e474397ad1ac1071e0e38e9c908b232c74b41c79cba3a6c0e385db176a2edc30597bb0d962ee20e3cacf108a010411a804b0cb2196c2ef8343067e36947438051020e49e4be281d1038e02746f08d611b8650f40ad8e591dbe57049e54e5d8bb609543638629087a5eec1a1833f1b4a07547434acf8bb6105c74e97b91d361cf4bbf841f01ee1b2c2e392311d252116a3888450686369456784172f965d7474d4acf959e3a7272cc0d303a23582567d7c91bc251c4422833f1d0e361c6ff833302ae2b3c11a804b0bb62c945bc8b7b05a2358406992a91cb2212413983631cba5f363068e9aaf97105cbbf841f2e7f5cfc74957c9a8e25f14422cd8702ae08d46ff81ef0666086c409884506b55eee11a94711bfe07bc10d8813108a5eec6f097c92f96361c0ab835aaf9721fca388dff2f763784be4823503de086c40988451b4a05441ad57c986665f240b48d86af773a54070815b1bfe07bcae082350096176c10d88130f5a105cbdd873caf9351c46ff83331b0e07bc43f81311b4a03e41a181512f6a206409c57c78bb60c1c74e57c586860cfc6d281bb1d0d5f0e14f830aaf830a8caea57bf81165532bdec08b01655eee74e97b984aa1b1c31457b782aa049abd7c09f2f5e073c07c8dc301fa040c6c38da5008201449a357b5846a0d0c10d57af8ca2196cbd797b385d25e7417257af9ac23a1cbd6808501a25ebc3e888170026176c2ef822d1c325ecc6d2810301f60d1c6e18d87043608d40978e4caf6703e404f80510392370c9a380fd0082361abd8c3bd16655eb62ed85df05660b04bd657af8bb6177c06095ed05665eb61168e189383056c06f89c105e55eae72f8e0b065e39f2bd4c0d301be356abd3c24b2d95535630694d4af4b0d4c58057a3832e4aaabd0c3471b3d5e7e72f833f1c4539763638e5c9d1b3a346ef579d8bb6177cbb9c24704514b76bb9805325b955aeab58dd8a5bb194432d83c525ba5dce3809772af37196c380839307615c4e02085df0bba024c08480328fab0e041d842f58faa0bd272ed7131cb95e660b885bf24a55e5e2ed85df2f2b092c11457938ffa0782bc8cd9d1b5e17b46d3578f9b6e365c1a18dbaaad755ac6e9578d9f6a01943ee5711ae22327abc4d7891d3d5e16bc28de2a89f513c21584291d55513ea278eb8af1717746c257899d6217b470e578782de494abc2cdd30bda37babc1c46307e93a9e7538ec8af0301f4ab748a18cd61c4445093acaeff10942158e96aefb37fcada8e18aaa3176c2ef9550aef7176c2ee84110b0e103aa9fc6510cb2192c26d953f0da1380674985e11c015de62f08d779c0a13f46bb57779a82351c27e8d28aeeb4ad43684ea79c4a17b47535773aece589abb8c769076d5dbe1299638aedb069c6a5576b9d923a742f08e0caed356646f75767830e062c93c53b7a76e328aa96cbf32a5a3292bb2c65b0e0254cc1e6576397e60eec5df5761887e)))) (q (q (ReplayFast.packedGroup 6 0x2f432886590bba34bc01b932501a256fc6f68de92f164784aaf90e91bca12dc6f183f52bde376424c84631bde057c39f84c88fd31fdc00487e9110e2b3cab785ad00f22e7a57ccec92e0e3aca567c009017a221c32c865b013a011437a86ff0e021bec37785ad037a04649a696d913d7019c0f54887adf655ba3f4c0090bb61fa42fb8595248d1fa600489eb0fee002407687e90b664cda3f4cacf01da43bc2318b9301ae106c0de978103d61674263888b110e1fa43e692af2bd637246cb800d2bbd2b3e4ad85dd159e2e4c1f8807d15f12e4e4ad84871d5d2be6ae78af78b723aca567c5db092e17dc24c89eba1de121c751495b8bba10d4ba0482d8b9248ba3dfc051021e1efa3fbc0091f8206dc00495bf017a002432886590fee478425b47f79bca37a43fb80090dea1bfc2ed85f71bc6126441687bf021e149c6cc850b1992332c4988def0c1a3332498c5dd2bdd20b64168d751a5e06a46ee8ded0ab224c2264c5db19a2333c305860f099124c66f985ab108b1da42b5482d80121f8608487e08fef37946f480bd0ca2196402880550f22366425b89eb1bc51fd62e68ec48fc355bc03e8130804b08a471040099d32009400447918dea1bfc02880550a4d119e1a3895a856b013c9ec41c7887615120e2c6cb2999061615f82f68013002474e82b5108900260c28de108ce3a4c0e3858b061e3a5ca3c8e99038e15646e180091b0e21fc6d2850b155a33540cc859f038a350474a8617890615c2233c1c70012361cbbd956d00fe10cc74b8e9b0e7e4e4472643ef8876510a0c2c2b5038e153c2ed85dd0b1e07040db81c3037a162c20a8d611b863a1c6d28e930112040c1f78e6906e606143fa87f70fd21f4caef92af1d2e579c74a43ef8dfe19641f795d31d390ad62c881c7838e119c4168e9c838f071c2ed8e9d056a18943c98466856b3a740e38e9b056a3a5cbbf873f1c9a5edc6848dff2b8208f430b87912ac23a640048d870f4a04f40e28de08f231e3474380091b0e1aac365813d1c62378406f815d2b2a4c0c139827b057e3504aea8d608c2f00246c38e9b056a3a5c39f8e4d02d619443258e952eea00246c3873f1c9a05ac100859f2dc6378215ac1c71d3a1e3437a846711a6185cab041c7838e3a72100c5db0f21071e3d187e11d32071c4988e9d0bbe047cb038dff0bb60c1c3b48e311cd209e451841c79d3224c408f80091b0e196c38081c51d3a37843b48169038e08040db81c303d639a41c88d411b863a1c15a837315ee2be254ec10724f124c63cf8e9c8fc31f8474c48478bb62a723f0c0091b0e196432587e1288615acae180790876047c2b48027244e123a3f0ce9b108e00246c386590c963a5cbbf873f1d3a3934bdb816b1a1237fcae0823d126254fc3f0848f0f3e047c530ce35244d24c642394790d5615b408f8931172637840ae8acf0a0e166c24b946914c12e4e0048d872ba207ac58782b51a812b3e0ae87bd019e036405d8d4092631aac29c89311bc2167c530ce950d96527c71895071a8124c60048d872ba207ac6a080cf056a03cc9618e30908f3a74422c79f105b3a6408f80091b0e1da47348a91038a37840db82011b8606846a047e18082176c2ee84d709a2120c2cd840f06c6565c028810703924d1a3e4c373068e298230bce990012361caa087690ad2370c73481c703363782233c56b1d310d8e37a86ff0b36074c293435f8d8a189215ac5df00ee03cc1048e3104f637fa0e3c009056a361a0e2c11f0012361c0e28d412f1a071c6e142bd8906527a0e2c1a703890ad632c864b02d24f040f5420181da489c01394ec838f066c0e2d7cf1cd104f60b4934481ff013cb8940238bb61774b0940138a7651e429f400981fe004c00480232b5a378474c81a51cd21564be7856a81ff3a64012c5ab1d39008ebd780231c62070c74380251a8203b4328865b0bb6177c0f5807b02c608a46d28e1905c24bfa012c013001206740d18dc31bc206d41b380130012008c0ce8dc3034637840128e191c623934328865b1d0e0b8415c833f16590096328865b0bb6177c0da81b305ca08b2011c01300120d9c72685db0bbe008c6a081a3004a3782011c3671c9a176c2ef8023004b2114bb98e188047004c0048de12b5a06944838e6880270d9c726823f047638c4a388dfe8013008c74a83671c9a055c0048da501f600946a080ff024e1f7c009880d06c503fe1b38e4d0bbe0ccc1988dff1cd20a8c10740258012369407d804900463a541b38e4d02ae00e469286510c96177c06e8013024e0ccc1988dff28e24954abe820f1c62386474d873d0da209cc08f83430d5e485c5ea861717b2119c15e82b52515004e07d80491d2a0d9c72681570072176c2ee87d90fbe1f9495484170e7a106c74984110a0e04f41a197971c3100260118e9506ce39340ab811b0072176c028802501fe21243ef8e590012358402387b7101207146ff83332bba049c6e180f90026080410287bf1a8209ec7188a59038e0d7cbe397cc8f7f177c2ee803f2b5507160118e951cb200940048d6106ce51c471880471c9a055c01c85df24aa55f41078e191d3609cc498400980463a5472c80ff0fbe009402883671c9a055c01c85df038a38c40048dff008639146e180fd024e0cc492a957d041e39a470c8e9b04e60a8c5db8d4125de0292004c0ff0fbe) (q (ReplayFast.packedGroup 6 0x1ee4bc58eb101c256ec0ae944f1d4a01343058d4b006e1f84a90460b801235e43dc454180121ee42ee86ad0c1615045c48d4a900b03f40c6454180121ee4356860b01262d7cbc5944f0bba0fd48f08463090e350c6a38d451a72013439f859f01c2320c2b38561100a21fc69480391292289c2a048059a8601346a386f50dfe149c695850b141a006a356c65b0c96176c2ef822f0d5a0904121823d046e389c6fc8e1104125c14ad846ad845e176c2ef8e5f046a08a4711460b900a024c5af80090f725e2ca27860b0fc2024c06c8037001247843568ea48fc3024c00481a30332364c3f08dcc8c17024c004860b1182068c0cc8d7f0fc236ea460c0090f725e2c30588050126036401b8b5f289e478472786ad809a5482305c8050126036401b8b5f00121ee4bc5944f0bba2e743058d8d2ade0fd48f0807d08c63a8491594b11b921f1c0cc8cce8c17024c06c803700121cfc4a48199034e4784641978b0bba55bc1fa807d08c6159c2b08d010a820134ace887f1b1115062ed80630a82223446d84cd098e1ab4305861f1a0e347457796ea8c173464305871311823412680cd8b2456371a4a4c73f1292024a5cec8050126036401b8b5f00121ee4bc5944f034647845ce873f12932524a904b9d9a023a82402c09316be00243dc978b289e56ec40295af173a395468091e11d41340612180930346036401b8009009a52c43e380370f6e1f6c2ef85dd2ade0fd403f8463014e485c0068273024e0824b954b9d812600243dc978b2b762014ad781a301b200dc37a8b5f289e011437f85db0b3e394439f824317aa33fc74f804d29621edc3e387db1a1a14ac5ce956f1aca01ac03f8e452b16149cbc48d009a1b02840e48da899ff47840044bd58126068c00487b92f1603647078bd5010e00dc2ee94b10f8e5e0c05348058126036401b8b5f00121ee4bc585dd2ade0fd48f0807d08c648ac70780870332029c3e3880529623a842cf8e9e900b20141218d0c8f7300247e087b88f8b1f140554ce9848208e411f8e0b1a12397a667c0a70286021c6b380ff1b91256e6988d091a711ee600485dd0c961ee432c96e8900b090c11e8e511a12380a3dcc0930012256c3dc80e11d5d1ee63dc88051d812ab65568ab507fa2a8a402cce900121bfc66791e101260be44ad87b9289e560437a8eb71b223a8c01c804d100a372c3df85270fee33fa402c009199e4784751895b1d5e33a4877846301260be43dc944f2b02350440281d31ad133fe2ed8ac519fe2b0a6a0cdad0fee4c02674c009199e47843dc895b012633a4692cdcb032e3642674c6ff0dea1efc2938b9719d133fe307860d003533a675786510c9636440d28e79120e1b4467f8c66999f333c09a4a9d80a22a72667d7810011332e06f80d91a6930860ae814f1b552f66026804b1c352e5e3fb8ea296bf0574553c15b1ca92556117928d07a524c60708ce8900b126440248ab9d724c5c75248839c225e84724482b8b9a132636587a487e3196c32585df041e06e4156412d8bb620ac0968b5e81270024553809307e217145ec43f187e25e0426443f18bba01e41f847b992620022264c5b903d50a3608186ea81272a9c26480090bba3554af78fc11bde332c6e8823d0076379421480932b7e37a43dc8dd501c60a34a4b8b96851b03fc6d987c71bda17745c483f51a5e118c043828c8f73024cadf8de91bca37bc02780450bb6177c2ee81011ba61ee406e8d2f011600cc0838d991106376439f834317ae5ce4bc248838126013c2ee85df008a37943dc80dd1a5e022c01981071b3256fc6f4810101d21bd437f85db04a6492c2168de32f0a149c2858c648f73332c08080931ba6012c6f78de50852374411e803b11061ee440d95bd1bb2374c6f7823d23c221fcbc294851b31220eadf8de902a62e5a049cdef1bca10a46ba8ccf1a5e03744aa809302ae05646ec88831bd1024e6658dd10202374c0258def047a00ec02285dd0f6e4bbc0498db32f065932049c1011ba6013c2ef85dd012639140198d9901f222ac1a381cb1bbd25566f28ccf1a5e03746ba8def0852332c6e8823d009e0114328865b0c9630843689755055625546928e451b3235040d48ded2ee237726a0c14d0bba5e0c90b4d259a5e4c9451d4cd19bbe37440808dd301f235d437f865b0e02366408c8347120e53846ee838b0fb2201c19a83ab024e0e745aa4ccfac16121c6f64ccb9bde34246ec8fc12b7e37a439f94710ca2192c61086d119352a9e2648aa71be5332612b924a87e30fc432c864b01ea54f20dcc5df0bba013c04580330dfe1c040dc81b302312d7e2ed8b5f10552b3e1008c82954f07046b647e98ca2192c2ed86252eba1b4a2fbc6cd2ae5132600486510bb6177426487e9092e17dc553956f07ea57bc21a8acf199216e4a959560999300245ecd4952add231e33188c6959f3ac424c8ea485ef021417b4aa78bb6125c2fb8de309322b3a3f4c4c90fd200247e085dd001257bc05e86510cb2478425b8ea50bb62a9a5ead1e11d3d1fa626480bd0012194432c85db07f21fa44988fc1096e3ac4553caa7154a18345544b9d8bba0fd47578463090e050c6a248878bb6221a5c9c41d28e52b3e7e08de4910f1b2431647f79d6e142c6d647e9899219641fc8651017a12e425b8a80899300243fb87e9099235e46f644c9808e) (ReplayFast.packedGroup 6 0x379406d88cb1c65184e2f08bd28757033c1739337075514ee00483df0bc237d4aaa83431b350eae21d82e7038e036c068817f019e35546ea84ab09c21b2c6f942e7838e0b9c2d780dd02fe37942e58eb285cf071c06e817f0dea1bfc1d585270af60b9c30943ab838e05fc1d587b90f92203429d85b71b3120362db8de88f9300241ef86590c96124c2e185c11be514ee2ce80db01a205fc02c805d0012176c2db8d551baa378c443810107a2142cbc28403196a33e443883e7114a14ea3dcc1c701ba05fc309caf71bc90eae0e380d101ba176c2ee8023082a12d46b241c7838e350c0bf8d2f2ada070469380d71a8a008c100c42f2b2d071e0bf8d2f038e070469341c7838e34ac0bf8d2f019e035c06a8d451a6a16dc10081eb110e352c694807d02de05c4acb94711a72351c7c68d308403035c6a280d51a6a05fc69785b70a1654e46a341c79a5605fc69781690402141c2858d470b660eac69380d7038e3512100c2011a8a035c1d58d26840305fc697800907a234ac02c805d0756349c06a8d35110e352c0db8d2d020604ec3f58875080617b410043ab82fe0704697417f80ba002406c80d30c2605fc6bd8d27110e04046a58d330f72350c1e885ed0f9234ac0e68d2d02060eac406840329a65632406c7b91a86141c2858d470b5e10ec0b68544875705fc06c87c91a5601746bd80d31a4e184c0808d33110e352c3dc8d430bda0eac00483d1009e033c2ed8d29100e142c6a3843b117251c469c8d3106660d0c5b04807acc623ea1d5c0090bb6010c1d58a1c8f9305fc06c80d303a6349a1d5c5e11a6105fe30980e102fe24c4bde804f020239c470e88070756074c3e443ab8bbe50f47018fb51b160eac13993948f9303840bf8da90c2624c40808e1d2f7a39c432d87011b8e0e440cd81d70f923a22403c0e102fe177c309943d1c0624c40808e1d009e00fc045927901f25ef402c80cf0cb61c04403880d0fbe25246d488db1d120b440e580cd0b320e44a3249499ce200fc3df8a9d2b1e362c19a812691b701641a394e082ff184cbce80d302fe236c4508d630012184c4438d6b0bbe50f46ab85e11ab217b41b38d671ad6176c6ae89098e7e344a46dc0d302fe22846b180090c26221c6b585df287a355c2f0803f019e176c21d92a51aa25e746ac85ed143e22e46ae834317a522be0f7805d00b6206c40788bd043e56d41a9861e9143128c17347b9894e0b9a0bfc1cd02fd157e00483df1c0217b46fa417f809e00fc04592790c26040444385df287a015c06787010f7212ac06682b31212228417381d301f2002432c86ff0bb6365c6cd8d9d1b4e5e44ae281ef07a2539c5f5855f02fe2052173c5db0bba0b9a450c6130116033c25580cd05a20acc3dc804f007e49e407c8101110e177ca1e805900b636bc7118dcd1c163a4454e8d93032e3b2436588a1024e1f643ef8813101a188ca1f979f04e65dba450cd930bbe50f470583352aca209c73e417f801200f42ed81ef0bc21ea40bf8d02910f10f444347e187a20ffa3dcc5df0c2650f4045804f007e49e407c95c50c26040402c805b019e382471081ef0956033415982d11d1e0d1c356d6bd0271184e06f80e12f52332c719808b2b8a38da1afc5db06bd182e2ed85df045e08a4509454181b20244a05895a84035e746994093883e4aa2004c0092b7e00242ee95ef012507a62ef8a13287a0f4a049c0930a823424aa883d28127150400487b92f16513c04985dd04023aac0f48b8902d6351c9158dc907c621fc6d541e9840233fc750860b012600243dc978b1d56038475c85dd05f2363401c94b110020fd424381e91a8d182e00491e10a820d3c30589490402351c04980090f725e2c75580e1289e230430984632ade1ab46e483e312b636ac3e387bb10fe0be2356c0090f725e2ca2782010c16351c2a0834f1292230430984630126076c70b8eab01c2177c03e807f24560be4ad787b703464bbc05582730412381414097712b8d184e8778008840300243dc978b01261f8404982010a8200243dc978b289e33fc46086ad02ba177430980390f6e4bbc1fa80090f725e2c049859f02ba118c2438d4503462f540a181cd1ac9184e04982010b3e150400487b92f16513c67f88c102ba0d3c2ee95af171205ac1fa8d011292351423184c78f6e4bbc4ad420180121774bc180090f725e2c04987e10f720024bc5944f0a821ab467f84c71182024c0ae834f114228344a482010f6e018c977888d12b6184c6c4812f1b89184ebc588af1a1205acab78d01245601e403f84cd093236d46a986ab0d5e36e41898101062209cc6db82b30c2522be6c58d73093207346a742019182024c0ae834f1292018c44688af11b60802506cd79001122863dc80092f16513c2a086ad19fe131c460809302ba177401c80630f76223445788db100207a45c4820181260574004978b0bb635146a184cd09321aac3578d271a9a34d42d580e904a60c4c080831100260804139811f1a660acc1fe86130c3e228468841e98126068c0f444c79182024c0ae834f00125e2c02285dd2ade0fd4035807d090e35ec4a487b700c64bbc44684c71d3e35144ad8d011b8e068c0538143243e35942858e451b51256e0cc961a929300ec01b895a918355445ec4805832e20123f0c0cf126235ec045963c8d5b00248f080930012))) (q (ReplayFast.packedGroup 6 0x2534343966912a20bac130867f055525364d487f712a52046466895103260f9c038806f06da25cc021804503fe443c1a9898c89f727fc515870d00321c7c231874900de010401f804500e2267c4c3836b102226dc4a68f391dce34dc27d84fd138d26de03780730a9a15c4b85494d93fe2044038806f06d6261c0208045129a26dc0208045232e11ac8cd85c7234925364ff881100e201bc1b58987141a11ac020894d2026170480c4a0d808201144dbc94d202126864bf8615130525262239624926301249b24909a3d247dcb4c48dfa3be5cda36bc9b70dae26f246dc4ed2a21220e332875e905742bc19a90c8903b35bc2a947599fd25b1c83d4757808200fc0218ef304f63fe2300c3e701463cc2258cee91fbe06647e8433b82b6405200cc9d50032064c4d181231319064e037806d00e201cc4d8401980de01b4038807313620cec1e3826b00321d5c258882b0eb209ac1e3882b0d4e007403880730f0a073417482e50452562c36086c7032618042cb84ae8eb31c4c3ab86a70f4a15f44db89d5139e14b433293c30eb227344898733274112c6038806f06da0f1c1358041008a4a3cb6688cd0f4a16ac2d8898d12e627541a9919680330cec35383c704d601b401f8019003e0114039881d071e0e4c947870113b61e4c3ca87690ece220c0c982e509621644270848d08c1220e03680710f260eb4189481d84d60cec1e3882b13b620743fbc3ad0fed20ae353806f00da01c403992cd24452076353806d00e21e4c18981cd05c9206638495289023267c4c3835314550cee4d0833b145920362e988df103a4cfa405c3e723d51fde130867f28951f2e029804f0cba195417440a981b609eca468811101621843e391ed002202a23e4c3d100c621eca4983fe802b178400a91ec8c4703ac31147b9830e0c8cb134623885e129c26f4613806e011cad441138226521caee455fa4ae4fbc112453b829e28521f8d2f303c10dce3a792e2838f5ac455840bf85264eaa02bc6150d0e19ac38f925f12421f2c678930f2a39008eafc8356802f008c0bf80171b32071c067800907be196432580571b52035c6a8960b2baa122c0f58169017d015e011817f002e36640e3805709065064173c11f0ae1015e00b8dac804705fc00b8d99038e00241ef86590c9616dc6d480d71aa2582c24585c51b61005e00b80570b6e005c0679337038e015c1b9949f090657541f880cf244e009c17380170bbe0804a76802303d601f403d82092b163aa42af8d690c26035471343f1838e015c1b9949f0906033c913802705ce005c2ef943d110e5e7499b820129da008c2af86131cb50dce00b80cf266e0dca1d5c3432c2d0dce1b98057002e071c2ef820100463adc75187f7075650f44438ec12ac61f2466c43ab802e0dcc1d58057038e0ad4325865b055200fc09e83f087570dcc00b81c7053e38dc06a81c11ad10dce08f81c70c2e015a173c01700ae16dc06794c6856b38dc06a8d6880af071c02b800907be1964325848b2c163abc06b8d68831316fc0f54057802e071c06786590dfe015ca0c948b023e15c459b856e80af005c2d6805680b30a7c1db4057802e033c0f580572f3a071c02c8017017e194432d8b632d0502fe0338701007e1bfc08f80af0ad649e40c4811880af016400b81c70dfe1c0402b82b52baa046408f85ad2ca10166ab1801680af3ec46ad80d71c65005e0e3817f0dfe196c38085df05ce016400b8de501ae038c6aa8dd502020ad4a1e97bd02320e44aaf8ddd2e9e55ac5aa83a1148d005e0bf80591b66040c0e383ab02fe36cc0e385df056a355406a80891baa50f44438dd12f3a2284004817f1bc60f446f7805700b600f46e9978503de005c3d4887b102a57a405f821c80b305fc02c8de506e6071a02cc1c702fe01642ef862285cf071c0bf80590bbe0b9c29d8de50c47035c0718d551baa0ad407f943d0396334229dc1c705ce05fc1b9d2fb1bd90b9e0e3817f00b2016c067800907be192c2ef86ef1b66040c1b9853b056a355406a8dd5287a221c6e8976905ce047ca4f84830eee1dbc365882706160c4c15982471ba655ac09c88190c450b9e44388a105cd14ee1b9817f038e0eae01395c51bd90dce0bf8db3038e196c3808de501ae038c6aa8dd502025754bde8dd3023e37741c881d71bbe0d1c1b98ba885cf176c2ef8d1503b223bcbc242b5807e177c2ee82b4838f071c17380db01a2356c0bf81c11ba90b9e3dc83ab0402008c0bf800907be176c44382e72f3a39746cc8de91bde5e146f1850b19f23424acc42e78f72221c1d5820100460b9c0e380d102fe176cbce853b110620346d58daf1b3e5e44415488391063762406d79d110e0804011880d027a157a441c5db1bd237bcbc2882b8e7e2f5a406d75b023e5e7444382010046176c415958517ae2f34a26850b0382358a29dd79d110e0804011956b110614ecbad811f105636c41a18e248a77176c3098dab1b5e5e4429d89088c2720343094883af3a35740df8882901b00241ef83431c36388c6fa850b0e7e33f2100c6f50dfe080429347c9801235dc27e94791b2656242f08cfc8c2739541a18e1e8abf00242ed855f1aee1f24a2686131d71157e2ed8bc717922d642af95648f93002427e94792b122f323dcc1c701a203740bf8de5038235921d5c1c701ba0eac75980dd02fe) (q (ReplayFast.packedGroup 6 0x1042022c3411389010e01e846b08424e22020c5850f4900fe32e848e803f1c54b81401d9f360aec89a401992e609644ef8019139219ac38a85970b22166436b89ac8033276c4b98019003a01bc0218071003e00fc891833306d6464201fc01900de01c4323401f80320074037804100e2191c8124019803a0bc400c806d007e010c038879306220a9c03880730c5e00644af89c912e625444ea89cf0c2a0c3200ec2f10032007400f8073008a1a7c39995430b32165c2064045808a01c41ca82f100e618ac1f286770f261a6436782eb0032257c4e689a3131a097c16143e5808a0e5400c83e513aa257c4e689a30be226321f2c9a91936267409189f8808b01c41788019003a01cc1d680450f2618bc112969507c901161d6804507cb27544e489cd126625cc4c689510e1e183418b83530c8501160388019003a08941d6974900de0bc4022874f00da010400f80730bb61a7c39992cd2a86180c1bf862f0cee1b4c32f947b093e27544e1893312e60ce44d8436f8e464d8a19cc1250a6a40d2186c01900da010c038827305de07fc186910a85e309644ef41938ed24332022c9c907ca0064037806d008201c4039819312d624a4178862f008a258c2b3833912ca2564186894f024a1d5c804404580320bc44b4825912da15dc4b389650c2a198c020804511a213bc1f3819d20550bc600c825912da15dc4b3870b06de258c236896483270f9412c8193145a15dc50882f106de27a44fd871708d90bc60c9894707ca010402289fb05e226140928339205a27a219cc67f003201b401f804300e2159cb3c845285e3064c4a38c9b13f601c4039862f003201b40218045061a255c17782f113d2159c8c0916f0bc24422178c03f008a18020c9c19304b2277c38583e506720f9c178846d0aee11a449e42f18afa01c4039862f07ce01bc02080450a9213ec30a82f109ee282227dc3e723950ce6037807100e613ec317857d0a920ce44d0897712f6159cb23433980e201cc27d862f00820ce4504893913c61854092856720710ce6039806f0a9201c427d862f07ca006401f801d003e0114273852d067219f49b0856711d2124c376840d0caa550c4d682db13990ce602089e70672185481b44fb86de26aa234c46900de010402280730aee15f44be85491406049427bc52d205111a612c8a010aee27ba1f2c2590f2a277a1b7c56726510ce619c89e084b30f941b784fb139e1a4c3a4825912a2096c17789c9003201b40388311008625cc0ff910d08d244141d1893288d30e543b3846884b30f941b784fb003201b403883110d2600fc021867f2d1a49f415583951346096442b898c8817067484443a5866a0ccc79b436f874a276c27b840b00de010401f804300e21fdc13c827d1dc625cc1b783311e451fde4e4840b0fee1e644b981ff129a010c01f8f2500823fc4037806d126607ac0d190b08fef25cc4e4840b00de01b4020804300e201cc0ff8ffb126604944d844f7881613dc4b98273003201bc020804300e25d244e4836f03fe440c1988fee8c8f1fdc1b586468fef0104021832f06623fea323c0410086446419a90188abb0c64a3b44f7874a276c1f2840b04b61a4c3a4867708d309cc00c803f00860114ba48973139219bc0ff880d220a4434790910708861da4234864688170e9427b89db0cee157420589508abb0f944b989d506321c7ca3b8399126513de1d284f713b513ee1d289da89ef25441d6839509ed13e62ae819489ef268c4b983e5063251dc38f89d488a70c441554445824a5a4a205d44b04ca268a1d2c193131a00641d2895e87cb00644af43a58efa24743d795010cd627221acc64f091d0ce649b812512ed0bc64c1812512890a1e34386b2806b19d4959401988a6275438484fb067200644c9897923ea0e940ff8353062e4c7200cc33908a613ec339801913aa1c2438f82b3006a13e449387f713120e7c12e9369122a244c486930f1042224c8ef83e5050e102c4c78359133a1a1c30a921d0e8649c40af82f088174c3c2e98749273233dc8f28445132a18244cd840b13210d6601f80451bd65a644c8428787ca224c12e871f0e920c640ff933f06b213dc143935a8fef13e419c84fb0032114c4ea871f04d625bc8fa81ff122a37c4987898f246a2afc4cd86150bb61a8c4ce9127274a265a27cc45313aa006438f83390ba61d2427d897323ea0e941a983172dd90ce627d801908a62754384871f0e9201bc02280710fee244c449836b13ea26644bf8353074a1d1441a8353062e13e419c84fd1c950bc617889fc8fef114c4ea870909f619cc3ad806f00da01c4039892a89f7254446689cf04c2006422989d50e1200fc02186870cca13ec155944b05d60e5498d891511ba1acc30a89c889f7064c22989d50d022724a8d89aa88a7275400c871f13b6204427d874900de01b4038807312e626c44d5895108a61fdc4de89330e76268a408c9db09f626ac4e489d512e607fc4a6807100de0dbc0ff806d00e626c4408856726522634a8589ce929b01bc0368041008601c403989b112660494b7e44538cfa00fc02284530aca124a408c06f0082010c039854d28f23fdc88f8331222513ee27d89c913aa064c1f3807100de0db40368811131a2534139831312a60d4c4b94953807e010c022910f1e7209ec8a8494d80320f9c01f80430246) (ReplayFast.packedGroup 6 0x69c4294a9d8e6e149a516d3e526d90d261a98219069128aea1b8a4a91c7067c0d08ee08963238c258400f8576003a513c199032e3bda50ecf7b1eee3e147bc80a91efd28567cb849922e9284e11d823f2219001e21080068817102c79a48b18a6222c49694a1189d223149ef46dd81e25a4236dc67304b61d1c22486950db623b445b891526121b749eb46db8dca1b6c92d4a0d886a138a504c14903b1280e276937925a5280639988d2919b25ec46649ff92b649ba4bec6a31bcd0a56027897c83e70a540f982088987040c213828d28f2130a4fec15902ba057c7ee44b78cb2194425b478789324abc3eb840089bf121ca45443d81e210d4b0f43d781ee1b2421e84de859f07c416780530872082c3c3895b07ad27ee3a085a293f32bb41778b2690fb12f443e49f5ae664f8c9b549ef8ba607fc9f449c98d0e26a2354c6a913911c5e38b871b14ad27a60be837b259e23e24f3c12503fe3fe24f1d0e1204e065c84e41f983f208a24f0c64b0edd277e39587270e522f2a4edc0e90101275680c8fed1fae3bdc7ff8fcb033226424e7d0cf2342167c8ce499384ba264a4e6c053049602024e4c0cb26f51c968d896e5236d0dde0be83992c460dda1a5c88125021ecc1a541f583ea083a333c6671e2a43440d48fe08ccf199c0d28724938f0f0452149c3850226f62f08b10936f422485286af215925464a88f8904f63b524d8c687129126b601e803b006e3c9a4d5c9ab183e2f441dd8b4e935726ac59a83c1174926ae1df83bd165d26a60be973486931cac1a449a380fe533a2aec3990ab9268638d92e4933f446c8c38333203522ce48e84ed089222ca333d63520350d2e2238667098a0d2c2aa496183f6197a493d26d0d5e2812479c3a31605239e191818707191d5e38696a08e4b3f840d38eea8d170d4c39287448d1306a478845e78ce2543c9a945e58a6249b430887408b0351845cd871b19d915de13c832f15d514fe345868716a1142613085088987054c29f930704b111be06e964c86c30e44a7887010646115a1a5c5a5033211ba13ac6150cc61c2c2e9896112ba0d843448577169a1d2438f834b16821124b8e8921283633c498788dd11da057c2f285e7247a0a1c211823904ea130c9bb434b967a15dc5a6834b0ae61d5a2bbc34b0aee23ca1b0c34b16760d842c08b4c86c32cec1a58615167a249c2bd8b3e86972d0c4cf8b3b06960d8447388df1699267e5a1899f11e723cc5a0499f8b0e163459f8b4d0a62506a1b0cb4306c22cfc4798589168123ce59e84e90c2a174c3a58b25128e2cb23abcb3f0a5a506a3a0c0e10e8a1d043ab92e0918b18f431c972690ab302cbd88b2c8dc7040c0c146ada73e1b8a007c2331afa1f44060800d001e1ab240ec3bf2825154639586e3250e1d2427485510c7a190493388f31239129e21784a715b10de628a859a86ef05f4491885506ee1ba41bc46e3924650144628bba86f320741bc86e32df117a62e98335065a599c2f4499dad761f3a4cdc74f0d2e19dc32f4999a3fe58524cbc08f016d265612a82472621264e9a9817d2a910f7622883dc93230d0c29d46a1817202ec01386a0931f00dc01e8f492376121c8d849878f261c6c4c3498d8cca508cb9949899e9a3cb42f68f56930f139cb5747f9886a137a0d6c7f90359043608695c291ab0f0446a49858e52316a4c1c10303012606115822d00fe00c4207401980324a424bfc019153925f600c92da92f7006496e497980325d9a0dcc019037125de00c8e2e92e7006498f44578032115a4b7c0192c9525b600c92ac92d700644c048b9803222e24b4c01922b9259e00c940089e30064278496580324d2a4b1c0192699257e00c92d092b7006493f4959803249e24abc0192475254e00c924280670064019408180320202474c69311d1235610c88d492a309f413c8ece929f44b48a1494d96620f041df8ba688c3026c2304947a46e203447e48d58be623547564945803210ec963493d82a204e249cc59d2a6114ee081853a802b08f400a4937809a2e4a499d7790011186601d86189257198ca7d492986fa2f12493c68723f123a6394939c907b19ec41e48d197320022321c04d0c8523363aa92f090eb1c54965485f8e1a4f4a281c7170a0500460a680108d6303f435847e188321f8242bc197279501b6218806c90a3034c76f48358e8e2142275c67909d51cee3a5873a90231d2c90a480d8e1e544a093c70f27ed010e01e95f2802303ec093400788d651ac3e380a7000e004402147f785364e523cac46b08d9180e30183a9074e2baa3c9c71b2839064600c819125751d5e0ae815b0e891b5e17f95d4822707bc08946b1833e2b0234fc1972bb9197601c80df2f45191e97a801286230c4418982b304e65242321c41f0585131e01b84c68c0750bc52543ff8fa621d4061801107fd18060ab833306b517fe1e8841907d917c6210803d01c2056c3db44fb806e03443d644f782da5bd21e1c13910be0f0a277d49f016a0a84047449f87fa517a0e2c43b038911b606c895a86c3198c39185310d6104fe1b095b3027d11a62629353254222fc5024453a04a068c7a44411805600bc0ca43e5833243e2186c42307d10bc60d28ac0858700eca08425982a604ea063c67f00e70a9c15681f3041901c600c8051261501be06b8499018d01b628d85ff005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32f6982946690b3216465e4ecf82120652766d33d29d918b621f862c9bd737ac8634e5981ae038c7cb45bf8b7e52ca6e2cdc521f52f5606d80dd22f5114e22990de944f4c8c5138e591fad2ea65d48bd49d3f069c0d28ef69d3b05540a78fca9d3742ac81d819d1eb136a612992de9acf36a46b34e9982e6151274bc1a31e690c860c5832100653a5608f81169a874b346a14e93891a19f4248845107e53a460fb82249d1f065c0d2909a9c3305340ab905a979b2f348c24df78ad638ba4dbcde1136e37dc0cb8e189427284c5814da99b5240041978fee9d131bbc38086ff12c53a1eba98d549753037c5d449d593aa39749904e69833a067c7a44e5d93aa065c72cc1a31e15395683890550d5e41aa5e6d1310bda45d2485c90b17993946284912d0555393e1a391949c9b44047ff914722764144199835a9ba745dc6e980d51f6d30be1a38343232912f625e8c2e9b1743f48dd819b21552b966c58ae521b5374e6e991769af73934854410b8262042c6bd4e4d83323d5a725c1991ea1392679a8f5b0d5e3d4a719ce33201539162c2830e9c6740f435790329c6308fc9554e2fa3a6460c35791da9c3b0a7cb324e1baa3e461270cd00b0d5e40f23accda70eb1380e8519031032e43c2700d0f52066065c8524dffa07643f40cb90aa9bef26dc6f08197206537c6b6683b29bd7402c0cb90889bc740c47a8819d2145378687f90c69b9337846e48ee5034e400a6f0d0c11e1e06a47ed4ddf96ca2dc45ab812316fd374e834919b22923edc693c1511a4d37260d181a51e5d02de04680b69b8f123401583f2807f0b944fb803e813b115404e4d8b9b163d140cc90969b17066c6c549b58b7a26d26e2d03903463d5a6d2cdc32189307e6d28c1e9b873ccc0d190089b77192c32c848a8927192c32c84929b6f2a242608a8086b30e344af8359071d36d632d97b29b6315642b649598e021bfc4ac4dab833e41ea59bd58f166d36a66b383350662440a693c343001d2f160248bc48a9301e403a85489a3b34746939103047a45526d3d3351faa066477948e38b2215aa429cfe503523c62258c8530962238c77f8fcc9b4b3bd47a381a32045366e0d281a71ddd365e12a804e90532a444148a4a9b1b113cb054d8b834e3c22572cf1b034241ea3e2c7c521f129ee5728a7b073629726c4d56d096d361e1cc83a717e135ee91596ab07610abe325865b055d35e678c81a120f135de14982a10cbd35ce325865b055935c65218a710776298a29ec53d016935be80e8197212535b632693c48c931924b8f4cb99ada32e47f44d6dacfe069c0d28ef29973478c78d4c1fa1ba3fac0d48f1c968b18543088cb895c31aac57049d1983e2742570d59115c1104e218841284eb09d45a24bd397a62c5a6b3d105229a0ccc8014d65a9ba414a152d057230e0d1c89940c5854a03126b0cb6f09822dda647c6650cc6323a6acc155255520ae4158fd91fba0cbc7ef4d199a32356480e8333223934666ac8331065e3fd268acd192cee3452402c1551009357638a931a9ab34444809833523110a66a38824d05324e6c3824d41807200f401b8eec99f30834a4d8d40943b28747664bc5809a2f124e8ccf91f8605447ee485b93a2216c6464b238c2a2c8a68ecd271a39355ebb49755162134d600482a71a6a38ac71c89c31bed354e26084c5184d3436686823b048644a26a8c3410a75353e2cc95b89a8f02245ce4d45847e08cc85b4959823225624e8c61513a134460248d109a270124689490b81be242a6a1c6a726f52f365e6890a983f055460f4d37829e5c8c0f04bcd81c62f32693c241047208fc69b9116999f349c6674d1d9a6e34726a0c5df0e090eae08183aa9a6f49545934d27884210a48b84d1d8476090c8854d13809a012c8274d118096011c7b44d0da22a08f48d14d078476090c8594d0580a6091c040482b90560cc419990b09a0709a4a3f4d01807235c219dc9fd067533fe06e80e11e3d33e60ab8155029a410a4edcf532f923ee2027c04f13b533de8448f350f2a45ca668c0530101333e8bc842522d92f565ea8f7b01a23c3a665cccb199e037406b8ecc999f3c640688f809997036407080d31db132d6820906b1eda4abc8334c1f82b6053c7e24c0b809e0394040490ba186242c7ca4bd581b2034c7694bd385de2d225d3c155174d12f625e8c40979b03547c04bcb890257825e4c15503c12f1e215842520512f160238f6a937b09ec4de4ba981aa036c7664ba782b205348234b9d81861f34bc94b9b829e05747e44093809a024a5a1cb0f05de2d0a496c08312592e6615c82bf1ebd2e4e07884e297131f6c2f84b6190aa2d321cbc679072d002e0aa8091100a1f7c005886b07d12d7e0aa8197249e02425acc7e50a8a141c47d4b5591f6505c0504b518862146c2a5c1670a952d3e01e9388966f36cc6ec8d751bba0cc40cf8a4a8fc3192c32c848e8faf126495787d70fc12cd606e87ad0f761f343e396150976029a598c29b2d012cbe597915304724452597c23b047e4422593cb27165e09041199138965f2c9c895823722a92c9e11a8243047e44ba581d13b0466455a57bc1f124a12bbe85d823521992bb6a5580b69583078497b80c08bff52f42ff4ab184865b22202c50b2bbe534c202435b829a0d0402295b306b524e627489388d5b13a435648538962) (ReplayFast.packedGroup 6 0x2b444538a3687eb0fdc1fa807f2bb1392607b8e489cab054c72a4e2f81e238bca4f4e5582be410a53cca791f7539262778d771c5f4eaca554ae381c214ea53ccfb70b3e3e0a51dc50b07fd1f1606c87c48bdb3c342f68f1c873f29e4571839f14752e7687e81a52075299e394872b14cd20ce03c88329717034c5ce4989806e26244e545ed8bda3c5a389c7130e221c545c54de1a65e55326e3c22305c51d0e387871f2a0a1d0a699cd3316fa4a1c49197329b6f1a1cb9a4d4799fe313429a8c689a7350dca1c8aea9a672dd49a98b6c9a431e8c3ba48919122168267fc5310a56316258ccc8515120e9c5bb46038c062a4c58c83a31701243e03e93548ea71d4c4874bf981a6351a5edd28323cd2e663cf91ba95cf1cac5d746bf8d721afa22dc67b08b5276e4ed8ae696b7326c5dc835316f92b869db8be517620a4463b4abda9561b4a554d027213a06747a54a7394e629f653e82b9057e3b4253ecbf91dad29ce537819d14e60ae415f8f6e94e73dcc15d908094df2e647fe82bb1ec5287e7b382bb1ffd276e55e8a7d024629ba4eac6510c961fa436646bf8d7e197a488c43f08761b423b5c76b218a036c78d476b81be0364799462d887638b227cc009084a106475244bd8c1a4b1224acbab06a62dba246c4e925f111461e2830a86070c04181808087e749ac95e42fd8cf25bfa17dd28323f61d7217bc31f06322d6a103c2bf05ed02ae35582070156176cb82862d0b2e00241ef86ab0f465cc4bb5891085a700241ef873d1bde3ac46a58dcd07c636ba089cd391a5a34a469881131a650b467538a1e815716542cb80ab05a638bc10386ab05fa0a7c24687a3097902ae2c582d30e9e145c3b5942921e61da43b682072f32145428c8e2f0d56141c2b4846305fa09cc14f83ad2bfa2aa4b6d89db05f654642288cff01560fcc24a96a519ce07e426089d514e502ae35581cf05a213e40558e5d17b50bf610386ab05f91046724901887e710dc23c83f32bc6104478a49d5a646077c4ea4aa9a81252bc2a649db887e52ea4cccd21190d11468ea8f5321ea2b84819431188a212420a1c14329023262169c59505a50bf631395fd25821532055cccb17b63a745548de10f86078c0558e5485a738bc10386ab05a638742b885970f4254e418842d39c5e081c35582d301d24cdc17e80c90b2e02cc2c5856b0f420c468e98f59133236da17ec0e9295e56e40668f511b8d0b4e3558f191c5e081c2838f5105fa0c4428a94290a320b4a188c90729663c5217ec2071c5e3d4423186ab13b60f141d9829f05f60bf499b8f591f7e332c18849db840e38bc7a884630d5652dcbe1942923a63d647df96ef2906126428a91cc88a31144b5340ab93b602ac20d84c11dee3bf41ff8edc93335bbc0b6969a85a73efc8e691d309322662163c2c705a6197a717c6ab040e10ec2ca8a0e840f38bc79582070bb638bc3558f3115f210eca659429105a3b246a68d951be62b860d18ae09e8f176c3558ae12e610e0e1c183ae9e63081c35585db0c4932d6b8d8a3099570ccc8864b619f5e0ae415f8f9086b7455c82a900b06b645aa403c41b100d1e1e20d87868817102c8054aab99060df46554aa99d3a1f343f28cb5027623ec0818fd694e72aac5548a7305222992103c2070d5653e242ac8552ec62d8277ac3d10832100a74bc41b255507ee0fd80329cab4284817964d1e9d2c0e11f8b029c93068c79e4e339d2e402a6fbc8fb0276040c7e64de18ffa1ffc3f292ef1bc2050c7a38f6c9bc33bdc47d8efc97b73fb478f907d1e62412a103c2070d563bd2161c58b0ad9081e28c8f571c5e141c28b8e490b16395402495fd1bee50a43b58bdb1c66053447d87eb0fca52cc7198de1136e1ff401c8207058539267ab95fd28524cdc2838e551c6623ec3f287fd1c925ae46f04f579c5e1aac4da43ff91f60ffc3f54f518b1615aa7a6c7ff2d710b0e8bd918501c210a43d682c3046e443489882a304153d1e3fe87ff0fca4bbcafb813a9e73053c0f04f3191f64bacb264f2d82065632795c7690ad61aac2c487a0968b320c1be8c50891b2d14246400781ba001a190c187064113e6123927a8677055419d409b813613e227dc04709f5180611d86009d9b03b47664db58ca236d25cdc1551735266e2ed899a8b8f17140f241c58b8e071219ec6e906793c9e06994a286bb53dc1ae44c781b2131a02bc70f00ad25be39b896e9e4701340238fb293c31bbc4f04f2181ea138278cc5970f413c5628c81d89deb1654b684e2f8b2a3bd435596d129f238ba673cc831252339a4cccf5920763efc837899911f512f625e91d29e1f45ac82a834122ad26062fd89809e1303acb674e958e9e0eb474a81949deb1aac77a4eff8eaa4f9a77ac5970f450e0e3aa838312f21c12001c0032b193bbe47d8e938fca330e3fe8bc88dc702243714bf985763caa5edc74f022e2d4e04687dd075a06525a2c4371d265b724a6c94d168a30941dd8bda968b25345a94b1d97f22c7466193d5178121665a288589ddb05540944dab9dda36ac7f4819b1fa936ae77681a51b553bb681090db032e425a76ac0d301b23b52192d5ff064a07ec1544d53960a2c2c9a98b0c897b354c25e4ee1a72a32e276dd0f12062068c7a846638cc619a45884ed99eca3b6c0ce8f74923700a40fb891a9da743f47ac81992155)) (q (ReplayFast.packedGroup 6 0x2d6c343877b123a4a0448f889304de57543aa93ab244e0e4c01384550e02052432f807b0c4e495cb2982df17a62fd424a4bfb91c22d143b4836717d22afc3cc8b5b00460f1422896530efa2f4c48f891d092a224c9408bf5a64e2fd25fbc4ed18992fd62da8e030d5e2fae5d6923713f12fa6866908d202d2e4680b90cd03463cea5c6cb8d11eb23d40e793fe971b2e341d685ab039e59c437996a2971b16ac9ac4b6bacb6066c0d38f00969b2d34b5682ef16092d366338b4d18e92d9e79b955d21912d364a48c3293632d345a38b3f168226c459c4b0596362c2c4a48b048efb5ccc3be4b4b824e247a55fcb7517620d4c63b4a098e522b9a42fc85f16e527a61db830b2e22459a42fc715279e479c42f49a798ea269c63346e9a3ce5a7437449a7971a479a470c7830dc1217e48691df0efb2ebc3be8b3e8dc32d142c286e08dd31c545bf46e18dd232943748c6b10be1ba46798c488dbf136432b827129b655341ab425b84b611243a586df0dc21b94470967c8dbf11243a5930918b622dc36f924c934b1c3c4c2c1250edd23e65a583c1177921dea5a8a248dd3217c374885f10ee23e461e472f8d260f0418b872f275d23e617d8899874e2dca43bccf323ce1c545b7485f968a21dc42f92891689217e5a2857918be217c2bc8b75285a4d42374cc4b17061ba463648778af231e242fc579187d1ec601396408edf14b424640b9817202ecaea802700ea28223afc6a305c918461e089848be70494246453797da2f944d88bdc89ff2fb45f78be10a5a506c5f44023968a160c011444da5462eb2225cb3d0aba2dc21cecb0d073a4f545d8427584ea2d2219ec7b118e10bdeb7795411da506be5ba855d1681008e5a285850a6e2d140118c07182a303c2bc8c1b264e22d44378c252d2604945b54023867a14dc17b8b4500462f840d78bfd18260c6e993928712465a620d7cb4505ee14dc19e802317c233cc3a48c03134e269460287990e1a14b427f856724ea2d9c1ca84eb024a027c2469693198e1134225888f11320c6c18e83170f5221dc3fd87e72daa06bc0a7813889ff2fd49c18c00804727a455f874f17c2139c5f686770f3213fc2b3857924ea278460c84eb182e14b416d8beb0d2e008a27fc4e70af230645fb870d0a5a4d4448f886f09fe0f9c60b433d8a6e2fcc29b876f067a2ff46048c130be64c9a19ec75f0d0e49dc48e9281067a4c9c5f0433d8d0e49dc48e9281123e224c44f886f09da2fec602870d0a5a59549c3923f11f2217c9ef92d5083e0f44308817906791dbe29b876f16892afe2bc8bfe93d315e460842898cd20bbc12d82888edf15e45f24537968a161429b8b448e7719dc3cc876e8a6f15e429b857913d21cec6268c5f02fa13a4a2a928712462afcb4c8b90957f2b9c1cc83190e360d524f4cddf0af20e6418c8abf0e3627a45704cc78a5a5cbc6c794291d6927a6394817d13d12afe1cc87291876313c55f8c58998b0e6468b4b85ae6e31a239dccc5170a333439d8cc6984f30ec5b78b07184e1ec4621473b8e3e1cea29bc5371946312c6368f1d18f5345e3918abe9a2b437c7a481992135308e8688f3f0cce0664767909084d309a46e348e99a2a345a3c1c58316890efe1df817d11d10bde5a2858305ed1d7e38f872918251d36273874c85ef2d142c28b450af20bdc6528bf118f231ac624952f1a3d0bde2bc82f718462f945f18cf317bd0bde17b875f18da0e8462592d3250e245c9968c908ebf4a2417bc3a105ee05f431b8f1b175d18de1d087832d3a0dd61de8bba85ef15e461f8c5f1e4a3ab448e87af23e20e8417b83750c6e1d7a792c3bd17611276276872918b60ff4276849d2681261627689849e3b1c8c55f8b829847306c60a8c0725a64a1c48b952d265a308a78dc31f077a486a3a6c74d06321c6ca2e4f19ad324964a07484d863221322f9d2092e6d127645b849d11ae0b042f94abf89da05f478c8d1e909b0494b9743d987b21182374c4ed157e4c222a9c75b121a4a840be85550aa61914374884c906b1cc441a4abfa50e5c5a22fc97b0f720f149ee95450f96256a019c18f0eaa25ec3dc83c52c0a09bc019445d8c2a2afa019c45f08ba1f2c01949e989da0d5447c463f82fa27a431f97349e330c6438783558e9a0d5268fc17d1a3d3c5e1d884b09e1b1ee4098478b84d61e2a77ec69d2b71392e8788e4b214534966928dec9def563c6ee4ee9a04a437c0cb909a96872d0c6404edd8eb21da42584ed7a676431a768c3ad284d2e765ce91ba94fb29bc0d18a7c9a4f03546934ea7847e1952752d0912036067479f4e9d9f3245348c486af0ca90eae848918720ba46ac1d5913c9cbb3cdc806819d211535de5cd8ba71fcd34fe01c93bb0d611f8600483df0fc1216e42d8c8b2afe326a68ccc671a7e327261bcc3718f24d4c63549979056167c68c4535932e14d2270c07d00ea13821d2cee9074a3c9265bc6cb141914d66548535196d34fe6198b7d2c5e31d21cdcc6b17c60e6c5b94c1d987614ac61e4b1f810e022476e465581120612326c64d0caa1b4204ec26d01392bfe2688d3e95a310ac21391d093971924a36464f8c9e195c36845ed806e17b44e54a3796620a6c01494d0932f14c42958cb0927b03bc6bb8996914f0d0449e43f7811a3b3a1d4c3f7114e0ea41d08afe914f2c7c1ce8c1c87ef) (q (ReplayFast.packedGroup 6 0x26a446e87b3137626fc616950d24ba131412085a10b4a14bc29981df26ed05260a48c75162a30cc1d193530146111c45b8821070a2d1c93282eb050a07fc64543858e921a4c8f78c8a82931e0c34397331242247441088dd2502354c1d1814924ba30b4b128645267e30c20a4c2eb24ca05221bfc39924090d5618c8992867b317c6358c2b18ce246436c925e85df34cc68c9733123a4a043d78875186d0b6e39481250f261c6c44789f523be2fb440e8b468513112c5f042779636327c3348b83074616741db8ca50f42220c38a89e9121a154c9508bf32ae205dcb61427586aa55c20d6ccab22ad06ae38a8552813f23840118395168a02e42bc8783171a088c0d689e1035619dc39d86f304ea027c01a84d909d6096c13b87dd0a924cca13bc6df072628241dc8c5a806b11243a4837f070a00d46268b7118a6316427692d30ba622d40938bac806b028c33a8449264e22dc45a888110de00d4a03409f8e761c1c61e8b6f188e30ec5838c271886049429684eb0cde07fc2469693013e19149d9889484eb1d5461f8c5f18ee313c638827f0a5a139c36f84eb05b631cc34b95f9157906ae47080b9035a1e0c0118b450af22e341118579072a09d40bb8a1908a2122c34884490512289445b88b511764a1c43787fb1246155c13b973703562dfc04f93fa84ef2df46338445193506ae3a4973716fe323409289e7261a3bcc0d5931504ee370a13fc33d185909d62bc8749072a0bbc1bf93610de6589c185845109161a442248289093a09d4993809f116e11c4ab1813502662fd403d802d04fe09ec13b82091c0e23b2144caeb162e2c545848329162109d62248749093a4c9c45b882104ea322ca208b4684eb0a2413a449da772315c5b88b3d103e314a245cc4516de311c61d8329188511c63ac81c30b6e536c1c9445196ea31d463b8c4f065231c2177c463067a309cb5a838508a221f412dc4ed09d231320d6c78311c2008c5a280b90af22e341118567035a096c0bb961914320dfc17796b513f2122c1c288b7116a4a1c440886f124619d405184710b7200d601a849c8b731a442abccdb0ef50bbe2d382ee84b723845a28567004615e41bf85ad04b50dfe6148b6d185630b461a871b024a5ad43b7425b8ace1db42ab8579144e21fc09a813300ea009c3dc9343019a309c0ec837f1336096a2abc0bb293e3874b86807900ee1b5434b862a8a0b2dc462c8353175912766469569088a318a1c2caeb162e2c2c58483850e361dba245cc3d16de311c4d28c3a85df2c345ba8c5f18ee313c05181250a5a3bc212dc33d04b60bba19ecb0d16ea0cf4627425b8d2219d41dc825b13be391c59e42ef960e2c2c5748b130d2212720d6c5670af22e34111839508a20bbc0bb81ad13f222dc943888112465cdc6238b1724e630d2177c4510b5a0bba228cb7d18ce31d462b8ca7134a326a177c2ef01761a84a4f8e1d106626da177c2ef0f7204cc513438595d6049458441ad987e2c345ba8c2d189e49cc051812503590e0657983c115d10bbe18581491dad088e6258b8318da324438c8c7b089231744c28ca281732d1401188e10f0602e41c085790f324edc0bb82230d0e2e34504877b123e2474449928105de0f149b986f3293a27e45ba8c77176233bc91b42ef923a4a0449088dd02ee088c331868704ea0bbc3598cef27d64ee2177c2ef0aae5ab21c0c5b9171a5b0c2bc879906164edc1c081490b5614145fa43818ace36ac2da9421026a09c4a2894da81732d142dc80b8850f5ccc5c2422398ce31d462288b326a102e601180b9070a0e040bb93b7168a23843c185790ed21d9c1ca8799171a0d9c5048223013e57549ca96192c8a1f74245890b00ea48ac0e489d1178a1ce430884510d0e1dec490882111ba454c86281e710020a1c5758b1706a62bca143c6870cd20a2435a828712ba2ac239cc75f05ca0b7c34182130ef6216c490930f11ae24045bd8b131926325422e8c8888a31844b56877d17a61144b56877d17a6247c48e88932502155c1778b3f2caa2cf22abcb07264e2c22111d3b711c22d1401180b90f0615e43b48b8d13622fac50c897b14120d9c1c28381030e05dc3b487670eca1e645c88b5b157e1a1c3bd85b5039a247494089f90922530422187cb12b60ba42ab822309ca1ce477f4beb91c22d143cc830b143236924d8d3b711c22d1401180b9070a0e043c185790ed22e3450c89b093f35ad42aa461198ce31d45a38bb90c2231124d8c2eb06ce05dc3cc8b9116b626c42da81cd1db61d7c35786251b8926c61b38b91157e1e645ad877d17a6114648e849525024c9c2248bf70aad05260a489b081734edc5a2802311c21e0c2bc87690ece1e645c6836701722fac5a6845089174e5c245845521da01e49134451960a11444fc8bf4960b0c2c3138f0c93f328245ad86870ef6247494085b52dae09bc55f8b0513f21ee4b1b4b05960a0bbc4d887b9026511465ad8a0907720f142289269123a4a044fc8bf5a18a421c0cc8f3293f32afc5e98495264e2eb41a989f897d72e34b398b4d969a489c03a8134969b009c0994505936214140a4c693169902e64708b4514120d9c3b487670f32008c76e95d517d22d6c55f868717f602e40ec85b50ef6380c48f891d11264a045fa807501de0524b2987b917a61abc24a932717d52fd6504836717d2) (ReplayFast.packedGroup 6 0x30fc3a58c1d18761c6c092848d0c822eac39882748173028c01a8b6f18961ca43a48c1d1876139c38d87930a8e223c437889723be230c3bd877f0b4618e434981dd188e1f04406884d063a0f0a01ac035013f16145a24035863209fc05c82ef013e2d1493a80230af2028c5c68035044509fe05c82ef013e2d1493a80230af22e3413f431981720bbc04f8b4524ea008c0518b8d184d0bbe19e8b73067a2e041b0833d05de16445ba92d3250e245c18c436181460cf45b74355a4da206447f863526dd0cf6051833d187a1b841b0828798be112414342f78a560bda19ec35501461b8419e82ef0b2231e496988b5113e224c650870f1162127ca2f926d0982325c1fc8609193a1ccc22043618b220bba1aac33d01461b8417793cf122621bc3c9890d25424b4cabc433d8146312405182ef279e24349508591187e13b447b86350c8220d45d542ef85de2dcc177833d17010d2e91f96550486576a19ec2ef01462e0c5b79351123a1ebc18cd3ad16f10c2e9f18792850b0ff414242f791221e4a177c0a3276e0bbc61e8c6b18d2226478c42efa76e028c37082ef189232849a8870f0a62247c449868b17790bbe38a93cf1226243444991df26a2311c298868b17550a163c993db242105265d88ba30732052213ac317130d0976387868a8147166405141ab8e3e09720a4c4ed063205f413a40cb8c3a23ca051c7830b1e351c0518c4d18da317c6348b7309d21c6c092871f274e4ba2051c7830292163c0518d4708c61aac24b93b70e52032c4ba8b7516fe25c45b884ed10721c349d388bf13f64d5a065c783276e1ca40a480a308c61aac24b80cb09da4e9c44788bf11fa1e4c6a38c59135e26cc2d182850b41032e3c193b70e521d240a480a309a2118c065858f03561aac2ce8497161a26ec4df8c77074614c438782ef061e313c73991b509ce1e4c44e8897118624144fd42ef8e52113c33b83af119a2d04349877b093a247a051c7830b1e028c6158c5f16e6111c143425d8746097418c817d109e0dea143cc690e1e351c2f98c4c81471e0c065858f029206ac9db86770e9e1a6c05142858e1e1d02051c7290b3a0c3c6a385691d6e5b4c7aa80a309da4e9c45f85a30332068c8538a192069028e58680a3185906ae2ce83b70c061e7c0d5425ba86e34e45b241498f0616743d1858f061e351c75f8ebb276e052462f8c6918ce2dcc626825b0e3e0a1c13bc89d123d05269db878304ee16743d181491a8e0c3c33e844f0b1e032c14288cd075e06ac69c84fe850b1ca4185917f050a13b49d3888f117e23f4903879318b2315c3878926850b5ab463a41498b1e1e0c234834b0b1e1e0c23480cb1a6605241aa42778f06032c2c7827709160dfa13bcc6d04ee31ea0d5c59d061e351c8dc40cb850a047c3a793b703561a6c3c180cb089e52fc937858f05de113c08f869b24de1d3ca5f8729035e0d8408f874f297e113c34d926f0e5206bc27693a7111e11420d7c1af17c9032e14293b703561e0c17b858f019630ac5f18c5f18d22dcc2238319073205f438f884f2e3228b2065c729067a032c90692d908860ee43bf938d15c10cf619e8b7506c32d941df8b24867b0cf45a08b330732111219ec7290d2615745ee894917c90bde08f874f0cf61a6c2c782652c520eb49228a0908860bdc62f8c6913722cfc1b0869302ee28b217bc2f7067a2dd4b948b24867b14c4387833d0c721a4c5a08b39165a0c5c1b7433d8e1e1decb12891f1762224c34542f798ee5ca45a442db90de1e4a142d3b703561e0c2ce879f050a4cc417f858f05b60e6c177cc69070a2dca16dc4d125621a6c132929512f21f8414f9724850b06ac3c1859d0f3e13549db867b0d36163c2b6844b1d8a3b1c177966f0a62476499b82f683570a14227833d241a163c9db87830b3a1e8c0d5872911ea0b6a19ec33d0b1e4edc14281ab073a361c2388c9d17e231e44818db6867b163c9db82850d02113c3c184970eaa09944669241067a06ae62f81ab18cd0cf629f84630e521dec48f892311261ecc17785310b460e7419e85a0873b2dd43748b80867b1ca41ce870f13ba27642f28c9685df32843748c76850b09cc3c193b70b1e1314177867f0b3a0cf41ca82850697319c6158c5f06960a1a142c5371a660a1418c863f18e90bbe9db858f05dd13162ce82ef0cfe0eb419ec5691a410bbe177833c870b1c7c1c24469994631b463d8c3908d2327a24ec86f0f26313a1cec729279e1c5448691e723be5cb45a0439b87362dd45b2863717010e6e6c3839c86ff319c5858b7307461a1c6358ae70a8506ae5b9844f0d020dfc90688cd18d62f8c1cd866503550dfe5b98b3f10be31ac24e837f17c512763a786810e9209949208c65189a096c5d789df0e361cba16dc28905b62dd45be89c916c9122e2ce87a10c060edc2388c79193a36dc0bb848b02fa5b0c5f8448b86164d3c8b34471931a269a228c7930511112e6358c5f16e630ac44c87150ce21b643da85530d262f8cb148b3e888b112c2228b3288971ca4349920312922f721d0cd8716ca0e845c0439d873a31e45f88445863218fa1cec729279e1c5448691e723be2f943bf81af0772032c96c438597c6157459f434b924224741a5892286ab50dc1c28bed18ea2c541aa8c32870b1a1c29b89a907390a1639486872e6614dc49089230aba)))) (q (q (ReplayFast.packedGroup 6 0x14cc24592c30b3e066c01e909e86df50841e642b985720dba1e1d18707864562062c755018a58322dccccf1aca414c8018f9301f600e406b893087330b7c22c95d48587120c16142f7898a0bdc2dc83990e7e426433491648cdf03540718fa28cd319547d440a9a1a602a486e46638856108c8d7455ba72644b448d45338b3e066c84240c5aafa0312245c55b091614cc961455ba1823f7c01c92c2815342e485880a91e2513ce35590e32586375c6ea86be875719e4326848e870b0eac688838487572e6c2ad43859b92307c1208d411752199c1d58a7d260610ac5e381a507090eae1208ba9143a13cc0c243218642259a0c2c2bf2605000601c803700023bac76581851dc904fe5b389d1027e0eaa279c42b084a43920fcd62704d60b7c3af81f8823313cc19181188caf2b4421491d68c932cb45c38b488c8b1c9c5eb4641a76e18e431fc71f28b518e655f93b710ee0c7231bd1691f5a464c8328d27228918d62708134827f0d0409f4291a13a43840cc8f4a8357320c148835315ea2f3c5e881ab17490ce6641837d13e227cc19c45f3826604d4017802d004e01f403d8075016a489cb38820d0be501be4f18e030c6a43dc7f4815903b2148c7018f2314f20afc03786358b3e40d40cb90a680df43ac7f490f700de00e4b35415782ae5b148668fe921e2431487b9049047e00e407d84270c3b0d0449846118afe00d2001c0490ffa20043f280030f7517cea56943489ab3e0c85d9049219a349c862427b89aa09ea2f2c4830ad11576108820f00ee00a4913455b974e35dc0a98fc286770cec2ad91cf084a4712299c039007a3f8a245c48b20e50cee213855c82af0cec4fe815689a3057472a449fa1b2127c84a43ab89a241121ccc94d0755032e1d1853307325e9406545b98756469c8c3873f235516965ef8c4725462eaa0abd0cb02ae056c7f3455d884210a48e4455b884610ac8e344c5898a45822abc36107990e161c290d88aa721543334549977a2ec45d582fb177d151e5de92c517690dde5bb8999190e3104637837717cd150e22884458746111229fcb7707322f9a29ccb5707322e8a29bc44b07322fb42608bde8523320c5ca8b5d05222da2299c39907462bc20efc1df1b36214a296c4651bb90dfe8c4905f22be0dfc7d144ffa30e0a94142894d0a7226aa27ac6891fb9135641581a5034e3b9c1978ee289a33f1c0d18ef881970e8c1cc80cb15f62c0449c8afc889b167c22644c5a31641847d28d272281127e0cc8f42893b0574454430b86323bdc01a857f0a0e12741df830b032e07d428e844c893b41dc2cf9094892b1254198832f1eb912567b8819f1ec10f0e7d0905d1a4e44f21b7c2bf1f1d048680682a502420a120efd01d06de077a1bdc37b0785122e0cf8fda88e3141c7ef904521ae434c226814d1bee14543f390d90fb653d2234c4691af2066c0d38f0688d33d04849819903bd11465c18b6f16ea2d5c5b8844f8e565322226d0771efa434c3eb90d4889735845be4447806a0d842bf87a2888b2bcc58d8b0d0aa22c221bbc44906ed0e960f8891a871b31fc6438c4118de3144393928309d24f7a1c0cb0916362c34356827f87022c6a13dc82b074a068c13d8ff084e30e3c01a96c304e25514473865712de0d141c6857f0d1e07940e0962d293609fc1d2907f14e609ec574430b932e0c2a124c24924ad0f0e6b781de877f40747e88fc7203e3f7c1cec59f09850e6e42a8ea4870b407c0d18f4286ff349c89f437b86f6066c0d28fd286f741e40cf8fe486eb5b0cb4f838e86df068c7a043618b2e00d21a5c1250a09065603b822a81371ddc65c86f3011a0e2c0ca40998bb6026408b855b12de026c4b0433d97de0d4c5d14339884e1ef218ec495188d0c66845900d032e4322185d01f0666447a17bd08b230e3a748c742ef84ca19fc3248d6d0cbd02fe07780bf29e50b6e09e816924a61b4a145d019211e067479e4287af0236ea142cf9920ae003c899427fa0063cbc0ce908280e71a04039427587620edcb55826f0e020c8c4ff4223978212ec5e141dfa1e21da486b4193832643220eec1b703863b4205cc06513d5028eb419252806b00d405180b9187a2dcc0ee8591050d077605c8c69017231b40518c3d16e65a6448f88931a8e09745d7414982fa28b205cc03501720bbc0ee814903be2dd496988b52542227c45f8b7f093e2dec399828516fa234c1e48dde8293077c0ee803501721674177830f19fe088c3918149079209d413f92d313424a8462b88bf050b1304502427f98ea313c26082f684eb280413a89a114060ff462a427598e60a14627414999fe088c1b38148844731644d08c7682931c8c387814906a60c5c72b8e53130e313c6628be083bf16440eec03501721674177822317062dfc34896990a62247c48e890910de227c449928116da4b4c5ba856503ba063c1458b71061e139438695032d82429a0eecb8316fe25d44b88b6505222dc43869503270e518c0ee81df08320d2a111c0b9006a088c13a8793111e477c9db96991d5a0dd45f7427598b211345f04223806a02e42ce82ef014609d4187859b0a6209fc2b2822305160ce49db836709ca14145d6874926a2394c5a5427f8a624edc9a88909123e0b6c6144275817200d46518c5906164d42111ca19026613d48fe40b98172028c5b780350b22) (q (ReplayFast.packedGroup 6 0x403980b903ca52540478447006a0d847a887692d0e0454ab1874f0d8a1adc33c87e1006a07040e1803f08f2197c0fb8e912f2a542404e84f1153900fe01f80ca822b558c22386c50d6e19e41b080350382070c16f80cb0c561cdc8f086068197123c1ac8d6d022d023e00080732a6e52540f280b9006a162c22386b70cf20d8407694b308f657947a881450e9e1da4754808f29e658b40f982630c56379cb0684f10b2a2a7406685fd0386001442a83c28153045401a407380e600d422380011ea21d8c36287e10e9e3b74b598737026a01f403d862a8133068483a4073888e000435b867906c200d423d848700e602640a397971ea21d3c3b180ca813311ec35b86792f2e3d443a787690ec6197c04c82d705b20762039c48708f6111c00086b70cf200d4039874f0ed21d8c054814710fe0d9c59b80cb8cbe023c028851f0a4a148c1ee81fb0e0902a603987630ed2111c3a7848708f6000436286b706c200d40548de708be575412d8ce706ce0b8c1bf93ab00ea57f409a84c50616167c23840a980e61d8c3b484470e9e11ec00086b70cf20d8401a80998b2a56e40ec83cd2eca031432f808f244e0e1c03c807700ca25b431540739ea200d2000c073036e01cc2e2949503ca000422382fd006a162c04c80cb0972136c23a882d12d604f4a6382011ea21d3c35f81f70b8a07940298447044a25cc05440cb8cf21b4434e8697045502662e281e50cf203b424186d10d3a1a5c2b582270ed20e92039c0350afe01cc0e48361088e000403980cb05fa1e7c3b48a191b92307c120812124aa0a9c23a83610f3e28643b480350b1605dc22386790a0e0d9c04c845f04b62d9c55f93b70a0a18e4356871f027d026635c87630e9e014c0c28737133602640cac38912c906161a2822d0bbe1afa090c6790c9a193c36883ab13361a74116850d0455032e33c84830c9e1b4434e8697024215ac0c792550762032a090c76924aa032e0ca960280e700d42bf8073006a032c43f81159dba3d42065c0730002111c01a8f510cf21d3c3b18edd285204cc09a802d00f6548c34e86d104025acc39b822880e700d42bf84470cf2120c368869d0ca6193c01a858b05fa0d842b587690ec601cc241803506c2162c22386790da215ac3b4869d05fa56e4000869703b208b4a7883cc800300040de80010392000443f8051088e19e4065869d12e61b442418edd1e2d032e01a857f006a162c000887f088e0bf433c83610f3e1d3c3b487631dba120c327807390fe00d41b38b37028e075428f8525071e1c146ef837710aa0c94aff80cb133d000622382fd0cf200d4000869d0da212e42e084db090611d4039882d027a531c100920f015206d40d982de8153111c34e8361006a162c0ed879f2ba6379c673825b1cba2afc282831d25924c9a039c00100e605dc22386790d3a1b4423a847d0906170417e846306c200d43cf874f0b161da43b18de708be286495c825b1b92083c0548d0f2d4a1c7431c836716cd01ce223867900021a7436885c1006a3d44223867900021a7436884d708ea11f424182b3006a5a2417e84630d561da476e8de708be04cc09a955f2852096c017802d00f6052c5939659093e103c10686631a2626b49b880a880030004241844709b6170408a813d298e2c9c0e181b703ca111c17e83612ba601cc1088117038607040db80350b16111c355836108a209c424a83a31ace111432a8380822f096c1cd41158002120c01a858b022a07340e7844709ae11f42e082fd06c21e7c3b487631432045c28b83790a2615341ee80670642154a08bc44708c61aac1b0803504021d3c2a9954505de083c1c24115888e000426b847d0906170401a968905fa118c35583610a0e1e7c3b48edd026604d4aaf9429005e00b401380f900f6052c593840f041a48640398d13135a07645d483b90a86596424f80a90cc61eb498192c30fca2544ac682bb2099000600085c5088e193c01a86ab06c206dc0e081c3022a3d443b495fb0d1e272c1c78b2704b60bda08ac001038607040db80350b161714223864f0d560d8407694b3298e15ac5938769071e0bdc002c539276e1cac0d74001888e00d417e86ab06c2162c2bf8319039a073c4858d11000a594450c876903be272c6e48c1f0cce10a4120836713a20004228827f030a4c0c1d18a7d1ef9001618c81cd1a22242c0e78177006a15fc2c584470cf21b44341864f2d120bf435583610a0e121c2b587690ec62864002838b06ce0c5459389d108a204541e1837f0b72048415c8648822b11441b38b272a8a0e8c1c0960d041a4f2419d890b071a114408b8115034a401c2cf9004822f4b0c01c8a6f12b904567ed8331217d00160e781cd02ee00d42bf858b0ca2194c1b096a9022a045c879871d06ce18e4144800509fe1312144c539035f4edc6ef81af051221542a84319806a15fc2c5844705fa0c640ec95b906de04cc3d88134863300d42bf858b088e193c1b0831906960dbe76e856a869715ac3b4836e8633075c1dc80350afe162c22386790da21a0c32782fd06c2121c2b5876906de155c1b3834b0a860c6455f93b70a0a0c7499392090f010d2e223803506c21b442c5857f0ad60d9c4e88b270ed2193c1c8831529e20dec688890b0d065a24355850704e6583410693c90676122c18c83bf06961142245c38d0916) (ReplayFast.packedGroup 6 0x4363858b0afe15ac3b187690e9e026c05485950d821b2c35d850708d207640748375017e1d4412d96890a5a127c04b84d101920c0461180cb084e04ccb598ce7005a03e4290859f041217b40c98f13208a341c06e893081970a941a0833f209902fe9f88593012d026e1b3800101de00d42bf84470d821b2c35d80bf013607ac0a3874f0196041414395f8820b00d4000857f013602fc0a384470e9e06dc2ca81050152162c36083610ee61bbc6f092d90009026e05f8447000200d42ca81050152162c36086c706c2051c0868177272a241c14992d9060a286404d802d044a5a2404c8194821b111c0a3874f017e000401a8595020a02a436086bb03b221fc6d58d252bf1041636b95b8817f00d42ca857f088e000435d8105292a54e40de81090e9e032c05f85dd0bb61bfc37a810c820b00d42bf858b088e000435d856b0e9e1da406580bf023e2d349ca8b3681971d3c0779665023e5a42054c1cf0002070c01a857f022a032c95a816b01521d62065c44700021b2c0e181d7022a332c0ea81cf077200d42ca858b0d8e0d8428381172ce62b943ac837302321d9455f93b7063a11240658e4b253a054448e928126121554272810502761fac09f94290cad04feb39815100922b94a54813f0532343479486131f1504feb3987370a4248844c492a915de090c6bd41198afe5a2a08bc035022e1da40844117822a073c00081c3006a111c1b084b102121d3c3b1811702325b0cbb296b2823312c41e682ff04b614b4b594117822a073c0e1800109621be408b96c307220994346411783ae00d429086f5022a073c0e1844700021b2c2589429021211a43a7857f0b161b041b08507079a0bfc163825b093e56dc23c844d19cd04561b38001088e1b0436586bb022a045c1b995f91c3a00241ef8dba822f04540e78001038600d42bf844706c236acb458b4d05fe4d641e64115800204543b48058822b000407781cf0386111c36086bb006a0454a148b3702121d3c08b4115806a111c000857f01de073c0e1858b0d821aec1b081090e9e0454b619765022f02fcb3741158e9e1b0436583cd05fe378412d93b71b7e5cf449496b1181904262bf8f5080df17ecba84001806a162c0378447028e0d9c3cc867700021aac1b0810903ca06dc0e081c3037a045408c964f15523b64b3a8117057e07e43244119aac6042208bc367075e4b6472888550c6d04561b380c72402558c12d8184821300d42ca806f06ce00041b0810902ee04543208b90822b2864084c0350b2a01bc223814706ce1e6400083610a0e1d645fa967310fe08fc55f93b7063a032c34884490ed6054408481d9052218fc05e83412e3a18e44c58bb3124205e449884bf093504261b39673006a165418e8361036a4eda037c06f088e051c3cc80ed03d605a401a81452966525405c80010b2a06dc0e1810926b20464137962d28324eac4ad802b0726266c37c8703021b103c293410986c200040a384470f3201bc07681eb006a52cc0db81c303820454002814502961d3c1d78297054604fc1b380350a0e2154597916920ca427489291bf23820124081813b00761f94a504005a402215400291a880df051c0d78765072a111c1b3874f00020d8401a8595021201bc04681c9039a073ca52810d075e59143ee818712165b648798035000205dc1b383610a0e055c9db84510c7e18e480b919f20b2466c092811d084e167c375410da94a02343b287990e9e047c74a83ad052e4b648798737257204fc116817d19cd01be08480350b2a051c22383670f321d3c00083612ca62fa411f8abf276e0c7408695d5036a3c5428296b11a4a045c03741b587724a7448e9281264e1412086d35906ce2fa4047d3b70c7e023a084c1af028e0434915810900ea2d4a086c035028e06bc223800106c2043443f85950eca1e643a781d92baa582cadc811f052e1a741cc94ab036904360eb810d169905f66e9817d09a9043643f87650f321d3c9ac811f052e0f3434e8c61021a04fc0dad29f026a5acc03e85f8821b145c08641af8002111c0a3836706c200d42ca81af1b5605dc3208194835f19dc3bb86f10dde1bb43a7887f026a04cca1485f300fa01ec01785270d721b14717813f081e1424b444185830a590a0cad017219a06948c64185a31a458c7d38f45047e081a0bed17d14f2167c836914b1a4e467a0a3c03506c215fc3cf413f8d720804a5586dc8243536c248895f0725045e35c8e2e822b4b649d592d68197412477d8199207d03161a0873f2c2d02c664195a516ed02765b3966d013902669db86390e3e1cac3224001806a162c000407380e602647884001800256da047cabf0c7205f419e8b6480e7066c0d38f02807f0794a4a80ed1d525a42000c03f006a00043b483b1031e15fc2b540018c220004039803f2ca21d8c047409d89ea4322047ca19036e37240e781cd006a1654223858b0e9e1b143f081770d6e19e41b0836708a2023caa282ef08be581c13d8380811f154cb528737201d01ce01a857f007e06dc1b0803f2b9a072401a8361088e19e400086b7007e594423d874f0b161d8c04787dd1bce03141e686c50b2a07344858072811f19e403c807700ca3aa4a79862b0e6e0654b52407386ce28644e8874f02ee02c46f3811f018a156cb52871d0c720a248a682a5050900fe3088073037a))) (q (ReplayFast.packedGroup 6 0x274403c8075019e4edc31f854d08a218e486791a12032416c4e7919d084e22a4a3c811d0dd500b600080bf00e623d4aea8b4d006a00b42ca857f1bfe37ac0bc876d057a02c418e8e0109822d6c01a858b157e16542cb80010daa1b4c34b869d0f1202640bd823f0002192404d8197143d01ce01a85950b16165c063800100e605e401a85950b16165c0474073806a000405f887f005a0ebc14b811f0cfe16542bf858b0b2e1d3c0398635011e055a039c18503b20f3434e8fbd157a5c84421402d817e000401a85950b16165c016810d00e623d49db855d0c7e025c0bb86390242464204bd3b70c7e37ac0bc80971dd101ce01a85950b16165c03980c782ee2b849db85a50c7e21da039c001005a00d42ca858b0b2e05e40828ee8805b02fc00080350b2a162c2cb802d11ea2d3450c93b70c7e53c468a820f16d601cc04bc5770c72066c85a402d943202fc000802d1a2a096cae580c6805b00d400080bf2852025c43f85950afe162c5a6867f27fa1dd43768135026615a4293807d00f6052c017802d08f6120c243840f041a25f497695b90c5e044468e833b0192459c86f898f2692554a064c53f0a6e032205fc00f006a165c2bf81c9037a05d401a800f037a07242bf887f022d003e0078001006a165c2c5857f0b2a05241ca83b7053e02fc07981b703d605a40a3828a817f052400783b7053e00d42bf8001017e289cb2896ee817f052400783b7053e000405f8a191da505260be80350afe165400780010a0e062ca5b80f3292a06dc0e081c3056607ac507814902d240948318fab236e426c47d80d714e9062e01a857f0b1600040c9818a832b54cc1c5419382fa003c05f81951432064a0cac001074246ea0c9cb0504ca5b0c1c89409064604c20bec0350afe00d4000800f02fa064c0db8f510152016474d4193806a00042cb85950b16003c0c38147072a062e2b58b9c830f04840bc813f120e46420bec00f174200d42c5856b006a00042cb85950b16061c0be8395028e46920bec0350002165c2ca858b001e46940a386031b160bfc0be418787620e845cc417d8b2a162c0bb81cf0316061c04c95450d2e25ba007c0350afe003a09fc411219d048686781a52031003e090949503ca04fc00080350b2e162c2ca81b7038206f40e18f2102fa0e541b983b1076e09bcb5581470abe1bcc37c870122ae416c7cf913b29fe035461790191c32003a0bec0010292426c8318fab2322459c8d6866f02060afc53a88a6824304fc00080350a0e165c2c585950242073c0e481cd02fa0e541db8273276e051c8679157232a416c7cf80df057e064c80c81a311f63cf43f682a3105e446411c82f28327550491584e1233a273c2258c8119061c3c3578cf082fb000401a8597024216542c5817d276e18fc0bb8001163218e486791a5034e069479e90190bca55044e7417d828e4642090c001006a165c2c58175024104fe0be81e5027e0edc139803507620e5400085970d56162c2ca81b70382070c0a392d904de423c8ab91951f3e089406a82bf16060bd476f4185ac164cc477e8abc82fb00d409f83b10002165c0be87d5276e063c1db83950b2a07340a392d91f3e455c8ca82bf11f22d2478c8b3a82fb04fc01a859702e905e699c90ce82eb00d41ca80010b1616540a390cf211e066479e91a5058618cc0abc001233a423c01a850710fe416ca1491a1139e130a0a3d3b7063a2afc17d8ca12532152209fc6ab027e00040db81c10386051c0a4c3a1284e180a0a3d19122ce426c7d58ea7235904fe01a80010b1604862b58b9d1432362a08cd2fb0219032e06582a520ba0d0c89e41179ea236aa08ace8f033e41f2086c4531d3e3c7c0d48fec8213066c7eb40c9a1ea066c85240a9a07642ac0cf91ba813b054430e4095812a45ea04dcf87245242f204bc6f10dfa1bdc37f96b2812b45d47cb91730fae4222002c35b035a402a000c3670136025401a857f000a06dc04e8b9102ee16542c5844700021b1c1b080970a2e0de42208098812f026c04a80350afe00140db809d172232e40e481770b2a162c223800106c205d41b986c70d761e7c3b280990bb61cdc20389952d7e11049e88303271e147204aca19000b027404d80a9006a16542bf858b088e000436086cb06c202543ac8da701725e1cb27800502424edc55f831d0a0a378c34896b12992540c3958222800b026c04e80950eb20d8422380a9000a07041d792d910aa2aa2002c09d0136025400080350afe1d64bc3964f292a02a42ca858b088e1b043658361028e4804188800505fe04346f14095813a026c05480350b2a15fc223800106c221fc5d08ae503b21e7c04a83730d821aec3b28097075e0e4c37c87012d65025e17f811f012d02761b3809c817f042401a409d813602a401a85950afe162c22380010d821b1c35d83610ad61d3c3b48763017e05dc0db8a19013a02642ed87372d7e1104b528409064102fe01a83610002162c2bf856b0ed2026c2ca80bf1dba03cc0f280c906125b0c12d8e5d157e4edc18e85050c7e5322086c25b03562afc9db831d08921a4425d8b1d02922f72064c0350afe111c04d83610b1615ac05f8edd0ed202a42ca81dd27e20e6c06481058a722afc9db831d089e1412064c0c9034206a47e740c99dce067c78140bf806a15fc0008ba1285221fc01a8361088e) (q (ReplayFast.packedGroup 6 0x2be02c80af0b561efc0d785df034a50f413d87e90866040468582fc84f7194432585f6834b0024328864b0bb61b4c312956115f23ae46c984fd156d02be02c80af0b56005c13082630ca2196c32585db0bbe09eca1e939504e60a1c3668367171e56c4ac2812d050a29746f781a51b250a1e139801704c2098c32d85db0bbe18941188f05171e0a1a13dc3591a1209ea185c5db19d502be02c865b0e0206bc1c889590b56194432585df015e50f412a85f704631fa403e823084ab2e3c5248a51148e048c52e423184aa0daa057c6510c96176c369830b0c4a09fc0578af9073d01662d5805905210476004803d1be60474118430b8ca2192c2ed86d30c4a0c2a02cc0592abe0d6414f80ef14c201f403d89d506250d66328864b0bb61b4c3128af92b0a326a02cc28b00b2118c13082630b3a00241ef86510c96176c369862515f2326cac28d092aa207a41ac804b144237d471143598bb6194432586d30c4a2be41538009007a018c44684cd1d650d2e1a18e22868b00241ef8e791cb63b04704970119810cf637a86fb06790d0632d864b05565d14588433d838206f4744433b801237f42f08e7c846f0cec12182371c210cee72f82351c450cc62ed8a5714b2297caad868514b50c960048a5714a20f9c526432184763402168c00907be176cbb582d0855f0abc0048e811d9235344e18e0c863b00241ef976b15a90c2618493b686332ddc6428c7d26322c3a18ad2c304fb09e413e8d3086172be418542c38586061a118c2312a410c4600483df009a5b9c49f430b80122adc56a83e7153d0c2618485db257a2b4c5668ac515be1684394871127510c2648e89230f5e1ecc2d08aca86070a8c15e430182aa056c6bf42fd801237cc7598e0d1b2a373c731823b171257720c3c65b0c960aac00483df030d0406133810117b10bee11a82331c4d0be66e897692eae2c4217bc2530d9658e217ac0091bda3abc6e58d4908d612220fdc2af03f60022179c60305df002469e8dfd137a39f2173c17f001200f41ef88c1017e1edc90b87db2eee34a40488d2c81b705fc6ea80db1a5d0b8ead1800885af00246ee8e751b0636fc69e84fd0a810b1e00483df0cb2192c2ef800b287a5d6c24782e680175cf432d87010722098c00483df0bb628ac08f8571151a29dc231976902fe56bcadd8e0f0c1e24cc00542c38bbe51ba15cc65b0c960aa451542a782fe37940718dd48037002401e83d30f6e006c4048e051c3e523475c42a5801227944f683e7140d02fe05f8008853315fcaa742319c1a08c47124297855e00241ef86590c96123cabb8dfd153629340ff8a32852300241ef86590c96123c145c5790add0a266ee815d1ce90a1e70686191c490a166fe86191c2909fe73a8e7d11a2360a13dc65b288a580a0efc1df2e8608e46fc41539842054a138c00907be196471a853c82bf057c5538de884cf01340238d6284c7002421084231d55098617c8b2a84b700241ef93812e3628d2113c0d51aa9088e73c8ded034a3642108ce2b1b72066c6ea4207ac1636220fdcdd11bba34bc4e18dee83f3002401e93771a8a08fc9e341f7823e2d3205cc6f50dfe1c0437d86ef037a02e20f9c617023e0af20afc15f02ba37620efd7431c4d0776350811f0add005640488670029054e6f481531b3106d602580491b3906be77b958f1b66067c6ba41ad823e02ea0d0c4650a5a34bc0d08db2804716742bf8022833b372c6a4819d1b2106ae6e08c828327128c26e418b80f648aa0c3d76b2e362c4205cc0b90382258a0c2c5db0c4a216c76040ad92fe02b4057856d0b1e0614328864b0d9e20fc36941858b221e7a0bec17d0f7e21fc69241178ca2192c08b417d90fe04220bdc5db0f4a216cb984179853e0af20a3c6510c96051c367406980d601a4754417580120f7c32c864b27d9055e6f98d95032e068c6e789071a9905260a48dd902a236620a4c14f02b6367a0a3d75f0da504fe3f28258822f146408b412191c61e7a08ecd4d1be606646e741179222152a08ac76d253504366878d2f1bba06a46ba4109aaae37b2014c0f5246100860148021004e099c22b4105885e031a079cee9022a04247f640c9886a1372063c4832a8d02fe20c84231d4102c62548f20815719ec41e82612449026e0558e44811f023c68a4099a492103a04bc4651aad024e11b809280030d9c000403580fa18aa016c63f276d000601a857f000202fc01681c3037a07040db8595012e077404c826f017252540f280f32a724e8c184878b0cee1a74b13897305d2549c37c87032a12149a04cc1e504de08240fc82251426558c726800516c219245968e4f20b5025e01a858b0b2a165c058408f811e188483e408f8336069c785402d805a00d42ca858b0b2e02fc00093b70c7e025c0bb808f11ea4e54063408f81320fdc0478186812f00d42cb93b70c7e00b42ca858b017e000405888f5012e2d3404d818681634edc31f8ae10b4a5c7448e9281264e4afc5f0402d800200d401685950b16165c9db863f016205dc063ca190c7204fa058c0350b2e4edc31f802d0b2a162c0008097812e026e18e8abf2992141204bd0cf012e423a04ccae1276e18fc2d2971d123a4a040478a25219e025e0cc8f3c80e70f1413592d6805b00d42ca857f0b16165c05f80010a0e01cc47a8b4d005a05dc0e487dd2c8a) (ReplayFast.packedGroup 6 0x2401e83df1a6a077c177827d16224b0c02696e68037003c00a86510c96026c00d830f288615ac2c489110f35006e04d80a7001e0054328864b0036025c3d2815f0d561b4445080bf019602ac15e80db015e002401e81df062234d418a82ee8157192c32886d10d56002401e83df0cb2196c2ed82731ae60aa4ae28fb50906022c13380ab022e04346ea8d5501aa13ca08bc5db045e5adc0f4410d82fe002401e95950f7638ac7138db91ab6200476140cb8c96194400d8015014e026c04b87a50da2228405f86ab02be003c06582bd2ca20682065c009007a09cc6b995c51f6a022c108826719d24b0caca8226812f006c04d80a7002a196c32585db069e3424154810b01960af469a82ef04fa2c4404b8a3f147a28e49be93ac812f196c32582a900120f7cb2880968197003c00a86510cb61c0432586d10f361e341c580ad0196558473e95bb075102b600a8fb50159042e32d864b055200241ef82f88197368c8738ace815b1f846d8401b81360d7c13180a7002a196c38085df2d160e2c085815f0036581c65e8ddd2b8e0c6200dc0a7013600543cf968b06be0a9c2ed86250c12003c328865b0c9609cc6b982a91f6a02b40fe82512b16006c2a382e1036a08440fc80cb2f1e353c0cd8e8682171c0432d838b054e098c2ed86250d56002401e85d10c963424a6b82a9086632f44608ddd1c5639b414495c71bfa39c41e88c831512321463e837d17ce08e42f184cb27121d8498140b99ea20c3a053c015001e026c32d968b014e02e4b288df08173026c00a968b001e196c325979b1f6a0aaa053c6f50dfe1bec3778cf900f6042a04dc015001e026c35580010ca2192c13a86d3028e55f41f797a71142077c5ec80bf02be09d43048009007a176c5498a91151a2a2c9d692c51c7a37cc75e8e63122a05fcaca9567261e4c0c0ff884911360d7204dc0010bb618943d28274801f0054090800f296602e2007c00f0136192c08f8651022e04d436880a7057a043469a82ef04fa28c209ac11f0bbe08c208bc5db0c4a029c0a4409b801e1da400a81210ca2192c04d8911034a1b3a04dc76900020772007c1350242026c00a86510c960504488811725ce003c3688595036e031c19e400f8ca2196c32585db1d52535c128824b171e003c1548b630b16165452f8a2f1482293c36d8a52828304d404d80150bb618940db856b0b221e6c6ca8dcf04ea067c74041358136048400a86510cb61c043258001038604d448881b725ce0e4c0a08157905a1b420a0cea90b8e09444ea8157076904d62ed86250509029e2ef820e81370484053809b002a194432585df02821e9448886d102f6083c1068d73026a268a0bdc64b0ca21b4432d82a9057a0bcc69a41498cb6192c15480012ac238e473e8e0b287609e451741418ca2192c367817a814f026c09085db087e3aa4a6b8251035d026e00a9651002a048411b827f2ada13e40008009007a1bd432886ff0e021bec32586ef01360a1436881170606005c0a4959d12b2258c041862d0c16118c3db92ef014e34bc0a08d2a850b26d413a409b802a000413a81210a52194432d864b076e0aac04d89110da212e424180c70ada055c2c6830881371e6cab0809b2aca296a13fc00104ea194432581730f4a24442a642758ca2192c12dc6cf2ae508de00a941f024106969e48ea882af005432d864b055604d62b58587018d04860ab80150bbe069411b8121023e096ca6380ed017306dc05c4121826a00540904237834a055c00a85df046e047c1b3825b8002083c5c78a5114ba295ca3c89331d7108de0d2813502ae0054b28865b0e020e442b884630ca2192c3d286d103e60ab465e82d6834b00540d2949503ca3aa20d2c1570bbe069408f8231ac0e342c0d7cb8f034f000452541a5826a0d7c0ab80150cb61c042ed9651072206bc0e3973d1a1655f453b8a7b171e294452f88eb14b1055e09a8015108a15643b485710ca25a2c13a41358ca2192c0ab86cf0269055e00a80010ca2192c2ed86250da607cc328864b0bb61894369865b2d960944155825a802b16a400a415382ae55ca00ac5a7002904d600483df270203fcb98411d84a61bd437f87010df61bbc478943112c503fe2ed8b29061500562d685ab002a054c08f81352abe0d6408e80ff2456073c6da9682823b21fc1ac979d036a192c37787712e0a005c0af82630b3a047209ac0150c961bbc3b8856702a604d4b82811f034e06920eec5db0c4a55ca0d2c325034a5c520d3c64b0dde055c3b841a58ca2192c11886cd256d04d6325811f0ca204d20a9c5630ace047c32887010c96177c0ee96192cca02ec03c80771d52082436881530ed24e2c0d782b904fd054e08f966506b2047ca2280ba826b176c36983590c4a0b0a00ac5ad0029001e0048eb1000e352a096c7e100120f7c2ed9577067639f442c8cba815f07f400d40599be6069c6a64023aac20b4a00ac2910b56005200dc5db151a2a4c54584bd152100560578299015e3ed402c82630b3a002401e86f50ca21c0437d864b0bb6177c377801702a6008ca1e80ef034a5e740da82850d9a561411b87b7026a04cc5a6807d004e09cc05a801b08c6141c1ed88ab11d255840968015074e37f2142d4c30fd10696aaf80ae8047196c38083910ca2192c2ed86d306b218946848af90552008cab0839f1cf9))))) (q (q (q (ReplayFast.packedGroup 6 0x176c3128eaf1d82006401a846b0d42352201ac5db10b232eca6a8cbe8017002c011c0070b623b1200bc5db15b5002e00a85b5002a008c3cb93b70b3a002c01a801700f201f4003800907be36ec6f68eb702ba014c915827105e9014e00380091b2213f402940178dea1c0437d85db0bba1bbc1ed857b081d002e005800700120f7c6dd8eb70846167437a86ff10fe36b45cb85270af20164470801680b30a346548cd719ba4efc669400b8012001c7518eb7002a008c3cb93b70ca2192c6c884fd0016016436880071d463abc00483df1b76014c07480ef1ad212dc0848499154501660038eb70012364427e83df1b765d1c029c5db00a62a5c5578abb07e62ad2029c0071a4a522c084400b800e3adc0048d9109fa0f7c6dd80230ca2176c95d85730aea06440058aad0766042414f948b2e8e51b201ac5db0bba15cc2ba84148047001c0c240198bb6189400380091d6e3b046c884fd01fd005e56183e71531002e00380090bb6088c0054015800e3b12005cd9109fa2ab2003c00700ce002c03281890029002e003806700d6002c2a68015800e003e000879100d2015402885db1276252c4a089430c1a22aa005c00700d20154029806b0bbe16ac2d385a913aa002c57c800f05a23b24740943d00b25582007c5a9000e01a42d585a700d627540058af900aa014cb8282d080171e44034805500a2176c5058a23145253544554007801e001c0de80152f0e5e7400b80190bb60004a38800b14ba295c52c8a470c1a397c1a58dae80170054bc38ba1171d001e00b8019001e192c377800b0002001c08f87712eb60af436582f72ac239f470597ab0c52352a003c001001e002c003801507de005c00c809700465d6c1f780230bbe50f426485db1e8e561456e8c9b27e25d2c5228e25043229b2011c2eb006a1b2c0114097801e56f4003400b800e005c007800b023e5d6c3808001169a0a5c32d81951455002e0008007002e006400780150bbe02b4a14800b287a05d2005c27b0cb61c041c8800b169a02aa005d79d0015008eab097ab0661002eb4587a5168a11646b88e8c800f005c00c800f0c961bbc00080070016047c3b8975b057a0bdc3658b8f2ac228bc73e8e0b0502352a005c007002a003c2648007001e005c00c800b28e20aba00dc0f7012d002e00a81f2800f005400780170002006400483df0bb6006c08f975b00161f840fd8367171e0c0452a8a5d14ae2964526860d0e425684bac823b000d002e08f975b0002196c38093950722071c12a8da90015006e00a800f002e000400c80af00120f7c39e80010bb6006c5c7892f14aa297c52e8a5714b25da430688eb02fe0c046c98e0b0642397a00dc0011b522d14b2882c6802f003c00a86510cb6005c92981b72f3a05a45b1833d053e028a00bc00f2e0a0054000801900120f7c00b95bd00360fbc04d87690045026eb8284c9006b00241ef8023ab0a5dac56b401b80020064328864b006a003c00b9705002a000400c865b015a008cb45801b1be1008e328864b0d9a3d1c18e4017802e008c37a811f0dfe1bbc1c14097887622e2011c0170ed2047c007802302f2228400a80010032196c38085db0bbe025c1d7839311de026c37a86fb279a4f24a188e88813700242ed958515ba2ae46ca84fd2899025e00a800f0032008c0bc80170ed2054c08f80f71142000437a86510cb6094c08e95512cf6234c17484ab012e05cc14a409786c615941714017876e0054b288019001e5c1400a8001012e0bfc4aa802302f25cec18282730d96228427c8101001200f404d89450296059c0b9801712b2044c49687b6813709842b884631be605fc17392170225025e3d281528047000400c86510c96008c01ac7690bed008e00a8019001e008c0ba80010ca2196c3258907006a1b34b458df0806b0024bde89072e0a55844138d931bde3ac46e68e0b1ad6397c34f804704762e22011c00f002a006e14f81748033003cbae807d110e176c1839761002a00049298e171511003e0078015004604f43258651006a1b44007802302d2006c377801501361dc408f865b0bbe561c0f294952ba206dc104801916c634d4096836d017209f406540238036005400780350136047c2ef802307de228415e80bf01b6029c355810b02be083c04b410b801200f468488c1021634d467482ef04fa28c442e8b0e814f047c32586ef01361dc415e85df0f46029c10485992971029e2ed810b1a6a0bbc13e885b2eda28c2011c015001e006c01a809b023e194432585df0da2029ca21816d2a8221fc03c807f14c2082469a81a119d2008a053c64b0dde1dc408f864b0ca21b4432d85db2b0e029cb15885b1c7237bcadd8b42814f192c32886d10bb6042c42d8e391cfa56ec7058279161d026e328864b00021da412d4035802a176c01a81e5013500d600785db014e062c01a922a814f003c00d80a703ee192c377877106be047c2ef96070cb61c041c881a1015728ac14b40a7823e176c31286510c961da436982bd0002047c2ef96071969006e0078015003604f405580a7002a194432586d10f49032e2ed8b1129aa2c8c59040b98bb6177c11683cb1cbd02ae007801b002a04f4053801b002a02e432586510d9e2be464d95851a125c240c340a7801e006c00a86510c96176c31282db0bb6171c04dd4950c55025e32d864b055a) (ReplayFast.packedGroup 6 0x61607d94a9066620da0bfc50f152505f604480fb0ffa1ffc3e687e50fe21f6c76f88fb0302004405087310e9905ee081834702710146042804701b200dc028952082f30afc00c41758ace13641ab84eb2cc21b5434b95ef087200ac3158077244d042e33b874f24ea159c1ab810b09d505a694387b3114655c42d185a115c64a9a0b0c7eb057e1f4c76f415f83aa4b320acc0011485055e23f8473014d02ae54a8a8701562a0a057ca95015e2a1a058c3fd1405026633d80b08043008404c856302a7000454340218b0a00040a989db0b062a0c2748a7114c62a04395802082a716ac04c80010ace2a5453f8099000223d454184e90e961c5c5318a4b14622a2c395831713dd052e5258a3110162a2a0a4c68707ce231a08cc11901e5051e5408a8511aa2a32010c3bd18b5001e00380208283001c49e4135800e3922096c0071c5d048e00387528243001c22d411f800e27fa08ec00715d9045e00382ce8227001c277410d800e5a42085c0072bf1042600392948203001cb7940ff800e52fa076c0072c1d036e00384ac8197001caf140bf800e54ea05cc007295502c60039244814f001c32f4099851602640538561150d029e2c28099152602640538a8309d24ec4a15857f158d02be5479285150102b64e38a62815750ac54240a781322a52051c71f0e5629b204dca9114e24a8c53140998b3a15fc47040978246298a03ecc59024a2dfa03cc14f03cd01ae57f86d480d3065c9fc4023862e008a033c5b70161016607b8cb680ab1a8c1344053807a1f22028c047166900fe38c85e8806b05743234017802e4f7a011c3c1069100660698ac0802f18ec462401582aa1972007c23f1381002e7708daa8013107420240078016002400780070ca2192c00b8ec1002a232c0ab800b11961e9400585df023e0794a5982090069005e007941f0013001c007800b00120f7c00b8dbb004604f40038ec100120f7c2498dbb08c63adc00586590c96176c2ee8d91003213f40ac839701323a8c00a86cb00b206e415a402380120f7c0038052802f003c0118069000e3b040048eb70016364427e8017007e35242358eaf01ea531cac98001157100fe0038ec11d6e00246c884fd002e056400c8423001600f4a0c80ed2c66582c08f92bb1b9635a4023803f002a1b2ca638e37056a564c72d824119ea338469f85e7280500fe00580ed000e194432585df0da2531ca1e8e1d0689008e003800f00165d1c0118b9f1b21008e00380231a92002401f846b00a23aba01fc0071d6e002427e8001152d008e2ed86250df6002c328803e801f002c003800907be01547608023001e16dc6dd400f800e003c6a4806700d3558c0054067800e3adc00580091b2213f400b846b0fea3aba007c00b1d9a003c00c4055800e00241ef806900ce36ec02a40698bb6189400585cb0b9210fc4ea40558bb61894355859d0016001c0048eb70846003c6a480671d5e11ac06e84cd1116222443492ef00aa2394b0e8d91010e57246e540558bb61894007800b2ac6001c6a48eb7001236440ce84fd02b206a402a40678016173400a4055800e1bbc2ed86250e7616742ee8caf195a32c4659870b0cd61d6c48a88d700aa0fe4b2485ef0afa4eda02ac0071d6e002c0048ea307a205840d88b96801f00240038eb708461bbc39d859d00163b34b198d912576372c27e80fd001e067caa58aaf15722aecb4e80258b0a4eda007c0072c1635a40238eb700163b346c881590012506413984230d5600f473c8e1d054638dc15a8e0904724b0a005c02500ce01ac005854d001d00d6003800907be5c041a04025800e37b40bf8035001600241ef830f2bfa4f242838055004a020421d8dbb0016176c00393c92e9a3b040d58eaf001201a4000884707ce12ec2358aa5040e3522012c009000e5d347608425007a176c2ef814b02da05cc0b38d911cb636b407d824312620d0c012406980020024032c0651541015601a80690016001c9e4974d1d82000402a4069800e00d400593c92e9a3b0400483df0dea1bfc37d86ef19da33e4b8040558bb62aca01ac009000e0154231800b0bb600d40d595831d8a37b475b817f02ba228475180590a5613f4a3c8d91000221fc1008ac680b3001c00480ff00861b2c1208e3680ab00d402c805480cb0f9c56b4059800e002c2ed80350356560c75b88a100121bd437f80590a5613f4a3c83e71b224f8467e40598012001c00585db006a06acac18ded1d6e228475183d1009a05740bf8ec5084a00f407f86cb1c6e0904031887b10c20fb402c8507280618342014059806a001c00585db0356560c75b88a119b22e5c298817d15710156003800b0bb606acac18eb71142002437a86ff002e14d427e852710fe364201ac035000e3b0201ac00700120f7c01a80539b7601461af8ec4806b00d41af8014806b002c00395831556098c2ed80090bba37b475b8eaf02fe05742358d4900a200d4b2484330bfa141cbae94d71c420bec19c4051ae8e06b201ac0070016320c1be8ded1d6e05740bf86f50dfe00d466a852702fa191a01ac00b19060df40038ce50012338c2358d490e162e5c3df92bb26ba337a005c00b006a16bc00740358016008c003800907be36ec02a80510f222e5c152400b800e002c4f085b50016001c4f085b1000e002c377873b023e001c00483df1b76)) (q (ReplayFast.packedGroup 6 0x6dc0e1826f004d010e044843b086e45ec8b992af07a24d9a013c1c322d6000c11592cd10a900160db908903823e5c04481bd20aa040c0e1916b004e45fc12c87eb0fa600148bd8e59255e57b476f80c322ea44c41598497130206dc84481bd20aa040c013917f04b21fac3e981c11f2e00148bd8e59038645ac04495ed22623b7c15991852bae44b48864005836e4224013800522fd009e0de9055036e070c8b581c11f2e000c0b88043009603d4013404b82e2000c0d0804b12ee1454909404b838245ec72c81bd20aa06dc7cb81a122ea025402f841b07fe13dc8054043887610dc2188094804f3344040913105be0b042334005837a415408182590fce1f6c07a81770a5206840f594c7292a04f48ab81a920161ac4050918322ce20ec23e8a0d2a2a243c34d81150d9d000e013916b00a6402c021917f00064224025834f045e072482a800501f60944062918480a7000c0c59088808701ec03f81a10a99009e00181cf2111000e02980270006010c028c4832305010e021805122f606842cf917f0a2a268a028c1a11689009e001846302ee012c79a81ab218e3b5c0ad846d25de1ffc87c40038086012c03b807f034201b40888f970356064c86380d302b605dc117807b00ee01fc8bd80b700a202d40018027092e515c3e887bb007204c48054051a18e3cd476b80508007431c05d80b50056103428380030a464152001c0d302b6040cac680030fd63b0ca5491670546443205bc4212c4245ca036c07b00ee068403681eb218d01b602181a1094e45ecb058f35045e074c82a819107c5010e02180538356431a021c06d22ea0134025822f02b6014c79a933b006e03640218e9722f5010e03f807700f608bc0259175008601b484480531e6a4cec05b8f97034238b205bc0d9006e056c0c380b722f5061e20d8050816f01340d084dd092e515c3e887bb126e10648bf96f522e5014e8c180b700fe068472080070b1645ec5a2859f00a502de02181a10ad101b60e4804322ea01dca45806d036e431a036cf3520aa068406c81cf00da012c82a834f1e1e000469b40438086460a036c5070a16014e4d1917e808745d4026804b045e010c79a803700a6431c0de905502a201b48bd8bd508364aa43d681b70fd61f3484492af02063e5c45381bf22d501b60258053218e06f482a815100863cd401b917508fa45cc0db9089020601b406881c11f2d01b620c804d045e068495487eb2bbe04ec8bf85071345014e0218f35006e118c8ba804d009608bc03d815b01b2014c8bd847d22e6106426390892456402c7198d5880a745d4026841b098e537c84487cd00a65854035c1cd1f2d014e0e68a148087118c8ba804d00960d3c1178483090e45ec8b98421007a01ac863815b01c2014c02187ad221a125c50a881304a20914adc9131179a0acc0eb81d31e1e0882035d175009606f482a815100be067c021405f83822852029d17507a200f4210804d009608bc03d807700fe056c07085f10f5a219c40991ed230a273489881ef0086125c50a95b9056601aa021c04d084200f411787ad10e2010c03d807f0342017cb2b8053281901ae025822f2f6a086c82a833f03a245aa025c07b00ee01fc8ab8957049e095c898910d230a07bc0d590c700da01ac05b917b030e45d402584632306121c8b98e1b07a20fac4368865103621c4a7395e90566125cadc8a14809745ec12b806b049e443403b807f00f6255c898822f00ee522c844804b029e055482a887f2015012e070803b00961eb43e692af0335061e8ab825700da01ac127910d007601dc03f807b12ae44c402581ab218e02dc8bd80e1045e061c00092aa830f053c0ae815520aa45fcb04900a816f01b403f81a1016e031c8c140b7a2ae093c12b806d025e386c8b9806b0356431c8c2807700fe01ec4ab91310342125c05b84e308c6061c8ba83d110e657a20c3d15700da04bc03b81a10356431c91880b7892e093c12b917300d6443401d807700fe01ec4ab91310096461411781a126621a6c4eb80b7034a50548448f9728ae1f4443187bb2bd2053c0ae917520aa2d448bf412f834210f4aac869b030d01ae8c281a10852109420f917b22e645d421e955907aa01aa036d1570356431c127910d007601dc03f807b12ae44c40258257230a3cd4036812f03aa073c0eb905521123e5c0d684290856109420f917b22fe45cc8ad9174835b0364117807700fe06843d683e3098e1f348bd84632c2a125c26e412fa18e053c0ea905480db06ac8638f35049e443401d807700fe01ec4ab913103de095c117916b00da3e5c09781d320a904be117807700fe01ec4ab8257049e443489881ef007606ac8638f3522d601b47cb80d9230a053c097917f2bae1fac0bd8195839a4222097c14f22d63cd406c8257230a01dc03f807b12ae44c4127822f034204bc8058e33032a0782097d10d0076012c0d084f722e6109495487eb02f604bc844406d81b244c40259185010a0b04af687d1102e53f410e83470bd62f3482a806d22fe057449241ab834207920d4c1a11c82102c0039182834b03640698f35282a3e5a0d0c0212305067e0e08e58833b01fc117840d079e2d3a0cdd60b1f2d06565ac87fc8323109c20d842122fe45d48b984b50a2a4e5a0c4c1d31f2d061e72080f109020432003d5c5057a532c063867b000d) (q (ReplayFast.packedGroup 6 0x137a0cfcddb1cde39cc2cf842701c206267398ddb00a639dc0108646821f06f46ed8e6f02a239cc2cf80e100a617642eb954f1b0200e40e98d5f008e067c07c810f1b7a065c0448188833f074c6af80472a9e360401c81bd1bb639bc0a88e730b3e109c07092971c86014ca7280531a4651d43dd8e7b047608d46fd81171c2506263d387fd03c505460b3843729b100ee01d85d50ba605440c488af10f1066e43f8d80832b074c6af4071886a03dc038418b8846062a0c9c5d90ba60ccc10241918baa174c39f82430856187a0c5c5d70ba613f41f641898a3639ac026805302a2107cb08418781c2037c7378e290307091c09841518bae1754283851b1cd6107c201405382a2376c0a78da102aa36040ad80531c8505461b38e4302a206f46d041819502060c0c08585150e2a44544920b1505060e540859103032a4454a9699124223744958a8a82fb008454440bfa526298a059c7af1ab900ae70e867d0166115401580ef053e4eac05f943282131a94084415f80022a0a09cc699013102be0578a92826f059c09840c58e120d5200dc0c50035047e062811e826303144a2412f818a597a08cc0c51991045606288b8821703144b44081818a0202083c1191739031600089348187450c1a19190817b1cb429880b081772a441a98a4a816f00045474095800229c2048c4871d9901ee3cc810a80d732345bc83531769014e083937480a317fc0944043aab21a6caa34027ab8a53a400340058bea12cca62400380863e5c0ca80431f2e014c8bd8005218e014479a80d9004e4bbc001917f012a41540a781a1020606642368463094e45d41f895de80a7014401392ef000645fc04a905500863e5c00290c70342014c8448cf7073a141c285957522e90146001917f000a431c028807b22f501460218f9700d6000c8bf809520aa142c8ba81a100a2129a035c0431f2e582c001917f000a431c04a90550342014c844839d00a245ea029c04300d5009e04a905500863e5c00290c70fce009c7968194804f1f9c05b916b012a415401383472262014c001917f000a431c0218f97034239042859175096a56e416c82dd0122017c8bd40918172129a013c005218e025482a80431f2e009c0ca40538ffe001486380431f2e3cd406c8053039a3b5a029c005218e0254029400380863e5c00290c703ae025482a81cd2112040c0a780910fce04e4787800325bd0246a1487f30fb64bbc04a905500863e5c00290c7017645ec0e69089020614a48058deb0122215c38d80bd1e6a021c237879525fa060a05ec005218e010c7cb80bb22f6073484480e1012a41540eb916b1aa2455c0b980032892302a05dc005218e025482a80431f2e000c14a816d02e6402c8ab80fb016e45ac78780450fda1f9c3f2884b0fb61ff430082f12d7244348b397c11e6902de02181d71f2d02560c480438086422404a8005218e5504805800101a602dc28381c91dde415205bc09503420c3a04ac0432112073c05b85970a0e00148639183012a45ec97d8f35010a45ac0e4905522fe057400080d3003234dc1e08a94816f010c8448005218e460c04a917b25f63cd4042917f02ba00045c580432112460c0e7916b0ab2000405e80030342125c2cd8d4314864b34160822b2261025600290c722fe01ee0d0805f8b3e2d12021c005218e025482a8001029e034c05b800300be0014863807b012a4154000939122ae010c05d869502060ee404480d30dc60604224825f00020acc00290c7000638fc71d853b132244c49308e91225a208c88691f106d218c43308283072a0cbc1548aea81770014863809520aa00040a78bf8816f1fcc50b409583aa01ee002805f02ee02f40ec804322d60b0489882b30006553c2cb822504de215202fc177000a431c069900b1bd6017c036c7db0ffe2f2202fd00b000a431c0aa81771bd62fe400290c7201605dc6f580d31792010c34a849720160014863809102ee37ac02f905501fa022405e8e3b0ffa1ffc3f892ef0302060c2a784e900da28548bd92a5107604bc9848f35116e11b48f98cfa80db0684291859b272e057c209883a80bf402c07e8005218e055401c81771bd6010c04480d3008e02f471d813703b20ee403687fd0ffe200c3e687e50fe21f6c0618f2d004e060434a873102fa0c7c02f825f0d622092036d00b000a431c0bb8deb01a62f2202fc507092e085410b92a90f56105c1fd83cf081a45d202ac17328921512021c005218e21440219055029e1f343fe80d300020782021c87f000a431c42887cd0ffa05dc069804280a73ce482a404b8686009a021d00b1bd62f22013c14f28b100160e081c31f2e45ac002913105be0b040ac4005800a141c0de9055036e422408181c303823e5c02480030342009c025803103da01540f886a9221a105401d91750a1645fc02192e68097001428381a10096014c973917e80a700140de90550a1645d40d080030386070401389f705663e5c02482290abe495ca84875f0d9e461413680292c5a45ec79a8e59006e32643e8947522ae05bca71404b804e0acc00281bd20aa06dc84481c11f2e070c0248003082e012c8bf850b22ea10bc219842d22f646148b98e59007a3b7c3e89475292e455c11e8249221a340c172404b8382000c0db90891f2e10ec21b843122f645cc8ba83d12cba1e1a013c003044a) (ReplayFast.packedGroup 6 0x17e06b800d1cce004c6d0804900a617642eb87a900ba1f9c24b8499027639ac283939680b7003473380131b42012401c80fb00b6141c28580591cd6357c9cb80d7092e017404481b71b7901762ec85d72d2d016e0098da101f600e40068e67009217642eb88fb0fce1ea40418e772c7e34ec04280871abe07346de4059801a399c0098da10a0e142caba8e6a807b39bc0c4803c8097175c2ea850b080500f62cf80e1084e3144a3c849d0077003473380131b42142c8f08e6a801b175c2e9800d007639cc211818b07d636042318e77007a39bc2358d3b1d9a376c010805e807b00ec73980131b42175402c8dbd020600f40258e6a80b3003401d8e730ba6175c2118e7707d6118c02ac02128a500f6006803b1ce600f42eb85d308460fac23181370946243a01ec03b1ce6003473b818b1b02004c6d085d5245636f4081804b1cd6008401e404babbe534c0ab403d80aa003401d8e73031636042eb85d308460fac2318e770096376c0098da1245636f4081803d0092014c2ec84a7085e04146af84dd1a763b5404480f703321ea43d38e290f9e1edc3e180a505da326202ac00d007639cc0c58d81002636849158dbd02061754004c4970012128c735404b8b8604f201dc04b1cde10ec01d8ddb02e217242a6403b809639bc01d85bb1ced00ee0258e6f087600ec9bf8e42807739dc2eb85d3001a015469d803b08c60fac2128e7b009639bc06c94291b0205440098da101f6014c9fa87c5066609cca8b8dfa807703640258e6f00263684a148d8101f600f401d84191cd6129c6af83e11e990156a148d81009639bc0a8843b007a014c97d94cb0906031c6de849700aa00ec20c8e6b094e2fe46af40558d36348c06f80d31c52357c36184a1028100ee0a880131b4201240298e31007638a2025c5d70ba6003421083eb08d634ec73b804b0b7e376a025c5d70ba6003421083eb08d634eca148d811cee00f423180131b4203ec02480530bb2175cb058d5f009602d4a4580831b7a1ea40cb87ff0f9e3c9a025d5fd0b7a39fa01dc1c51cfd0036436886510ce206c3e687ff0076376c006841700c201742118421084a10647398e6f1cf639ac0258e2900b2360402780eb01e2357c69d8c992c2a0acc15d84971302384a027c0131b4217642ea816d02322734721968f1c25012e00684191cd6109473d84211cde108c73980f70d9239dc2dd9230801b00ec6ed88650fca21b440780131b42003473980551b0205b402780cf01be03840c3810f1c5239bc7098dbd0036012c721404f807a21840068e7300263684024805300c6013c714823f046609047218e131cf651144a9404f80263684024805310c200f4031822f001a39cc02a8d8102da219c0988e6f00b6357c027843f1cf62edc11e8e131bf60b34896405b801a39cc02a8d8102da00ec6ed88690f8e2194438803d00b639ac05080ef1a761e54aa08dbc80b7175c2ea80cc80ab00f4430803b1bb6003473988670ffe21943f288710026368402480530bb2175c2ea80fb0f4e23ec283805b00c6015403a8d5f1c52021469d80ef0182390c00d81151cde10c473580cd89321002060c0131b4208ec11a80451bf6384c57b8e6480b700ec6ed886d101e016c06f80d901c238a469d8e6f0036390c73b8193090628dc6fd40558026368447d8507138a1f8c024805300c601d471480c11cca072c6de88572bea0d442ce80551c85030607480131b42271407d88a7068e390c70982cd12a644b473d823d1bf501d611f82411c8658ec73d400d8076376c43087e3002636840068d8101f613f40008eec801b17540098da110ca21c40ab8e6b007a218401d8ddb019a36f43f287cd10da22f4407804900a6038c03a816b1c86064473d810f00c608ec11a823f1bf6384c71481f10bf601bc47782b3059a39946af88a7001a03020abc50b1de9043e2ec85d300b6037c06c8e291a761f743fb8273040637ea071c03d10ca218401d8ddb019a48ac6de40cd8fca004c6d0804900a617642eb8f2d0206141c28587a71cd6020c04480871abe34ec25a80e5019a075c732817b1c260b349198e291cf6037c12080628143218443680131b42012402985d50ba610c44bb822f00c6035c0718d5f1c52365c6828115049a39ec7098e43115e37ea023c001014100ee01e88650026368402485d90bae06dc0e08dbd1abe040c01d4013837a004c733803d0bb2175c6ed887f1b02074c0e48d5f1b7a011c069808901fa065c3d38cc2802707246de819b002602240ca4013837a376c0ca8197002638a4029817903aa399202cc151179100ee04487a6802717642ea810f086a03dc0388e430026376c0b1896b021634141178e7b1c2600ec739819111b2204c10f833f0376399201dc03b2bcd004e08780132a9e36040a88059151204de2da8e7e8027043c0388e43086a00ec739801300b3167473b8e7f08fa016201dc0f702ce04dc0858d05045e093473d8e13007637ea038c25300e1004e087850702ae004c2158e7b028a042a009c053002606260108e7682af14a408785071a4622b445288bd10e2064473d810b0d92062420e8e6b07aa1294af095f102ad06260d081db021e175c2ea8189080603647358d3b07aa2f2a0a8c1a3032e34ec6de92fb1ced043e0de8ddb02a2043c283819f034321fc6c081a3032e34ec6de8e7701de)))) (q (q (ReplayFast.packedGroup 6 0x4c02988fa802746f48db801920c6009c812814d00721fac00980930c86450c89181f10419004e07080d70026437a007d6850002006c84d8007236e437c070854d02e6003a00dd0df004e40940cb8007236e038400c906301f6053400d85071d2604ea00dd0df004e40940cb8007236e038400c90631d3214ec00c906321be009c8128197236e03848c88d51235a0d0c8a1806900364caa003c007105a437a003c43b009a00d484d801920c63a148dd80071e92012c029c507061d013e0e191ac806b426c01390251d0a00d4054404d836e0134283801920c6009c81280fb029a04ec3f287fd21be013cb5c8f48809f4bec8dd404d804e013c416804c809f48bc083404da1be00dc00c843b20c6009c81280fb029a3a6479c959b001f464400c9063004e409407d93f51e724cac00787fd0fca27141a1894e808b01b4094402fa37a48cc8a14027aac6009c01091ba804f286484d8045285246e486f801920c63a148dd8a892692009c7a4804b0a0e142c8d984a3085e1034017813280973cb43f392ef029e021c236947d08c6153c2b44045943250a4742808f2376008401391bb00424d245a2403d8032418cb1d9233018500ee070803b236d00de06c80371e9100ee06f80d901a600f48b38f491f56133c01d403d9d0a037c06c80d322ce3d247d5960b2b7211dc24280ca806b001c7344019837a437c01e8019237201140e481d5213646b40e9816502ba3eac0448034808b437c00c91b902ba012c9a4859d008a00f48c881c9213607540e991ad02223eac04481e1171605e4400849722ce286c8de970f13a651d200cc1d30392426c0b390df007a3eac044804d204a055400c81d5235a00d60bc92b522cd006601a91b30392426c7d58167007a00640ea91ac806b059c025859d006a10c42a2404d806a553a00cc08921be46440ad8bf9003205e424c82c122ce46dc0c19142809700f40214015a32208ec00a404382fa46ea00ac015224500d601a887f204a00e486f8045028a010a01ac04b0a3246e429191b3083a437c2838045007a16542bf803523764d24a2480c68097059443f90250a3246e429191b3083a013486f815d0a0e011401e81c903aa074c2bf909b235a3eac58f803501fa05e49a4916700e2042c8d896f7237a0144402861b06c9011606981d31f55010e8c885192372148c8d9841d009a437c0ae8507007a15fc01a8e312692459c08592ab048646f201ec87f039203ca01dd41504e6022c0728e8516620a4c150912301b656e41eb82b305fe0b348de87f90c46450c8d891b303de5234a4494e6806f3a1407080df01a646dc8b38fab2c16575434084770526036c06595b8801f046c8c8815b1d0a4cac092800f235a01143f287fd1e7243e406780e101be034c7a491b722ce3eac14d808d05aa0b2408e400f8566056c0079143068608d46be88011e72034c0e58faa801f0acc10582cb04e6003a00dc1f1041644b492882730566003e0078002802b46447428235047e090c8a19167009e46f2009c1c11f55003614e9606801306240098da10096360407d80151ce600ec12c87e7007a175400485d70bb2004c6d0804b1b0203ec01b80490f520034733803d086a10f469d80851cee357c23e8ad8802b01840258d81007a014c6ed80430036357c02a8e6b002636840248f091cfe073436286cb1b7a39ec714841f04820052029c01b0382357a021c03d003612ac6af401b8bae17640098da10096360407d80370092010c69d80850f521f9c3e787a700aa39ac01e805300b223ec4e28c990a0e0fec15984fb042a384c8968dfb00ea08ec714801b1c8501660098da10096360407d80370092010c69d808501a2017202ac03d001a456c7334043801a399c01e84351a46120407880611726010c086404ba85200f40068e6700263684739803b1cee11f47f98d851cd600bc20e804b29da21ec6ed87ef1e5a01546de404fabde00bc08b4037801a399c01e80371a761204b72403d807a39cc027803928523602027c059039a013a02cc04f1cde004c6d08d5f00b2360407d805f010a34ec73b803d1ce639bc0068e670026368424384df2c4239ac02d85070b4e484a030c5b11cfd016601e95411ce5013e73780131b4236f4081804f1abe022402f404f9b7a013c04180871a76039400680591ccd013e0278ddb00263684081800d1cce012402985d90bae1ea43ff83e51a7603940458059ac7a39da027c00d1cce00f473984371cde004c6d0804900a617642eb817100b236f408180611a7600dc06e80870f521e9c3e180631abe039c040822f009e1edc6c0841b2c9a233c735406380263684081805e809f175c2ec80131b4201646de810300c234ec01b8049010e1ea440a8e6f01ba0034733803d1ce610dc0298077045e1edc02784291cf5018601e8e730b7e39da02cc00d1cce00f4739843700b2141c2d992e680b3004c6d095c91b0203ec01c80490bb2175c47d87e70fd61ea403080631a76021402c4063801a399c01e8e732b92360401c84371cde004c6d0804900a604bc0d9822f1abe035c9544061801a399c0098da11cde57246c0805b1cd60f5421495ef1cf5016e2eb85d5100d01660d98d5e807b00f46ed8e6f001a399c0098da10092014c2ec85d700b6360473b95c9012253b46de8d3b01f200dc04387a900be1f9c6af80590275) (q (ReplayFast.packedGroup 6 0x14b554035800a1e7a014c005006900960028a92803300142b64017800a05fc301942714e100260028008801b00141db4007ae06245446e88850cca130492d82b70dca2042002c1a70076001c0008005001a2d1454785910b322a1c540920b02bd003600285970002005c0068a84802f1664540400d800e2d14298800d0e460014000859101622a1a006c005000200341e48a011519003604a815f0002025a002d3b7001a00040038a89150e0014541400d8b1600340008a950002001c5428a83061e005c2c78a80802f139c298874900025a6400b891e801b0004006401786ce20a45318e53024d003e48f88930eae2a0a002c71f0e1e24e4a3c80050656005c31e848c801b2a24003c585000e009493a93b7001a00045258a8b01360eb4518800f00522a3a006c025000e159c0068a9100fa40ea003c0010032003400393b7007a1d2c0128a4b150629fc5458a9109d2174c33683e70e3e0d9c0018039007e0c9cb5785028073000c525800700860cd488c83f5233200e438f804080870d9c80c400d80860094010956300190106730832d066a58c488c88ff07ea5bc43a24019807a00641d6815f008248b445b930f0002052a021d3b7000200f40af803b151612e418d8a8109a6133c547814914fd01060008a7e801f00943a792750ace05d400784ea802b0054547403d8af2054a012c799004a02da01dc00115210096012803d123e00ec4498c8d00d6318cb2a8c52807b16149db8687005a1dea01dc03b123e224c0008a4b2c022a4201dc585276e1e645dc8bbb176a2d5c1948bac804b15cc0af8799004a1d240d38001150e2a3c5458a9109d2174c30a894714c500e60328ab8806f1cb4058403580821e72017c001105100ae3539262802f1c3c38f874909d24db413b86e50dce005a014c45d11be2322013c4ed0e624e14ab840138026298a00dc0ad15290066000809a802b060453f4013952a051c52140119226224c48b87230a6209740b4400f80f6523c015400da852173a004c0212ca1001e1a68580800b1d2c50840038006001401b90de800b000c0678e8503823eac06b80d101aa46dc7a491670b6e0014003949500cd001e0968113052602e2002c6bd021a11dc09a4003801a464400480072372001429580112692003c7d5859d0032418c013902501f65e1c00181b70386096484d8161235900360138007000a5bdc00491b90a5600448db842726920064831902501f600e41a78015013a013a002c01920c6009c81280fb029a004c00391b90032418c00d850b2366141c00891b7084e009c812814d0072012474287df255200a48c88185046a08fc12191232286459c8de81f10bf601bc002800d23ba0b1405340298032418c0248027204a00e40a68007237200448db84270fbe4aa400d850b2366141c00493490b3a5e1c0018241046600ba00dc007237200648318027204a03ec00d813f0fb1006e00c9063004e011c8124013800204a2008c01920c6009c81280fb029a00ec00890df020e0112008c0090b3a006c01d8011236610bc00391b90032418c013902501f605340248e8501ea00a426e867908c6004c283852f272e1034a4c84af23620f3c34b819d169e0fa4053808110c205bc3f19191025608fc121932b22ce46f41479516802700ec00c9063004e40945aa80090b3a00448d9842f036e00d2008c01b0012167400391b90032418c013902501f60534024841d0a1600ec009803d01ea00448d88001000e46e400c90630a161074013902501f605341b294ef00a2118c30d883f237900f601390250032418c0838b54807712e400391b9004e4094b7b84fd237611f4392401b801e3eac00391b90032418c0139025092e006c2518a3b2365006e00391b9083a128c8d94011886a00ea007c009000e003c8d9801b002100ee117801502de020200dc00723720064831850b01d612ac0e0859d000e009c812801920c6041c8dd8b552dee11f4064400f801216740038027204a006483184b5001e006c0e0934901d610bc26e91bb08fa5bdc5aa401b801e12d42ce8007237200648318027204a03ec0a685070a5655d48d881290fbe21ac00880eb085e529c26e83cf08c60c32007c007001e00460e09348801f009c08381cd0b6e10bc01a4009808600240138b9d00422d12004c0070086009c5a280210b6e4ccc05440078032418c013902501f605347418009000e167400790df0076006c01e95a703c61ff43ff87e50fb623ec4e280110a0e139c38d831706a254948c888312c760cdc11e91bc807b001c007802700422e7200dc007001e437c01d859d0032418c0139025029a00e4024803d020e46dc00d87bb100201e201ec007001e437c01d859d0032418c0139025029a00e40249521003616bc8db401b800e003c86f803b0b3a00648318027204a053420d8429084246cc8de91b107aa006c0f187fd0fca23ec4e285070079006e007802708a653ac5ce400f8b66001e00d800f000e46dc01390252136012c86f80e116bd012e84d800f000e46dc0139025009602a42df8e688097426c00c9063004e409407d814d02520ac43ec87cd0fe207040e18fab235a022402583bb1305012e06b8ede803706dc0078007236e00648318027204a03ec0a690df01c20004022401380020632007c0070032418c0139025001e01fc218843f2366) (ReplayFast.packedGroup 5 0xdc0038a85152a1a1c3948a4b00121dec0c7891d002e02ca004c005001200da002c00f0b2e001200ad3a51505003e0128589152a199405f800b923a1ebca808a82800b16540024009800e00fa001c001000600bc1b3800900424692004c003001e00bc5258029002a010400583c50011005601380a302b2006c9f9891f1082006400a82132dbe298a00cc6930e862a4200ac027003605640148a910c12298c9f9891f113e21040118a8d002a181402383f9150a4e1c541400f8b3a027a001c0030b321d54001800f148603fc5258265005e0d9c01a8019009600749db401980324692007c003092e0dc4159802f06ce00d400d9425039e070c0ea81d7211e433c82d8f9f0206034c044899d28ad000e5448a4b005e0d9c0018029006a00ec2c880530792165c00781cd005605640168043072a0032016c46100320f640188f9d232654d411682c1226d003e5448a4b002e0032001c003150200bc54893b7005a003cb4c4003800e000a00ec0251522015c5454011802a03b2006c02515222a1c542871300221d72004c039005e0d9c004801d04de00340e6804c801b000400d9192801300d400685b5001100761b3802f0002013c132957b00a2007402687b9023e582a00ed39302b2006c8a7801d1b1a56e2015c00b0055001e35580068007000c05b4053827202da028d1c3016d00163558004809f026405b404d80e602da019c033016d012e09180b68093048405b4047ad1202da022d629016d00a6355802880831a7405b403b8d3202da00ac697016d003633d80b680170bfc05b40098da202da003c01500820f1c003800d008202dc1e38007072a0024084803b0b2e00040128a81150e236c5424009878e04040068007800e002468d81588013001c00486a702b1002600a80430012002a021d545276a0c8c08f400b802a0104b7081f504d6118c00381b7039a00f4745802b05d23e9c81082470c4e002c2808143034e448495a8f368083001c0ac401580020052003c0b70b0a16642c88b450002069c0128a870e2a001c540402b878e00aa01fc0ab0049005e1ca80168007000c1e493128073008401a4037950a00dc04d40158b32005201bc0250b0a2a2454887230a6216645408591150e031401b8a030c12144454640278b0a2a52001c585168a000c01f87330b2216640008a6914ca29ac05e8a6c8007010438987850f1e010401f871d0df2164401385310002000c05d93b50e8a0e54a2340278f0a1e3c0208747007e1be41b38001007202ec5258e61159205dc18b802680830004012403f8e6a00045424003801a00f40014005800a02ba01ec0050c0500ee0028c8e8073))) (q (ReplayFast.packedGroup 2 0x9940018755000a00245408049008a110c52186932c4a2a1a004c00317b62a1a003c0070b162a1a003c003002a028c001c003152a165c01b4003952a161454485911496001c001803d0019001e2cb8a94800b001401b8007152a001401b800907720f145218a67282624743d78025003e292a004c025000a) (q (ReplayFast.packedGroup 1 0x162c78005000628c4540867300164d42002c0030e52001c01b8779000a00242c780330036292c3bf8715123a1ebc9af8a7f0022004a004c007006e) (ReplayFast.packedGroup 0 0x200940038a8500061ca40028015150d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37100 : (runProg 6 (evenMask 217) (s37100,get4 s37100 0) p37100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37100 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,Z7107,(R u1 Z4 1)⟩,⟨Z885,(R Z4586 u106 106),Z885,Z885⟩,⟨Z1788,(R Z5536 u114 114),Z1788,Z1788⟩,⟨Z2660,Z6374,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z174 68),Z3675,Z7323,(R u68 Z174 68)⟩,⟨Z1093,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1963,(R (R Z5634 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u117 Z2789 117),(R Z6566 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3860,(R Z7500 u64 64),(R u1 Z396 1)⟩,⟨Z1215,(R Z5112 u124 124),Z1215,Z1215⟩,⟨(R Z2159 u46 46),(R Z5808 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2943 121),Z6767,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4291 u90 90) u114 114),(R Z7683 u46 46),(R Z620 u15 15)⟩,⟨Z1476,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1476,Z1476⟩,⟨(R u111 Z2435 111),Z6129,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6940,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7133 u46 46),(R u65 Z24 65)⟩,⟨Z942,(R Z4679 u114 114),Z942,Z942⟩,⟨(R u4 Z1831 4),(R (R Z5574 u114 114) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2698,(R Z6434 u46 46),Z2698,Z2698⟩⟩,⟨⟨Z242,Z3721,(R Z7382 u64 64),Z242⟩,⟨Z1118,(R (R Z4846 u78 78) u124 124),Z1118,Z1118⟩,⟨Z2007,(R (R (R Z5650 u32 32) u96 96) u124 124),Z2007,Z2007⟩,⟨(R u117 Z2844 117),Z6634,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z452,Z3884,(R Z7527 u46 46),Z452⟩,⟨(R u121 Z1279 121),Z5183,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2232 111),Z5895,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3001 57),Z6794,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z660,(R Z4366 u91 91),(R Z7726 u64 64),Z660⟩,⟨Z1510,(R (R Z5412 u90 90) u124 124),Z1510,Z1510⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6193,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3314 u96 96),Z6992,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3575,(R Z7187 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4768 u78 78) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,(R (R Z5601 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u53 Z2731 53),(R Z6492 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3759,Z7424,(R Z302 u15 15)⟩,⟨Z1146,(R Z4869 u78 78),Z1146,Z1146⟩,⟨Z2038,(R Z5699 u124 124),Z2038,Z2038⟩,⟨Z2900,(R Z6694 u46 46),Z2900,Z2900⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4028 u78 78) u114 114),Z7592,(R u79 Z520 79)⟩,⟨Z1347,(R (R Z5239 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2268,Z5998,Z2268,Z2268⟩,⟨(R Z3073 u64 64),Z6842,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4441 u32 32) u96 96),(R Z7787 u46 46),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1571,(R (R Z5451 u91 91) u124 124),Z1571,Z1571⟩,⟨Z2494,Z6258,Z2494,Z2494⟩,⟨Z3359,(R Z7036 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3613,Z7252,(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R (R Z4799 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,(R (R Z5618 u32 32) u96 96),Z1919,Z1919⟩,⟨Z2753,(R Z6529 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),Z3803,(R Z7457 u46 46),(R u4 Z352 4)⟩,⟨Z1177,(R (R Z4898 u78 78) u124 124),Z1177,Z1177⟩,⟨Z2081,(R (R Z5765 u106 106) u124 124),Z2081,Z2081⟩,⟨(R u57 Z2921 57),Z6733,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4203 u32 32) u96 96),Z7647,(R u68 Z574 68)⟩,⟨(R Z1419 u32 32),(R (R Z5322 u90 90) u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2376,Z6070,Z2376,Z2376⟩,⟨(R Z3183 u46 46),Z6890,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4474 u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1723,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1723,Z1723⟩,⟨Z2576,Z6318,Z2576,Z2576⟩,⟨Z3418,Z7073,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R Z7114 u46 46),(R u1 Z9 1)⟩,⟨(R Z911 u90 90),Z4606,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1805,(R Z5542 u106 106),Z1805,Z1805⟩,⟨Z2666,(R Z6386 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z186 1),Z3690,(R Z7342 u64 64),(R u1 Z186 1)⟩,⟨Z1100,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨Z1970,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1970,Z1970⟩,⟨(R u53 Z2809 53),Z6578,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3866,(R Z7508 u46 46),(R u65 Z418 65)⟩,⟨(R Z1229 u96 96),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2193,(R Z5838 u114 114),Z2193,Z2193⟩,⟨(R u57 Z2947 57),(R Z6775 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4314 u91 91),Z7691,(R u79 Z638 79)⟩,⟨Z1490,(R (R Z5373 u90 90) u106 106),Z1490,Z1490⟩,⟨(R u111 Z2439 111),Z6142,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u111 Z3245 111),Z6949,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7147,(R u65 Z29 65)⟩,⟨(R Z967 u91 91),Z4696,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2715 u114 114),Z6453,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z251,Z3727,(R Z7393 u46 46),Z251⟩,⟨Z1124,(R (R Z4856 u78 78) u124 124),Z1124,Z1124⟩,⟨(R u111 Z2011 111),(R Z5663 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2848 117),Z6653,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z462,(R Z3982 u78 78),(R Z7562 u46 46),Z462⟩,⟨Z1290,(R (R Z5205 u90 90) u124 124),Z1290,Z1290⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨(R u57 Z3011 57),(R Z6802 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z669,Z4406,(R Z7737 u46 46),Z669⟩,⟨Z1520,(R Z5429 u91 91),Z1520,Z1520⟩,⟨(R u111 Z2482 111),Z6210,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3319,Z6999,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3585,(R Z7198 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4785 u78 78) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z6498,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3775,Z7434,(R u79 Z321 79)⟩,⟨Z1158,(R (R Z4880 u78 78) u124 124),Z1158,Z1158⟩,⟨Z2053,(R Z5719 u114 114),Z2053,Z2053⟩,⟨Z2904,(R Z6710 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4039 u78 78) u124 124),(R Z7619 u46 46),(R Z543 u91 91)⟩,⟨Z1363,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1363,Z1363⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6014 u46 46),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6847 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R (R Z4446 u32 32) u96 96) u114 114),Z7810,(R u111 (R u79 Z744 79) 111)⟩,⟨(R u79 Z1595 79),(R (R Z5468 u91 91) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2498,Z6274,Z2498,Z2498⟩,⟨Z3376,Z7048,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,(R Z7279 u46 46),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R (R Z4805 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1931,Z1931⟩,⟨(R u53 Z2757 53),Z6538,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3827,Z7468,(R u68 Z366 68)⟩,⟨Z1181,(R (R Z5060 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u57 Z2089 57),(R (R Z5774 u106 106) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),Z6738,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4238,(R Z7656 u46 46),(R u68 Z583 68)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R Z5333 u90 90),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6086 u46 46),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3200,Z6904,Z3200,Z3200⟩⟩,⟨⟨(R Z784 u32 32),(R Z4502 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1734,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1734,Z1734⟩,⟨Z2585,Z6330,Z2585,Z2585⟩,⟨Z3425,(R Z7078 u46 46),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3496,Z7120,(R u1 Z14 1)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z4638 u124 124),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1815,Z5551,Z1815,Z1815⟩,⟨Z2671,Z6406,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3708,Z7353,(R u65 Z208 65)⟩,⟨Z1104,(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),Z1104,Z1104⟩,⟨Z1974,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1974,Z1974⟩,⟨(R u53 Z2820 53),Z6594,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,Z7516,(R u65 Z427 65)⟩,⟨(R Z1233 u96 96),(R (R (R Z5121 u32 32) u96 96) u114 114),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2213,Z5845,Z2213,Z2213⟩,⟨(R u57 Z2951 57),Z6782,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z644,(R Z4326 u91 91),(R Z7696 u64 64),Z644⟩,⟨Z1498,(R (R Z5387 u90 90) u124 124),Z1498,Z1498⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6154 u46 46),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3259,(R Z6970 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R Z7159 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z6462,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z270,Z3733,Z7401,Z270⟩,⟨Z1128,(R (R Z4861 u78 78) u106 106),Z1128,Z1128⟩,⟨(R u111 Z2018 111),(R (R Z5669 u106 106) u124 124),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2880 u64 64),Z6666,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z3988 u78 78) u90 90),(R Z7577 u64 64),(R (R Z490 u90 90) u106 106)⟩,⟨Z1300,(R (R Z5219 u91 91) u124 124),Z1300,Z1300⟩,⟨Z2248,Z5974,Z2248,Z2248⟩,⟨(R u57 Z3015 57),Z6821,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7747 u64 64),(R u79 Z732 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2486 111),(R Z6230 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3333,(R Z7015 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3593,(R Z7226 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),Z6510,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3782,Z7444,(R u4 Z335 4)⟩,⟨Z1163,(R Z4887 u78 78),Z1163,Z1163⟩,⟨Z2059,(R Z5744 u124 124),Z2059,Z2059⟩,⟨Z2908,Z6718,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4138 u32 32) u96 96),Z7635,(R u4 Z554 4)⟩,⟨Z1396,Z5303,Z1396,Z1396⟩,⟨(R (R Z2316 u46 46) u47 47),Z6034,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4455 u32 32) u96 96),(R Z7838 u46 46),(R u79 Z748 79)⟩,⟨(R u1 Z1663 1),(R Z5493 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6294,Z2507,Z2507⟩,⟨Z3385,Z7058,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3642,(R Z7292 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1949 u46 46),(R (R (R Z5626 u32 32) u96 96) u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),Z6546,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3833,(R Z7475 u46 46),(R u68 Z373 68)⟩,⟨Z1198,(R Z5088 u91 91),Z1198,Z1198⟩,⟨(R u121 Z2123 121),(R (R Z5780 u106 106) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z6743,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4261 u32 32) u90 90) u96 96),Z7665,(R u68 Z590 68)⟩,⟨Z1447,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1447,Z1447⟩,⟨(R (R Z2400 u78 78) u106 106),Z6102,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3206,Z6921,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z840 65),(R Z4561 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),(R (R Z5519 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,(R Z6345 u64 64),Z2635,Z2635⟩,⟨Z3441,Z7085,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R Z7127 u64 64),(R u65 Z20 65)⟩,⟨Z935,Z4659,Z935,Z935⟩,⟨(R u4 Z1822 4),(R Z5563 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2680,Z6418,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z218 65),Z3715,Z7360,(R u65 Z218 65)⟩,⟨Z1113,(R Z4840 u78 78),Z1113,Z1113⟩,⟨Z1984,(R (R Z5646 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2834 117),(R Z6614 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z436,Z3880,(R Z7521 u64 64),Z436⟩,⟨(R u57 Z1242 57),(R (R Z5125 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2222 111),(R (R Z5860 u114 114) u124 124),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2955 57),Z6787,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z654,(R (R Z4346 u91 91) u114 114),(R Z7711 u64 64),Z654⟩,⟨Z1506,(R (R Z5404 u90 90) u114 114),Z1506,Z1506⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6174,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3304,Z6982,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3569,(R Z7168 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z4763 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z6486,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3739,Z7413,(R Z279 u78 78)⟩,⟨Z1134,(R (R (R Z4865 u78 78) u106 106) u124 124),Z1134,Z1134⟩,⟨Z2030,(R Z5693 u114 114),Z2030,Z2030⟩,⟨Z2893,Z6682,Z2893,Z2893⟩⟩,⟨⟨(R Z514 u15 15),(R Z4014 u78 78),Z7586,(R Z514 u15 15)⟩,⟨Z1311,(R (R Z5235 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2261,Z5986,Z2261,Z2261⟩,⟨(R (R Z3050 u91 91) u124 124),Z6831,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4436 u32 32) u96 96),(R Z7762 u64 64),(R u79 Z736 79)⟩,⟨Z1553,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1553,Z1553⟩,⟨(R u111 Z2490 111),Z6246,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3352,(R Z7026 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3599,(R Z7244 u46 46),(R u4 Z152 4)⟩,⟨Z1023,(R (R Z4794 u78 78) u90 90),Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2747 117),(R Z6517 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3793,Z7448,(R u4 Z345 4)⟩,⟨Z1167,(R (R Z4892 u78 78) u114 114),Z1167,Z1167⟩,⟨Z2070,(R Z5756 u106 106),Z2070,Z2070⟩,⟨(R u57 Z2914 57),Z6725,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4190 u90 90),Z7643,(R u4 Z561 4)⟩,⟨Z1410,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1410,Z1410⟩,⟨(R u111 Z2325 111),Z6050,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6880 u46 46) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4461 u32 32) u96 96),(R (R Z7845 u46 46) u64 64),(R u79 Z752 79)⟩,⟨(R u65 Z1698 65),(R Z5504 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6306,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3412,Z7068,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3649,Z7301,(R u68 Z170 68)⟩,⟨Z1087,(R Z4822 u78 78),Z1087,Z1087⟩,⟨Z1955,(R (R Z5630 u32 32) u96 96),Z1955,Z1955⟩,⟨(R u117 Z2782 117),(R Z6554 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,Z3841,Z7481,Z387⟩,⟨(R Z1208 u32 32),Z5103,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2140,(R Z5802 u114 114),Z2140,Z2140⟩,⟨(R u121 Z2938 121),Z6754,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z606,(R (R Z4274 u90 90) u106 106),Z7676,Z606⟩,⟨Z1471,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),Z1471,Z1471⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6118,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3211,Z6933,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z851 65),(R Z4574 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5529 u124 124),Z1765,Z1765⟩,⟨Z2648,Z6358,Z2648,Z2648⟩,⟨Z3455,(R Z7091 u46 46),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,Z7108,(R u1 Z5 1)⟩,⟨Z887,Z4590,Z887,Z887⟩,⟨Z1789,Z5538,Z1789,Z1789⟩,⟨Z2661,Z6378,Z2661,Z2661⟩⟩,⟨⟨Z175,Z3677,Z7333,Z175⟩,⟨Z1094,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1094,Z1094⟩,⟨Z1965,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1965,Z1965⟩,⟨Z2806,(R Z6567 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),Z3861,Z7501,(R u1 Z398 1)⟩,⟨Z1218,Z5114,Z1218,Z1218⟩,⟨(R Z2161 u46 46),(R Z5823 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2944 121),Z6768,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4298 u90 90),(R (R Z7684 u46 46) u64 64),(R Z621 u15 15)⟩,⟨Z1479,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1479,Z1479⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6130,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R Z3237 u47 47),(R Z6942 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3538,Z7135,(R u65 Z25 65)⟩,⟨Z956,(R Z4680 u114 114),Z956,Z956⟩,⟨(R u4 Z1833 4),(R Z5576 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2699,Z6442,Z2699,Z2699⟩⟩,⟨⟨Z248,Z3722,(R Z7384 u46 46),Z248⟩,⟨Z1119,(R (R Z4849 u78 78) u106 106),Z1119,Z1119⟩,⟨(R u111 Z2008 111),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2845 117),(R Z6638 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z453,Z3885,(R Z7530 u64 64),Z453⟩,⟨(R u121 Z1280 121),(R Z5184 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2233 111),Z5914,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3002 57),Z6795,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z663,(R (R Z4370 u32 32) u96 96),(R Z7728 u46 46),Z663⟩,⟨Z1517,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1517,Z1517⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6194,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3315 u96 96) u124 124),Z6995,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3577,Z7191,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z6493,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3760,Z7428,(R Z303 u15 15)⟩,⟨Z1151,(R (R Z4870 u78 78) u114 114),Z1151,Z1151⟩,⟨Z2040,(R Z5706 u124 124),Z2040,Z2040⟩,⟨Z2901,(R (R Z6697 u46 46) u64 64),Z2901,Z2901⟩⟩,⟨⟨Z523,(R Z4032 u78 78),(R Z7596 u64 64),Z523⟩,⟨Z1349,(R (R Z5240 u32 32) u96 96),Z1349,Z1349⟩,⟨(R (R Z2289 u106 106) u124 124),Z6002,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3074 u64 64),Z6843,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4442 u32 32) u96 96),(R Z7790 u64 64),(R u111 (R u79 Z741 79) 111)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5461 u91 91) u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2495,Z6262,Z2495,Z2495⟩,⟨Z3372,Z7038,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3620,(R Z7256 u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1924,Z1924⟩,⟨(R u53 Z2754 53),(R Z6530 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3806,Z7461,(R u4 Z353 4)⟩,⟨Z1178,(R Z4899 u78 78),Z1178,Z1178⟩,⟨Z2082,(R (R Z5768 u106 106) u114 114),Z2082,Z2082⟩,⟨(R u57 Z2922 57),Z6734,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4206,(R Z7648 u46 46),(R u68 Z577 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z5324 u90 90) u91 91) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2377,Z6074,Z2377,Z2377⟩,⟨Z3196,Z6892,Z3196,Z3196⟩⟩,⟨⟨(R Z780 u15 15),Z4478,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1724,(R (R Z5512 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2580,Z6322,Z2580,Z2580⟩,⟨Z3420,Z7074,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R Z7117 u64 64),(R u1 Z11 1)⟩,⟨(R Z913 u114 114),Z4608,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1808,(R Z5544 u106 106),Z1808,Z1808⟩,⟨Z2667,Z6394,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3691,Z7343,(R u65 Z202 65)⟩,⟨Z1101,(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),Z1101,Z1101⟩,⟨Z1971,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1971,Z1971⟩,⟨(R u53 Z2817 53),Z6581,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3868,Z7510,(R u65 Z421 65)⟩,⟨(R Z1230 u96 96),(R (R Z5118 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2198,(R Z5839 u114 114),Z2198,Z2198⟩,⟨(R u57 Z2948 57),(R Z6778 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4317 u32 32) u91 91) u96 96),Z7692,(R u79 Z639 79)⟩,⟨Z1495,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1495,Z1495⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6146,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3246,(R Z6955 u46 46),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z7150,(R u65 Z30 65)⟩,⟨(R Z968 u91 91),(R Z4722 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6454,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z254,Z3729,(R (R Z7394 u46 46) u64 64),Z254⟩,⟨Z1125,(R Z4858 u78 78),Z1125,Z1125⟩,⟨(R u111 Z2012 111),(R Z5665 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2859,Z6654,Z2859,Z2859⟩⟩,⟨⟨Z464,(R Z3984 u78 78),Z7567,Z464⟩,⟨Z1291,(R Z5208 u91 91),Z1291,Z1291⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨(R u57 Z3012 57),Z6809,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4422 u32 32) u96 96),Z7739,(R Z675 u46 46)⟩,⟨(R Z1526 u32 32),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u111 Z2483 111),Z6214,(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3323,(R Z7000 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3586,(R Z7201 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1888 53),(R (R Z5607 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2738 117),Z6501,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3776,Z7439,(R u79 Z327 79)⟩,⟨Z1160,(R (R Z4883 u78 78) u114 114),Z1160,Z1160⟩,⟨Z2055,Z5720,Z2055,Z2055⟩,⟨Z2905,Z6713,Z2905,Z2905⟩⟩,⟨⟨Z546,(R (R Z4040 u78 78) u124 124),(R Z7623 u46 46),Z546⟩,⟨Z1364,(R (R Z5245 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2293 u124 124),Z6022,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6852 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4449 u32 32) u96 96),(R Z7817 u64 64),(R u79 Z745 79)⟩,⟨(R u79 Z1599 79),(R Z5476 u91 91),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2499,(R Z6278 u46 46),Z2499,Z2499⟩,⟨Z3380,(R Z7052 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3637,(R Z7282 u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R (R Z5623 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z6541,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3828,(R Z7470 u46 46),(R u68 Z367 68)⟩,⟨Z1182,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2093 57),(R (R Z5775 u106 106) u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2929 57),Z6739,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4242 u124 124),(R Z7659 u64 64),(R u68 Z586 68)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R Z5339 u90 90),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6094,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3203,Z6910,Z3203,Z3203⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4520,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1735,(R (R Z5516 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2613,(R Z6333 u46 46),Z2613,Z2613⟩,⟨Z3427,Z7080,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,Z7122,(R u1 Z15 1)⟩,⟨Z917,(R Z4651 u114 114),Z917,Z917⟩,⟨Z1816,(R Z5556 u124 124),Z1816,Z1816⟩,⟨Z2672,Z6409,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z212 65),Z3710,Z7356,(R u65 Z212 65)⟩,⟨Z1105,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1105,Z1105⟩,⟨Z1975,(R (R Z5643 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u53 Z2821 53),Z6602,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3876,Z7517,(R u65 Z428 65)⟩,⟨(R Z1234 u96 96),(R (R Z5122 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2216 111),(R (R Z5854 u114 114) u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2952 57),Z6783,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z645,(R (R Z4330 u91 91) u106 106),(R Z7701 u46 46),Z645⟩,⟨Z1499,(R (R Z5391 u90 90) u114 114),Z1499,Z1499⟩,⟨(R u111 Z2444 111),Z6162,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3292,Z6972,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7162 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z4756 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z6470,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3735,Z7409,(R Z275 u78 78)⟩,⟨Z1129,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1129,Z1129⟩,⟨(R u111 Z2020 111),(R Z5670 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2881 u64 64),(R Z6670 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7578,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1302,(R (R Z5222 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2249,Z5978,Z2249,Z2249⟩,⟨(R u121 Z3036 121),(R Z6825 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z7753 u64 64),(R u79 Z733 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5436 u32 32) u91 91) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2487 111),Z6234,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3337,(R Z7018 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3594,Z7228,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4791 u78 78) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2743 117),Z6513,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3784,Z7445,(R u4 Z339 4)⟩,⟨Z1164,(R (R Z4889 u78 78) u114 114),Z1164,Z1164⟩,⟨Z2064,(R Z5753 u106 106),Z2064,Z2064⟩,⟨Z2909,Z6719,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z555 4),Z4174,(R Z7639 u46 46),(R u4 Z555 4)⟩,⟨Z1398,(R Z5311 u124 124),Z1398,Z1398⟩,⟨(R (R Z2318 u46 46) u47 47),Z6038,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R (R Z4457 u32 32) u96 96) u124 124),(R (R Z7839 u46 46) u64 64),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u1 Z1666 1),(R (R Z5494 u91 91) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6298,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3386,Z7062,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3644,Z7295,(R u68 Z167 68)⟩,⟨Z1076,(R Z4815 u78 78),Z1076,Z1076⟩,⟨Z1951,(R (R Z5627 u32 32) u96 96),Z1951,Z1951⟩,⟨(R u53 Z2762 53),Z6549,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3835,Z7477,(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R (R Z5783 u106 106) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R Z6744 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4262 u32 32) u90 90) u96 96),(R Z7666 u64 64),(R u68 Z592 68)⟩,⟨Z1450,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1450,Z1450⟩,⟨(R u111 Z2428 111),Z6106,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3207,Z6923,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z843 65),(R Z4563 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5520 u32 32) u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2639,(R Z6346 u64 64),Z2639,Z2639⟩,⟨Z3443,Z7087,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7128,(R u65 Z21 65)⟩,⟨Z938,(R Z4663 u124 124),Z938,Z938⟩,⟨(R u4 Z1825 4),Z5565,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2681,Z6422,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z219 65),Z3716,(R Z7361 u64 64),(R u65 Z219 65)⟩,⟨Z1114,(R (R Z4843 u78 78) u114 114),Z1114,Z1114⟩,⟨(R Z2001 u47 47),(R (R (R Z5647 u32 32) u96 96) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2835 117),Z6622,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z440,Z3881,Z7522,Z440⟩,⟨(R u57 Z1244 57),(R (R Z5126 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2224,Z5864,Z2224,Z2224⟩,⟨(R u57 Z2956 57),(R Z6789 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z655,(R Z4350 u91 91),(R Z7719 u46 46),Z655⟩,⟨Z1507,(R (R (R Z5405 u90 90) u114 114) u124 124),Z1507,Z1507⟩,⟨(R u111 Z2448 111),Z6178,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R Z3311 u124 124),Z6983,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3570,(R (R Z7169 u46 46) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z4764 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2727 53),(R Z6489 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3741,(R Z7419 u46 46),(R Z280 u78 78)⟩,⟨Z1135,(R (R Z4866 u78 78) u106 106),Z1135,Z1135⟩,⟨Z2032,(R Z5694 u114 114),Z2032,Z2032⟩,⟨Z2894,(R Z6685 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z515 u15 15),(R Z4016 u78 78),(R Z7587 u64 64),(R Z515 u15 15)⟩,⟨Z1312,(R (R Z5236 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2264,Z5989,Z2264,Z2264⟩,⟨Z3062,(R Z6835 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4437 u32 32) u96 96),(R (R Z7765 u46 46) u64 64),(R u79 Z737 79)⟩,⟨Z1564,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z1564,Z1564⟩,⟨Z2491,Z6250,Z2491,Z2491⟩,⟨Z3353,(R Z7027 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3601,(R Z7247 u64 64),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R (R Z4795 u78 78) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),(R Z6518 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3799,(R Z7449 u46 46),(R u4 Z346 4)⟩,⟨Z1172,(R Z4894 u78 78),Z1172,Z1172⟩,⟨Z2072,(R (R Z5758 u106 106) u124 124),Z2072,Z2072⟩,⟨(R u57 Z2916 57),(R Z6727 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4196 u91 91),Z7644,(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),(R (R Z5319 u90 90) u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2328,Z6054,Z2328,Z2328⟩,⟨(R Z3180 u64 64),(R Z6883 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4462 u32 32) u96 96),(R (R Z7851 u46 46) u64 64),Z758⟩,⟨(R u65 Z1700 65),(R (R Z5507 u91 91) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6309,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,Z7070,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3651,(R Z7303 u46 46),(R u68 Z171 68)⟩,⟨Z1088,(R (R Z4823 u78 78) u124 124),Z1088,Z1088⟩,⟨Z1959,(R (R Z5631 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u117 Z2783 117),Z6561,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R Z7484 u46 46),(R u1 Z389 1)⟩,⟨Z1209,(R Z5105 u106 106),Z1209,Z1209⟩,⟨Z2145,(R Z5803 u114 114),Z2145,Z2145⟩,⟨(R u121 Z2939 121),(R Z6760 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z608,(R Z4278 u90 90),(R Z7677 u64 64),Z608⟩,⟨Z1472,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1472,Z1472⟩,⟨(R u111 Z2432 111),Z6122,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6934,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4578 u106 106) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,(R Z5532 u106 106),Z1770,Z1770⟩,⟨Z2649,Z6361,Z2649,Z2649⟩,⟨Z3458,(R Z7094 u64 64),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3475,Z7112,(R u1 Z7 1)⟩,⟨Z888,(R Z4599 u114 114),Z888,Z888⟩,⟨Z1790,(R Z5539 u124 124),Z1790,Z1790⟩,⟨Z2662,Z6382,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z176 1),Z3684,Z7338,(R u1 Z176 1)⟩,⟨Z1097,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1097,Z1097⟩,⟨Z1966,(R (R Z5636 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u53 Z2807 53),(R Z6568 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3863,Z7502,(R u1 Z405 1)⟩,⟨Z1221,(R (R Z5115 u32 32) u96 96),Z1221,Z1221⟩,⟨(R Z2162 u46 46),(R (R Z5825 u114 114) u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2945 121),Z6769,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4302 u90 90) u124 124),(R Z7687 u64 64),(R Z625 u15 15)⟩,⟨Z1481,(R Z5364 u90 90),Z1481,Z1481⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6134,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R u111 Z3243 111),Z6944,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,(R Z7136 u64 64),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R (R Z4683 u114 114) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5585 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6446 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨Z249,Z3725,(R Z7387 u64 64),Z249⟩,⟨Z1121,(R (R Z4853 u78 78) u114 114),Z1121,Z1121⟩,⟨Z2009,(R (R Z5652 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u117 Z2846 117),Z6646,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z459,Z3886,(R Z7535 u46 46),Z459⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5195 u32 32) u90 90) u96 96),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u111 Z2234 111),Z5923,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3003 57),Z6796,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z664,Z4377,(R (R Z7729 u46 46) u64 64),Z664⟩,⟨Z1518,(R Z5424 u91 91),Z1518,Z1518⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6202,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6996,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3581,Z7192,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4781 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),(R (R Z5604 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),Z6494,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z304,Z3762,(R Z7430 u46 46),Z304⟩,⟨Z1156,(R Z4871 u78 78),Z1156,Z1156⟩,⟨Z2044,(R Z5708 u106 106),Z2044,Z2044⟩,⟨Z2902,(R (R Z6698 u46 46) u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z526 79),(R Z4034 u78 78),(R Z7601 u46 46),(R u79 Z526 79)⟩,⟨Z1353,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1353,Z1353⟩,⟨(R Z2290 u106 106),Z6006,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3075 u64 64),(R Z6844 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4443 u32 32) u96 96),Z7803,(R u79 Z742 79)⟩,⟨(R u79 Z1593 79),(R (R Z5466 u91 91) u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2496,Z6266,Z2496,Z2496⟩,⟨Z3373,Z7042,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3632,(R Z7261 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R Z4802 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1925,(R (R Z5620 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u53 Z2755 53),Z6533,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3823,Z7463,(R u68 Z361 68)⟩,⟨Z1179,(R (R Z4901 u78 78) u124 124),Z1179,Z1179⟩,⟨Z2083,(R Z5772 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z6736,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4214 u106 106),Z7650,(R u68 Z580 68)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2382,Z6078,Z2382,Z2382⟩,⟨Z3197,(R Z6897 u46 46),Z3197,Z3197⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4480,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1726,(R (R Z5513 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2581,Z6326,Z2581,Z2581⟩,⟨Z3422,Z7076,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z7118,(R u1 Z12 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4609 u124 124),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1813,(R (R Z5548 u106 106) u124 124),Z1813,Z1813⟩,⟨Z2668,(R Z6398 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3696,(R Z7349 u46 46),(R u65 Z206 65)⟩,⟨Z1102,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1102,Z1102⟩,⟨Z1972,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1972,Z1972⟩,⟨(R u53 Z2818 53),Z6582,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3873,(R Z7511 u64 64),(R u65 Z422 65)⟩,⟨Z1231,(R (R Z5119 u32 32) u96 96),Z1231,Z1231⟩,⟨(R Z2210 u47 47),(R (R Z5840 u114 114) u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2949 57),Z6780,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z640 79),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7693 u46 46),(R u79 Z640 79)⟩,⟨Z1496,(R (R Z5378 u90 90) u106 106),Z1496,Z1496⟩,⟨(R u111 Z2441 111),Z6150,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u111 Z3247 111),(R Z6958 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,(R Z7151 u64 64),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R Z4726 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2717 u124 124),Z6455,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z257,Z3730,(R Z7397 u64 64),Z257⟩,⟨Z1126,(R (R Z4859 u78 78) u106 106),Z1126,Z1126⟩,⟨Z2013,(R (R Z5666 u106 106) u114 114),Z2013,Z2013⟩,⟨Z2871,(R Z6657 u46 46),Z2871,Z2871⟩⟩,⟨⟨Z466,(R (R Z3986 u78 78) u90 90),Z7568,Z466⟩,⟨Z1294,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1294,Z1294⟩,⟨Z2245,Z5966,Z2245,Z2245⟩,⟨(R u57 Z3013 57),(R Z6814 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4426 u32 32) u96 96),(R Z7740 u64 64),(R Z677 u46 46)⟩,⟨Z1535,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1535,Z1535⟩,⟨(R u111 Z2484 111),(R Z6218 u46 46),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3327,(R Z7005 u46 46),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3589,Z7217,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4787 u78 78) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2740 117),Z6502,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z330,Z3778,(R Z7440 u46 46),Z330⟩,⟨Z1161,(R Z4884 u78 78),Z1161,Z1161⟩,⟨Z2056,(R Z5722 u124 124),Z2056,Z2056⟩,⟨Z2906,Z6716,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z548 4),(R Z4042 u78 78),Z7633,(R u4 Z548 4)⟩,⟨Z1367,(R (R Z5246 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6026 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6865 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4450 u32 32) u96 96),(R (R Z7829 u46 46) u64 64),(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5478 u91 91) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2500,Z6286,Z2500,Z2500⟩,⟨Z3382,Z7053,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3639,(R Z7283 u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),(R (R Z5624 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2759 53),Z6542,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3829,Z7472,(R u68 Z371 68)⟩,⟨Z1183,(R (R Z5078 u90 90) u106 106),Z1183,Z1183⟩,⟨(R u57 Z2095 57),(R (R (R Z5776 u106 106) u114 114) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z6740,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4250,Z7661,(R u68 Z587 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5340 u32 32) u90 90) u96 96),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2398 u78 78),(R Z6098 u64 64),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3204,(R Z6916 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z811,(R Z4556 u106 106),Z811,Z811⟩,⟨Z1736,(R (R Z5517 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2623,(R Z6334 u46 46),Z2623,Z2623⟩,⟨Z3428,(R Z7081 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,Z7123,(R u1 Z17 1)⟩,⟨Z922,Z4655,Z922,Z922⟩,⟨Z1817,Z5558,Z1817,Z1817⟩,⟨Z2677,Z6410,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z213 65),Z3712,Z7357,(R u65 Z213 65)⟩,⟨Z1108,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨Z1976,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1976,Z1976⟩,⟨(R u53 Z2822 53),Z6606,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3877,(R Z7518 u46 46),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5123 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u111 Z2220 111),(R Z5855 u114 114),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2953 57),Z6784,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4334 u91 91),(R Z7704 u64 64),(R Z650 u78 78)⟩,⟨Z1500,(R Z5402 u90 90),Z1500,Z1500⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6166 u64 64),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3293,Z6976,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7163 u46 46),Z35⟩,⟨(R u4 Z978 4),(R (R Z4758 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z6474,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3737,(R Z7410 u64 64),(R Z276 u78 78)⟩,⟨Z1130,(R (R Z4863 u78 78) u106 106),Z1130,Z1130⟩,⟨(R u111 Z2021 111),Z5675,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2883 u64 64),(R Z6673 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7579,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1305,Z5228,Z1305,Z1305⟩,⟨Z2254,Z5982,Z2254,Z2254⟩,⟨(R u121 Z3037 121),(R Z6828 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4432 u32 32) u96 96) u106 106),Z7754,(R u79 Z734 79)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u111 Z2488 111),Z6238,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3341,(R Z7021 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3595,(R Z7237 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4792 u78 78) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),Z6514,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3787,Z7446,(R u4 Z340 4)⟩,⟨Z1165,(R (R Z4890 u78 78) u114 114),Z1165,Z1165⟩,⟨Z2066,(R Z5754 u106 106),Z2066,Z2066⟩,⟨Z2910,Z6721,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z557 4),Z4175,Z7641,(R u4 Z557 4)⟩,⟨Z1403,(R (R Z5313 u90 90) u91 91),Z1403,Z1403⟩,⟨(R (R Z2319 u46 46) u47 47),Z6042,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6874 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z7842 u64 64),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u65 Z1689 65),(R (R Z5495 u91 91) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6302,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3388,(R Z7064 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3645,Z7296,(R u68 Z168 68)⟩,⟨Z1077,(R Z4819 u78 78),Z1077,Z1077⟩,⟨Z1952,(R (R Z5628 u32 32) u96 96),Z1952,Z1952⟩,⟨(R u53 Z2763 53),Z6550,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3837,(R Z7478 u64 64),(R u68 Z378 68)⟩,⟨Z1205,(R Z5095 u91 91),Z1205,Z1205⟩,⟨(R u121 Z2128 121),(R (R Z5786 u106 106) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),Z6746,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z595,(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z7672 u64 64),Z595⟩,⟨Z1469,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1469,Z1469⟩,⟨(R u111 Z2429 111),Z6110,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3208,(R Z6928 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4566 u106 106) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5521,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2645,Z6350,Z2645,Z2645⟩,⟨Z3445,Z7089,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7131,(R u65 Z22 65)⟩,⟨Z940,(R Z4674 u114 114),Z940,Z940⟩,⟨(R u4 Z1827 4),Z5570,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,Z6426,Z2689,Z2689⟩⟩,⟨⟨Z225,Z3718,(R Z7366 u46 46),Z225⟩,⟨Z1115,(R Z4844 u78 78),Z1115,Z1115⟩,⟨(R Z2003 u47 47),(R (R Z5648 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2836 117),(R Z6626 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z446,Z3882,Z7525,Z446⟩,⟨(R u57 Z1245 57),(R Z5135 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u111 Z2226 111),(R Z5866 u124 124),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z2999,Z6791,Z2999,Z2999⟩⟩,⟨⟨Z657,(R Z4354 u91 91),(R Z7722 u64 64),Z657⟩,⟨Z1508,(R Z5408 u90 90),Z1508,Z1508⟩,⟨Z2454,Z6182,Z2454,Z2454⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z6988 u46 46),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3572,(R Z7172 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4765 u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),(R Z6490 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z3756,(R Z7422 u64 64),Z281⟩,⟨Z1136,(R (R Z4867 u78 78) u106 106),Z1136,Z1136⟩,⟨Z2033,(R (R Z5695 u114 114) u124 124),Z2033,Z2033⟩,⟨Z2895,(R Z6686 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z517,(R Z4018 u78 78),Z7588,Z517⟩,⟨Z1344,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1344,Z1344⟩,⟨Z2266,Z5990,Z2266,Z2266⟩,⟨Z3067,(R Z6838 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4438 u32 32) u96 96),(R Z7768 u64 64),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1566,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1566,Z1566⟩,⟨Z2492,Z6253,Z2492,Z2492⟩,⟨Z3355,(R Z7030 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3603,Z7248,(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4796 u78 78) u90 90) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),(R Z6519 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3800,Z7451,(R u4 Z347 4)⟩,⟨Z1174,(R (R Z4895 u78 78) u124 124),Z1174,Z1174⟩,⟨Z2078,(R Z5759 u106 106),Z2078,Z2078⟩,⟨(R u57 Z2917 57),(R Z6730 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4201 u32 32) u96 96),Z7645,(R u4 Z564 4)⟩,⟨(R Z1417 u32 32),(R (R Z5320 u90 90) u91 91),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2330,Z6058,Z2330,Z2330⟩,⟨(R (R Z3181 u46 46) u64 64),Z6887,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z771,(R (R Z4463 u32 32) u96 96),Z771,Z771⟩,⟨Z1706,(R (R Z5509 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6310,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,Z7071,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3671,(R Z7306 u64 64),(R u68 Z172 68)⟩,⟨Z1090,(R Z4825 u78 78),Z1090,Z1090⟩,⟨Z1961,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1961,Z1961⟩,⟨(R u117 Z2787 117),Z6562,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R (R Z7485 u46 46) u64 64),(R u1 Z392 1)⟩,⟨Z1211,Z5107,Z1211,Z1211⟩,⟨Z2151,(R (R Z5804 u114 114) u124 124),Z2151,Z2151⟩,⟨(R u121 Z2940 121),(R Z6763 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z609,(R Z4282 u90 90),(R Z7678 u46 46),Z609⟩,⟨Z1473,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1473,Z1473⟩,⟨(R u111 Z2433 111),Z6125,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3233 u64 64),Z6936,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4579 u106 106) u124 124),Z864,Z864⟩,⟨Z1782,Z5533,Z1782,Z1782⟩,⟨Z2658,Z6362,Z2658,Z2658⟩,⟨Z3469,Z7098,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z7113,(R u1 Z8 1)⟩,⟨Z890,(R Z4600 u114 114),Z890,Z890⟩,⟨Z1799,Z5541,Z1799,Z1799⟩,⟨Z2665,(R Z6385 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z3689,(R Z7339 u46 46),(R u1 Z180 1)⟩,⟨Z1098,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨Z1968,(R (R Z5637 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u53 Z2808 53),Z6570,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3864,Z7504,(R u65 Z415 65)⟩,⟨Z1224,(R (R Z5116 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2189,(R Z5829 u124 124),Z2189,Z2189⟩,⟨Z2946,Z6773,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z637 79),(R Z4306 u90 90),Z7688,(R u79 Z637 79)⟩,⟨Z1484,(R Z5369 u90 90),Z1484,Z1484⟩,⟨(R u111 Z2438 111),Z6138,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3244,(R Z6945 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R Z7141 u46 46),(R u65 Z28 65)⟩,⟨Z966,Z4693,Z966,Z966⟩,⟨(R u4 Z1836 4),(R (R Z5587 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6450,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨Z250,Z3726,(R Z7388 u46 46),Z250⟩,⟨Z1123,(R Z4854 u78 78),Z1123,Z1123⟩,⟨Z2010,Z5659,Z2010,Z2010⟩,⟨(R u117 Z2847 117),(R Z6650 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z461,(R Z3915 u91 91),(R Z7560 u64 64),Z461⟩,⟨Z1289,(R (R Z5198 u90 90) u106 106),Z1289,Z1289⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z6798,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z666,Z4379,Z7736,Z666⟩,⟨Z1519,(R (R Z5428 u91 91) u124 124),Z1519,Z1519⟩,⟨(R u111 Z2481 111),Z6206,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3317,(R Z6997 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3583,Z7197,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),(R (R (R Z5605 u32 32) u96 96) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),Z6497,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3763,(R Z7433 u64 64),(R Z306 u15 15)⟩,⟨Z1157,(R (R Z4873 u78 78) u124 124),Z1157,Z1157⟩,⟨Z2052,Z5717,Z2052,Z2052⟩,⟨Z2903,(R (R Z6700 u46 46) u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4038 u78 78) u124 124),(R Z7604 u64 64),(R u79 Z532 79)⟩,⟨Z1358,(R (R Z5243 u32 32) u96 96),Z1358,Z1358⟩,⟨(R (R Z2291 u106 106) u124 124),Z6010,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6846,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4444 u32 32) u96 96),Z7806,(R u79 Z743 79)⟩,⟨Z1594,(R (R (R Z5467 u91 91) u106 106) u114 114),Z1594,Z1594⟩,⟨Z2497,Z6270,Z2497,Z2497⟩,⟨Z3375,Z7043,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,(R Z7277 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z4804 u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1928,(R (R Z5621 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u53 Z2756 53),Z6537,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3826,Z7466,(R u68 Z365 68)⟩,⟨Z1180,(R (R Z4902 u78 78) u124 124),Z1180,Z1180⟩,⟨(R u57 Z2086 57),(R Z5773 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),Z6737,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4222,(R Z7651 u64 64),(R u68 Z581 68)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R Z5329 u90 90),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2388,Z6082,Z2388,Z2388⟩,⟨Z3199,(R Z6900 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4498,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1729,(R (R Z5514 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2582,Z6329,Z2582,Z2582⟩,⟨Z3424,Z7077,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3495,Z7119,(R u1 Z13 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4611 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1814,(R Z5550 u106 106),Z1814,Z1814⟩,⟨Z2670,Z6402,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),Z3707,(R Z7352 u64 64),(R u65 Z207 65)⟩,⟨Z1103,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1103,Z1103⟩,⟨Z1973,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1973,Z1973⟩,⟨(R u53 Z2819 53),(R Z6586 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3874,Z7514,(R u65 Z424 65)⟩,⟨(R Z1232 u96 96),(R (R Z5120 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2212 u47 47),Z5843,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2950 57),Z6781,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4322 u91 91),Z7695,(R u79 Z641 79)⟩,⟨Z1497,(R (R (R Z5379 u90 90) u106 106) u124 124),Z1497,Z1497⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z6153 u46 46),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R u111 Z3256 111),Z6961,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R Z7157 u64 64),(R u65 Z32 65)⟩,⟨Z970,(R (R Z4752 u78 78) u90 90),Z970,Z970⟩,⟨(R u68 Z1851 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6456,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨Z264,Z3732,Z7400,Z264⟩,⟨Z1127,(R (R Z4860 u78 78) u106 106),Z1127,Z1127⟩,⟨(R u111 Z2014 111),(R Z5667 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2878,(R Z6658 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z3987 u78 78) u90 90),Z7576,(R (R Z487 u78 78) u90 90)⟩,⟨Z1299,(R Z5215 u91 91),Z1299,Z1299⟩,⟨Z2247,Z5970,Z2247,Z2247⟩,⟨(R u57 Z3014 57),Z6819,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4429 u32 32) u96 96) u106 106),Z7746,(R Z678 u46 46)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5434 u32 32) u91 91) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2485 111),Z6226,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3331,(R Z7008 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3591,Z7220,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4788 u78 78) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),Z6506,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z3780,(R Z7443 u64 64),Z334⟩,⟨Z1162,(R (R Z4886 u78 78) u124 124),Z1162,Z1162⟩,⟨Z2058,(R (R Z5740 u114 114) u124 124),Z2058,Z2058⟩,⟨Z2907,Z6717,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z551 4),Z4122,Z7634,(R u4 Z551 4)⟩,⟨Z1394,Z5297,Z1394,Z1394⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6868 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4454 u32 32) u96 96),Z7835,(R u111 (R u79 Z747 79) 111)⟩,⟨Z1659,(R Z5481 u91 91),Z1659,Z1659⟩,⟨Z2506,(R Z6290 u64 64),Z2506,Z2506⟩,⟨Z3384,Z7057,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3641,(R (R Z7289 u46 46) u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),(R (R Z5625 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2760 53),Z6545,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3830,Z7474,(R u68 Z372 68)⟩,⟨Z1186,(R Z5087 u90 90),Z1186,Z1186⟩,⟨(R u121 Z2121 121),(R Z5779 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),Z6742,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4254 u90 90) u91 91),(R Z7663 u46 46),(R u68 Z589 68)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z5341 u32 32) u90 90) u96 96),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6100 u64 64),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3205,Z6919,Z3205,Z3205⟩⟩,⟨⟨(R u1 Z814 1),(R Z4558 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1738,Z1738⟩,⟨Z2634,Z6342,Z2634,Z2634⟩,⟨Z3430,Z7083,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7124 u46 46),(R u1 Z18 1)⟩,⟨Z928,Z4657,Z928,Z928⟩,⟨Z1818,(R Z5560 u114 114),Z1818,Z1818⟩,⟨Z2678,Z6414,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z214 65),Z3713,(R Z7358 u46 46),(R u65 Z214 65)⟩,⟨Z1110,(R (R Z4839 u78 78) u106 106),Z1110,Z1110⟩,⟨Z1977,(R (R Z5645 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2833 117),Z6610,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3878,Z7520,(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2221 111),(R Z5858 u114 114),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2954 57),Z6786,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z653,(R Z4338 u91 91),(R Z7708 u46 46),Z653⟩,⟨Z1505,(R (R Z5403 u90 90) u114 114),Z1505,Z1505⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6170,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3298,(R Z6981 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3568,Z7165,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z4761 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z6478 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z277,Z3738,Z7412,Z277⟩,⟨Z1132,(R (R Z4864 u78 78) u106 106),Z1132,Z1132⟩,⟨Z2026,(R Z5677 u124 124),Z2026,Z2026⟩,⟨Z2890,(R Z6674 u46 46),Z2890,Z2890⟩⟩,⟨⟨Z493,(R Z4002 u78 78),(R Z7584 u46 46),Z493⟩,⟨Z1310,(R Z5232 u124 124),Z1310,Z1310⟩,⟨Z2258,Z5985,Z2258,Z2258⟩,⟨(R u121 Z3039 121),Z6829,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4434 u32 32) u96 96),(R Z7758 u64 64),(R u111 (R u79 Z735 79) 111)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z5438 u32 32) u91 91) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2489 111),Z6242,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3351,(R Z7023 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3596,Z7238,(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4793 u78 78) u90 90) u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),Z6515,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3789,Z7447,(R u4 Z341 4)⟩,⟨Z1166,(R (R (R Z4891 u78 78) u114 114) u124 124),Z1166,Z1166⟩,⟨Z2068,(R (R Z5755 u106 106) u114 114),Z2068,Z2068⟩,⟨Z2911,Z6722,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z560 4),(R Z4178 u124 124),(R Z7642 u64 64),(R u4 Z560 4)⟩,⟨Z1404,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1404,Z1404⟩,⟨(R Z2320 u46 46),Z6046,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3158,(R Z6879 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z7844 u46 46),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u65 Z1692 65),(R (R Z5500 u91 91) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6304,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3390,(R Z7067 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3647,Z7297,(R u68 Z169 68)⟩,⟨Z1079,(R (R Z4820 u78 78) u114 114),Z1079,Z1079⟩,⟨Z1954,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1954,Z1954⟩,⟨(R u117 Z2781 117),(R Z6553 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3840,(R Z7479 u46 46),(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),(R (R Z5102 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2138,Z5791,Z2138,Z2138⟩,⟨(R u121 Z2937 121),(R Z6747 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R Z4266 u90 90),(R Z7674 u46 46),Z599⟩,⟨Z1470,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1470,Z1470⟩,⟨(R u111 Z2430 111),Z6114,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3209,Z6932,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4567 u106 106) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5524,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2646,Z6354,Z2646,Z2646⟩,⟨Z3446,Z7090,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,Z7132,(R u65 Z23 65)⟩,⟨Z941,(R Z4676 u114 114),Z941,Z941⟩,⟨(R u4 Z1828 4),Z5571,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,Z6430,Z2690,Z2690⟩⟩,⟨⟨Z228,Z3719,Z7372,Z228⟩,⟨Z1116,(R Z4845 u78 78),Z1116,Z1116⟩,⟨(R u111 Z2005 111),(R (R Z5649 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2843 117),Z6630,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z447,Z3883,Z7526,Z447⟩,⟨(R u57 Z1248 57),Z5176,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2228 111),(R Z5869 u124 124),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3000 57),(R Z6792 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z658,(R Z4362 u91 91),(R Z7723 u46 46),Z658⟩,⟨Z1509,(R (R Z5409 u90 90) u124 124),Z1509,Z1509⟩,⟨Z2472,Z6190,Z2472,Z2472⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6991 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3574,(R Z7184 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z4766 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R (R Z5600 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),(R Z6491 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z291,Z3758,Z7423,Z291⟩,⟨Z1137,(R Z4868 u78 78),Z1137,Z1137⟩,⟨Z2035,Z5698,Z2035,Z2035⟩,⟨Z2899,(R Z6687 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4027 u78 78) u114 114),Z7591,(R Z518 u15 15)⟩,⟨Z1346,(R (R Z5238 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2267,Z5994,Z2267,Z2267⟩,⟨Z3072,Z6839,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4439 u32 32) u96 96),(R Z7783 u46 46),(R u79 Z739 79)⟩,⟨Z1568,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1568,Z1568⟩,⟨Z2493,Z6254,Z2493,Z2493⟩,⟨Z3357,(R (R Z7033 u46 46) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3611,Z7251,(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),(R (R Z4797 u78 78) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),Z6526,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3801,(R Z7452 u64 64),(R u4 Z351 4)⟩,⟨Z1176,(R Z4896 u78 78),Z1176,Z1176⟩,⟨Z2079,(R Z5761 u106 106),Z2079,Z2079⟩,⟨(R u57 Z2920 57),Z6732,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4202 u32 32) u96 96),Z7646,(R u4 Z566 4)⟩,⟨Z1418,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1418,Z1418⟩,⟨Z2346,Z6061,Z2346,Z2346⟩,⟨(R (R Z3182 u46 46) u64 64),Z6888,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z773,(R (R Z4466 u32 32) u96 96),Z773,Z773⟩,⟨Z1712,(R (R Z5510 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6314,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,Z7072,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3674,Z7310,(R u68 Z173 68)⟩,⟨Z1092,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1092,Z1092⟩,⟨Z1962,(R (R Z5633 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u117 Z2788 117),(R Z6565 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3859,(R Z7488 u64 64),(R u1 Z395 1)⟩,⟨Z1212,Z5108,Z1212,Z1212⟩,⟨(R Z2157 u46 46),Z5807,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2942 121),Z6764,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z619,(R (R Z4290 u90 90) u114 114),(R Z7681 u64 64),Z619⟩,⟨Z1475,(R (R (R (R Z5349 u32 32) u90 90) u96 96) u124 124),Z1475,Z1475⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6126,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6938,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z882,(R Z4582 u106 106),Z882,Z882⟩,⟨Z1787,Z5534,Z1787,Z1787⟩,⟨Z2659,Z6370,Z2659,Z2659⟩,⟨Z3470,(R Z7106 u64 64),Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37100 ok37100)
