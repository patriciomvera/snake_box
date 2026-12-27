import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s25987 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 9371864810638310735902) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 1153022670414479392) (lf 14027399367) (lf 14027399367)) (lf 7315693613)) (node (node (lf 1646745) (lf 1144008872278605868) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 846767996055027750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 1153049059767681072) (lf 131405666967695) (lf 131405666967695)) (lf 15638143161)) (node (node (lf 1812127763) (lf 102265185058846) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 7305631307199385174030) (lf 31339638464533) (lf 31339638464533)) (lf 103971162662587912732344344) (lf 3277083)) (node (node (lf 34636696870927) (lf 126456320278586) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705583) (lf 1153049057888632852) (lf 69823216705583) (lf 69823216705583)) (lf 123709890896033) (lf 3440975))) (node (node (node (lf 1204359) (lf 1089588) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 95664222945326) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 8117540257918819696672) (lf 13893197963) (lf 13893197963)) (lf 7449731119)) (node (node (lf 13624270987) (lf 112159112134708) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155307) (lf 5903597691702104670220) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192777) (lf 1153035866433257532) (lf 62128917192777) (lf 62128917192777)) (lf 17249067247)) (node (node (lf 84022336846697872777953286) (lf 11543412780) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813353) (lf 7231979438893234110478) (lf 31339772813353) (lf 31339772813353)) (lf 68725987057749) (lf 3260711)) (node (node (lf 10671579287) (lf 126457662455886) (lf 10671579287) (lf 10671579287)) (node (lf 4228259873) (lf 7674593214670058078230) (lf 4228259873) (lf 4228259873)) (lf 108203214782563847118798886) (lf 3227993))) (node (node (node (lf 1613957) (lf 14362001415) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 1144016568389681206) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 7674728330355460833316) (lf 112713566560397) (lf 112713566560397)) (lf 141303419363537)) (node (node (lf 113811198713999) (lf 112159112200268) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 7231916387398939181068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609906966672) (lf 1153040264614051902) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3383707)) (node (node (lf 5972893719) (lf 131953073193006) (lf 5972893719) (lf 5972893719)) (node (lf 103366643761306) (lf 7969669061156398088212) (lf 103366643761306) (lf 103366643761306)) (lf 1761487) (lf 3424567)) (node (node (lf 123705863954577) (lf 139652339056726) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681079912863791333380) (lf 1153030366324899862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282128667113555558440) (lf 3408231))) (node (node (node (lf 598041) (lf 1106044) (lf 598041) (lf 598041)) (node (lf 90673421238057828838834188) (lf 1144027563506499662) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 8560118009296671146032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 679987)) (node (node (lf 5436088337) (lf 139646903238740) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 5903633721598635327502) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104419557713788998) (lf 8117540284307098763344) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326223)) (node (node (lf 14564139161) (lf 13690830902) (lf 14564139161) (lf 14564139161)) (node (lf 1548460) (lf 7010591491709087449108) (lf 1548460) (lf 1548460)) (lf 1585320401323098144) (lf 3195205)) (node (node (lf 88253503491431971867082756) (lf 7527055295275178770462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1153030366593335322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 614443) (lf 3457393)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 963857189998084126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 7305766425083811184672) (lf 14564270277) (lf 14564270277)) (lf 16175177933)) (node (node (lf 1006739467) (lf 918829990421299246) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 140749300523056) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893165199) (lf 8560145035292481929272) (lf 13893165199) (lf 13893165199)) (lf 1007675)) (node (node (lf 46732801155093) (lf 117658348077086) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 7674584203072756809742) (lf 34638441930791) (lf 34638441930791)) (lf 15101272279) (lf 3178785)) (node (node (lf 10551816850933027094542) (lf 113263388508236) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 69823216607263) (lf 7305604289999667413014) (lf 69823216607263) (lf 69823216607263)) (lf 9445746396616225063072) (lf 3244369))) (node (node (node (lf 1597579) (lf 1105974) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 918829989817319470) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 6789149506826970382372) (lf 42336231399437) (lf 42336231399437)) (lf 16175194287)) (node (node (lf 9887797121270329483268) (lf 6711312391) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 1152999579327774732) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901350691461164236816) (lf 1153042463503122492) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17249067249)) (node (node (lf 87421443301523) (lf 11543740460) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 1153025967741452302) (lf 3825639449) (lf 3825639449)) (lf 1567320846489067604) (lf 3457325)) (node (node (lf 105014031999119) (lf 14362001492) (lf 105014031999119) (lf 105014031999119)) (node (lf 3825606689) (lf 7674674279463350894614) (lf 3825606689) (lf 3825606689)) (lf 131407143297191) (lf 3342685))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 113258019799094) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 7010591501604692099110) (lf 114912724033677) (lf 114912724033677)) (lf 132507057660081)) (node (node (lf 7600842263877932630150) (lf 112159112527948) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288719405) (lf 7231952416195958210572) (lf 3288719405) (lf 3288719405)) (node (lf 51132995625029) (lf 8560181070686570725444) (lf 51132995625029) (lf 51132995625029)) (lf 3260681)) (node (node (lf 3825475609) (lf 12482723892) (lf 3825475609) (lf 3825475609)) (node (lf 4094124077) (lf 6493974571253223391252) (lf 4094124077) (lf 4094124077)) (lf 1695903) (lf 3309881)) (node (node (lf 123156108132496) (lf 15033401440) (lf 123156108132496) (lf 123156108132496)) (node (lf 109964384813188) (lf 1153049058022850582) (lf 109964384813188) (lf 109964384813188)) (lf 132506789404873) (lf 3178857))) (node (node (node (lf 1187975) (lf 17046757502) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1144031961553010774) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920481182758551622) (lf 7969849220534656024624) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8523800631)) (node (node (lf 11879456911) (lf 131950321729636) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 7305586271203111387150) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384967) (lf 1153042465382170712) (lf 14564384967) (lf 14564384967)) (lf 3277077)) (node (node (lf 102815008776339) (lf 15033172022) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 7969840197942238478356) (lf 4228341791) (lf 4228341791)) (lf 15101305041) (lf 3342661)) (node (node (lf 92370051022980) (lf 86869740519454) (lf 92370051022980) (lf 92370051022980)) (node (lf 1646665) (lf 1153049058291286042) (lf 1646665) (lf 1646665)) (lf 1941675) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 1144001175227432990) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1153025968949411872) (lf 15638143177) (lf 15638143177)) (lf 8523751535)) (node (node (lf 1812062219) (lf 1008901982968873006) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994319) (lf 891816086956720188) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 1153035866164822072) (lf 1712209) (lf 1712209)) (lf 14020088513050138345532)) (node (node (lf 10182981059645284720644) (lf 131951999451166) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 30239992635415) (lf 7674593210272011567118) (lf 30239992635415) (lf 30239992635415)) (lf 15101272217) (lf 3326241)) (node (node (lf 10805829787) (lf 13691027532) (lf 10805829787) (lf 10805829787)) (node (lf 140200551768223) (lf 6789122477532624715798) (lf 140200551768223) (lf 140200551768223)) (lf 811043) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 13691314252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1035923578652622894) (lf 12416524453) (lf 12416524453)) (node (lf 59929625468997) (lf 8117360116132747804708) (lf 59929625468997) (lf 59929625468997)) (lf 17114718383)) (node (node (lf 7527046280383705464964) (lf 8926167094) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 7674521151578461880332) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178595473) (lf 8117450202418946539582) (lf 132505178595473) (lf 132505178595473)) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 102266258800686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 1153030365788028942) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1843407) (lf 3309873)) (node (node (lf 7010483411371519295630) (lf 16107044948) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1597507) (lf 1153024868766679062) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 3440993))) (node (node (node (lf 1630343) (lf 15436128358) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 117656066375734) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629957) (lf 1153022670817132582) (lf 130306960629957) (lf 130306960629957)) (lf 9445818464107210014928)) (node (node (lf 1140973581) (lf 1080977169192976462) (lf 1140973581) (lf 1140973581)) (node (lf 3288719377) (lf 1153029266142167052) (lf 3288719377) (lf 3288719377)) (node (lf 51133264076821) (lf 1153040265016705092) (lf 51133264076821) (lf 51133264076821)) (lf 3195149)) (node (node (lf 10805780631) (lf 14362001460) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860077) (lf 8117288049742616723476) (lf 68723570860077) (lf 68723570860077)) (lf 17114456223) (lf 3522875)) (node (node (lf 2617548835) (lf 17046683748) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 8117288053041151606810) (lf 47834058006599) (lf 47834058006599)) (lf 16175145129) (lf 3309929))) (node (node (node (lf 1187973) (lf 94566925893676) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 936826794463068174) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920480632667160590) (lf 7674728336952530599984) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2105561)) (node (node (lf 14026940557) (lf 126452763689062) (lf 14026940557) (lf 14026940557)) (node (lf 1080961228892078224) (lf 6493947546356924235790) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 118761685827734) (lf 3211543)) (node (node (lf 18144022454295) (lf 1015862) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341879) (lf 8117423157731438084116) (lf 8523341879) (lf 8523341879)) (lf 17248821465) (lf 3260743)) (node (node (lf 30239724216359) (lf 1008893184392478750) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028807) (lf 7010555469509138186272) (lf 7047028807) (lf 7047028807)) (lf 130857723052202) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 11543830572) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 8265105209906579554348) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 8117459193125526880288) (lf 13758980291) (lf 13758980291)) (lf 7449927759)) (node (node (lf 11476770955) (lf 95666438111278) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1044938474623098940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412361) (lf 8117450201319434911804) (lf 53331750412361) (lf 53331750412361)) (lf 14093884496544902529086)) (node (node (lf 10201768068) (lf 11543150636) (lf 10201768068) (lf 10201768068)) (node (lf 93696104730989123407855638) (lf 1153018271159943182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1663131) (lf 3309861)) (node (node (lf 105014166282383) (lf 139651667968076) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650795946142) (lf 7969714098252183502870) (lf 139650795946142) (lf 139650795946142)) (lf 13134568224772871192612) (lf 3473751))) (node (node (node (lf 565253) (lf 1089620) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 112158508154932) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082885) (lf 7010609514903689986084) (lf 114912724082885) (lf 114912724082885)) (lf 13577312605488510992464)) (node (node (lf 43433863667727) (lf 139646903238710) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 6493974566855176880140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353681) (lf 7969930293024530235454) (lf 132506252353681) (lf 132506252353681)) (lf 3293443)) (node (node (lf 1253401) (lf 117659421818926) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 1153042460416114702) (lf 105015911211163) (lf 105015911211163)) (lf 17114603735) (lf 3473717)) (node (node (lf 6509830175) (lf 14362116182) (lf 6509830175) (lf 6509830175)) (node (lf 1613893) (lf 8117423158830949711894) (lf 1613893) (lf 1613893)) (lf 62129454243913) (lf 3375461))) (node (node (node (lf 204817) (lf 16107233392) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 112158508220492) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 7674701309857208188966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9445818464106941382832)) (node (node (lf 2214731789) (lf 6711574535) (lf 2214731789) (lf 2214731789)) (node (lf 7583703081) (lf 1153042460281896972) (lf 7583703081) (lf 7583703081)) (node (lf 12544200348022960848916) (lf 8560226107782356140102) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3162383)) (node (node (lf 12416393365) (lf 16107044916) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810925) (lf 6789194534027151147028) (lf 68723570810925) (lf 68723570810925)) (lf 53332555800609) (lf 3473729)) (node (node (lf 11476983971) (lf 16107143280) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1153018271965249562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 893003) (lf 3457387))) (node (node (node (lf 1253521) (lf 1008900883457245228) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 846764697520144416) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 8560226095687728234544) (lf 131405666967751) (lf 131405666967751)) (lf 1777849)) (node (node (lf 1204243) (lf 139646903238780) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 1153006176531857422) (lf 3691405347) (lf 3691405347)) (lf 48934106603545) (lf 3326231)) (node (node (lf 34636831121431) (lf 12482936890) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576148527) (lf 1153029266679037972) (lf 34638576148527) (lf 34638576148527)) (lf 17248821409) (lf 3457357)) (node (node (lf 88858040197222780681601030) (lf 7600977379558972555294) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 8117360113933724549152) (lf 5973352521) (lf 5973352521)) (lf 7584194637) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 8265069173412979130398) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 7010609512704666730528) (lf 14564270279) (lf 14564270279)) (lf 8389501005)) (node (node (lf 1646761) (lf 95666437537838) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 936839988602601510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 7010609525898806263864) (lf 13893198023) (lf 13893198023)) (lf 140753059381432)) (node (node (lf 10134659219) (lf 112160789856286) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 7674566188674247294990) (lf 33538661720085) (lf 33538661720085)) (lf 12691760790363645214744) (lf 3359007)) (node (node (lf 34636696838159) (lf 131953878499386) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 5903651740395191353366) (lf 69823216705567) (lf 69823216705567)) (lf 141302345474209) (lf 3457359))) (node (node (node (lf 1597575) (lf 1105972) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 95665833558062) (lf 7046832169) (lf 7046832169)) (node (lf 1663171) (lf 1153040262600785952) (lf 1663171) (lf 1663171)) (lf 16175194343)) (node (node (lf 9887652990688889487364) (lf 8926167092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524510351) (lf 6493893502061884063756) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553310987325458780586000) (lf 8117540273311982485564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249067199)) (node (node (lf 84023517438318590189256710) (lf 117659287601196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655849) (lf 7969849201842958352398) (lf 3825655849) (lf 3825655849)) (lf 68725987057741) (lf 3309863)) (node (node (lf 105014032031887) (lf 131955220676686) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094107697) (lf 7010555464011580047382) (lf 4094107697) (lf 4094107697)) (lf 108203214782563297027211302) (lf 3277145))) (node (node (node (lf 122887) (lf 14362402902) (lf 122887) (lf 122887)) (node (lf 3959775267) (lf 112158508154934) (lf 3959775267) (lf 3959775267)) (node (lf 121509793849485) (lf 8117360117232259432486) (lf 121509793849485) (lf 121509793849485)) (lf 132507191877809)) (node (node (lf 113811198828687) (lf 1008918475643289676) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 7305703363693911605260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855446076609906933904) (lf 1153042463637340222) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3178761)) (node (node (lf 2214797333) (lf 11677958190) (lf 2214797333) (lf 2214797333)) (node (lf 104466155389082) (lf 1153003977911222292) (lf 104466155389082) (lf 104466155389082)) (lf 2089175) (lf 3473719)) (node (node (lf 88521290481808) (lf 15033204832) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115941660810297348) (lf 8117504223624242528278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282160193960348811304) (lf 3424615))) (node (node (node (lf 598057) (lf 17046683653) (lf 598057) (lf 598057)) (node (lf 90673421238059478307602444) (lf 117656066375764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 1153022671488221232) (lf 1695823) (lf 1695823)) (lf 13651140118577370775602)) (node (node (lf 5436219409) (lf 123154228609120) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849681) (lf 6493929531958414721038) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419557713788950) (lf 1153040265822011472) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3178773)) (node (node (lf 1269787) (lf 13825065014) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 7231952420594004721684) (lf 1564735) (lf 1564735)) (lf 1585320401323032608) (lf 3227973)) (node (node (lf 88255274378863047984037892) (lf 783713204902936606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 8117504225823265783834) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 109412288176133264657432618) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 1035920284480454790) (lf 86869740912670) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 7674701306558673305632) (lf 15638012101) (lf 15638012101)) (lf 16175177901)) (node (node (lf 1812045835) (lf 927837189676056622) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349391) (lf 846777891659677752) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 1153025970560024632) (lf 131405532684431) (lf 131405532684431)) (lf 1711436586065690716)) (node (node (lf 10182836929063844724740) (lf 123155906297886) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 1153011674090078222) (lf 34638441930775) (lf 34638441930775)) (lf 14564384969) (lf 3211553)) (node (node (lf 10551816850382935736334) (lf 13690896460) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105015911243935) (lf 8117261029244364079126) (lf 105015911243935) (lf 105015911243935)) (lf 827491) (lf 3260753))) (node (node (node (lf 1335443) (lf 12483338298) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 8265069182209072152622) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140421) (lf 7674593222366639472676) (lf 51132727140421) (lf 51132727140421)) (lf 17114718439)) (node (node (lf 112711552868493) (lf 126452763508788) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458762415) (lf 5903624713299868942348) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709085573325) (lf 1153049060572987452) (lf 123709085573325) (lf 123709085573325)) (lf 17249067233)) (node (node (lf 118207768879251) (lf 139649520484396) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511025036863824265240) (lf 7674728318260832927758) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15101305037) (lf 3522861)) (node (node (lf 10671546511) (lf 15033172052) (lf 10671546511) (lf 10671546511)) (node (lf 1441185969646010416) (lf 1153022669743390742) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 130857454854342) (lf 3318163))) (node (node (node (lf 1171591) (lf 1089636) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 8322187318) (lf 11745452195) (lf 11745452195)) (node (lf 130306960662733) (lf 7231952430489609371686) (lf 130306960662733) (lf 130306960662733)) (lf 141303419314385)) (node (node (lf 7600842271574581174406) (lf 1144026464464650316) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 62125695688749) (lf 1153024868095590412) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995624981) (lf 8560226106682844512324) (lf 51132995624981) (lf 51132995624981)) (lf 3293449)) (node (node (lf 5972959257) (lf 13690830900) (lf 5972959257) (lf 5972959257)) (node (lf 8389107771) (lf 6789122476433113088020) (lf 8389107771) (lf 8389107771)) (lf 2089119) (lf 3359035)) (node (node (lf 1008894837821472912) (lf 139653010145376) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112163408068740) (lf 6493974574551758274586) (lf 112163408068740) (lf 112163408068740)) (lf 132506789404841) (lf 3211625))) (node (node (node (lf 1253511) (lf 86870344892446) (lf 1253511) (lf 1253511)) (node (lf 95119232770189) (lf 139646433460324) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364581849158054887438) (lf 8117423173124600873008) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 7986798679)) (node (node (lf 14026940559) (lf 8926494820) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026328744) (lf 8117243010447808053262) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564384919) (lf 1153049062452035672) (lf 14564384919) (lf 14564384919)) (lf 3293461)) (node (node (lf 12550660251) (lf 819254) (lf 12550660251) (lf 12550660251)) (node (lf 8523341883) (lf 8117414150532183326740) (lf 8523341883) (lf 8523341883)) (lf 17248821469) (lf 3162439)) (node (node (lf 94569074278532) (lf 837756396002263070) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 6789140497428692369440) (lf 4899528773) (lf 4899528773)) (lf 1958091) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 10604290078) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 7896134299634698403884) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 7674728328156437577760) (lf 1663051) (lf 1663051)) (lf 7584211023)) (node (node (lf 2885902347) (lf 95666437914670) (lf 2885902347) (lf 2885902347)) (node (lf 25841409253391) (lf 936852083230507068) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 1153042463234687032) (lf 53331750412365) (lf 53331750412365)) (lf 14020088513050138345532)) (node (node (lf 83572884127876) (lf 10604216350) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638307581975) (lf 1153012773601722382) (lf 34638307581975) (lf 34638307581975)) (lf 1008925627905540248) (lf 3178789)) (node (node (lf 88521357582479) (lf 126457528238156) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015844126878) (lf 7010483406417541988374) (lf 105015844126878) (lf 105015844126878)) (lf 57731139018789) (lf 3490133))) (node (node (node (lf 106501) (lf 13825064965) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 95665833803822) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 1153018272636338212) (lf 51132458639373) (lf 51132458639373)) (lf 16040714415)) (node (node (lf 918828891648401540) (lf 8926298166) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 1153003977374351372) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 1153029269497610302) (lf 132505178579145) (lf 132505178579145)) (lf 3195139)) (node (node (lf 963853893275631750) (lf 112161863598126) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559979) (lf 8117504219226196017166) (lf 105016045559979) (lf 105016045559979)) (lf 2089185) (lf 3375413)) (node (node (lf 1318945) (lf 1015892) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 7231979443291280621590) (lf 4765294659) (lf 4765294659)) (lf 62129454243941) (lf 3473761))) (node (node (node (lf 204807) (lf 15436144742) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 8322318390) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7010609516003201613862) (lf 121509793800333) (lf 121509793800333)) (lf 9445818464107210014896)) (node (node (lf 2214731791) (lf 113258624155726) (lf 2214731791) (lf 2214731791)) (node (lf 7583703087) (lf 8117459182130410602508) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 1153042464039993412) (lf 48933972254741) (lf 48933972254741)) (lf 3244301)) (node (node (lf 12416393367) (lf 15033172020) (lf 12416393367) (lf 12416393367)) (node (lf 4094074925) (lf 1153009475469443092) (lf 4094074925) (lf 4094074925)) (lf 1144037465017401502) (lf 3350935)) (node (node (lf 2886000675) (lf 131956831289446) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 1153009475872096282) (lf 56630687948871) (lf 56630687948871)) (lf 1080992019110232232) (lf 3342697))) (node (node (node (lf 1253509) (lf 918828890909671468) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 846758100450377748) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300615) (lf 1153029268558086192) (lf 114912858300615) (lf 114912858300615)) (lf 2105529)) (node (node (lf 11879587985) (lf 1144040758115811430) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 7010456380421731205134) (lf 3691421747) (lf 3691421747)) (lf 1777753) (lf 3227927)) (node (node (lf 18144022454287) (lf 17046683702) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228243487) (lf 1153025968144105492) (lf 4228243487) (lf 4228243487)) (lf 15101272225) (lf 3293511)) (node (node (lf 56628540153895) (lf 86869740535838) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416069) (lf 7231916398394055458848) (lf 5436416069) (lf 5436416069)) (lf 1941613) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 11678031918) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 837765192095285294) (lf 3288670245) (lf 3288670245)) (node (lf 1679563) (lf 1153030366995988512) (lf 1679563) (lf 1679563)) (lf 7449927727)) (node (node (lf 13624254603) (lf 1144009971790233646) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 140750105632828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434569) (lf 1153029269363392572) (lf 62127843434569) (lf 62127843434569)) (lf 1720444884832141374)) (node (node (lf 1237015) (lf 11543167020) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7010591488410552565774) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14765605018) (lf 3162407)) (node (node (lf 10805829775) (lf 13825114190) (lf 10805829775) (lf 10805829775)) (node (lf 4228358177) (lf 8117288050842128351254) (lf 4228358177) (lf 4228358177)) (lf 1892455) (lf 3490135))) (node (node (node (lf 1155205) (lf 1106004) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1008919572671742004) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 8117414159328276348964) (lf 121510062301387) (lf 121510062301387)) (lf 13577312605488510992432)) (node (node (lf 81604190059559036492267526) (lf 102263507550266) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651750) (lf 7674566187574735667212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609906966728) (lf 8117504245614475083838) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3416479)) (node (node (lf 1677910037) (lf 123156980039726) (lf 1677910037) (lf 1677910037)) (node (lf 104466222637226) (lf 1153049057485979662) (lf 104466222637226) (lf 104466222637226)) (lf 15101255839) (lf 3522869)) (node (node (lf 6509830169) (lf 126458199326806) (lf 6509830169) (lf 6509830169)) (node (lf 46734412161093) (lf 1153025968278323222) (lf 46734412161093) (lf 46734412161093)) (lf 62129454227529) (lf 3424613))) (node (node (node (lf 335889) (lf 1015813) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 113258019848270) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 1153025969352065062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445818463007429755056)) (node (node (lf 3288473613) (lf 126452763508820) (lf 3288473613) (lf 3288473613)) (node (lf 7583703057) (lf 1153049057351761932) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 1153035867104346182) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 14563877013) (lf 1015860) (lf 14563877013) (lf 14563877013)) (node (lf 12685099180) (lf 7010555462912068419604) (lf 12685099180) (lf 12685099180)) (lf 53332555735073) (lf 3522881)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1153024869035114522) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 892971) (lf 3285391))) (node (node (node (lf 1384593) (lf 94566926286892) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 846766896543399972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 1153035865627951152) (lf 114912858267791) (lf 114912858267791)) (lf 17248887001)) (node (node (lf 1543675923) (lf 95668115193886) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 6493974567954688507918) (lf 29140480991253) (lf 29140480991253)) (lf 53332287348809) (lf 3162395)) (node (node (lf 34636831121423) (lf 117660227125306) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576148511) (lf 1153035863748902932) (lf 34638576148511) (lf 34638576148511)) (lf 123709890961617) (lf 3490125)) (node (node (lf 88859811084653856798556166) (lf 8265060166213724373022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 1153018272367902752) (lf 7047094345) (lf 7047094345)) (lf 7584194605) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 927828392979054622) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 1153024869437767712) (lf 15638012103) (lf 15638012103)) (lf 8389500973)) (node (node (lf 7379454317793767374980) (lf 95666571755566) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 846773493613166640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197967) (lf 1153024871048380472) (lf 13893197967) (lf 13893197967)) (lf 1024123)) (node (node (lf 10403094675) (lf 113260301500446) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608782372) (lf 8117288046444081840142) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12691792317210438467608) (lf 3490079)) (node (node (lf 10551816850933027127318) (lf 12483264570) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 69823216672815) (lf 6493947550754970746902) (lf 69823216672815) (lf 69823216672815)) (lf 141302345441489) (lf 3490127))) (node (node (node (lf 1204363) (lf 442373) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 1144009971319881774) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 1153042461624074272) (lf 1663115) (lf 1663115)) (lf 17114734831)) (node (node (lf 9887797105876965343236) (lf 123154228576308) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 6936615359831718608908) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901283135817486237712) (lf 1153040264479834172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17114718399)) (node (node (lf 84023517546404981246148614) (lf 123156845821996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 8117423154432903200782) (lf 3825655833) (lf 3825655833)) (lf 68725718556749) (lf 3326247)) (node (node (lf 10671579279) (lf 13825441870) (lf 10671579279) (lf 10671579279)) (node (lf 4094107681) (lf 1153018271696814102) (lf 4094107681) (lf 4094107681)) (lf 131407277777095) (lf 3293529))) (node (node (node (lf 188423) (lf 15033475168) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 1008919572671742006) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 1153018272770555942) (lf 121510062301381) (lf 121510062301381)) (lf 132507057856721)) (node (node (lf 6420178585566483398790) (lf 112159112331340) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 7674638245168773726220) (lf 1450033) (lf 1450033)) (node (lf 8855446076609772716176) (lf 7674737355146901635140) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3211529)) (node (node (lf 3825410069) (lf 139649654702126) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 1153006176934510612) (lf 1548349) (lf 1548349)) (lf 1761439) (lf 3522871)) (node (node (lf 1008894837821472912) (lf 126458870415456) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681115943860034904068) (lf 1153035863883120662) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 13282160193960214593576) (lf 3457383))) (node (node (node (lf 79791760605869320014184452) (lf 17046741118) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 126452159529044) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523139599) (lf 1153024870511509552) (lf 44535523139599) (lf 44535523139599)) (lf 8523800679)) (node (node (lf 9731956877) (lf 1144037459580928096) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833321) (lf 7010438366023221690382) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419557713690646) (lf 1153042464845299792) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3195157)) (node (node (lf 10404224882845061103626) (lf 688182) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228341815) (lf 7010609506107596963860) (lf 4228341815) (lf 4228341815)) (lf 1585320401054597152) (lf 3260741)) (node (node (lf 88255274414891845003001860) (lf 9371729702649489375262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 1153035864151556122) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1958125) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3473791) (lf 286731) (lf 286731)) (node (lf 1035923583082487942) (lf 1035914784036143134) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 7969849211738563002400) (lf 14564335817) (lf 14564335817)) (lf 15906480301)) (node (node (lf 2885787659) (lf 95666437783598) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994343) (lf 855787289937690684) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040714383) (lf 7674728341350577111096) (lf 16040714383) (lf 16040714383)) (lf 1711436586065690684)) (node (node (lf 10182981044251920580612) (lf 10604019742) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 6789149494732342476814) (lf 31339772698647) (lf 31339772698647)) (lf 14564384921) (lf 3244321)) (node (node (lf 88521357615255) (lf 117661435084876) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551866543) (lf 1153006177068728342) (lf 140200551866543) (lf 140200551866543)) (lf 843875) (lf 3342673))) (node (node (node (lf 1597587) (lf 12483354682) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 927837189072076846) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 6936768495413189017636) (lf 44535388872717) (lf 44535388872717)) (lf 16040911055)) (node (node (lf 774698310208405636) (lf 8926494772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221903) (lf 7674512144379207122956) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595533) (lf 7305793463174249873470) (lf 132505178595533) (lf 132505178595533)) (lf 17248952545)) (node (node (lf 118208171548823) (lf 11677368366) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416516248) (lf 1153029266276384782) (lf 12416516248) (lf 12416516248)) (lf 15034196172) (lf 3457327)) (node (node (lf 12819095703) (lf 819284) (lf 12819095703) (lf 12819095703)) (node (lf 1441185969646010400) (lf 7010609507207108591638) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 130857454854310) (lf 3375457))) (node (node (node (lf 1237127) (lf 1106020) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 1035945568885194806) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 7674674288259443916838) (lf 121510062301325) (lf 121510062301325)) (lf 132506789224625)) (node (node (lf 7600842271574514024582) (lf 1008919575154917454) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288719401) (lf 1153025967607234572) (lf 3288719401) (lf 3288719401)) (node (lf 46734814781461) (lf 1153035866970128452) (lf 46734814781461) (lf 46734814781461)) (lf 3326217)) (node (node (lf 5973155865) (lf 13825065012) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 6936696429023057936404) (lf 33539064504365) (lf 33539064504365)) (lf 17114521807) (lf 3391803)) (node (node (lf 123156108083344) (lf 15435874404) (lf 123156108083344) (lf 123156108083344)) (node (lf 112163609419908) (lf 7010483408616565243930) (lf 112163609419908) (lf 112163609419908)) (lf 15638257833) (lf 3228009))) (node (node (node (lf 1384583) (lf 86870345089054) (lf 1384583) (lf 1384583)) (node (lf 103915460059277) (lf 846753702403866636) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920481182758551566) (lf 8560145030894435418160) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7986798647)) (node (node (lf 10805715085) (lf 139646903238756) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 1153003977508569102) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 1153049062720471132) (lf 119311441649815) (lf 119311441649815)) (lf 3326229)) (node (node (lf 837756402512576650) (lf 15435874358) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228309039) (lf 1153024868632461332) (lf 4228309039) (lf 4228309039)) (lf 15101304993) (lf 3211591)) (node (node (lf 94569275629700) (lf 918821190502891550) (lf 94569275629700) (lf 94569275629700)) (node (lf 5436416071) (lf 6936714450018637217824) (lf 5436416071) (lf 5436416071)) (lf 1958059) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10604306462) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 8265069181109560524844) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 8117450185926272122912) (lf 5302231115) (lf 5302231115)) (lf 7584210991)) (node (node (lf 9597722763) (lf 1035923580733145134) (lf 9597722763) (lf 9597722763)) (node (lf 34637770743823) (lf 972880880249536572) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434573) (lf 1153025970828460092) (lf 62127843434573) (lf 62127843434573)) (lf 2089087)) (node (node (lf 83572884127876) (lf 139648580960286) (lf 83572884127876) (lf 83572884127876)) (node (lf 93694038668630720082395158) (lf 7010555459613533536270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810635) (lf 3195173)) (node (node (lf 105014166282391) (lf 131955086458956) (lf 105014166282391) (lf 105014166282391)) (node (lf 139650796044462) (lf 7305631311597431685142) (lf 139650796044462) (lf 139650796044462)) (lf 13134568226422340206660) (lf 3408215))) (node (node (node (lf 172037) (lf 13825531982) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 1144009971320127534) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 7010591500505180471332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1974385)) (node (node (lf 1171471) (lf 126452763508790) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 6493947545257412608012) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353741) (lf 7969885257028256448574) (lf 132506252353741) (lf 132506252353741)) (lf 3227907)) (node (node (lf 963857191877664902) (lf 113261375242286) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105016045559963) (lf 1153035863346249742) (lf 105016045559963) (lf 105016045559963)) (lf 1843359) (lf 3391797)) (node (node (lf 2214846489) (lf 17046683732) (lf 2214846489) (lf 2214846489)) (node (lf 13356277955) (lf 7674701301061115166742) (lf 13356277955) (lf 13356277955)) (lf 57731273498697) (lf 3490145))) (node (node (node (lf 335879) (lf 16107044869) (lf 335879) (lf 335879)) (node (lf 24741897609229) (lf 139646433460278) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 8560136018197622521894) (lf 130306960629901) (lf 130306960629901)) (lf 8892402629997261095088)) (node (node (lf 3288473615) (lf 1144027563976278094) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672361) (lf 1153030365653811212) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132995510293) (lf 1153049061109858372) (lf 51132995510293) (lf 51132995510293)) (lf 3260685)) (node (node (lf 14563877015) (lf 819252) (lf 14563877015) (lf 14563877015)) (node (lf 8389107765) (lf 6789140490831622602772) (lf 8389107765) (lf 8389107765)) (lf 1843297) (lf 3375425)) (node (node (lf 11208532131) (lf 15436054630) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 6789149501329412243482) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 909421) (lf 3359083))) (node (node (node (lf 1384581) (lf 927836090164428844) (lf 1384581) (lf 1384581)) (node (lf 130304812916909) (lf 846759199962005526) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 8560181059691454447664) (lf 114912858300559) (lf 114912858300559)) (lf 1908953)) (node (node (lf 14027071633) (lf 131950321827952) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 7305604285601620901902) (lf 3959857203) (lf 3959857203)) (lf 53332287348821) (lf 3277079)) (node (node (lf 34636831121435) (lf 112162668904506) (lf 34636831121435) (lf 34636831121435)) (node (lf 8523341871) (lf 7674728321559367811092) (lf 8523341871) (lf 8523341871)) (lf 17248821457) (lf 3342663)) (node (node (lf 30239724199971) (lf 1144001175226859550) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973286981) (lf 7305703374689027883040) (lf 5973286981) (lf 5973286981)) (lf 7584194661) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 11678048302) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 918829986595913774) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 8117504229121800667168) (lf 13893198019) (lf 13893198019)) (lf 8523735119)) (node (node (lf 10403045515) (lf 8925921332) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 140750105829436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 8117459208518689669180) (lf 62128917192783) (lf 62128917192783)) (lf 1720444884832075838)) (node (node (lf 30238650327059) (lf 102266124582956) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 1153022669206519822) (lf 1515577) (lf 1515577)) (lf 1810525) (lf 3211559)) (node (node (lf 12819112095) (lf 117661569302606) (lf 12819112095) (lf 12819112095)) (node (lf 4228325425) (lf 1153009475603660822) (lf 4228325425) (lf 4228325425)) (lf 57731273252903) (lf 3178841))) (node (node (node (lf 1220741) (lf 14362001413) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 8322187316) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 1153024869706203172) (lf 114912724082829) (lf 114912724082829)) (lf 13577312605488510795824)) (node (node (lf 81605370651179753903570950) (lf 1144016568860000314) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781442908838841073806) (lf 1153009474932572172) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8265082710607389065360) (lf 1153035866567475262) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3514795)) (node (node (lf 2214797335) (lf 11677761582) (lf 2214797335) (lf 2214797335)) (node (lf 104466222637210) (lf 5903633724897170210836) (lf 104466222637210) (lf 104466222637210)) (lf 17114603727) (lf 3359031)) (node (node (lf 10625756950164884619280) (lf 131955757547606) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042086981) (lf 7674728322658879438870) (lf 55531042086981) (lf 55531042086981)) (lf 62129454227497) (lf 3457381))) (node (node (node (lf 598033) (lf 1089660) (lf 598033) (lf 598033)) (node (lf 90671650296583557193433100) (lf 8486511193479468286030) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 7674728331454972461094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974931)) (node (node (lf 5435957261) (lf 131950321729620) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 1153002877996924942) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 1153042464174211142) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 12416458905) (lf 17046683700) (lf 12416458905) (lf 12416458905)) (node (lf 1548474) (lf 7674638249566820237332) (lf 1548474) (lf 1548474)) (lf 53332287299617) (lf 3547567)) (node (node (lf 55528894308389) (lf 17046683772) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 8117423161029972967450) (lf 127008023109831) (lf 127008023109831)) (lf 909355) (lf 3375473))) (node (node (node (lf 1646737) (lf 1080958477495304236) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 936838889090973732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 1153040263674527792) (lf 16040730831) (lf 16040730831)) (lf 17248886969)) (node (node (lf 1812111379) (lf 10603626526) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 6936696425724523053070) (lf 33538930286629) (lf 33538930286629)) (lf 53332287332425) (lf 3195163)) (node (node (lf 17044242358287) (lf 123157785346106) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705591) (lf 1153040261795479572) (lf 69823216705591) (lf 69823216705591)) (lf 123709890961569) (lf 3359055)) (node (node (lf 88859811120682653817520134) (lf 918821192113684510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159881) (lf 6936804522011184791584) (lf 7047159881) (lf 7047159881)) (lf 8389501029) (lf 3441021))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 783718705347707014) (lf 8855401012569777553438) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 7231979448788838760480) (lf 14027399365) (lf 14027399365)) (lf 7315497005)) (node (node (lf 1138699) (lf 837765197128482862) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 140749300326448) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 7674701319752812838968) (lf 16040714439) (lf 16040714439)) (lf 1040507)) (node (node (lf 10403111059) (lf 10603888670) (lf 10403111059) (lf 10403111059)) (node (lf 11363464596172608782356) (lf 1153009475066789902) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12691792317210304249880) (lf 3522847)) (node (node (lf 10551816850933027127310) (lf 139650460008506) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 69823216672799) (lf 7010456384819777716246) (lf 69823216672799) (lf 69823216672799)) (lf 123709622460577) (lf 3211601))) (node (node (node (lf 1335435) (lf 1089590) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 9371783754641110941742) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1153049058693939232) (lf 1679437) (lf 1679437)) (lf 16175194319)) (node (node (lf 81000834017446539126980612) (lf 8926298164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 7674485122781442850828) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461298454544) (lf 8560280145480326545468) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140754603065534)) (node (node (lf 84023517546408279848181766) (lf 131952938975276) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3825639465) (lf 8560145012202737745934) (lf 3825639465) (lf 3825639465)) (lf 1567305453124878412) (lf 3440941)) (node (node (lf 12819095707) (lf 139651802185806) (lf 12819095707) (lf 12819095707)) (node (lf 4094042145) (lf 6936804516513626652694) (lf 4094042145) (lf 4094042145)) (lf 128108608413863) (lf 3342681))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 1080977167783411766) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 6936804525309719674918) (lf 130306155323589) (lf 130306155323589)) (lf 141303419347153)) (node (node (lf 7600770206283894702214) (lf 1080976069681348684) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189365801) (lf 1153018271025725452) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 8117459212916736180292) (lf 5839167571) (lf 5839167571)) (lf 3227913)) (node (node (lf 5972893717) (lf 442420) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 6051252713483388846100) (lf 4094124085) (lf 4094124085)) (lf 2089167) (lf 3277113)) (node (node (lf 123156108132504) (lf 131956428636256) (lf 123156108132504) (lf 123156108132504)) (node (lf 918844288368394372) (lf 1153042460952985622) (lf 918844288368394372) (lf 918844288368394372)) (lf 16175145191) (lf 3539303))) (node (node (node (lf 1106053) (lf 17046683655) (lf 1106053) (lf 1106053)) (node (lf 103915728511147) (lf 139646433460308) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523106831) (lf 7674701315354766327856) (lf 44535523106831) (lf 44535523106831)) (lf 8523800663)) (node (node (lf 10805715087) (lf 126452763508836) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833297) (lf 7231799294908138962958) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419007622332438) (lf 1153049061915164752) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227925)) (node (node (lf 1270031589404983306) (lf 14362001462) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 4228341807) (lf 7231970434992514236436) (lf 4228341807) (lf 4228341807)) (lf 15101305049) (lf 3293509)) (node (node (lf 774711505958748292) (lf 918821190502875166) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489704943750) (lf 1153042461221421082) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941707) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3506559) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 9372026940224896368670) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 8117423164328507850784) (lf 15638077641) (lf 15638077641)) (lf 1957999)) (node (node (lf 5033271307) (lf 963865986695086126) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 882808887701962812) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781587041621250719886) (lf 1153030368606601272) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1711436586065559612)) (node (node (lf 83418980840614172431630340) (lf 126454441230366) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307680279) (lf 7010510423617259749390) (lf 34638307680279) (lf 34638307680279)) (lf 15101272265) (lf 3277089)) (node (node (lf 88521357615247) (lf 123158993305676) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866527) (lf 6493974572352735019030) (lf 140200551866527) (lf 140200551866527)) (lf 811075) (lf 3391829))) (node (node (node (lf 1597603) (lf 13691297868) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 95664223191086) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 7674638258362913259556) (lf 51132727140365) (lf 51132727140365)) (lf 16040911023)) (node (node (lf 918813498284261508) (lf 112159112134710) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96218744414351) (lf 1153002877862707212) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353743) (lf 7969876249829001691198) (lf 132506252353743) (lf 132506252353743)) (lf 141304291786976)) (node (node (lf 711652314142883974) (lf 11677384750) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550665770) (lf 7674737325460087685134) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1843415) (lf 3244337)) (node (node (lf 12819095695) (lf 15435874388) (lf 12819095695) (lf 12819095695)) (node (lf 1441185969645944864) (lf 8117414151631694954518) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 130857387475110) (lf 3408225))) (node (node (node (lf 1368199) (lf 15435874309) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 1080981565829988406) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 8560118003799113007142) (lf 130306155323533) (lf 130306155323533)) (lf 141303419117745)) (node (node (lf 1187857) (lf 113258623959118) (lf 1187857) (lf 1187857)) (node (lf 62125695688745) (lf 7305793435686459179020) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133264076869) (lf 8117540277710028996676) (lf 51133264076869) (lf 51133264076869)) (lf 3178765)) (node (node (lf 10268893333) (lf 688180) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 7969714097152671875092) (lf 68723570860085) (lf 68723570860085)) (lf 17114521759) (lf 3440955)) (node (node (lf 1335331) (lf 1015908) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7305631313796454940698) (lf 1630279) (lf 1630279)) (lf 16175145161) (lf 3260777))) (node (node (node (lf 1646727) (lf 783720902088310828) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 846754801915494414) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758518798) (lf 1153025970023153712) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 7986667575)) (node (node (lf 11879456909) (lf 139647037456484) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026295952) (lf 5903651735997144842254) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14430036119) (lf 3162391)) (node (node (lf 1302559) (lf 16107044918) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 7969849205141493235732) (lf 4228309023) (lf 4228309023)) (lf 15101272273) (lf 3227975)) (node (node (lf 1368103) (lf 963857187447685150) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 6789149504627947126816) (lf 5973286983) (lf 5973286983)) (lf 1663147) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 11543814188) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 94566322176044) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 1153029267484344352) (lf 13893214411) (lf 13893214411)) (lf 8523735143)) (node (node (lf 10403029131) (lf 1080959577006932014) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 990895278759051324) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523155985) (lf 7969876248729490063420) (lf 44535523155985) (lf 44535523155985)) (lf 1720444884832141422)) (node (node (lf 10000416900) (lf 95669054717996) (lf 10000416900) (lf 10000416900)) (node (lf 93696104730989123407855654) (lf 8117360104038119899150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810587) (lf 3260709)) (node (node (lf 10805829783) (lf 13691224140) (lf 10805829783) (lf 10805829783)) (node (lf 139650796044446) (lf 7674566193072293806102) (lf 139650796044446) (lf 139650796044446)) (lf 13134568226422340206628) (lf 3424599))) (node (node (node (lf 303109) (lf 688133) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 1144009971320455214) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939107644646129676) (lf 7231952429390097743908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129454063665)) (node (node (lf 43432789811215) (lf 8926494774) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458745999) (lf 1153006176397639692) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353737) (lf 8117459209618201296958) (lf 132506252353737) (lf 132506252353737)) (lf 3260675)) (node (node (lf 963857191810515078) (lf 11677630510) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399583387) (lf 1153040261392826382) (lf 103916399583387) (lf 103916399583387)) (lf 15101255887) (lf 3424565)) (node (node (lf 2214846481) (lf 123159664394326) (lf 2214846481) (lf 2214846481)) (node (lf 13624729795) (lf 7969849206241004863510) (lf 13624729795) (lf 13624729795)) (lf 57731273498665) (lf 3514795))) (node (node (node (lf 204805) (lf 16107217008) (lf 204805) (lf 204805)) (node (lf 33538124898317) (lf 927853681746493516) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132676) (lf 1153024869840420902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445818464107209818288)) (node (node (lf 5435957263) (lf 8926298196) (lf 5435957263) (lf 5435957263)) (node (lf 7583703085) (lf 1153035863212032012) (lf 7583703085) (lf 7583703085)) (node (lf 12544200349672429731908) (lf 8117504250012521594950) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3326221)) (node (node (lf 10805780629) (lf 15435874356) (lf 10805780629) (lf 10805780629)) (node (lf 8389107757) (lf 7010501419716539875348) (lf 8389107757) (lf 8389107757)) (lf 53332555800657) (lf 3408193)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 7010555466210603302938) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 893027) (lf 3391851))) (node (node (node (lf 1646725) (lf 94566926155820) (lf 1646725) (lf 1646725)) (node (lf 130304007577741) (lf 846761398985261082) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1153030368069730352) (lf 14027448519) (lf 14027448519)) (lf 1908921)) (node (node (lf 14027202705) (lf 1144046255673950320) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 8117261024846317568014) (lf 3959873587) (lf 3959873587)) (lf 48934106603593) (lf 3293463)) (node (node (lf 18144022421519) (lf 113262180548666) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341855) (lf 8117450179329202356244) (lf 8523341855) (lf 8523341855)) (lf 15101206689) (lf 3375437)) (node (node (lf 56628540203047) (lf 9371783745845017919518) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 7674638256163890004000) (lf 7047028805) (lf 7047028805)) (lf 8389533805) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 425989) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 1008901980485500974) (lf 7046766629) (lf 7046766629)) (node (lf 1695947) (lf 1153035864554209312) (lf 1695947) (lf 1695947)) (lf 8523735087)) (node (node (lf 11476787339) (lf 102263507337268) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 972881979761164350) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192781) (lf 1153030368875036732) (lf 62128917192781) (lf 62128917192781)) (lf 14093884496544902529086)) (node (node (lf 47832447049751) (lf 112161729380396) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 1153024868229808142) (lf 3825655861) (lf 3825655861)) (lf 53332555767885) (lf 3227943)) (node (node (lf 105014032031895) (lf 123159127523406) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228325409) (lf 6936723451720333836310) (lf 4228325409) (lf 4228325409)) (lf 108203214782563847118798918) (lf 3211609))) (node (node (node (lf 1351813) (lf 14362386518) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 8322318388) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849541) (lf 7674701308757696561188) (lf 121509793849541) (lf 121509793849541)) (lf 132507192074417)) (node (node (lf 81605370723237347941498886) (lf 927853682350473292) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 7674584201973245181964) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855378520966094717072) (lf 8117540274411494113342) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3547567)) (node (node (lf 3825410071) (lf 126455514972206) (lf 3825410071) (lf 3825410071)) (node (lf 855787295844155546) (lf 6789077440436839301140) (lf 855787295844155546) (lf 855787295844155546)) (lf 17114603679) (lf 3408183)) (node (node (lf 123705863954585) (lf 14362312790) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926090784102505085681668) (lf 8117459187627968741398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 108807456308923179341512744) (lf 3506533))) (node (node (node (lf 335897) (lf 1015815) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651620) (lf 1035941172315209806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 7674674293757002055728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974899)) (node (node (lf 3288604689) (lf 8926494804) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 5682272792713718054926) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426780905495) (lf 1153049061244076102) (lf 65426780905495) (lf 65426780905495)) (lf 3260687)) (node (node (lf 14563942553) (lf 12482723894) (lf 14563942553) (lf 14563942553)) (node (lf 12685099180) (lf 1153018271562596372) (lf 12685099180) (lf 12685099180)) (lf 1585320401323098192) (lf 3178821)) (node (node (lf 55528894341157) (lf 783713200071098398) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 1153025968546758682) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 811051) (lf 3408241))) (node (node (node (lf 1384601) (lf 94566926483500) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 936838890701586468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448463) (lf 1153042462697816112) (lf 14027448463) (lf 14027448463)) (lf 17248755897)) (node (node (lf 5570207763) (lf 10603642910) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286613) (lf 7010483402019495477262) (lf 33538930286613) (lf 33538930286613)) (lf 53332287332377) (lf 3244315)) (node (node (lf 34636696870935) (lf 12483067962) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 1153042460818767892) (lf 34638576082975) (lf 34638576082975)) (lf 141302345474257) (lf 3408207)) (node (node (lf 88859811120685952419553286) (lf 918821193724297246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512069) (lf 7674674284960909033504) (lf 13490512069) (lf 13490512069)) (lf 7315693645) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p25987 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x741f1807300ea0cb400d8207161a220c44a888f11160c7c1e98c8e961b0d540398075065a0d74413831f188e21460fb88508f0709046e9468f8d0a1a3a39cc2411a09006603380750036081c7158073065a01c400c801717aa0ba43c18625189e194c1c785b1018a350c586889311061ce443747838f0623b25eac06700ea006c10380710076005c01f824705062194627838f066a031440d8b0d904e214418f81f717de2f5470e8b0c9c57171c7154e3d84ce17c271dce3903de0b1414c4e398b8e35b631186528f0701c403a82e9007e226c44082c903be30ca34cc68d1ada1a623a5c7e30f051b06360874a9c6f200c35f83aa9c3b05cc4094d9b8d0a366c3464c4989a6387239cc1df0e711eee0ef87ba8f7b07dc18f8c488e7318042c5835305e60c7c2cb83050f7a1f8c39c4caf86c20cea656ccaf195a13745d94e35847e0d246e94e33807600fc16f824504fd1eee2c58601059208f41a9859704be1eec3f887269c630bcc18f83169c5f17b432b4d1d9a3a198a70bc0651c2e02a2716c627095e1942627c6250d4d312e01f80411852313c2c98c4a9c57188c2d64e298a3e34423e1c7c30fe21e026f9c7e30f791b1e3f786c700c91c463c681bd0ea61c42253c4a71be60192713c7bb0fe21ff2712c1530109388e15282089c431e74377c7f30ddd387e28880849c03057470047e78ff61f9c3314e09837a38243794e1d9c32043470dc79f0dcb1fd43724e1987ea141a70bce050d89385607d81229ab7055409746d19ab61b42709c4b90109384618c880b0e831fc43a047e98fe21fa433147358ff61cd23d0c7ef0f41383e38486d98fe61b62706c1bd1c171e84704c7ef0e19381e3c38e058fea1b42701c15f1c0303cc0424dff81ea02126fec6d10fea1bc26fdc06503c61c543624df98a0e1b2603286c90f4537de03284a91be737cc3634df58f4237ce3f7878891df23b447780849be333e41d54def82c202126f6c2df0c520afa6f5c13f029a138a6f4c60506ae1a426cbc6311b2d379e31586a69bcb1a241be87b49bc703cc0e547978fe21e5a6f0c0f70109377e3ae87509bbb1d0c3e2c7e30f8935ce344837d1ae5376e31080b905920a6a6ecc68905ee0dec19743dd87ba16aa34cc8050e961a1c34c865f065d375e3fb8807100a1a5a6eac4c10fed374e34483651ae537460c881c69b0317ec6c04dcf8ff61eba3bec7f7100e1df26bbc58d1aed36e61bb8db89b9b199430b86969b970f4c2cf4dc98b6618ea6e3c61f0d393716256848e9b87105c22b4dc1881602126decdbd06811bee3f986fa9b7f1b240324dbd8bde146a3a4c7ab0e911f6630886968bc71f642f14dbb8c16367e20f8d9e9b731a14333869a8d771aec3fc4db7892a18f2360c6c10fee1a326dac24d0be1108621087968d3b1a1c34e4db380fa36c604081c49b5f187434e4dad8d0a18141ab82c90d220ebc6d5c7f90ff61d5a6d4c6271a991ed6334869a8d7b1af43da4da7820e04da6d2c61105db19a434b42eb85da01ec1754da38c160d826d0c61f0d0e19a41c286989b3f189c2f844218fe2202a20ec421083a00c26cec6870d16366e6bf8d998d0e199430b86988b4716342d14d97871a1a9a3eac6c10faa178a6cac5e30fee201c3ea4d93854a0bba6c8c2d70c75363e6bd880a9b1b199c34b4d8b8ffe1de63f187788fbf1fe43fd87de9b1333dc3ee4d878c1a35326c2c6111b071a1c34c4d8185ae18f26bfcd6d100935ae343823d1ad535f61d183169af71fc43e14d7984820a623ebc7d70bc535de1e985a29aeb1f143f187989ad70dd4164869f1ad60a626b9c2f7065d35c626384e09adf05ac1a146978d0e1a5a3bbc805100e1dda6b6c8070fed1cb63f1872c9ad71cb43f1880c9ad3081c317820a9acf013c103862f1a451b263ed86c89acb0ed41f04d63807e089c0ea81e89ac303cc0e64d5f809e08a41528206815b00ec13980ac9abb1b946adc7f50e15046601e81189ab300f40ac80849a73169c2028d389aaf16a42f84d5580a20edc20b83de8907120c1db83de9aa7353c6a883e507c611dc1da84569aa30ffc20084569a9f120c6794d4d848e17c26a5c161082235126a4c62d082e17c26a3c00f000213541df4d39809e34e26a2c04f045602126a1c16d1a830ce469fc5190be1044e0828159022534f6122860d1a77106c2f84d39841600bc1f14d3782ba070a69ac40108ee130a699c051080a0212698cc270c6e307a697c03b1a5534b613c8d269a5704140894d2981da070a693c03b01591c563fa87149a47089c6914d2582ba072a691c04f03aa082a690c04f045208323b5c7f30ed5347e3438669070e1a7a349c40f0109177e68f86930fee1b043a587e5065e177c3314d1f8bae176c331832f1a3b1fa43f8874e9a37040c08b4d1980f2144a68bc4c709ea138268ac42307c11306403874a897712ec03e84c09a07162c3008d029a270c7c1d64d1189ea157a687c6f30fde1b72686c41b0a351d6e40883af0d7f1afc3ad4d0b99ee1eb20c2c11f0309342630283590d19341e404874d8ff61d32682c2f5065d340e0ef85989a030ef464c4cff8926157a3ebc7fb0fad33f61da83ff079133ee164861f06ea0eac34c8cf98eaa33de403880499eb1af440741c98a3e135a0e3c1c700f20722679c3b707cd33c620a83d308d133be03c807f05e1) (q (ReplayFast.packedGroup 6 0x39ce19a83969ce313d4737c68f1cdb1fe42b04e6b90121aec3454e698bfa1a2a733c09f01991ebe33384f50f5e1582732c3771b5d398e30283570d1913863fe83cf09c1108621084e28f5f1ebc3d686bb19ee1a2c2ea86969cc316c41e785aa9cbf35fc34647938f2620023cdc3b507bd157e2918e1d0926157c40046cd8f361b3272ec1711775396e3b687610781396611682069caf05641964e55877e1da40324e53813a0312728c1071c9f054c0974e4d846a0cb2725c2bf0582092c1054e4984321b1a723c15902293916126833a9c8702740664e41868a0cfa6a9c5ff1aa507261de84f5098e072271fc6b30db5388e09286ef0d6d387e04e80c69c3b148c70bc6030d151f8e24987e29c2b03ac0654e0181ea07122afc6bd0abd34462908d109bd32c1c0bc8aec9b97041c0974d6b8c06148c6ce4d53877a165267dc5fd0d2113863cb84e099e303a40654807847a178a3fdc6b10d6d1fd60248e1e894f012425347f38066385a2efc6850bbd1fc60258e1c8fdf1a1c67d47ed8cd6372a3f5c61f1ad51f960288d528fc7186467847858b1a1e1239cc6890e711f860228e148fb7013c71147d3846a38023e7c6851bd11f360a9832c8f6b1a1c3da45958b161652085c0350215167e2c6859e83c700dc0f141e5806e07920f0c03703c10f0601c83c0877f00e41df43c380720f0a053c033014d028e01980a2814b00cc05240a9806602a2092c0450249048e0228122824f01140934121808a0482087c035021d02ee02180ba817f010c05f40bd808602f20fdc04703f507f602381fc83f3011c0fc4201808e0802088c03502210f1601c83c483ff011c0ff410d806a04321ebc04907ad0f6602483d887ab01241ea43db80920f6a34dc6870d3516862c685a08f1f1fec3c746cb900e1b2a39ec8070e791c0e4038702802b1f6c00a47658fb61d92390c7db0e411c5e3ed87168dab1f6c36a47b78fb61f3a36fc7db0dbd1e2e3ed878a8ee31f6c3b846b58fde1ad23b7c7ef0f991d8e3f787628e3f1fbc38f46f38fde1bca373c7ef0dcd1d763f7876e8e8b1d743a2473b8eba1cea395c75d0e551c1e3ae87068f371edc3cd47938f6e1e4a3bdc7b70ef51c163db87048bc71f8c2f147a98fc61f8239bc7f10e6d1e463f887908ea71d4c3d447698ea61da23e8c7530fa51e9e3a987a68f1b1d4c3c647758ea61dd23d5c7ab0fa11cc63d587308e471eac39147198f561c62359c7f50d651d863fa87608dfb1fd437e46b18fe61ac238dc7f30e35198e3f686628d9b1fac33146cb8fca198a032c6cd00c91b1636580648d871b1403246b78d86019200ac6b700291ae635c80148d6b1ad400a46b38d6600523a8c7510eba20446c14daf8d0e36ba197c689065d0cc634483308d171a1434546918d0a1a422cbc58b0b2d16662c585989a2b014468a4d0580963412258c60b0961356e0268d5a90e3182443848b58c1222d26f6c2451bd9359e1138d669ad3013c6b440ad81de02b26b2c0511ac9369e0268da69b1b18746c64d4f80a2353a241c0510905044e01e81129a7308b469c4d2b807a34aa697c1591a5d081e02782068413013c104420b809e082a107c04f041d0f8e02883e287cf01441f343e180a20f821efc05107bd0f9602883e499e70144679420d809e0832057c03b015d045e01e81168193012c06440cd8096033268dc03d1a3504c60268130826701340994137809a04da09ac04d0269032e02580ca818b012c06240c78096031a058c03b016102ce01d80b2822b00f408a412f809a04ba0f3c03f03cd07b601f81ec83d300fc0f441eb807e07aa1e3c041078d0f2e02083ca879301041e443cd80820f32684c6851a11350e0258d429c67182c7194cfd808233f2358c6b10029387e07184a787da129a70ec0c5013e028605085f09b9f3014650855d194931260a38039189133d66028c85075231923c2c6170b411a7e343861d08da1a7c67a87849a8703ac23a8d049a2b11cc68a4d058142031a12fc60103be097a657c6270b8e0f72647c415092611b2258c2e70961316e594828f18b5312e5e8858897ab057c0e64bd18a1e387a586cc0915fe119c60548ab97a22e6c0be8b04911f244c0dc89c890e3189c25686568963189c2588656900b09041c088048ff3373c3fc48058c3e1a6634286988d8317f4346c6850d19006642e80191c6620145868685114e227c43885fd069622743608e34900b217400c8b0d1b2e2194126888f0d0a229c2fe868d0fee201c4028e33195e0d8c6cc8bd511552fbe1bb8d9a8e531f8c3944b0d803201cc03a832d10ba0d54719836116192f5631485c70b5a0a9471c4b0d807a00fc479cc3d16da0c0464248b58076010425a8460911f00ec01f834506ae0a0c4384019803220823dec37106ea220a033c54b0725006642e8067003601d41038e2b0f7a0062428ccf907591ef60398075065a019c03a801b040e0d543de8893110622542fe83711b351ef61aa83750f7a0c7c4288c508f7b22cc45a83958bfa366a00cc06700ea006c1038e2b00e601c400c8395189e067429981ca872b01cc03a832d00ce006c10388b9113623b4479836d05e60c7c2c5861b0cda07dc62583170b621d142d0875d0f8d006603380750036081c7158073065a217400c888f11720e5444d88f306da1ef2447cc4f0726153c2a8806700ee) (ReplayFast.packedGroup 6 0x7540f3493381de349a496c1e91ac608cc2d649178b5e39642d5477d8c92190c2f8477b877a1dea32fc6691b05196e1aa8edc882718746eb433b925a3ddc49989450cb624e47a58941127a0cec48b89430c02077c68483590ffe1ff43fb8df30e6e33dc2cb8dcd0b6224fc3118caf0b5624d4274861d0d063dd418e865f06090cee32d89391eee24cc4a28f4b1282182c4a185fd1ef624fc3118caf0b8e3d242d58d4d126a124419d83cf082618741a284690efa1a327bdc943126625146e688090d763de27a4c6230b8e194219dc24712663d2419d4f7986aa1b027bbc933128a196c49c8f4b128224dc49686ad128624ec1aa8edd0fee33dc6e6893f195e24d46d783770a8a23ea7b0c6df0e0124ce7b0865b926623ec32d854b12893dd672f86968cb7199c32d893311f61a5c40486bb0a6a3dd40b589430d161a3c3028345122e091c1a04f75927614740b58dbd068a250c7afcedd126d196e49988fb0a96251430e85491269196632d85e50cb124ce4998f5f0a6614c44a2861d12693d8e30484b50ca13d7e49989430a66251433386971ec617f449e47ed8b1a1fb2499c16f09b63d7c2a989450cce24ec1bb869b10121aec499841f1e9625043138d87122e398c4a14f5f9e9625043548547126a3d2c4a08625127605bc26d8f5f026e04d4016802b010201fc0a883df040e06e42d7893f07a6306a7afc92f023e24ec0b78f5e9ee7398c3ef8d909ee30bcc33786ca9edf00ac10345b9843e16e27b6c1b918393d862a189389e973d2c2fb89429e973d847b6893b1e9625142a38935093a24e47b788010d7a24dc6888942926724cc70e89429edf24dc7a0894297ff2fdc605839d17fd3db67a58f6b8a6625127b4c15302693d867a58f609ecf1aec3464f65882a11a27a5c9430bee18447a586971ec7202435d868d06aa24b27b0c54312893d7e0e381b917393d7611782e89cf7360c2ee832e9b2317ec6c847bf9dbe0bcc73d477b8b2a10d43bd87be9eb708cc0f64f5988160f327abc3d31b1a20343a584689eab08fc1974f538b620b1431d4dc38956370a7a8c423078d06161c381849e9f057c7004f4d8b6616527a5c669125d3d261a0816b07313d1e1a7868c9e8b362434b4f4386961a427a0c5210d153cfe14b81f89e7b02540728d27015e3b840628f3b882e18cc6fd46e18eea1b8279cc0fb021d11862f285eb08b5116623085e708b1115622a84430be11c46070871109453cde12883409e6b055c08a4f338b3a07ea798c59d03f60f6c392c7750e493cbe01980dd0d6d3cb622383c69e571b0c794c6e50219290670280a704a607b2398c7750df1160e2c181c68e271b1439882dc8b770dd41b3836d148116e6023803703a216e40fd871b0e261adc2dd81e29e133c2438946d7877e1da436b4f2781ee1312792c44d09893c8e07884c29d5b01fc7564011824200440fc4f2185de08d411b86829e3f05740e64f1d880a0f9278dc07d03993a562f285eb08b937ee3068e948b7300dc2dc85b31bf53c660838d5a9e2f03b45ea4f1587e21b1a789c5f706aa1a32788c43d089e17c2787c21d006e011409f8dbe9e1b106c22e4f0b88f60322784c71b03f53c1e37386dc9e0b03ec0864f03844e081a780c10b0016028a77fc4ed02653bf626d85129df73ac40864ef981fa043277bc47709de0f7a77ac097015d3bce38d87128dd71c643754ef1861a07440fe4eef876a0f22776c089017a0294775ce050db53ba61da83c69dcf04040b381230de61bfa772c4e907bd3b8e04580a302ce1bec3674ee1812a03940634d079b06341c1974edf85e60c7c1824edd8a421a3a76dc177027a3b4408086dd0de6048a6e0c0411b813b663e78dd51c69347668e87389daf389c2ca4ed58cbe0cba769c10102413b4604880bc9d9f187c12086989d9b13440864ecb8d8a1eac2e241e183a2078248ec34706a62472764c0410076116a763c6691d1d3b160dc869d1d23342c2b145159d2215ac28a86ae9d7f056c08c4e918a2a3afc295852f13b6276428e8377137a199c74889949d83119c2734ebf9d7e27644e3851d1d820d144b78e9d1d87202435d868e9d83145c28a81b902de071c4b7838718220e6412683409d7f14544ed4ebd82a204d275dc0e701953ae60858eb78dca1bc2751c0e501653a8630f8d829d2705f457f45158a661452741c36f1d4114562a1851702de3a4c0e385150d463a0c12383429d0705bc4b7836f137a047c5c983611d0514564ec816f12de0dbc0e38e930a2a3044352838d0a3a14b46c38ea29d6b087c6df4eb389ea15822ccc5ff0b313ac636a86e89d5f0dbc4b74ead80f20bba755c24d06853aa66df8ea89d43047c3378ea09d531e8c2814ea786ee3a7a752c10702613a8e7498927128236b61b98dac9d430c7c17983189d3f203c400869d0baa1a2a1eec62d07b93a761c387b49b8f0e246e34e9b869e1ce274cc24505013a5e12282be9d2b09142f84599877a1662689c3551a253a4e0dc89c6883b10742f846638e8a198a748c6031d1f1a2c6bf869a9d0f18147434e8d8c3a347a745c11f07a6139a744c14f025d37766ee83169d0f0d6434848078c42201a742c0b90c420a6a741cda706793a0636587f69cff02e43108c8e8d9b1b34271433185ee0cc273ec155026939ee39d86629cf30b241d54e7782a204ba73ac4c709ad))) (q (q (ReplayFast.packedGroup 6 0x24c27edc0951fb53e4e0ab8d2a8b53010c2d44d7381ca3e4a3cdc3ff0f3534562008d149acf07546b34d6587fe35923a8c37d0ea235ca861c23f06fa0cba71bc35505a638dc7894e6b9cd6197a860ce5f0cbd386e0a38e1a9d330b7c74c50bf89820cba683c5d50bb6341a6f7c2351bdd42f6117826f05e122a611781e68a0705041d984dd078622a42814f379e6e0d0412682068e7f1f9c39f8316a17703c405950b98ec21f2a85bc40108ee0f9285ac0830102081c0158132a16701140a086c6a163020c03e82e90c520bc27d9c2190b2607440f140a181d203247d980a08ebb119c06b86d30d9e1d7436c83d5001e02fa857c0eb08fe42b60d28e1e9d9b03f40a38ecca1570894854c14d0d8d429e3058654a14b0534283400980721d8c3638009077d428e0779076800700040018166a14303d40e6509f9c0a41a284ec0f1089a3bd284dc023079142660b98fa8a12f03d45ea4693846e1a4a23cc5a508f20f82823c0f1208d3b961da8ee49e0707547815095876a3eaa849c47f212303ac25e508f8c4e105c846c6090be137fe0a88dfea06340c41df508b8546422607487f09ceb149473a4435882a10d2843c2d71cc61f7e3ef863ca10b0b4c31d508388020f82687c15703850b067f281011a1d0ae616085ed05710a6e30a829a8e0f061438388111a3d41d683a84569e9b17d47a64d0b9a161592840c0e71c3d41fe7e9851aa0fb055c695851aa0f700a4016816d0a3541e60769077812e349a83ac60d1a4e1162616c1df185941ce0b386fb0dc53e8e07d8fa29e0b04ec782507189de04c2837ce0520353cc606380c508c60a1c798506d9efe1702835c42f20d302248344b0b80fe2c2a834c0d10149419e1d99018a0cb01fc03d81c2a0c707440fc50619e2202ba82fc03907e636fa82ec13d02e23b9a368c0d901161b44052505b8806021282cc0911fd5415e045803301c204f40b880450d6e1bec0b3505583023faa77bc4011ded414e0cb81c49f0706ac7c15051880211ec1ef504f8912066c770504d9b7e412e3d18504a0931dd40325047889202ba822c56d038d410e6df870f03793e660788f98a08311fc07580c6a07f05c40de503d82fa059a81dc6d3014a109c1e342859e2a1b74768427b84f617a414250398e620f62687cd0f024112060af8480a06f140c794879ea06b166c1055033831e3cf2818c8a90a0140be2d3820a9baf375c0de502d81da40ae22980aea05303b4057502789b6065c09a502581da349a811c3b507fe0f1a810c4490979407e2048512a03b037421680a4a037022c052501987da0f5280bc13d02e238240914fb7847202127d1c13b1f6e3e8a80ac22b06593a960c68ea4a027022406880bc989f1aa4627501188c6128a807c40307bd40360d28f3ca01703ec6ae5009812a039405750079dc20e2c7c95005846634ca801c10311b14006702876108660efc00780a49fff04147df4f1580923c527fec1a11e313fee21980a49dcb103423b8ee49ff31e243c386e71c0a042c7fbc00b01493fd602483b31ca933be67782451d59026e0a18ef88133026404d85f09fe710347f8c15509d6144a7f7c40b07913fb614b80ba926b089c49a4feb88ce02f27f4c17d051e02ea7f3c0b100520f1a7f2c17d1da13cae01a8f2a9fc700d40a383f91e553f860c98f3c9fbf0ecc2ce83d69ca7068c7294fdd811210b40534f818c163e027edc0e51a4d120601d80ed010911d623a84810be13f663b0876c8e730d1c1b387389faf0e441034fd58cd20dc418f8df11b050a8e15182ad0be13f4e0d08ea49fa313740914fcf81fa0c04085426384b2029a12ec25d0bb6098a705c55909a206f470585009f9b15b40e24fcb80fa01ec1e48fc9805e07a27e3c037028201141fe8eb49f8b04f408081711c1204827e1c0fd028e134470dc10d1c3614027e0c4851a093efe0ad81149f7b12241ef4d1980fa34627ddc21303a207927dcc4891c3d3ede75b810c9f6b130c25e860908bd3ece04f82a3019135760de8d5d02193ec61ff84890f351a4e07b86929f5f0a9c104802701913eb601c83f51b7d3eae2038445078d3ea604880ba9db7034c76d4fa785fe05140854fa582763e8e07d81209f43039404a80c49f3f00fc01d82829f3b03647cdc08b01453c6e0408f1a9f3311340574f018d8e1b0c36986e51e013e5e37281109f2b007c03480ae9f2702540644f9181fa31227c7c15702313e360918e210a013e2e08281168da31b440de4f89804a02ba7c3c13d02453e160dc89109f0711fc7704f8185ce195a7bfc7ab0d893df6410882301093dee20383c69eef0b9411c86529e97056408c4f25880e03c422484c49dff03c47924b3781e212f2598c71b0d6d2cb616f86528feb119c3fa4b0b80f607324a0c0f7098516a602285a915d91b2636485008bcb17942f482be925b140c3b887a291b3055477f45a980922cc427785a891531d943d145a9808e2c4c0248b311a722cec4548b3711b2020404181330056040c2d4820a91b322a459b80491662011c5898d39167623644a0813291b30124598802d0056040c1f185a995ba01245988047162616a467e892d165a2c2c269859311b122a60248b31008e2c4c69c8b3b02aa04cc0818cfd0cf22b745968b1d1ac62c2c18085931151375e38586e5021525060a98682927f040c0a78132926b) (ReplayFast.packedGroup 6 0xa028a4d16d0579446607d8f2a9c6b446471a4f0984263c22894c3f722511d761f6875ca0ab024482a4fe981aa3fa2764c667229122d645a8ec88b4719942d1513d8c1244f2798c2191e6146a63048652a34f050c79544358bfe10d28d2c5250bbd3d8e20684bc883312d422e84591d2a10647f78f62a347252c292895aa34326fc292898ca33f151c25e4435877a10d28cec7ff0ef210d25bcc4cf16f1466e03c84bc886b124c21a4b23981a05dc59151958122465235cc7ab0d7136de2fc8db6a3330d2c4ee50a785be429a8cbc34712b52cb63058629165946560be8ee6a327127431e51918c2218e28c7c62f1a793d962498f64a31b180c2fe8990883b189c20e4f8d82823e328c5c1d5218d445e3019116a3131a2430f82410bc5461e1fe86c6a30b091431482df05753c260e88f0903c928b630f8a2ca25f0bdc1be912ea307091415e5181a0120af28bfc26504e217c2516c61d145945f625a8658a2f7091c17451799a0e3d52365cd53098e1b2a6eac2411ba945de30586529bab0cbc6ea8690a18318448604ec98c12010401d913d1d9145d62fb868aa2e708d46ac517194561a5a80cd049203145be11f87509cc3105431c8e6108d1439687287989c2f385c6bf8d8ca2db402413f516b9dc242bc22e516982a604ca8b3c40f097945963088e6aa1eb1a2411f841521e9458e116820c861f0c3c3f45029812e40a23eac621082a1f527a3c60b04fd168e30b85a29d030bd47408f469f5f08a47d7516181ce031a6b3cda9048e18a416f8d6721b60a048038d630579457e2928e169acf0b7c6b3515d86ee3a3a8adc61f2285456636f80baa2af15141cb50df829e437a8aac37112d1287e1b88375143d454e1ba8ea0a2a32fc45d181771629453e7ac83cd080e19428a6cb7f19d2134c669512ba25627228a5c16b21c5452630e8d828cab189c2568654a25f341c86950f9895a44bc87c4a2b8c3e28aa8a3c6110bee3d5273dc6291a791fbe1a987ee8e9f1d3c4058e7a945718745154db58c5236d28a2cca51936134c5b651438c0a0d5c7aa51418112034405350d18c524342649cc2519260ea463f513f8c6234f2895c35512a53ed689583429d9301dc020803b00e23ed476450f98c1212b487c513d895a105c22d513b880e0f3275cc0fb02763ae289cc15f039539161c68e44a26f18ac2d5513588120f32899c2d30c2a18f2890c6ad224144c629289988e771cec4014e7986da39e2897cfdb091d44b637387888bbf0bdc2ef5121a24214cc4ed512b848e0d82882c685098e44122efc4c70bbd44a62c983c0a24f0fec8214ec1823e19bc760818aa24b34344cc512387f61b1a890d1070a6614bc4e084c7138217dc34289730cde446c34687fd13a2162c3f482f312b9447e1de8434a23b09341c5833ea2370d544ae51199baa398a88bc4150bc5177e33785de8b5f013c02885ae9c0f17bc13f4b3183f21c8639086f48637381c25142f986320c6c17c8047166207ea88ac0bd1c1f383c0de511381fa042a75cceb90241375e07e81431bad444601a803909b144162c69104a21f01e47c4510d8e461ae2885c495086944262698c2086630d9419851078a662772875c633083e17c2874c52f1381359e12290eb21d2359c13e51058cd61fa2881c62b0b59440620483c68507179c2f78282a1ff0b5c1d750fd807e00ec13d50fb805200b40b650f9882e117269dc6091a7543de07780b0a1eb181c2f14db78c2636da879c24d067d2dbe26a8b6e9d570e3475547b99dbe25ca365c6cb0f7143c620483c88f1b01943c684a298d701f404081c298d331ac5ad84d118d141b61fd906c985b0d4c61650ef89221162876c0f3038543ae1409009057143a614090091d2d439e873836d06de278a873c9f306e6288a872c7c50b45438e126838b068536466c887d50fb9438630586568e870c5c14c872d0e853d4e0a98130868318bc15d8f530b59033672180cd013e0d0286fc1030261165e2d881db0b2d43763348cf70982360c2ee8dd28b2f17f42cb50858c2a42126c3c41b1b0d37663468dd51bb1436e305824704f94366308835305ae3f5286bc353059208f412f50d586a62482869c34b0d1a1fdc260836b0cd2374c2ee8f54a17f1fdc2ee90be9c7738ec71550d1848a182c2f84dc985a63722867c68d219b35fc74e4da98c16107c6d4472b8e56200a7aace5f1b05384e25b8e129d373d1c6ea8e9a869b0bd41a68f549cd717dc73550c18bee4302818c3f52061382e0a58e0aa01704f48055037828e40da7fac3eb1fe935760a18d5c9ce3148473847518cd21d42281c3ef0a0542ae1fe90aaa10f17dc84350858bee4212160c17d0581405e0809016a0ab035c82a50578202415a800c0d920013fa60488fe8a08b0674822503f827a40fa744c1031d113d5e30e8f56a1870bdc861465f8c22197a852c3fd214937fe0268dfe9f9f05147e7505981ae4162131c0db04c53fae06b8fea9fbf0fdc7ef4fd182823f427eec0d71fb9432e2bc8dd0a0f7108c83d4faf81d23eba7bbc60b1eed43260a1810c9ddb03447764f3384323cca777c40b1ddd42f607790bc9e5b103c7964479880a11e2863c23303d1401e07290069fe715bc7f950c588160f1a817c22d205d078610981e09f7306947dc47ed8c321fb23c2c6650f091f8609d87e08fb708a43ed49318676)) (q (ReplayFast.packedGroup 6 0x104179831f240e1f9c5aa84cd021230dc2ca8ac90b720c0c06d8fd496ab17d401e803f00822d545b183070b260d1431d82c521f944664098da5104d18ee308863aa1e7106c22f48ad909622b41a981df0b1601cc03a832d104e237c4098687007a00fc0208669063e1efc5aa84cd186d22b687988aca21301cc038807500ee3df2879c8131cc61fdc67b87b511393de6639842d158d389e7438e271a053a4e0f78e2a9cdf011488c48df91ae39bc46f8f79114539be41391e31025388e0228e229c6738cc42b4c158076010456d8cd5085a339a5f5c5f70d212e4e5f5830317f921161a59196907f2f347498b92902721944098838905717dc8e8481380e601dc299920d0a6621142a58813037201cc03881c5007a01042a1885d107e148427a91af1cde39c461086a310560d1428b90f296a330548848b509ae30f4c6b8527b8bfa181443d4eeb8112034477591b4a4f3013c02585ef0bd60b0a18dd06908ce0c6a77ec3b300ca1dd477e83d4a4eb03ac93a416982d2438a93ac40108f612fa74bc6eb1f9d26060c08fa892ff35a474b820692ef035c82f44e189c225ec93d854112ed138693a897d09c213d44bc44e1a4f2261c27089832376202435d927512fa26144bc91db12fd138693c89870cce49d44be927b12ee189c93e898512f225fc4c084c723b61384905527da4f2261c93a897d130a25e44bf8dcd1afe476a93dd27512fa49e44c3861d130a25e44bf91db0fee33dc34b866912bd49e64bc927512fa25244c283550a86152c4bd890124ef06e47385275a4ea14c44bb527592fe25244c283550a66261c36087f719ee39946c689010a7625ea3bdc5ff0ef549ce0cd8577038d3f360ab8fcca07340e43f0526d80ba016c3d585c080b3016402e926ca4e306a415480c4a4db49b4091526f87660f52598cb31024149b637a877107a9486e70286e524360292758ceb1203548f60aa816f247949ae1f68dbea4d30fc46df524781d2491a933c16f1c9d41be83786c2a4cb05bc7b4526381d242b26e0c2391b8149864d489af07a6266a92fc3f9094637d4280525d82e641627c6c1711f19383e0b98e0f21313e360808f8ca4b7109c1e54d598472356292cc5571f85446609d9118a1530fbc85444d9898e136292bc0ed1a1d4956076925382be070a829c56d20a5425e2c390969d4b054475252518ade06447a7524f81da0712775ceeb0145221618988849e4f193c793524d889a14b2925c44d217542860ab90a0a493022c06d80a2a43f03d490f52478552394a922c15d1c99490e21780a8a4830224051523781fa48da91fc15d21d948f62758134a47703840de5239808e086436152378286042a91ac217061a07e250dc371143527de1b7836513ed48ce1b28972a4630cd41ae522f845a082a88dd11b13b948b629d8e88a4570204041832c9ac305746b05229936a277429089ca9a4b06646925227944a0dbc4f25225845a0822911c3ed1e55488603a807105d1487e0a881c28e57398c39590d6a43b0bd41a78304a437002c8645219881a130a2d1cdcd1b1e168a7dacc2519d21574672433d9f6a0cf290bc3591ef948562ad855919c5484e16482d7112d48462e785d10109371631380510096105c6e2520f882a3d5a906c5430a2516be31585ae983b05dc60c84671839482e2e385aaa00b00fc802520988062364276802d07bd481e33483711c61481671f80bc9b8718346e1520385461fc288ac0892229480605780b30c1602628ffc1411dcd47f61d383a11929416e18681fc9afb014482d4d799afa35e221ac51f086947ee0a98fd296d732645b584d3194545e60dc9178a3f31e84283473f85e60c7c39f47859b32363c3c251f78cce360a6bbc66b1aed47d63028dd89b2317ec6c84d958b1617f46ca86c0a3e70dac34c50c386a2430a8f8c5f70d1947be1b58ed4a3db08cc0f3425184a20d0a8cccbb102ee2c7a6bbc6191aed45e61b78d129c6f0db471b4d9d8bfa3672330c6610cba0d2c85fc36b1a0e45e485f868c992f46644c34b6996d2135464b4bab963a2eac0bb8c00a37b17f42918493237947ae3518c248c03162c3004e998c163a628eac561030e14748ea51e9883614ac22b51e5a3ca354a8f3cc730b2630ca840c18f210128761c38a1c8f270ef48af87931ce94796713915ea3c71fdc67b87b4a3c3147c4cb46018c02201a8efc69b23bb0ddc1b888fe8f6b0dc43da51db8bfa3d028ecc56d0a3509562f082549dab1a7434d85dd1da92b9e1de8ae6a3af20346e350e5a1ca139a6c5c5f50a4a0ef46c5915ea3ab058c68651d38c221a72366c4c709ea1b326ecc23f06a237628e8c49d1e821fe468846cd8d120bdc08f866f0d99362e6c5910aa39f14946a98e270d21473627a8c7ca39712748994dad837236b28e4c669225d471e3148d3aa38b17dc7a04e6f83720d2c73751c38092011c2d151c18c1236d2736ce6d1db93dfe3ff87a92109095612a84368b873dfc2e151bf85a636da8dec68b0ff2158a7dbc40f1f6d38a62498e28a377199c3ec47e785e61f9a8dcc22903b20a7c10351b786ee261a008c6f30e3e00428dac089017546ce2139022a36331f45af84d318e546be60b8c2309a62d4a645c3a1191546b6374810ea3570054380816481ff03fc2658d5ca29318a412282df229146060d78396a2db18a412282df2302) (ReplayFast.packedGroup 6 0x1ea48e58878807700f4084807100ea0064177862b04c200fc020803b112e222c44986132426421c8f3849d0d56224201dd10906b208241658615047a00ec02090870922116428e881a841301cc084807100ea00641779109007e23a49098361185900f600c8017221200f410488c700e621f43dd88e8841300f400b910900ee2324039887f0f7623aa039c10900e201d400c82ef105e01ca03bcf7f1e2500f60848019002e098444c8897111622243098f7310de20bc1ae8282803b0d3c6ea4017803a0984084801711160064468861511a6180c31591091e260b4c3ff87a90c7a127c35588cc803b006408480710076010403a801d007a0bbc7bc403d84c2005c00c88d1003a127c466807100ee109c25f862b00ea18dc60a85390ba50076130801700322344084888b05a601c400c810900ea0bbc130801900e201dc21384bf18f5005e0848019002e225c24a86131132180c20a807100ee098421384bf0c56442400d803f00ea007414587ff0e961ea42348639079e16c41449137041222542ce8c2a803b00643159109007a00fc020807500ee31045ba8301191a0a5400e867d1bce174a00ec62b02120104130801b00ea332c40b810900360074020807500ee08241f0889518ba1674662429580821a8c666428b8c061a34345843305150a2608485931125005e00b801910ad005e03880770032098421384bf0c56005c08480c9003600fc03a8495051211ac53e8a7f161202e44368295187e3f5c61582ef051e30ba14ac5f905220a546db87d50fb911ae00c846b021201c401e807505de0b4c5ae446ba2120064084807100ea0c0423582ef05a6317a235c46b00320424038807505de0b4c63d88eb0cfa164c63c446b80320424038804100ea0bbc1698c70851312542fc807100ee00641308427097e442401e803f00821a14144868d0d160a2c2198c4106062dd2145c03d007600fc5568303157d0a2624a85f90c42105403880770032098421384bf0c56005c08480c9003601d43ff87f70e961ea431e86390b620a2c2358a71079e1f5489b828904122c42145c4950bf2042400d807505160a3c3ea82071505116e2f7845a84c3151c130801911ee23e4084889b22123c4c3ff87a9210a1c9c29888e48e4f098447b810911360b4c038807505de00fc02085550d5e479c47645f382f6060c5c745398212006c00e80770a7101ce1ae90fc80332084130810900e623e444c88eb0d520064305887f21ae077c1a987270e6e3b7c45b407380820984084807300e200ec03a80770be6226c47788e1104e232c304801911421cac3fb888109821ce420d88bd1a9a190422d482786aa098403a807300e201dc47785fd0212226c5b1852511021a4430587ff0fee00643bc84c10d5a1ce447288bd086a36a446a45f382121aa4627801906c617cc30588271072224c46b887b06aa149411e86910ffe151c2a5872d119e376c4354839904e042435480190c16488441c888d16c621ba41cc6a90032182c30485f300e201dc1aa883910ee473c2d886590a66467a41cc35521ae077c5b187270e6e3b7c45848278d520064304810910e62224462835521ae077c39387371dbe098445c88af0d52237a40dce870ffe1ca412f884a902f081c881462b84c2219229cc62b0a720f7c48b47df99ee474a22fc5f506ea187c6e48d891b310986130885c850718342fb803b007e010413d8283058a117c22d851d09221f7c8ba42618212206c413826105a6205c13085f70c2200ec0208da1070a20348b287a90a3a43bc31e482f821201c401d803f00ea183412382ef04fd205e4178375102d20be1308109111222348af87f719ee36944414817905e20e413086110a4a39ac41347bd8a46127c672426190ae0984084881a84c31ef440b888704c2228c68487f719ee3684459426180e601c403a8077242e08f430f88a50d0e01cc038807500ee1b046ca87ff1be609842148d031ef9098636087f719ee36843ff8729114a08f4301826103be22723dec8a50c061ef4453889f06963b3a44fc60b116a0d147cf824706aa227a45ac887114e187c3de88a50c063d5433488b0914f221c084888c8f7b04243de48a5910e237445388c110ee229408483751119229645285fd11ad2296451803b007e22ec45288090d761a2c346851d068a0a0c45a48bb8212199444688db1d36188c6c388ba8d33188c905435186a21a6246ec88702122234451861f06b20b247ea88b0914f221c46e48a5821200ec0208ea11b06222430e913d1115221e44388269143457c731887300321ab445083550d823b7447148a1914e476c452488790ae228408480750036081c71588950c2e224c2fe866906e2204c8a18d9b110e21bc1a282470c163e7a450cda110121aec8af88e71142010401d841b0c12116c45a80190a3a193c345868f24f60d1487e48e79b42202c3a0861f070a01d4084801b040e19a46f885fd11ce389e0fb92069be30d547aa48738c12182c43948e79c56239a6bfc7d9186f35fc8ba4b63877a14947134b55a3861702564c4c119ee0e0c76a48df8c120062456c37105ae37c46d248138cd20d2c8974109915a042440b45b99be21a72084c8ad109601cc03a832d1c664464406880b101237cc3d487370e82209c039807100ea01dc7be88130cd217d430888df0b161a1c143803b007e)))) (q (q (ReplayFast.packedGroup 6 0x2b3a56cc17d1f452b465b28b7515b210ac5684b75885a10bc6694b65999a2b5c2198ce496bb2c642338c76966708741108c32800b0fcc0024b3191fe15244b14b2f880e13121bfc66712cd0dee597837f06f624ba597c8fb06f223fa131c15d01ea098a1a8c23f06a1097e1ce825e965704fc07d82ff021d2c4621583f301ba128c3c487870ec638146a38ffa84d709ac0eb81e691a304041fc88d09613089401a81451e292b4e23390550dc20f5a55fc0351e012ac6224904700523dea556c0f1080e408225fc0f70c9a103c25f4aab820e3d4a541c4dd14ff03ec81b4a7d82be144a1e3c6851d010d1e17a8347078d138e6f583ad027a052c2714a71898e19bc74540c38c66030a528c37912e5293608d88ab02e205dc57b4a4987f2141a4fbc0e9010908b6027822d0109030e0618e4a92ef326c89d8ca08d3f02e434f4917893e124c4d148f9938e263c24a899e91ef0a9c62b48f597b22f9431b8be891e319a418b48ef844a415a476c08300fe144a475c61d1b063b246cc8669149923a62c983f71d95239e1588d430be123963338e8e869f0d3c8e448e39872320c1808b648ff3158c3fc869091c301e419648df86e219a41a582f7107720ec68387f71e8523761ab823f23e5236e045816491b3026483048d78066036c6df48d581ce3ee2469c559029640c2468c1410a0a388403948cf81ba406a428c37110a21ed236bd01d085a1b5a466c1012079004601a814301be1ada006c21500221b7405d800b001a2cc2465c15b203d232627588c7832e437a462c19d1bc5230e3f388089183100423d909090c729446578a48909f103c262425d806600dc16b825c906f101c25f483384620cb2412c34b06d63b0c6c1431190b6213c41988370a5e20f433583d310c636342d1880b06222092431c53310c520ce2988832917f15bc32c48bd89720b9c32c44b18c161ab425880171c5907061b88ec8837f06fc0e0808491771fb46c78d8c8843047c2108d1e86231e5c26391050622139a44bc385112d22e6080817f02c922de148886c833f04140cf43e1841a083c041802f07c122d666b842d15a5005e00b92109167005c6be441d802e1072458c0171c2522be00b8dfe914f005c6f74693802e1a4a452c0171895228e00b8bd09143005c70147d3802e1f4a44fc0171a89227600b8d4a9137005c6994031802e00c2042c0170109226629981c6912f07dc44acd771b1e3b22449c58b0fcd224600b840d1bc112966f4818302f62e72165c13f024102fe0a084dd08ce497a053c08901a21b4c36e8789014e02fc16584a4892f012424b483990723c0a12cc21b04b1223606c921a803b0bd400e488b809242a2444c5ff223d09562ed8254910f182c8a448838c1645b242bc62710ad205e02488169103010c4bb487f8bfa434a43ec37113ed21ee0738d2490f3054482948778a424782004c13b001121d607e8fa68a7303ac29c487387d649ba01fc403007d21be074927090db034c84c486b81a246d2432c3f11e611066304841890bb06948b54857882e43e2425c685222d20ee1b890dc8faf00e47fa47af8a421eba3bfc5f92215006e00b8411046e380a004c0fb0215001621680090da60294002800f00351c9613790a2892f03849354431885a0a5220fcc05073e32121e3c667217d072e02580510396107c247862710b2212443483c71b9a202435d8861238a20ea1e3c1cb00a2012c20f848f0c5a214a100cbc7167205dc61241d382e62baa0e5c869102a072c418841b00d2007c011806f079241d20e5c849106a18743438051009e008c025806f084e124c20a83c7092e072c6478b2f162229c4595877f0e96154c21883b307d61f5c40684db03a63a346e38dcd07b21c9410041cb8926125c213804d03962ef42198f951561072e2498497084e01ac03481771f2a212c21981cb1825212e035806903962aea24bc04b009a2f0c599806b00d201440e58c1c816f105424b80b708d920e669185c7165a24d2417c4eb1cf9209e7068504904333c424690888077182434c8e2b1c723d2401d91b91aaa1df22e5c5cb1ad9206e6a180cb018e130c25e809f0c524232131c0171f6d096612c8263001a078a40bc3f100e91f56019906e8f8705c409147bb81a6383a39cc35506ae24621eac6df0ee202f400783d48e5703ec7e8472784561f3233ec21b051a418a315c3b307d60f0a2e9c03301ba1b122e4c3f3007203840a486c28b3f00cc06886b68a7311ec06344b3a17602bc13b809888d7012427f84f520310f8e2cf87c308d10d660dc8e9123a50bbe2068f26852b036480d428b87e60fec6644289806a00cc55542838c261ea43a584951cc109ee1308c11073a3002130c3a9191508f60758f0a84130fd41df419f834a05b2084c19f1ca101d601b8eb480e70504091407184f60a040eb81e880cf1ab48be4041802e0134712403f89da236401683e2807b0c2c7d2403b8c12188c25985c90ca1006e01c842d07e6395200cc067189d005e084801b00ea0064315803d0b62005c47a88eb0b66205c4784017802e00ec46280170076098445f8019118e042444485f722123c4c3ff87a92266127446182d3007a01c403a82ef0c5600fc02086ab23cd00ee01e810900e201d400c82ef0c560984884803f008201cc93d803b10fa21bc43d887505a63c4c8f387ff0d56) (q (ReplayFast.packedGroup 6 0xa526a5c0f5098533563348946989731bc5d2830b18c509ee13d8d4b18dd0f862d383e0988f03ac90c449b806a126a59fccd5188e31ca577cb3f15dd233604888cc8937156c625849b208535b62ad923a9897312c3884d2781ba3ac2136c26d1a4d2c5e06980df162d2a9606980d91549355611781ec9a63113c6aa4ccd9e8a18f2648cf891e69318606b80e3163131062be8f16987f036405247f191ce1fc25d1c0db01ba31ea5c8c5f70bf2265a551cc4115452d2e0a1813d1685032e47c8a4c80ef01dc7ff80ca93eb466460246a5974a05e463740778a6601da252cc87187e2eec31b8c9088b30acc72140778c6a01dc68c8c6085e30e7c63740778cea01da0f5cccd15a2262c43b898e80ef032c28b8d190a9634c420d80cb03d62d2c7fe86710a8e3b8403b86a505e2025e04b8b9121f643c2178cd8720ed01de6f386a70c62129403b41eb8a962d2c06586711a62106c5d18d6d0a2e3464476841b0ce218d422c89f508120f241788513005e321c0b081eb111e2dd439c88f29adb145c19a89f506b534c62a58b4b01963ff43388d190a8e145c70f87bd8f7a23e4648cc91183d333647c8ce497471a9c28b8e9496973744065428b8516410c5a58ba2988f18dc66640cb8a66032a59dc637167509b6306826d0be1032e0658b6582c223b419640cb91da18d45b28d190196311c89f82f0988f152c33880cb1cfa365c68c913916ca151c89f835f1a62311a065c6710a96151c68c80cb227239f45948c469a8f351c6404d558132349a6a5cbfb073e318a620c0df18810a063068280978b2f245d286371789351e622859d18ed315610b8c5497cb0c0c6194b658a6614b42a388f90ce2152c31a8d19189a1ef45f2857316c9351624a89a497cb39f45f24cf5855233c21d3c3a719ea2fec1d28c629a630e9c45547bd9226240c3de890a99b3321c47a817117ca22ac31b8bc897bf2f7c5e98b9d02fe304256bcac715b618dc56b4ccb8ab6410a5efcccb17be05e45c64ccb82ea39725bdcb7b16bd2e06242920296f72e0431b8b7a998b339463f863719d9322663f8b5f09aa31ca594ccaf16522be40bb8b8c98f3479c6404c4d881a1312594c17302e22bb2526cc7918f522ae5948bd883a7313452681d31155321e6988bfa98bf2fc40bf8bca8163025c058445b8bd2116a5ffc55b224d2e9e5ff8ba718bd2efe0228bbe99071ce4494835312b531d619a835e970709a413b8d5696072c0c5c18495140531862a39218974301145d04b4b85162d2c8214c5988123d42626ca4d1715312e1f683fb18e9311e48289071212242c4158912977b09d471e498586aa261203bc07711f52ed611b89f680ef244c48788fd121a16cc03b4ba984d209dc2f84b91a0ea02ba59fc63717522ffa48bcb3f172123e631a88f9122e12744c44aef95de31825d4c637174f0ea41d08c8693eb183422e487d90fa27ac1b589f497272e9c6418313188d2d362f38e0696970fdc1f88cc4968f2e4c5a38b4b05fa2d325adc1551fa52d665ad8b58974733641f58cca974301246254b9197222cf409f8b4a970b2e140ba817117452e165eb817917092e0e58189fa95df0e841d48c8895bf2b7c6438bb5061a316256fcadf17520c245d04adf86160c4c626483f95be20fa145c0e1037a1c3438786c7092e0a2a41fc83f177a2bbc0c18b8296b70ea41d08b60967f050c59f4b5996b60e7c5ac4aa7819e13145534ae1808a2b825f6c04f045202125c9cb9305fe0c045f64d3380862baa692cb1917b205f45d24d079fa62f625ddcbfb163205dc5d24b2997f605c45d244a5894a2ca460881771775340e125824503cd164e2c9850295c3010c5704cd79e0e21b25c8c145028604ec5c84cc987e60f0a633c0e118f52fde56b9241166927de02589f688632f64563843118e52bce027808495bf2ef4579817b02f22b7a562c30d06552aee55d8ce707e2336a55dc3fb07da337a553caa701b203845624aa7957203745fb4aa395462bec0688ab895432a9c5508aba9607127c24e89f89543037406b8aa095772aec0688b02954f036407080d3154d317e62f839f18cd32be5e98b0702fa2e72636cb8d178a2bb492e8bc098c331841cf8c6c99232cd40bb8bc4967f052409e8b3e991f012c0728084954703640698aa2991b0c2c75c4c8b8ab631ea600ced70d810e9e16283a719e92f965f28c1f02e22f121d3c3a70746300263ccc910752307a5ccc143173131c622490c498bb01441ff808498a305cc8094c4b80862ba2620c0d501b62a82092c0fb024930fe5e4817716752e660a3813b17312d0609e814b168130e60249268986b0acc7814c2f89de04da616c045006a1adc377851309b61f82615c7e11d6e3c1260ec0391ca930560af80e703991b5e1f983b30dad1b8623390590dc221ca609c0dd0d6e1b1c36c86d32026124c0524bd5832a3a225e8c26f21ed2f36628821518c52f0e0ea8d5e970f0bfc1818c34943b089489143db89ba3f4439883da93c308a4103405987660162210c66708410e1650e89ed070a278250ec3891439247648e894906922462579cb87179a05dc5794bbd977a06040ba817f15c12ef641f817302e22b92158c2b11ccd2dd647e81b912a52d9668c8bd4801b0a44189800c959f066475d40139892134c00580130dad22d62488acf116a331a567c42f0856) (ReplayFast.packedGroup 6 0x343419b8d3a815b142c28682ad00b20d74307801f015a008c29683610836099c6c3877d21e21182307c2e706c1157e17082e301090b9e17282e701090ab62a182ad0a8a0164279835d13560d141b08da9136a241c1bb855f0c1e266c0dc84351315183e1a28d870c1e1a7440486bb0d8226b22afc1b906ee296c2af8e651cf6203c51986bd0e0a02e48ea455f8372296c52c8e650926342a21ac6030a46124c3fc42f186e6489a156c05905e20ab42a08435139219541bb855f0ffa1fdc3a08cf71cca366451d8a5d1c5607bc9038a448cab10d42a282f1055a272432a837113e119562a289fb0c061504501861d068a3d5433489f08abf457c4c742ad85e2151402c8345055a10d448589c9133e399440486bb0d82270a21ac9cb05e3016427984db05e219542a0843503720b542af87ad19ee3a747328dcd10c6297a2afc4f310ee158221ac6550a820bc42a2834509e610d476e87f719ee24143da855f13d910d64ff8a050a3e33fc3d98779086a282a32ac2f10a8a0164279841b0c120ab432a837703720b541ae91c1038e28b434e880f0d7a15842b2851d092234344d284e9066a217458642d583720ddc16a4655868a19541b08d870c46244c76e87f719ee37344874655868a244c76e87f719ee130443e87b51daa27aa178c545122a06e41a284f3245239b44ee42d58a42158435e8e9e855b21c433d86090ca90aae18f885080b301641a284f30a8a26c44e38f8513b214847364273925625744cc8b6313a107ae84d8016812f341415140598a8218d45ac805906c209cc2a282ab122e136c27584e91d7e025c29681eb24c61ef204bc27304ea094c213841b1e1a2ef428b8097055a33c2155c15f1bc5025e5948aa1012e2d2c3ae82f10d9e06f416a8bf701520fb424e8aaf156602ac55442a185420aac2f849178c6a0164206854112810a3662d828d05222c4a47ac3ed20711f0e1f68ad28ebb2d2c36c86ef18da048c3f08101168912861d983eb07b10b565f0901b15a9098613082d487ab1b6443542f18e121c2c3778e0505e241a42508aec85e32abc3f08ab280b319d402c42d585e2318a167c76b07b1029e0538b01172a05f45e740a7814e2bd40bb8b88814f05cc0b88ae8812f2d4c55e8bd31b1e2e7202cc059212e025c29684eb014d0a260b781c6814f01645d380a71e2e2b5a053cba700b213a455d8bc5012e305475f8b7b09b62e8c0538c7b16ba31dc58c80ab0a2e3492055c7e107aa1bd2053cba7174601642748abb1d7e2dec5e2813b008a3054213803509b602ac1448ce719be119c05386c7059e0b543ae914085132e9c5d180971d7e2dec09d80350c6e088c66d8f150da6406c28b88f481572cec59a405989d6016428b809680b3025c5d38ebf0a1a142c31a84db00b2321c5ce80ab180232ba055c635190e3bfc0558ab917962d243f086f10dea381436f87710512033c5518aa724321114231847b17e621cc5fa4289a036109c62684bb01d6118c7f28afa81572f4c55e80db05122af45a98c270fc204ec11186f10dea30b461c8e0507ee306c80d91b3182d01665d38ebf0a1a142c31a80ab00b21f0c0b8817718022be23e1c635171a05cc6008aec80b318d428580970a1a3afc0558eff09b61f0c06780d901be2a8c90c84c515662ad4231847b088a0404561805915811f0e04b8ebf0c6a142c28680ab1dfe1f0a250c7090e161bbc7028ff7024502ae5bd80ab01be319a055cbc509b62ce43f086f50dbe04f402288f5012e02ac80b8ad709424024647845304222cfc616905f07ee339a250c4a118f62c6424e8ed0894304f416c82d3185a21b42508b348f871434285863509b61f0c5778427122e2adc5ec850d0a162fa255bcbc91681245e5c68b4b17811f0e5598ac7156e04f431a81010f861bd436f82d905a62abc56d8c2d10da0fc4554891715a92d0631a81010f861bc47028295084e313425d80eb08c62d025f4c13d0c6a0b6416982d717d22d146168eeb07e22be448b8be0979304043e186f11c0a0b5c7ce4bc1852a1b3c36c86d3006618d45e48ba504463c541698bc110d62bb448bc47b188d02ae64384db167223d448b8bc5027a040409186f11c0a02ac7ce4917978a04f448b81010246127c6be4d8f8fc237f480d4c9182021f0a600c47f188d2d0676d8b18967313ac66c435986ee0d62002c0dd00090c6e1f6831a894b050c2524b0381ba490a571c2291b2529362fe8c00922f036480b419f813a067a3e1c13d0f85167e021859e8427084c778445982763ce20d1c1a308b11f560768c90824b04ec092458582862d02177c58505dd0f8e30c83e28be703643ea431b81ba0c6a252c0d92229126e59c8c2502e62f9a13fd1510be62b8c0bc8afa8197244c4858521120d025e33c809681570b5c63d40979d7e1514065925504fe143428584e909d62e9c2a085431dc2072c6c78519012e293458186750949025e1b092551742245c21380ab012e021433a83350422331464384a50935363e6868b2916062932065c5411b1e09fc2a28543038e18d435780ca83d7146c62c81ea9b1f09fc786860d06c109fe28586351b1e0d741b082470a1618d42a084c30976183413f8fcb21e5363e2a08f2284db02641364d8986d246da5d3c63516b3150c3574aef8a8212ea24dcba716b22bbc070849a977f01245df4d7d9bfa))) (q (q (ReplayFast.packedGroup 6 0x278e554839892eb0e6419e496193c6284246fc97511be25825b1c5550c8127be6cb833a8fb333c404bc0e9012d17e65f585f90fee33dc3ec91bb0cd227ba566ccf70f6a25ba506c36b12bd245e6c291f7122d28168ba87f719ee36bc1aa894c870723f41aa89128027004c2b583828bf32fac3fb8cf717090e0e28e85350a6614bc29885f9167e24444ed899513b2260c4de8603070623922fcc5170d0614747b48a0d140a17e2506c9051212244c48a8c371b1928165948cf517bd17e67b48cd8802714d4009856b0a5e14cc29885171a3616c408c811700f200940638b29120a242448189071222245430e85f91b19004e29a8a05002524066c4836b1201004e28b85550ad614cc2978531141a16c45b18b6916d6325c1cb8377159a330465e8cb300262dca5b5c51d167e446c5b38b6b170b0ddc8e94b6b90121aec8ba8b6a96d32db46528bdb1f22326a5b3c6110c3a268a506c517068a16c428e835d06c2091c59f8a0d06c60d0a506ca0d06fe18445b591d2941b26645b389dc940b14d4502437fa28e43041bf4a058ad6145c297853120122da45b149e3940a28244f189f3112e28325b3cb6713692dae5b5899696c72d8c4814b7da24226d25b5c9b313b217e62fc880d10121ea435d863922be35125b4cb29026a443c09b4b678c0647944e888e513712d8e483890d122624446c58904841f2784107446599e61192522ca450cb111f62bb847c95df46e457745ad8c9a16b2327c0f70c9d2a0e09f8a82840b18bc1024b618b0e3d3a101c62f04052d6601c8efc96af010c609446b87da11aa413c14b104d1ece01b87b2958b19ac87240bf81ae02fa1edc3ef07b50d4630283509507085c5624a3f87de2a0a469c4cf11a50b3e16786b6947b03dc20688a6947328f451c83bd147d01662848058969f03e40994b4d80de01a425e4b4b89de04d25a4c1ad1ed12d16916893e9687133c70c401387e6004a5a0c37112c92cfe28a8910967b151407f426f84de3d72242c4850c4e11fc8458656967711fc25d4aef8bd22bba52eca5d17992b765a1817715b92ce66cf8552966b2e1462f8b8e883b11fc70a424981ea34d2013c027003e0094124841c964b100457a4b0d995232942ab8ca095f3101c25e4af79a1a1ef257ac44d166d11f623e8d4a95df076410741e7804e079a569cad319c52bae10c8c38801b03540064ae98c6e32aa56dc1ad04f52b5e070905e95ab1124811430b86162e4c5d6830d18a52b4e31b8cea958304fc56046e198f631dc58c8c730dc22f62107c20f040d2b0e2f48e2e841f172c1074a5f844a3152185cb9306160c245cf4a358b4e489246cc0f111b128c610d8221042a30a22c2c58514bd28be5188a33146a0e545174ac18616388a23dc0eb08f5297e5cc8a5f02822cf223dc47b098514361fc84a31bea2ae2285c50d0a16021255ec3710cd2384417642fd970e2d5c17e8b6086eb0dac1ba4abb845635a2468c55d11a12ae61fc8504898710042614ab7871e313a470c07b11c101c63068070945705842894a1f99ee13048f74a1b833a3252230c2f3063e11824e3c66b1ae124967c58d0c8eef1ddc6c6445d896a182422e45cd8c5e16aa125c62f057d081612582048b5b3ab43494203840617342d6437586ea286a412c4c7104921461b58ec8904b1a2417a8d1c8fdf199c30e882488cb35441f2429b86d61ea4396824105a644cc8c484650535190629a80fe8b730b7c6f6918521a240246918b4c88c319bc0fb836d1bba35da212c31f1c6d03fe2a589c9139626dc33389530c82109489580ff124a27241b0911d1276287c8ad40ff88c225a44e590c1138e0c7c17989b70cce1a1c0b78549006245c451588510b72202c4048f7501be1cdc35d85d7060e1a3c07f87e88c8305ac212c641139105a618f87ee806305ac0b4838b21a209440184423849a471a018c425084649e40184ab58c5e0a0e2fc828287c70f4c1f14ab38b6222ea557c24d22f52aa631482df21c100761b3801c954f107c64a4aa3805e403a2f5c5e70bd61942550c1731dd9297e2c28b99169d297610b822118890f567d18f0506da0f54371464f8c9e2cba133c267164a2ee40be8bdc84cf099c57b817f15d50d261a48f9a94b3350c3248643211529162568f7a9477102c1164a038a7200a4828484f81ee193442749fb81fa41cc88948a997a209bc01388a8873747f4632839b18dd27c64668f611fc90b2e18582ca93d727ac5b549ed9eb21a0a39dc73b0d1927ae5b484cf09a22d9a1e5c3cd0796020c7e449ad89aa2df24c7c26f1aa9217607b885c92fb03c469890ba84e709cc4ee485d89662ea4698437b86f6217449849418cce245e334896691d303c477a487d91d221f42ab855918150236047808d0bc509ce13989b491bb296c46e8a3291d321f465c855b181923765318a4b112e2992102c205057921f665f8cbb0aba303a431d0d5129d21761ba83731229206e5cd8c1909ba308232ac6551f691fe630288dc8f7b02048cd47b3843e23a23d6c2231b7d1d761b583751261195690a8c230aae307a323cead1c9907ae2e781ea8c8326dc4a9897d068e272a156c6410559183e2f385eb0cad11868aa89ca866f03ac40d42ad8c8e17c2133c18103062e2a056c3f107ee331a02cc05906ba0ab4286850b0c1e01a42a180ad0a8a15040e584bd0c86) (ReplayFast.packedGroup 6 0x13a43cd407d837205bc91e8c7d018e136c2778c771d122d7c01a83c907de01243f2807d20990f2607080d901a631ec5638f83163101f603e8c6314ba358c599407d80fa499a063c07d02de04da040c3f507de31cc63b83b51ded01f691e8c7d02de1f94016802501f2040c0838bd902e605d458c8c6f0fda01f423f848918f631dc2ae8049018e3da409a8b5f18fa020403c80c5056629741e48fe2818f31f41fc846302062d7c07c802d09b6386c8d8925b0a1901f60838bd902e62c640818b5f01f20094016923d18fa05bc063807d00f203ac63d855d07f204d426d8e1b07930f248d847ed819e0384063847f18f51f9609e8143174a3a245af466382de3cf220bc0f108924802013cf9924963bfc57a860b004d079e0f3857718f5079e040807f0aaa05445d2815f18fa055c5af815d027203b458c8c6107f2079c63b8b5d09ba02ac692856d205231fc213841683cf31f45af81e709a246c463f84531dd1079e1fc8c6118c62e9431f8c330cc62cac6328d2d04f2079a331c6ed0f4e292231fc0fb1e1e0c048d644b5832234a222ec13b01f639bc08682110dda31743d38e1918e5115e0c8925688332eac1d289f4882f134405f436f97c615d45f3433b8c5222c42af865685cb12e47c0428d8cde198a0f5ca671b32299205bc3530e72256a033c0670a762d8c03340998c12105c313887101322ea449940678a5e14ac35684b50832162420d91d90c1212d429986ad083247a420d82e51e7a0cec2c481b300ce41e455491631fde00bc83d81eb0732431c86d80b7068a23fc14689df05562792146c36d051907ae31f8ba8816f1ab425a833b00ce10642c482e520f22aa48b182530c1214cc8f483b908363cf43f28ebd01da16c418886350aaa07ac83e8fef02720574017907b0732431c86d8345016e0dbc5118a4d14410dbe1b9828c816f2e8456f836f016e0a3406b8a2f18d228c438987f507f232d220cc67500cd0b96356852b083101be4b889dd137e269444b89d48027004c2c440678fda019c35684b50bd614ac22e80ef0c12115c328806f100a0b9445192450d05201685883c900524092137c0ef04dd1fbe29a8d3680df1ab425a85eb0a56182422b806f21351fb635684b50bd614ac30484570b121fb401190f08fdb019c25a852b0d5a1624288850f05ce17ac22e860908ae0f24014893287030e0452846a78c621a9a3f4c42f0da11e6626885008f2b024407d87090e161b6437786fb0dca3ea43f0816500123c1433788248f1f348c0ea8d690b550d261a488da8dd7040418981208d9b022402180d900662d5c82146338c6618bc6b245d796260c3457645098a1201da2eac477210511b607d84d502190cfe236874b23ad0c1e1cc833e823b0e1c334868505e60d5418f86cd219a398c360868d0d1e17542eb8d83157a202c408811d0e6e1d043f486bf1dbe0c1c9038d13043607440f184cb0dd64322366c31f06aa3f541d585d51ece1d5a34ed1d319f206e487f4447888e24ec498894306961a743fb8f5e8d3b24c44a1834b0b76287c4a245bb8a96150c47d8939125e111c49d8931126e1b342c5893c888f3dac4988943102624ba1bac5bb06e90a361468c6e86eb0dd434e4439888e10e42f8477f95860af22efc3650bbd1de691989868eef159c2b4469f8c163532331c6631d051a765128365144d1a2e1a588048cbf25742fcce8312e5177e1a585de86670ccc1d345698ad2004a1f1c66b07c517be1c4869e8bdb38542f4c2b711cd10de4e089b512e6269c48a843713ad16d6446879e8b3317dc8c840138a56004a21bca711aea1fb219dc6091e9109561d983d8802714cc297801283e7250434b40138a3a004c0f9833b20460ee429a85311202166434c8255137e26cc48989a5086e275212ac5b51282095446f45b59352266c3f789788b332d9c34e880d10121de435d8599132e26943bf89d88b3316d4345433ba1d214d448a89b513ba261c64b8d890bbe25ca0f9c0132046147429785990d5a14c434c85350a2e07cc19d89bf136626944ea891306ee10de764880b0f2e29c44b8433b8d5a408c34c91dd128217a455484370676242448788ff112e24122f4c91f1d1d07ce28b89c1136a277448a81f3134d16662cc80128b6b17dc30189948b3314bc1dc851d0a6a14c459f85990b6a265c4df89a50eee1dfa2dad1dd140a17e22cccb3f0a3a26d44ee8999134e1dfc3bc87ff22bd13663da89628827189c2f485ef0825135e2f485ed0ca1123e31490a6890b1edc825443782de2aa44ba4413890a123a17dc3870cbd004e2998012816f2c6c587830d15c9004e29780b700250956301915f08261e3a05bc5b50d0e147429a85310f2a26cc4cb885f137e244c4d286670c3a0ddc6c1880d10161d2c05b89cf0f221de46f98415098e162c2ff83bd1aa6166444485e30fd2135c21b84d905f6087c1fc825509f22afa3cad18d23ba1e5476389668f2b4774472478f933a2414333915c8b6b27042b585350a2e14c44d3891513ba26644da81f3192e261c6c491a512e507ce4e8899910ce14744b981f313ae171c7a48e2b0d0619646d182351e6d07ce08f866f077a162c20a86030d0a131c30c83d314e22b143cc879503e637cc3bc874b10961e3c44985991aa610dc05b84d91cea09542da8147157d247e3028603123d23ae4758d991341)) (q (ReplayFast.packedGroup 6 0xec46398c45085622041f983c1146a12a42de8c808263118c0aa81311dc200b48078b5c83bb079c0c68bfb00e231fc63d8d6d0e121b642aa87e9158e03840078ba51da22c640d58f3c831b0774040c00f174a02045a28b5e8217103c116408189e6079c63f800f174a1554268818d02a6042c5fd858900e20f240408d5d1c1603f4130410b801e2e940c6815303ce31fc2aa8577032e31ec1fc810b17b210cc7e1410b8aee31ec0078ba5032e06340f38c7f09a22aac085853706b506360f38c7f03c23b345ec818d04b50d6e8408c60831b003c04e8ba48217003c5d28ea509b606340a8810703ce31fc2aa857720e214dc63d908116ba497c213842f0215096e0f38c7f09a213cc0078ba50aaa2fec2c483c901020f148fc870c83c3003c5d285550dca1c2c0f08bfb07920f120f0cc6304b62b1c0f38c7f09a2155437687a7214a32043748717001e2e940a880ed06b6115c20788af045a08441198c451866011c1808fad03c231cc12984491fcd115e0078ba502a2079c63f85550dda1e9c63d83f9032e1e64219c4db02690d6e631825b158e003c5d2857718f63f84630425b83ce31fc26885550dda1e9c85286e50e161d4c37487170daa0d6c12d80d90aee2fea12dcc81081e079c63f800f174a15541e28bfb02a203d4457809d045a08cc5ec8c451866149c7cd852906023eec219825b14990f1603881bc86b71bb43d386e90daa13cc0f38c7f001e2e942aa8c7b0b120fe421781510f32233c130c4db1a0d095e06c80d3158e3a8c58c41e784ae13cc2b68568813b041c0c68e76801f003c04e81e704af159c63e41e7801e02742798568801f15b40078f8f16bd068e8118c72817f020c10883df07623072007cc7f04c2003c5ec8c7f027604042bb8c7b0aaa043437186e90db21b542b98c7d07f2386c26d84dd18ee02fc639842b119e2b1c076904f18c2079c22e40bf9f621e6c58c8c6108c63f92007c57718f60d6c0d18b190ada31fc007825716bd003e298856d18fe068c58c835b001e31cc2bb8c7b0aaa3ffc63e8457158e10bc05f8c770a5e1e6a12bc13b01f6095a0d1c35b0aee31ec2aa80e7031e40cc8408ac708c6343c5d18b5f027603ec46a8c7707da068c21784a3225a04321adcf9316be15b463f826189a207762b98c7c801f0ee47c9800f236215f4644400f9f262d7c07d813b0aee31ec2aa835b001e40cc5638b11034715b463f400f8aee31ec7c98b5f027603ec1ad81a307e600e4022855518c2128c3c687890f0e0844373876308b20f141df81dd001e30cc520826086b7118c8408b190ada31fc12bc25704c32b1c0f384b484af3bec83541a3884e10b4085d029158d02765fd81a30ade027463e810b18e5068e0d18588813b2fec09e807118fe15542b78c7d099e0fd404e8b1901a606f438687a11c3102762b78c7d17f61554857847f17b202747c68ac709b613746b98c77216e10043178483201237ec7ed41a397f604245fd807102c62fec09e8c7f0ade31ec6b687090df615545ec87e9158e233458c85310a6a3b820cfd0091631042e203810b158e11240468f510a35042e04e8109811a2f6204ecc7f029601c42ac80d9037a1c2c04e8c730dca1c243778ecd16be2d145d28101202e3f4426d8c77015311dc3cd409d87ea133c800408d80e2023403e8ffd174a23f40d3809c80fb042c0548ba518fe31f42ac814b011a01f403881a50211042e0548ba518fe31f42ac814b011a01f403881b31216162485781099632034c0de870b0dca00240898b5e8153023403881a111f90236046809d174a3ff403e809d174a044c5af8c7f00e231f426881a1120d0276637807d02262d7c63f807101f602747d2831311c248ac622889f02c231f43958559189231dc67e8c72813b2d7c0a1807d18fe01c437886ef0dca1c247828d6d09a231ec63e8161081a15bc28980590735023603e811316be31fc0848ba5011a1bc43728f0509a2023e33c8c7c811b01c403e8109174a0d8c0898b5f063a31fc5448a870fc23e94337808d099613443f38c7d0eae05841d5883317c9023603881a7120d01f613081b324620e9a038c1b300fa22ac28b81b903462b1c0cf816f036601f44558bbb0fea2e948578c7b018e02743f680450fca31fc21780710f1a118c47090ac80e301f45d2816f036622ac3528bbb013a1fb40cf81b9034631fc0898b5f01f62b1c18e90af18f6031c0bc8a89150e0c0c6408071068a0eac3ac808d09a21a0463e407180fa1a940d98bbb033e0c0c5d2816f0fca22ac04e87ed0372068c0898b5f01f62b1c8578c7b085e031c5448a8718ca01c404786e9219101c61818c8118ca2d7c07d8ac715122a1c038810b0dd20d6c047c6d50f1602a425184a9014a095c309808f1b210d6e213842d1eb231ca181c21f04320d6c619407198ca08445af8303186601c4640821906b730d4622407198ca2d7c1818c330d0246c47ad80711eb10236217888d21921e1c37484a309521b543098b03014a17ec04641a380fa06cc3318bba833f05bc0d9807d1776143403e8ba503662eec0b788ab100a0e9c3528335033e2d7c28b8c7f18c642bc63d80c7013a1fb402287e5085e068c3f9825306b5068e52e832703463fe48084805836601f44558bbb215e322c28b8c7e8feb00cc286cf3d158d031e1fc83ed07e631f463b8c730912) (ReplayFast.packedGroup 6 0x157463e84e911d9079e0078b3c831b00fc0a481b3018e02cc001831d042201ec0b7800f1fb618340c68c7b044e079c6b9848b04da0e9a113c0e1001e110c2208c7f18e6156c01c83f3108e410a0f3c03f063a37ec15b827a831b025421e847b21a208f208ac44d08a631ec56b8c72818f02cc213803f063a05bc563808b018e079c5fd82950d9e1bec13d81a9174a04260808166818f01fc03d800f02122c642d48ac70166109c001803f042201ec041816f001e052455086d10be6118c24c8c7b098618242e5854507c902ce001803f00f6020c0b7800f018e16a458c81e7016611dc25e40b397f6034c0a4821100fe01ec0418c7b031a089c05780b3004a118c76886dd0d8e00d408a8b5e844f2fec3668ac681672fec05980af00520f7c26d822709de2e92113c0d302023e1c37a83a51e1e319413c8c32831b0fcc0d140c780fe01ec00780c7021307345fd40c78006003c4608c7b20122b1c10881ab174a031c82b4003800602c60f38bfa8007089c5ec80b118ee00fc18e821100fe01ec036808302de06cc0018ac7031a2c6412b8c7b07da415c0848ba484af05bc041806d00f601fc108803f18ee02c41138bd900062b1c0c68b19001e424a0c6c0d900660524007825718f612f40c68463050a320212bc3ed0d99063600780170989000e0018083001e009c2a28c7b01fe15740c6400398fe00fc0a4822717b202c463b80490422020c0b7800f0a922cdc63d8c8b07da038420b90430e121bec0014227844e06445fd4227834e06cc01f81ff863a09ea058c0b1027200fc18e8ada821306a413d40b1816231dc0f3803f063a2e9409f810917b207fc58c81af04f507fe5d29195174a003c26d84dd031b23b463e40b198ee012401f821102de02c45638033031a2fec09c8ba5027e07fc63d8ba307da36fc35b81910dea1b645ec905902022c64165819918dd07fe01f818d17f604e45d2813f01622b1c0198c7702de1114639819117b204040ff80d103362c620ffc3eb009208440078dbf0dea3f440918c7d09b623b20c6c0b1158e109c63b8049007e0c74108807f001e06cc0a480d9031a31ec2228c7307d61f5c2f98bd91a5646c447681f980b20e9a0c6cc77009205bc1f685f31e5e2f6436c818d2026069458c418d834a2d72058c42718ee012401f831d042211342298c7b18e60fcc01c81f917f6052407080b1031a1adc619846316ba1c6c11982271ae631146a38287035e06ac62581fe83f331dc01f8139174a04fc0cf818d033631820cfc19b16b902c663b83b300720fcc024803f042201fc03d8083029203842e486b70ec21c6c8948c81045a31140e8818d08c62d746b982870161063602483f30072084435b876b0fae01fc041800f20ce1e345ac91cc816300fc108923503f22e9418481a918dd00fe108807f00f6020c0b78c63113e08c411c8c45186632040e881e717f600fc1e280b118f6095c63b819f084e06342298c7318f20ecc1e087670ebe1c8c3b58f331fbe0a1c2318d7316b9063663d80e1186600dc62280470319067e63d8239078a08c4619807b010601fc44f819f1889063663f8c8b208604f40a1818d1749067e108807b1dea2f640cf813d02862e9468d8b5e833f038401b80470d6e1b6492e819e882f35b463f425798c608e401f83c5046230cc01b807b010601fc44f8c45008e079c5fd80b118f60384108825702de003c821855d18fa13a45154257827a052c0a18ba518fa400c5af40b198c608e401f83c503ce2fec1188c33006e01ec041807f113e31140238211001e0f246398c7901622cdc7918af5084e113c31a91a918fe172c3148d731632034c12b908308ca0ec426d83c111a61d8463e86c309da04f45d24257990231dc6a383b30b7e42e41e040b198c608c411c803f079231e463983c503ce2fec640807b010601fc44f8c4502de003c23180b1098a109c12b8c770766396c7ef425798c600fc1e4807b001e05bc0f38bfb1a6a02c62318231047231e41e2807b1902084431a88710c4e3ddc05882571d462f6458c8ed10dba1dbc2e243c9801e2ab47928627082d0f16640800f07f60fdc1f88c7b18e631dc5568f25076a291201fcc6303ce2fec1188c33006e01ec041807f113e3114023823919022b1c01f83c5035a069c0d78ba517b22c641e483fb07fa0fdc1f88c7b18fa31cc7728c7687930364108807b0106003c35b90570be61b6463d842718a2118c25e43c597f604f419bc1ad174900fe0f38bfb158e08c4619803700f6020c03f889f188a074411c821102de31bc01f8b19066e06ac5d2433782de084403d808300fe227c11c8231186631140e8803703ce2fec5638c6f007e2c6406c8c81027a0cdc63e8fc70dea1bac1adc1a517b10cde041800f07360164515426182262f6201fc0d9188a011c6408089052e3fb436e871f1e7e07ec189859b1a8e2e9401f8c7d04b7052c8c341e7801e2c2a0f0c47f066d07760138c7e8273065c040c1c7001f003c5d280810272077463e814716be040c297813283bb02040078ba50ae62fec0a4814318c606365af81318206391a084c08d17f502060f3818d17f604240408c7d0ade079c0c68bfb00e2020463e8c7f001e2e942aa8c7b01c21fa46b684eb158e1c24385870f0db21d843c581dd08c604c40d681ab18de2c645ae8981201e1e6c1438297005e))))) (q (q (q (ReplayFast.packedGroup 6 0x59e563807d18fa003c20481671fe22e920b3c10100fa31f420480b100061f94038800f018e28ac4658c6316be059c090819f2036109c89a419f8da61b9c18f923682cf040404586f10dfa059a0c6c08b1dcd031e080807d18fa000c3f2807109b6016409180c718c9032e63f80710006003c06540c7818e1bc208dc32306ca318c63783030d02320208ac1b3074d02360468bd8818f381437e80c6816303640588ac6818f03641a440b18006034c58c80950fd901f605e807d00e2000c00780c7016213d448540c789e601c4001800f23620f2463d855d121502c603e84f300e2000c0078f4b12162424744868309e215742ac840503ba31ea03ec0710006003c563807d17b2022c485855d0ab231ec63f80bd09ea02c474491ff174902f60018071120d02c627991b1088a44ea03ec4f30a2e01f203ac5a5090e3c72001c0bd16320d6c05e8b19031a31ec07580b117f6045456380d90066000c70281e718fa046c5d2813d008a05bc0078101052a109c4608c7707de3f4437a8dbf035e11fc1cd9167190201d410c8c33018e31120c6c115000638140f38c7d02362e9405e8b1901622fec0b7819f17b210c446884db09ba3ec463b411583ce31f40588bfb031a31ec2ae8114831b02f458c818d09b6079c63e811b174a137463b8fb118e6000c3b0800f11821134828842718fe0ec42678208822b003c08a818d817a2c64804818d0df21e9c0f38c7d01622fec08d8ba5027a05bc0cf8bd911a231ec1e4844d18e631fc1fa85590a09063608d8ba501622fec0b781b103e21f846488c4b16be34bc5ec400382362e940588bfb02de1bc40c680030fc232441308b5e80071bc40d88c6f02362e940f88313188a000c0f38c7d01622fec05e8b19001e136c26e8c77091235cc15782b503fe31ec2ae80fe83ff3c4446041f181622fec08d8ba5017a2c640b780b306b5000e001818d816207c2001c0b117f62b1c06c86f10e16046c5d2813d017a2c64001816f037a06940d78bd918de02cc04583651cae22e40c686fe83cf02f458c80b117f606bc637839f03cd07d604a80e5201234b42139129186507c613d81b1817a06bc58c41a38e62324205ec0bd17b2067e0588bfb011b145c046411589b603fa061c043092e045444081a318ed02f606180b117f6067c5d280bd050e034c0018e5718c623340588bfb027a000c0b786ff0e021bf4379870b192204e40de8c45040e3c0c0158c331f7e3c3c27d8c7c833f06b405880bd02c602d40d880c318de0a5c6228287000624fc2a7820704a20dd205ec0bd174a046e0d680b100061f3413d40bd96be03f40588bfb028600d40b180c30122034c02180b502de2a1c08d81b106c607c4384870b0e1e1b6437786fb0dca02f464880b302ca1884337879505ee067c12088750e8507c65af80fd01622fec0a1809101a605bc0de818d039f1bfc0b3419f89b6118c0f881f51b7e00541f483d107620f7c63b418d81622fec5af814302de003c37386f30136444c64880b309ea0c7c26d8c7d16ca318a061c0b117f621b436d80c3174a1bf446640c7926a094c13c8f9d158d030e06180b1035a1c9c13d40c381622fec43686db0dfa02440b780c3031a031c631418d988a02d422382b901622fec43686dd0de605bc19b8139861a02ca063c15900060cb2061cb5f01fa059a059c13d1da502c60cd819d163231bc0588c4505720a5c22340b18162136c09c8ba503222f64080819d03362c64022800302de003c059818d005e073c10281d5018630cc1f3803718ee137463e80c714f9063605884db001e06340cf8a7d18f9067e0588139174a137463b800f000606740cd80b30bca0a1c58c804502de082c4bf8d69205e092c3298c81049e09248128c7b158e3184019886b0dba42ac631815d202906360598287016204e45d2819117b2066c58c819d008a000c0b783e9031a31f426e8c77080210141ff8c7b190231cc63080391f521b7485590b318c6087c55d8c331a060afa0c6c19d0336000c0c88bd9163231bc2068409080631ec6398c77076640d43e140b38006081c0c8819d04a202ca063c091081a102463d8c7320b20ecc71f40b3833a31bc001820d1bce0dd2058c19117b2066c58c809102722e94080819d18de05bc0598c7d00e61bd436f80b118f6318482c8fed1f5202f463b8c45050e118c1f0819117b205bc09c8ba5020202cc63e80730dea1b7c0cd8b19016231ec630819d18de02447f68c451f520a1c6408fc71e0630ca058c16f03222f6405980b118f902ce09c8ba503220674637819b1632000c0b7815f031a031c07a80b2818f057c001800f018e22cc2748d18818f066c63d8139174a06445ec8101033a31bc58c816f18ee067c06386f50596079e33c8c62831b103420484030dc1031e36f8771202641644398ac718f60f2463940b395e6021462282b9052e2212058c139174a040403986f10dca03d4279800f039a3c7c8508c6316be3b3443a8f0518fe31948d88445165e3d643de86271b46194a01fc1d5205d000e03f807b001e073401f81ff0006069c5ec40038162031c059800300f6020c00781e7089a113c63f818d0ab231f423b8d3509d2172c1f2418d818e02cc0f3844918e600e40c68b1901a616a401f8149000608440b7800f01fe410c26d83f5202e31f42768ba483cf000c0f38c7b001e) (q (ReplayFast.packedGroup 6 0xb5c333804f07f60d5c78986c1075e0eac12e81b5036e089419587470f6e2d546df42b986ee199c1ab9146856f0ad415b85b3139e151410682b70bf60d5c5f742b78a8a083415b82b50b620aec1ee82b906ae0afc29b89c485831d5c35d8e62857f0ddc34e42bb856e258c86c894c857326941ee89d4856f15141068e65101202de2fd86bb0c220adc33490d904a602dc7ba895a856f25c46848946856b17ec16b863b0fba33dc6d282b51cca08342a28d8d12cd0ad62fd82d70c761f7467b8da5056a0ddc59842b58bf60b5c31d87df0fb90abe29a820c855b03845ff429d89a23c1214cc55502de0da40dc81c7180602663518c0481270a644e080930a6626da049c9bf12ce25ec1a58093137a0a644e08c4f0a8e152c4dc899d041a0e4c2fe8dd90372248c21a913f1319024e14c897b137e0d2c04c809312cd0a664df89b912f621fc4b342438ad203dc2c440998fee0ab2049c36505ee26fc4e0873d09821e0c1988dd30b76024c11d85dd048618c414e82ad10060a6435f89bb07560eb433682c5062e0c640f7817105760e4404c42ad9e26254214cc299053b0c7c4a842998b36200c35f87ff0f520a1c4df85f7107a21041d583ad05b20b6c14c81ef03f6440c1a087230b6226e41c88639149a08341f981b50d890a6682e8314852b36944b341f38c2207ca142c7f71c3909e61118ea884db16042b4426385be09147a342619d7e3e3c0094257884a25ca0b4c66902d109462a5820c849f2ca4106424b81d61fc211ec8bd015e45da093c13d1c12049a113c155038508364898099122a08343fb8cf70f6a23fa106c90d07061b02105c2f7065d02662a38905041a242c4898099120e150c484882b04150836355809884171aa448840b385a6000a04cc0b3013224442a18909120e244c415820a8133083404c80b38a66242a04cc90709ea244c290890d1cd21e4c3fe880112061e5c35e8609013234444828491138e3d244874099a11e12b404c80b308b508362a189088417151c482401f803e0cea103c01f1479081600f826283ff007c28541f9803e16b20dfc01f037d07d600f917283e3007c2af41cd803e0b9a0e5c01f1b81071600f84b08387007c4484183803e120200dc01f003505b600f8d58802f007c00b40af803e229a053c01f0d25023600f88a4810b007c451406b803e2282034c01f0fa5014600f8084809f1844666404d8c3e0a641d188f08097315c1868c848047203476440218c521dfa00fc8611052007c42c818310d2369440486bb1e26208a00fc01f00d601a401088430a8a14bc0e24021803e01ac03484db0046071401088288047007c03580690a6a070a00fc01f102a14d400f881510521514010c8490a9220d40c1886903e2214c6e688090e9a20343a58843112e1f8c40e88311cf6108c40c90c31059007e02881cd030621a401188490096013400f883f06c600846e28d6b106100861b1818302de00840c188690a3a367442640219a1a023200fc0231092060c4348dcd10121aec406874b0e5a185c0b78021003e012c0b685190a2e072c24880a7106a02348e0844701720e2405e804f08de178432582ad053a0ce42ce8b26814f36a46e288191062148c3e74023830621a405385310a5e145c41a884303e2214c6dc83d3030621a430e806900a2007c011880d0e96019c35680af106210542348491116a44042c441f180a21a62053c051039a029c0f8852f108507c61e985311069029e028804b009a029a0e6c69910a5060e299854b0a86210c0358069039a21242d7885300a2012c02688150372151c41a83d3172a2c0460d81830d4630220f3c61d0ff10776301919d1e81073e309919283630b24493416785a6111a0b2c36d088d04861a5895e823716cc3bd411589ea3382065c6251a75031e30f91f681870d541a58948817b187405c833e816733f420940b18ada1dda047cbf1162a05cc5eb408d969a072a040c0ff121500360c1800c80db0fb4665404f809e2c74035806d0659013e027804d0bae20a203ec3b30072012410f80650ed244a424f87b280e3011c724400f8566075472c4003801e2fec0018080801f0234007807d011d003e03e8c7d0006003c5d2811500b239f2007cc63017a02c403e8c7d00061f940d98045001e0fa420684090822100c63d8c73190231dc01c8225143a0ecc03286dd074e1da492e81f51631003e0588c63008a02f4065807d18fa000c3f28071001e3afc5af803512163cf40138b1918f6030c0598eb905821bd419384991b7d030e01a80bd0196000c3f2831f0646444c06186e8817b01f463e8003001e2b1c05e815b1d122e9408d8c630242031c289412180fa31f41f4840d082231ec4778c808237000c03e8c7d017a3a245d28ac7039e020c1f4840d0822100c63d8c8120ae087c10c8c330f1e311205ec167158e022c0b1807d18fa000c3f2807116be03f40d88ba5017a073c1f4840d080631ec63b843120ae1b4c36786f30db21bec0908feb02ca046c58c41cf80fa31f400780c7145502f60d88ba516be03f40b38c73158e022c01980b1017a000c3f2807118c6067c80d83bb039e011407e86e70de61b1c91b83210241067e369819f0de602ca0d8cb5f02ce01f463e81b3001e055433c8c63036207e428941b18162058c03e8c7d081a10442018c7b190231dc2188b090da5) (ReplayFast.packedGroup 6 0x3c24143828f018a29ba095ca7314ee101c0c187cb0dca3b3454b84450799018604e8a770422054400d8a850b2216340ca8193151a29bc06a829113021b7438f876f03f62a041158a3b1516060c54c401b8b22163400d840701ee0444545806114f2054445780a717da08441178a99150229ec0838a9503061f243e5871b0e2a07f40eb830914e62f5454641078ce22a6a030c01b02222a2c030893f14e6041c54a822716b608441178a77046e29ea083c01b025604542ba8a9a80c3006c0888a8b00c22a54083812b8aaa156454b8a9b088a193a030c155044e029c108822f1532018453d4111846a08a2083c01b09b6041c09483fd1532029c096812b022104a6029850482230fbc088410789e6006c26d87a50f3a1eac3b581831532029c326812b020e0fbc54883b508f243146778438820f06cc00d858f0b1a09641ec80d9152229b41da8c70806f0ff4242818280372a4c00d8a79006e2a541fc855d0252136c0838a7915262a542ae83f901c2096654a8a7900a6163c2c68505104e1e740b7876b07b204466178a90800f00d426887991c361e7c3d180070dca36fc1938110820f136c54a8107020629dc5398fc3152e04ce2b481148253006c53c8a93006e2a542ae80e100a616442c7893f14e600d40948a6f008604cc07c810714ee02440b982828267006c53c8a93006e2a542ae8641026d04a60948a6d003629e412c8a8b012a21bc1cf8a8c8253006c53c8a93006e04a453781ab026e369c0128a7710de0a02094ca79127e29cc01a8a950aba03840298043011204cc094813702de129423184670f362a42094ca790252041c53b828582e60832099c5910b1e04cc09a80f902de0a0e3588709037900de00d8a7904b22a2c5498409006e19d454c403782aa038402985910b1e08941fd803714f608bc02889f701de29bc536804300663cbc044813f169e1ac201bc225006e04fc5ad893f14ee29cc11bce9703ad006e12c8a8b0b1a162c11b8a950812006c03581451532297c1178a8114f6018473e893f032a064c5398a8d14de0c0414b8f0880c300dc2c6858b00c204fc9368772846f03cc0a8825915162a4c02985910b1a0fe41418bed00a22a041088237045e011c54c8a7b030600dc3e487d10f56019438d85d301ae07ec5368a6f050e02540c980c485070fe40a8858f0b1a102c1ff8a991522060c3e4876b204e0f62140ca8d02ea083212cc1531c9908a620380f7008107ce38a8e050b162b548118a6d084e09620f2c3f5028d075e2c8858b060207920c1c58d0b1608941fe85c0828f163c2c584d307850516114806a827f13b4548804900a601841f890488263038406f8a93150a08a40e140618b1e163426d84ed15220fc41ec405f8812006c8638f5b046600bc0eb81830502431202bc21504322a1400d8a9880a7014c53c813d14ea050c539814902622a2a029c053013a29d409d8f9314e5014e0298a8b029a051409f8a9514e6232453a405394ee015c02985910b1e07cc5398147027603f454a8a7500be1f243588091011629bc7f08a6c80bf1a0454c806100be16342c585c083e707cc68d8a7483e7050454a867f1535025e52c8b3b083a11fc2258096823700b47de4115810204544e589c912a604744b441159392270c2c5896901021a144a982f30a8626dc14684c7135502064858545010102f615b82d9036a02f42a2880f0d7a202435d811b017a04548af89bf1c5214d44e4411b817a04544d981b5101a1ea42a282db058102f610681f305ce02f44d9811b05f6259208dccf7050a14bc4d540bd83e614bc05e811505ce105415c84270506273c4e489d510ee046a141c5251b1627343328d7e817b0b9c10681150572105430980bd088e18bc14187ff101a457c68f897085cf0adc16cc2d9022907ce0f9820c85b7045420a861305720b6a16bc0b9088d07ce08a82b7082a0ae416c80bd088e07cc16b89be83e70ae408a82b705b2105430981f305b72034404874b0f521aec234859922be0f3c2d885cd24c10b664ee89b51b16274216bc4151b1a483c05e880d13aa2ad422342c1a37e111a15bc427056e02c429642b78572109c31a82c1136614cc25d89c910ee0adc16b854500ed0b5e4e482b719c213d42a789be858314cc08a82b9084e18d425d82d71356148c16042d79b1614944e182c18a960ada15fc54301250aee29989d0822b04544d241bb865206ec1d642b7841a071c7b641158572109c31a82bb09b60adc29980770976267c291852d022a266a15bc2bb134e46ec40486bb056d0aee4ce852f0a8615144cf89a7041a0a1467b8e9d12c50ae621388f9092a0ae429989a6856b0ad478942b99a8a125415a82b7a2be266a15ac7f719ee06d2156c9891aee264a14ac9a51aee275212ec545041906de7328962836b369430881b5041a0ddc73291f712ce15044b141b58c221a5c2a28940816f02dc40481b704ba36340da8b3106ae0dc4860425d836e0d5c0da82b7056a0b5c3088841107a09746c0896706e20bb445682c11012089419283af0d760ab43e7425d856e1f7467b8294836f0adc4df82b7036a06dc04085fb05ae199c027849d041a15244d241b7855e06d615b861106ee06d43aa8cf7122d06d61bb82b7036a26fc1ab837e836b0ae40da90d912b506d615a897106ee18448fb88090d7620343e287290bf6))) (q (q (ReplayFast.packedGroup 6 0x2e01c800114ea1d9c3af87690e461b64376801b14f2002c1f4806307ea0fcc1fb83eb152a2a4c54c8a91007a2a1402d8a7300ca03ac0788a6f14da05dc4359013050e0a3c23183e11501016e377800114ea01142c8858f01f6016c358816f02ee021c29c8a6e80cb000453a85910b1a056c0b6822d1516416c540405b800229d47d28009063e1a04545403d80160fac54883f715320fcc54983f5152a1da4376800114ea014c07b80a70c9a056c539846d152e15ec69a400b803629e43af86ef0ece1c643b48039000229d40058a95001e00f4539815b00b6033c06f80e1026204b45428a93150229dc10381391515016e01c876900162a540008a75008a014c032805b00ae2a1202dc00114ea0114029876900720194108800b152a00f4539815b0ec2070c549805b14de27dc2088a992472087c5408a7b054e3c0a02dc00b152a00f4539815b0ec61b4c3af876b0072016c548812b01de29b4044901c80b7163c2c68146807b00e43b4801b14f2003c0058a950ec21c2c3af86ef0ed6000453a804500a616442c7858d01f61ac402d80650176015c5378a85011229b4077803d1516081c0578a9308062a440a3c46707ad00f60008a75043a085c01e8a7b15022f0c546405b803629e43b486ed0ece1c640008a7500a6016c06f80d901c22a145368a93040e11b45458a9703ae11344548a7a8177000453a800f0fc2136c7d286ed008a014c0328057150a02ec546924714ee48dc81f83210aaa2d9454540bb81d2000453a8fa501f60b2c1898a8b15020a9c44e8f031532087c53d40578442088c545803f8d022a62007c00114ea0114029817102ee05e453b8a6f151a491c54280df00ca0854111821b15022a640078a7a8017006c53c87690dda000453a800b14e603ec26990c8801716340008a750ebe1dac09f8a9100721da400d8a79007e29dc37786d90ece1eac38c804500a6015c03c81591516060c54c812d00ca087410b822114f62a0454281d50b4e28d43ed8287054e2a3453781790596002c05d413f89ba1282096c5910b16016c06f80d9150a29b483b872504a6078c53d405780721d7c3b4801b14f200fc02b40c98a2e29da02bcd2b14ed00fe377800114ea011402985910b1e32440b8810109b613743588a91010e02440458a6f14da12240728ee1019206bc54686eb15020a9c69c8a851532037c1118064803700fc00d8a9509a6011e7c78a7280371d9c391810b0ec61b4c3b48039000229d40228053008e2a4c00d80cf01e6039c0768065150a29bc536805704363f745408a7b04a624d200dc75f0072006c929412b8ed21d9c0008a75008a014c2c6858b080622cc108806501ae038c5378a85176a49b454c404782be1d9c391810b0ebe1dac3d5800114ea16342c580f5081a161c0288a7d0422136c2e084a115322a44102822d008d042e0008a750b1a0fd41f983f707d62a545498a991522057c07a810b040a011e8028a811516084c53d403f8ed21bb40008a75007e3c14539403f8ebe00e40008a75008a16442c78f3501f204143588a770122022c5378a6d1e7a006e0008a75008a16442c78191033629dc53781010325000600d815100022a3c2c6819716963a2475e882f152229cc26d8a9507de09547ec81468037000454780390b22163c53c801b02de346c53981ab035a06845378a8d14ee010c069809101fa46ac35986db06ce3ea200dca791d1229cc0008a8f0b1a041c54a83f509a6051c3af87690ed61bb404d90c914ee03e46d38c2f09b60954548400180022a4c0958047003629e42ae882f1529006e01f8a7702563a24539801b150a39dc015812d153219dc0ca8a8b0e2e431c374813e825b04ac75e84db02a2006c54280011526163c2c6858b04460fec31b85bf0f921dac1ec8b4b1521011e0958e8900022a4c00d8a850b1a162c0238e77025a1edc38b81951532088c1fd86370b7d06560158a730cee2a2c11081d7218e29ea096c12b008e39dc015803f14ee3a2453986e9025a2a6433b8a8b218e04fe7e78a7a825b1e8c09580471d7a136c7448a73006a006c54280011526038c029822307f604fc2828a94808f006c5428a7907522a2c3398a9a807f04ac7448a73006a006c54280011526038c029809d1ca23c646d38a7915162a5426d855d04420fe409487a50f461c643d584971b7e075c0c18a91008e29ec54c803f150104ae00d8a85032e04aa000c001020e2a52030c08b14d90006203801b150a018453c8001032a06a40a9812c8397163c2c683ef059d06a653c80511b9603ac53b828514dd04ae0958a78832b018453c801b150a04ae0d6812a80230ed423c8f2d205e169c0ec8d150be1000600d8a8500c229e40088001153208e4096400184220ff40008a81045604b61d48a8a800305bc06f8053000229bc0d4812b87422a32000c0470b22163414781fb0e361c7c35b86dd000202ea008c21100fe01ec0308a79080e006c54285910b1e372c09781351d1229dc01280f909b629cc09580351516072c44f8a9915020ff4023812d002229bc0c9c0910d610186203801b150a014c2c8858f02a222bc04e80f5042229dc0308ebd1cee3a2426d802501f229cc01a812b1516072c44f8a9915020ff4023812d14de035404887fa825b164429c8865152104ae53980250b1a162c0958a990466042c53d8a810602) (ReplayFast.packedGroup 6 0x4147f78a771532022c35c8182808f002c547800f080e011c10d821d150a2a2c07b81f4808f00fc00a800b151e003c203800114ea011402985910b1e015c2aa855914f23e4c53b81010116011c35884fd0b3e3b9c537805d82de078202bc03f00a6015c54c83fd006e2a2c825801500162a3c0078407000229d402280531b7e235c06781f51509015e00a800f00162a3c0008a75008a16442c7858d00ae2a2c02e8a7901ea055c7c98a3b14ee2a04080808b221a084a02ec03f002a003c0058a8f000229d40228053003603640e5812715220c340088a8080af00fc00a800b151e003c203800114ea01140298159040a05b40538a79019e2a1400d81cb037a2a440f9870a808f00fc00a800b151e003c203800114ea01142c8858f0202011c0458a790d661bc4039816f02fa29bc2bb81e0807f136c01f40478ab2405c02e8f8c807f003c0058a8f000229d426e80a9152100560058a8f001e00cc5588a6c801f003c54a8015006a3afc5394015802a042c01f8a791526156c0078a95022a15c454d4015807e29e4549800114ea29dc0808171002a29bc0488128802b00fc53c800114ea29dc0b88a9301c2002c5478015010e022c53680e5008e156c80b8fc509b60204549803f14f2014c6b687090ed603840058a8f001e2a54204800114ea01142c7858d07da01b41eb821100ae118c6478a851ae6058415482a70615011e0058061151d00560008a75020201142c8858f002a1c040234061a0562a5a023c03f14f2000453a8171021100fe0058a8f001e2a542048a93000229d402280530b22163c0af803f14ee04040238a6d0066037404586b30d621b3c0308a6f01ce014410886c307da406c8d98a9080c3000453a810102fa04a2023c00b151e003c54a8c41007e011c62c851a808f003c54a8c411a1a00fe0058a8f001e2a54204803f09b615cc53e403f800229d40058a8f1f2629cc549803f008e163c2c688f4807f05bc0078a951f2629cc01a815f1526000453a804500a616342c58573249e29b454d80dd0cfe19ec0328a8a801f000453a800f14f200fc07d8101017629ca01fc00f14f200fc54980af00c204aa098c555038d04b62b6811480c30184539816f07f204b492c8a96825b160c54d406182de000453a8061152e3e4c53b817d14de039c7e64061825a05bc1fc800114ea014c2ab8f9314ee05f453780610f3a1412030c00114ea01142c8858f0d623cf4030412d82de000453a8035006629cc5368f3d14de05f405d40af807e003c53c800114ea02bc537817d025729dc8658a9a808f33f4548403f9526003c53c803f008d04a606b800b151e000453a804500a616442c786b302521bc4231846702462a4426d879a81773e4c53b403f80162a3c0008a75008a00d407d803f09b613740578a9114de1e6c06b84630252024405d8a77152e06442ab8531121504a62c8858f240902ee0058a8f010e02248168a6c807f000453a80fb006a0fe40058a8f008a16442c7858d0fc240e437886f915221acc3d380870252155c54b902d14da02240458a6f11aa29da007ca93000229d401f817102ee29dc537900d14da003c057c00b151e000453a84db09ba02067d88a90801f15741fc80530066003c3d38ab8807f2a4c040855d01c20fe40058a8f000229d402981bd0e121dac01e8a912046109c38884630f3614ec106403d8b1e163426e83d88017000453a858f0b16002c01e8a9507ea07941e083c314e6109c2678a97007e2a4c2168a6d20121f545378a790ad205dc040c55d010100fe005803d152a0794539800114ea163401f815714f2006c0958a77020202bc05d8a908257002c01e8a950b16163c1fa83c3099e042e28b8a96815f002c01e8a95007e163c2c583f50782109c05784770f7902be005803d152a162c2c783f50786133c54b857f153500fe01e8a950b16163c00583f50786133c54b81e514e6000453a858d1a5629dc080803f14f2006c05d8a910ad202ba05dcfd10e6204fa057c0af001600f454a81e514e6163c2c583f50782109c1e184cf152e00fc53c801b000229d46958a77020200e402280530b2223042008b2514de12f45368aa5012203dc35986b1150a1b6c36186cf24920b1c43540af801600f454a81e514e6163c2c583f50786133c54b803f14f2006c0008a751a5629dc080858d00b7118c1ed8477152100fe2c090a0807b002c2c7858b1d7e29cc01f8a93007a29e42c3805b07820f0c21384d50a5a2a5a02dc03f1526103401e8a7902be03d402882111d7e29cc1fb83eb02162a64548871d040a401438a8a8b03ae29ea01ec03f152600f400dc001003629d201ec05b1d7e29cc005800114ea163c2c5803d152e13541e1862b1f4630ac1fb8a91061a136c54c8d39150100f601f8a930016163c2c5803d084e112c21d83c107ee2a641d4839f150a2a3415081f8807b00fc54983a9007a2a1201fcebf14e6002c01c800114ea0114029858f0b1a162c1f98cc9078213542168a9714da00fc5458c4114f2038454d867b00cb2a64112906c807f163c2c5800b07e60f042168a6d1d7e29cc66484d5152e00fc6208a78807f00fc07081610b1e162c00583f3078210b45368039000229d402280530b1a16c483682110432088c10f8a81150a29ec07788b30f1d016e33c8a8a807b0bbc54d401b82e205dc53b90af14dd)) (q (ReplayFast.packedGroup 6 0x1402a8ca916da134403d8bdb16da03f400d8c85029a018464f804907de3cac110821d18ca263c61e406180f62f6c07e800501da006c642814d02a2413c06485a91e560844112889b195500ce00d8c85194a053403d8bdb000a05440cb8097193e13bc0649071118e00b407c8b6d1dee32840198037085a326c03080651e5500ce0198c85194a05348a280611f6201948118b1f0d86109c84f409780f62f6c045803300363214652814d000a065c02483ef012e222c6df86d30dd20294213809d1d122db48a28fcf079630f204ec01b190a32940a683ef0066012404b8dbf0dd201ec5ed8005032e3be47448b6c812f006c032407b813a0012038c1151c022c3202ac0ed10f1006e00281970f9a01ec69b40079936451436b4005980a0424003800500aa32946e78559195202ec04b91fb16922f6c64a92650036054c0a585a9163e0e846328235022203dc0538041193632ac200803901b6260436e807104b6315c10f878f1879036e1438297216a315a04bc105041a30140dc800480ab01540d5882e80ab05540038c0500aa2d2464a83a11c9a319202acc051ffa2f6c58f8173083e32540d6820c800b001c6028109012e327c00291fb17b6499402a810b163e040c0a180da820706f438486d9023501566028007000a47ec5ed9265169232540848ca5029606f438486d900362c7c04887bb116e3fb41438c6518ae08d47b79168803706ac1064005812e327c0038c05021232140a48103194a0324093848903563ec45018ee121be326c8a28ca11596006c02a8004824f025c64f8103194a03246028007021216a449f801a820730146428149012e327c00381091ffa2f6c08181bd0e121b640858b1f02373b4423192088217100c0d58fbd005a356a081cffd17b6100c0038c0502de05cc6ad811b163d025e04b923d0216321404b8ffd17b6040c5b68c05028605540848dd7037a23cc384870d0db22c247f98cab19421044119905900a20ea458f80e918c9042e04b8ffd17b6040c5b68c05028600d40aa8007021249940de87090e1e1b647f98681194232ac82c849715d6088c58f821118ae31944fb82a72169025e003893f194a0fbc602814b0092001c0848b6d003647ec5ed9265037a1c2c3728ecd012d0196642821d00c9006e6528b6d0036041e2688097826632a200dcc05006a32141d48c65029637e46428217043a315c61e81d51abe2a9a003cc050212136c27584ef194a327c0a5804907de040c5b68035020e3214093810b1596006c1d4800718ca32a404b81290d9214043cf83271f2d04a64f6914480cb019461e409796da32941f78427012e45142228451087e328418d8b1f0546208204bc14b0b6a140200dcca507de0124602814b0aaa373c2ac8ca9074e025c0948b1f084e11148348c9b228a1b4c3b1801a825332145b68035194a213c65582251d5244ec8a2410b820e32140818b6d006a13ac65284ef193e0fbc0248c0509b6042408585551b9e15647c18ca9163e113484e8bdb01fa05cc1d48c65109e32ac85590370dba451476884631559042e6428b6d194a0fbc602814b09b6001c654810b228a114c4f64127820e0412085ce1b01fa145c5ed410782062db42758ca509de327c1f78c0509b60424083816f034206b45ed8c95104e03f41d08dcf18ca04448a29036820f13ac60281071b9e39445ed820d02e6393c58f80252081041e26d84eb09de327c65283ef020604cc5b68c05194a32a42ac84d11c3603e472741038206391c083410981c203640698ca115963e0c58f4107829e040c0978105835a2a9a06dc93f16d903261fc803d1dee328205dc3f507de326c84a8c9e815f326c28180451956326c26e814107e224b40578c6507e200cc25088730b3616742db846318ae3aa47d780d1163d02be1f8803301b609e204ac39d000502067518253012a03945e8826904ee30f423a8d73097e0a1c16f82a7195620dc93a8c571936327c0e88fb31de63cca036c0e101be034c6508c65163e40247ed860d087a09a423a82a31ae501ae11788a9217a09ac314845480cb321410b822518ae462c6554061809216a47d88c9e80b7016c2b78ca107f61a04655405b82c2144c2748681193e0fc4655405782de06640c78c9517b60c4c37587210cf9014e201857309d229f2023d013163d00fe13891ec807b0fbc1fa8c9f076a326a01bcd271df1006e1d983eb077d00564b689731236185c1a8400f845e01aa005c22301be39ba000c00f0002002c00d8a79007a071a000c107152a00fc0008a75006e29cc07d804700e600543784047801e006c2bb8a78802b041c54a800114ea00dc539800f0dca005201ec107152a00fc0008a75006e29cc07d800f02de01cc37886e50016005614e826d152d002e0008a75006e29cc07d8107152a00fc03986f1001e163402d858f0b22000453a803714e603ec00a80450d661b940838a9500162a3c0078407155a29b414e8089152e29bc2229090806f3afc007800b151e000453a8a95007e011c5368037152e42547d58a91005a0fbc01e8f350eea29e437c8c910191011e01f800f00162a3c0008a7508922b543ea88e9152229e453b83ef034600f201bcf4b008e29ec0058a8f1516015c01b8a991fde00bc8634037807e014c01b85591e6a29e202bc01500162a3c0008a75008a16442c7802d01f2) (ReplayFast.packedGroup 6 0x30140028bb113ea05c40bc8bdb192a491c00183a90cf23212006c5730017002c6e880610017002c0078005176200b45b68bdb001a30140b8809b1f461b8c37d88cd163e08340d78165192900365ed800b001e0034650815f004e2f6c0028bb1005a2db407d813b021a3e8c37186d90df608340cd819d163e3254048801b06f222e2013c005176200b45b680fb027601140b7817d02fe2c7c64a8fa1159e231443d8acb0912000c64280dd193e0884911401b81ae3ea2005c287001e00b45b680051762014c031806b180a01ec00d8bdb02e23e8c1918c850d0232ac005821911ee319200dc28700a601ec0358c05001a32840028bb1034a015c01381790182006c64a4057850e01ac602805b001e0034650805700d101ee0358c05001e00140168b6d163e27d403d8bdb00fa069c106407d980a003c0168b6d000a2ec464a839b083e1a04655821f187a1c941ea8aca80f7335c04d406b80b6003c0028bb1005a2db407d813b182a2c7c0e3816f03222f6c7d486dd0dce0432034cc05000a2ec4016900b16d9017e0dc811480b7003465080e100be3012029c05b00be003c0068ca1000a2ec40168b6d01f604ec02280531e55017e0068ca1019e035c89c819b163d016e0068ca1180a03840078005176200b45b680fb008a469c1f683fb07e6327c6558eef1935009e0028bb1180a05e464a89f502e22f6c92380031ca60acc62b82151f72327c856846301c200b45b6813b006a06e41d384a70d022ba2007c0051762003c0138c0502e22f6c006805b1941009e144800f801a32842798005176200b45b6800f01060fa420484030822326c64f84d5099a017c3f08fa509b6137c0138069036600145d88a9d000236cc07f819d0ac2325418787b080d300346028cab193e326c6508005176200b45b6813b006a011454e800100d2315c3c78c3d043e01f41454069827600d4022821924720a2c372807d0f7e002202fccab194200145d8802d16da04ec01a86f5004e2bac40b8c57187a07540f4402781c2037406b8c05159601c458f400f801a32840028bb1005a2db407d813b006a01140138a7d09b6048c37b86f50e92017c642800f1506315c0a2800301c608846df805387da014c64f405f800a2ec40168b6d027600d402280690d02000c65580e307f61eb2007c005176200b45b6813b006a011464288f3001e000c07182211b7e417c1fd8c9b00be32aa013c02717b601860068ca1180a016e08a80578ab6011e28b8ca8804f30140068ca1004e32a42ad8114804f30140168b6d001a32840028bb100ae2b2c08a807b041a136c5158c85073e067c0138c95119e06bc249804680af30140168b6d001a32840028bb101f604ec01a805709b6048c37a86df09d2327c82c8497163e084407281fe80af00b45b6800d000a2ec468c88ed1456015c75c83a711e601ac1374057800a2ec46028c85073e32541868c57074e0a946908ae305d21a645c185a70bd5009e36e86e70de648dc18f8fa4801b003484b8c04801b103404b805517b600145d88171001a009c565808b005a2db403d84db145632140cf80a5084e14b2006c40d012e2f6c0028bb1005a2db4654800d180a05c408a820d00aa015c642839f033e32540d78b1f0122016c26a851f193627c480d806108c62cdc565405b812e2f6c0068c05005a00145d88171041a015c642839f192a06bc58f809116da04ec56c831f13f5015e654800d180a103404b802d022a01545ed8005176205c45b680fb0276058410380030d0232ac111805701e203ac5658b1f012a016c08686e305921b64436405b800a2ec40168b6d0276011428f805b0be5025607d8ee280af088c0028bb102e208340168b6d01f604ec01a8045113e014462b8231074230f464a81d1035e2c7c0488fe9051e1b742238f150d6a080c64f83b10ba900365b08a1b02de103407a815f00a200145d8802d16da04ec04a8207113e20cc0018c57187a003402b8b1e812b00145d8802d16da321464688f3045e025204bd251012e136c0168b6d000a2ec404e8c2b014e02a4565909d089232a426a8c9a8153109c0028bb1005a2db407d813b02461bc470290690175029e04b84db000a2ec40168b6d01f604ec04e81230dea1b7c3788e05180a10340548acb01b2029c05dd0af163d02a62a08b36814f0224809886b0146118c1648f6301ee319204ec005215e27d204bd0af081a001492889f5041a069c64a8a2b083d02066558d3918ad01c60cd8f3c803733d4159801b000500b67c7802c80db02a464d402d800a2ec4602813d1d7e32940368bdb02e200b42aa8033202e06f426d84dd0e1a327c05887a1195216240548b43193500b60368bdb1d7e32946028005176201c465481151b9e4934565807b09b6137464f847708020f7c016811680f705c409e818c80e301c4652406d9d7e3294602806d0a2e32a4038c559022901b675f8569000a3afc2c490af13ea044c10681a7154d012e0028bb10d0234e4025403381c200cc6504061980a109c2248c3f1595015606c806d159500ce06f80d901a600cc6328acb163e12ac040403381be03640698c6515962c7c8048d73087a113c151401b842a315a002c005032e20bc0028197003600cc56580dd243e3282019c01b000a05440cb805500e23f842bb8b1f01ae328200dcca5000a065c0198acb1d12)))) (q (q (ReplayFast.packedGroup 6 0x202c3cb85351b7a08340b1800912ae29c44a34009807a257410680090bee207c2cd8947098e3634407870510161e5c3a0880d0f52199c30e8421023e3b0438384f909ee062c02791910752037c05c822305f1014e4ac803d12ba0454029894e80ab00f44ae80538a4233546bf405190121aec7a0894e80971abc023c35d0186001201ec03d129d00fe2998114807b00f434a9121022a150c4a886a912b2256c4158521238a253440085510d7a2dd4759403d8a6600f44ac854712b625342a18951022a20ac4a7403d8a96189401e894b1a7608342998c4f038e2dd42a3895b129a0ac458380b9088e27bc89f8949123247d44a3403d8a6604545ba854712aa25348de895a806f04544a7802712a21ebc2a48b74804f253c2a180270a822532013c11512b600dc4a58027077a255201bc95b083604544ae8521006e25242a291c1041a2dd42238e6506ee3a9c6d680b910121c1448c81870d760e6412381631c821a3a01bc813128d00ce4cb80bd13b100b61758003088e059c0d840299eb244ec32c40278a4a077200dc3771d89003e246800e8023182c6b3400f81d22e02006ccb7197e2ee45b88cb109a628fa005c2fd11c500261c38946800f17a420e4005800a001c02a8c04800f00140678007163e035c06880d519422b2c63285770012002c78d847c801725f425982691e2100263219201087a2172003c071000a2b2c06e9273194100160088c8500160024652800f09ea00346e78007163e15540028bb1005a2db407d8d610006006c0b78191033a01cc5ed8c950dea024414891588037002c004800d0262373a008c02d0012003c0058ca509ea003465083f9161a373c0028bb116da03ec01a831d00ca2b048228c94801f00145d8802d16da03ec09d810d001232940028bb1001e137464f84db001a32841fc802d16da04ec01a80450dd236fc0088c850c7e085c1108225187a315c6328cab03aa169c51a8075007e353c14f85f0802300145d88045005a2db401a813b001232940068ca107f21ba46df800f09ba327c26d800b1b9e15546b0800304460854040400f80123294005800d1b9e001c58f8555000a2ec40168b6d01f6003c37186ef00e605f46e88bda801f00145d8802d1e0a2db2006c01b193e10040068007163e002c2aa8009194a00145d8802d16da03ec0228a9d001e009c60289f5002215648648fa309b613ec65486e30dd21e6c1ef91a7164a1b6436a876519360ec41918acb20260efc1e18089085221ac05186010eb239e2013c00b0aaa0034007801b193e10040048ca5000a2ec40168b6d01f604ec02280f5049212f43048427004e136c27d879b07be42dc2418c9b0762188c05f8c1d077e17c4028876902ba1bb4642810f044208944798c65195609947ad4027801615540078005176200b45b682891855006e0078009194a00145d884dd07de00b453f8b6c802300b45b68005176227d4615400f89220024652802d16da451426884d3195211144bb400d800e2c7c0048ca5000a2ec40168b6d08c6003c23b8c9f09ba02ac0be8bdb001a1344023400d800e00140048ca5176211dc64f84dd08c62c7c0168b6d001e02ac4fa80f501f604ec0228f2b001a326c4398f290ed9003e0048ca507de11dc64f400d880e00ca003c00b0aaa0024652802d16da00145d8800707d20fe427d84fd19420174615400780161554004800d193e00446508dcf033637440738bdb000e118c79e8acb0036003c0058009194a00b45b68005176200cc07d813b006a01140458f2b004e0ec4235400781ce00246528005176200b45b691611dc200a40438acb000e006c0138033842201940ae8050804f00d4859903a8037039c00585551b6100460048ca5000a2ec426e8555005a42bc075847f17b600440cd8ee103c22b2c203840f228a02ba008c555001232940168b6d000a2ec4602855902e232a46159145088a2be2006c00b0aaa0024652802d16da00145d88489001a00446028dcf0ab242bc0758401097a32a45ed844502e245146154011801612242aa80e7209e066c46a91611f822b2c75d8bdb013e004420081e08023002c0048ca1161a003c31985f108a2408a007c009000a2ec40168b6d0276326c8a2842d006d00362448555001232940028bb1005a2db407d813b09b613d47d88c9b021a1ba436a8765001a32846e7904f03364584565808720390036075840120a212f41d884270411002e0048ca5005a2db4005800d09a232a4096802d00120034652810716d900360048ca5000a2ec40168b6d01f604ec70d810d18560fe41fa83fd07de00f4371816f1942326c6558c9f1e5a1bbc23c81250022315c189830d192a3214125820513e9002e0048ca5000a2ec40168b6d01f604ec02284db09ba327c005810d0dd200347f18fad00da3282006c005176200b45b680fb0276002c08686ed0f4e002465280630a0d002e0048ca5000a2ec426e8c9f005a33f48a24009800a2ec40168b6d01f604ec54e8001001615540068c050066003c00d8d5d037a1c2438586ef0dca1f847d28009098e0bcc1908f71190a1ccc3408305043e32aa00dc00f0016003460280330aaa00145d8802d16da04ec01a80452086006c2b78ca08037003c005800d180a00cc2aa8005176200b45b6813b07da0fec64f8cab037a1c2437787e11f4a136c025400f801a) (q (ReplayFast.packedGroup 6 0x262a014cdbd067a278c1b0400d91c21fbc33b86ad002612e425b8f4b005208d401e8041006a14d435680130c9215a40338643229e12bc29784b707ca005c00681ed06c2320c01c400d8d5a004c3218649165a00341238d3e801b15a400b83930a660dec00640399876329c6518baf193232744f58592806b3d2c3568013097212dc2b48029046a0104257852f007a0f9401a801703a60aba01ac6ad002619240338643229e15a42578017215e1f64050853f035e0b7c871836104e6247400689eb168100a635680130ad23d2c01a90af002e1ab45bf80170d5a33a435680130922005c033855506de3e440148cd2806b3d2c2b4803500aa014201ac01700ce00d401c831116ee408c34c40558a5e2d8c7b440518ad21ab400b8ced0ad2005c35680510446087c10c8c311072310a028c0170ad2015c2c286ad0026019c29785550c6a014458b802900aa42dc2cd85c307fa0fdc6674057808a34ca02ac569162e16142aa8bbf015a33a48a68df880a316146108ae117f22c141fe80d5209a37e440d902316a1008629a8c6a802f015c28e86ad00ce262c0108e2b0d32171c81180170d061444287805517da12e402e40178a3a008471586ad0a5e005c01e853100b603cc17180510b11016e356803d1c5608ac922808c807b1a64715852f096e12bc1ef91b9076e1df200bc02100ae019c4c580170a66180c35686230b8e45dc29a89b510c62594867820c802f008434c83cf0b8e015c356853314ce005c32c84af14b618740304017804238ac01e822b00ae14cc5338699079e1ab402d853114b61874030801301e6057400b405b804238ac01e80570a5e298c2998a670cce07bc31185c70d5a1444287823d00b500f602b80210a5e298c2998a670cce38ac0f786230b8e1ab434185110a1e015401e805b83e2285c3f58a328043015c02d80210a66299a010c53100ae016c532852f14c6296c559852f00ae016c531806713161054343806300422994335858d0d5a196434185110a1e07c40e68a33142e454c30388071019018e010852f00ae016c5318a650cd6019c4c586ad092212bc52d841507a6186429983e308d216c43c0874b0d061e5c6bd880d09e635dc0f584e50626292a00bc51d0d5a023400b86590a6a43b2010c05b00ae14742998a670a62296c53286170a5e298c1e9806100ce262c20a86ad149623741b881c1112a20340f7874b08e202d429a802105c608d469b808c80c3019c02b898b082a14bc531849108d21d2c525880d038101760778ad080b7015c033898b0a6214cc29789af136a26a4930899b00b610542d8805d09223d5a02ec06700ae262c20a8533136a14bc4d486170cd6163430186850a3a1ab432c84d70b461a5c0f7880d0e96178c23880b50526111c31482e105c60b0c042808d0d06067491f405b80ae14bc4d48533136a26bc45d899a80af14d400f40519a4227845518698803f007c287851100a207341b086750a2219e428781f1039a14c4678856f0d5a43b4033851d041a14bc2f5907f0a3634ac6aa91a308322d1a028c01f0a22016c02880570a661ab42b786590d02018a02dc057003e1ab402d8361074d016e340805480af15cc00f402b89a22de200fc53100ce1474299801f00ae14d4356805b23ba00ac34c85c71e96408c5968361190627aa02dd13113b900ae28e80570a6a007c033802b0a6614bc8d086290d5a016c009815d18d634dc0f880e70cb22b0c15e85b103de10dc475880d0f8a0a5429282ac80b7019c28e8057003e1ab489d8f4b13d60d8433b8b2c805718a43568067068a00ac2c484b924023a64641402b82ba4194196401f80ae14d428e86ad00ce14bc34185b10b8e3d6478e802b036615dc75e8aa9234214cc106843723ba23ac4078705003e179c8ec907d02c6016c0c28c7512e21ce44f5401f80ce147435686830b62171c29785cf0ba200ac8d080570a6a14cc21b91dd1d7a15dc0d98f1d1eb218a432b801f058a055c02d805d072e0d146a08dbc80bb10dc3ad88ea80571ab434185c700ae14d4314851d00ce14bc2c48645097e14cc1d3827b1ce617b41cb824d057a48bc0158137049d015e29a805d00ca0184033913b095e14bc7b4841d0a660e64034898d00da015c1c282f080af01ac267805680db27e44fe8a0113ce27fc30e85fd070a199c6f840698a4a01a45058961141228444f989e90b1638ac87384c70cce1a1c0f7873e80d314941cc837b00d228b403584cf099228e41de8a9f14a61a1c33488c31a3d01ae5d98b2102ee301a034ca5514d229845358a37023e02e457340658a6a1ab4341805d095e019c25f80610a66018e1cc827a80c315dc02ec6ad0026017434192450cb1017629786ad0026019c29a8ebd0b8e3d6413091a10a6614c41cc837b1e3a016e65684cf16dd015e5918bb680ab1ab445f40518d5a18a459682e5002d00f60e69176806f077c3dc402786fa0bdc334883a8013002401e895d12b6009c01b85310011009e004853112b204544a7805512b500264ad800900a22544297802680a714bc08a405180a217f44aa4051807a25744a68053022a01446c64053929a00244a7803d12ba019c4a591a31c2d002601e895d12b2253405e894b00a614bc4a886670bee18747ba80090185013e1dc91e8801300f44ae852f12a218742fb8667129e3dd41a28d8d0a56) (ReplayFast.packedGroup 6 0x15c4e98a7112dd01162238053137a023c03e89a3017200fc4ed807d0712031c40486bb13b2457c26389a30cce0e24063880b0f2e011440886bf101a1d2c396861f13b2215400e84e31eea176c2ec8e85009a17ba042c01f13b101f6044820c80e3369c755406d95ba2d4a005c00b001101660748f208033152c10680590a660dcc00c406599ba42dc67240598d4e111a012c0250189003e00787d880ab36345234051803a49da027c6810019012600e91f0803f2484027801d00921a3c8f8801f124d013e00e80491dba0452024c04912561fdc67b820d06ee36bc6dc8043009e14bc2988a12809f014450c404386ee200c35f88010d7a1fdc3818cf70ffa1e4400e81b90a420b545c28dc7009e0eb41d784ff09fa1a6c07182210cba0b74888872f00861c4a028c5411429013e0dc85210ac5013616682d1009a11c2021d0b300860622026c3ed1bed012e00e868f1b5645e2024c03f0aaa00740e3805f00120d84002891b063e19cc5fe404786c20012013c1c700be309200ec355001100562fb85f5139d000600e8071002a0afc00084e100e200742a5820d111e071c1b481150d52276426d80770d46303427a89b2803b01c43568001003a14c4019401d800214cc4ee86ad13b202dc494860d036a20343d48df30c2215ac27089cf0b1617d400e89a50536111c01386390b2a124402740278b66463c4ea401d939e17d46e183b919fa3d342ca89d50b6201b2000c35d09c20d2c0008115003a0014011c53316f90076270801d00120ad41a7896e803b000408a86ad0039000601380010045009e01384e10696152c106835d0531009e31a85550095008e4d884e106963b743fb8023041a152c2608cf709c20d2c4ed80491da9008e270834b037226c42908edd0fee200456486bd13b63acc15f4019838e017c60840158d5e000600c86a900a201340008015024225cc4b6839512d5005602684e11026138400c86ad0d5201340008015008e111c3148115004614842ef80931a7a455c2dc402380321aa44da401580a20454270891d002a008c2908921047e082c6ef88111bca48a2011c0271db224aa000c0190d5a1aa402384470b8e000424782450c1618a4011400180321aa42e3804d09c200044958e3512e5000648e835f000213848e4891b0cc2079c302896307ba25041e38008809b0064354805109c227744b8866905ee01343a7874100aa38ac0f792070011015600c86a90d5a011c223804d12e213844ee89d50c2e1d4411d916f1252182c028862900aa07bc6918785010a098a02ac0190d5a1aa4023844712e22774270804d0c2e45bc49482df0c5246148c09182809b006435486ad008e111c1a2891d0c160b7c122827d009a348c73d8882809b182c1228e990c52021a023c05109c2090402389dd12e2187c3348da105ee1d44406880b0e5a1d0402c804d1d262752023c4e1008e0d2c08a87831bbe200c4088edd1b4226d2023c4e100ca25ca00cc05500fa011c00c407d808e111c27083810c16025403e406586960904345861f0bfa019203ec24113ba25c430f86691b421d44406880b0e5a1d0471d805913a9011e31480550c162aa4122802391b20d7474c401d8a5e024c033801709c21a24011801d132e273c004835d108a0bd4023853d13ba199c03e857d226a34044d9407d8b16019c4cb800d0d0616c436589b2808f15dc2b98028803b14bc04984e1003a00241a382ba803b002400b84e1069633ec3fb84c10ffa1cdc3ff87291be6019c8c6852f01260d1c00e807d088e022c299892a8047008c25780130a22071402a40238a5e024c033801709c2008c4c88997131217f41a586910fee33dc29988511331008e297809309c2011c4d28415139e162c2ff8023088e441c20a861d06d63b2440690f512522aa459684910b62171c1f189d480471a24120862106ce14cc2f1802313b9022e0458597165902561a5835d0009024615a8008811f14c408a405b811e016c5e5808f00b6060457d408d9a123b74490407b80f6390c1a1408b8c52182c1228aa911b2098a044c5350229020e4b984230012182c4ee89990c060b7c314824706aa020c34687fd0e6e3b7c0ed8f47010f23642e3848e8107182c123808721d6020a043ce7b0f8e1d143e0873513ae19b42dc8363010e07bc7188008810f220c443834503b63b7c004408385be18a44eb866d134e18644ee8087230a460c8038e99068a00241798e7b063e26643018082810f0b7c314860b048e07bc69185a11e8e02162d888d9091d020e44381db0e760c12040c0f31e4101f60ef8355047e0d3412f921c80f709347334075816e24a2039c8e1245612f201ac02b006901c6004835d000a21144c2406d8c5a16aa024c9db06d6260a022c049008a139a035c9a713ae0f4c4e04069841a0dcc223405985ee07dc30d8d78805f38ac34c85c71e922bbc1078d570d0611cc0178059201d01963a8896a80c702f44c5402b805645344d68cd080c30d4c004405f80be083202ece4315fe0cd457e4055923a015202dc17b02ea2bc202bc9271e76268a02ac35f000901463bc837114190106223875d06da25ca01ec6ad001a1a0a01cc2ff001100ae015914c805315b42bc800d0d06173c2e88261037e005c033852f0a6627b475e80390a3600a42f3860f072e1f64133820c807340a48a6803595a2))) (q (q (ReplayFast.packedGroup 6 0x174892400d800a00340008007048e021c0588552801b1474002820d001214bc08a804b12e5001600585450009002e00380250012002c014800700a1002e495801d022a02344e887fd0e6e00da002c0090002001c01389c1000a014408a8549001a275c0428045001500360038001004e15244d38083088e11844b9400b879e00040038083088e00744d3862113a21b043ff874b1b0e3d944cc4005803a00140038001004e25cc0008007004e020c22389c1007e002400589d700b601c401d802f040e003403b8072801711842a489a6800f0004005800f00260e2c22380190002002c003800f00260e2c0168247088e27740da82d3101a1ea4010860d005627546a489a5002a073c044402b8002002c4ee800f00260e2c223845f139d0086000800b13ba06d440687a9001e004c1c5844705a618540198b91132e18f424f808e802700040058013004200642234021801e452c00040138002002c4ee8075048e35bc007c00f0002002c010801313b9008e3fe87410bf10086000800b0122008402487fd0e82197c1064021801e000400580911381006600482b504ad003e007809b13ba14bc08a8007036a26cc40786bd0a8200cc4d2849d0a8a08340e3805f06b2159428e84d1124a2d4a007c5f70a5e045404d8091136a3d0440186bf001225cc297811522f20972003c0010016008400389bf001e008c4ea800b13ba269445d85b3139d003e010800f088e0064000800b231e00cc011c53100ad003e000800b001e155402b400f8c2a003c004811500460ad41698fd512e1006600c802180120ad4000800b0046015a00cc001001601d44ee400f801e14d4007800700460074009c9bf036a202c3a08009006a0832007c09d0001001e000800b0a5e015a001c0010162006400180b100a214d42c48007215e003c28d40078006004c297853521be014400380b10006162401c8da70a363d4401589b2802702c40288535041a005c10040078162014400e80050a6a083400983770006014429a820d002e00646618589007a001c02340198006014400b8535041a14bc298856f0a220084007907f013233d400c804f1925013600480359d0625c2009c051006a02c42978531004a00f400b801300aa12440358064806b14bc01284f313ba27044cc89b50f262742010c2011fa6126a001c0211f2601b42b685730aee15e429a8531006a1a0c91f8003198a013456984d100c500d62bc85770ae615b401090291f263d6401a4021804201e4036856d0ae615e42988f8f0056018a03ccf5123b101b629885730aee004a029c09b0049011e19a849a804b14cc0008025008e146404a8c8306c2014c002402580a600046cb85470a96011c08a81c7004a003c066809506c10096029854b041a2ca402985470a96150c012813500da2bdc32a406d8a86152c09a805300da2d2403c807f0a5a025c0008aaf0665009602980470a8623b468c8025012e19d40408aaf000100960368025071a0002012c5431a32151c7b180250cea0062012c0470a86346447682e9007e19d4012400f8bce003c045409f855625c200fc01f1251022e6a1808a813b002c02b4093848e00fc049409b80160002026cb7b0031001e0268006813330945e38179198501660f78058804f2adc013400b8c6a002a027c04f004d020e0418026805f00bc0134017802e009a04bc0cb004d003600680268027004c013403d807a009a016c635005900ce31a8032812b1a7c013406780ce009a049cb39004d00c601880268117183c01340879b76009a01dc03b004d021634c8026810346a401340118022009a03ecdb5004d01ee42b802680ef36a401340719e92009a036cc4f004d016e71c802680b338ac01340578c6a1aba02ac5c7004d014e354802680a31ab4013404d8c8a009a023c625004d01163118026807f182c0134039896e009a012c651004d006632c8026801700940058447227e0d8400c40258a66152c0e38543041a045429985470a96017c01380bd0a6612ec013800b131a00945148a4314ae01c408f849d172d00964c680511315006672284470017002c00c86a30679002e2a580190d460094143801905d6002c12382750d4234fa005c025050e3ab400c82eb0232191c350851922fe08341b9800a804b009c1698019050e09440b780250d4600e413f8b350a8e390a01cc16f1131009600c86a304a205bc44c8287004a016c2a18da6804b00942a6807a804b04d409b80790049006614380270032142416980030102090c79040198032009c143803905a6000c75688c50a860064756838f004e01dc09a8059049d00e61438027016600641c78335000a083475688c50c8e491c6e58bab023200e403640298e72011a009c0290d5a004a008ce7b0021009e4d889d9003a0134029802713b2011401f40538a9601364ec803f0a421a3c3fb804d0a8a15244ed89d9007e148434787f719ee1ed402a8a4e809b009c5668a0e808b150c5038f851ce1009e4ec803f0a4205bc2aa8045009a1abc0138515072d013601f855502de071c02281b913b2007404c803f0aaa01140dc89d90a4205bc0e391eb0a2a0d72022c9d9007e148400e868f10021af40dc856109e615540b785631d5e12440e3887d0a2a000201fc053137a011401f807d02de276c4ec8db9101620243cb86bb1cc6457c0428995231e) (ReplayFast.packedGroup 4 0xc494816912e1000e0008005000e00944ee8077134a000c08a861d048e00fc42d800b09b600242a2820d111e0ddc732880d101e20443a587050d7e00340078447060e02e473f8345030e06244cb82ab03760eb41d781011a1a08841688e230a3a126400d400f800a000c0058545111e0024003802513ba00444b883450555003600381630a32061c03e82d680170014003802513ba01dc4d289bf1b1a202c3a0800b00620024223897100de0164903400b8006001c0128092800b0074002800d001e18140058e5f23bd002e002800b1281003e0078003800e019c001400f801a002c00080050d2a001c049801f001b001429a81150016003400e8549133a18744a0869710121aec76e89a8801b00142a4800d0fee33dc6c684d8801b00740068535022a0234004400d800a199c0008695000e00c4020869b101620243a086bb0a6a04540048e1d003a196c36089910002001c0188447001200146c3804512ca389c4d7400b8a8a0074002820d0a5e0454004811d001602343fb854119ee06da005c005041a14bc08a8253001600141068009023a2592005c01d00863b72002c00b000e0094002820d00120074003800d001e14bc03380171382266430180230d21003e0008007010601a42238247041a007408a81c700be021c4d380b9086a)) (q (ReplayFast.packedGroup 2 0x223c8ef880b101e1e443cb86bd1366001c2988115000a014c4ee86670006072468b8eb3132e0f3c28e807a801b001400489bf0002083402989dd134a3b244058741009900262978009000a014c4ee8001000624a44478061013d002e1c389708003000400183610012002c223816b2239002e002805313ba) (ReplayFast.packedGroup 0 0x1402989dd000208340058001000a014c4ee89cf001226fc333800d0a62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25987 : (runProg 6 (evenMask 217) (s25987,get4 s25987 0) p25987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h109 h111 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25987 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5001,Z943,Z943⟩,⟨(R u68 Z1851 68),(R Z7443 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u68 Z172 68),Z4186,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,Z6409,Z1126,Z1126⟩,⟨Z2013,(R Z7687 u64 64),Z2013,Z2013⟩,(R u124 Z3098 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z4737 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z6939,Z1302,Z1302⟩,Z2264,Z3446⟩,⟨⟨Z719,(R (R Z4821 u14 14) u78 78),Z719,Z719⟩,⟨Z1568,(R Z7172 u64 64),Z1568,Z1568⟩,Z2495,Z3683⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3986 u14 14) u78 78) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R Z5216 u91 91) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),Z7479,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z214 65),(R Z4266 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1157,Z6716,Z1157,Z1157⟩,⟨Z2047,(R Z7758 u64 64),Z2047,Z2047⟩,(R u111 Z3245 111)⟩,⟨⟨Z514,(R (R (R Z4758 u14 14) u78 78) u106 106),Z514,Z514⟩,⟨Z1396,Z7001,Z1396,Z1396⟩,Z2360,Z3503⟩,⟨⟨(R u111 Z744 111),(R (R Z4854 u14 14) u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1614 32),Z7221,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2635,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4015 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5430 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,Z7540,Z1957,Z1957⟩,Z2893⟩,⟨⟨Z317,(R Z4474 u106 106),Z317,Z317⟩,⟨Z1180,Z6821,Z1180,Z1180⟩,⟨Z2080,(R Z7790 u64 64),Z2080,Z2080⟩,Z3341⟩,⟨⟨(R u4 Z555 4),(R (R Z4780 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7048,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u111 (R u109 Z2438 109) 111),Z3575⟩,⟨⟨Z793,(R (R Z4875 u14 14) u78 78),Z793,Z793⟩,⟨Z1735,(R Z7277 u64 64),Z1735,Z1735⟩,(R Z2690 u60 60),Z3786⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4044 u14 14) u78 78) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1101,(R Z5752 u126 126),Z1101,Z1101⟩,⟨Z1976,Z7641,Z1976,Z1976⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z352 4),(R Z4586 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1215,Z6902,Z1215,Z1215⟩,⟨(R Z2210 u47 47),Z7833,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3390⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z7119,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,(R (R Z2477 u47 47) u64 64),Z3633⟩,⟨⟨Z885,Z4925,Z885,Z885⟩,⟨Z1814,(R Z7382 u64 64),Z1814,Z1814⟩,(R u53 Z2735 53),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,(R Z5027 u126 126),Z966,Z966⟩,⟨(R u68 Z1859 68),Z7454,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u1 Z176 1),Z4206,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1130,(R Z6491 u64 64),Z1130,Z1130⟩,⟨(R u111 Z2021 111),Z7703,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z456,(R (R Z4742 u14 14) u78 78),Z456,Z456⟩,⟨Z1346,Z6953,Z1346,Z1346⟩,(R u124 Z2274 124),Z3469⟩,⟨⟨(R Z730 u47 47),(R (R Z4838 u14 14) u78 78),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1573,Z7181,Z1573,Z1573⟩,Z2506,Z3691⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z5256 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,Z7490,Z1931,Z1931⟩,(R u117 Z2836 117)⟩,⟨⟨(R Z254 u14 14),(R (R Z4291 u90 90) u114 114),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1163,(R Z6730 u64 64),Z1163,Z1163⟩,⟨Z2056,(R Z7765 u64 64),Z2056,Z2056⟩,(R u124 Z3295 124)⟩,⟨⟨Z520,(R (R (R Z4766 u14 14) u78 78) u126 126),Z520,Z520⟩,⟨(R u32 Z1406 32),(R Z7008 u64 64),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R (R Z2371 u14 14) u45 45),Z3531⟩,⟨⟨Z748,(R (R (R Z4859 u14 14) u78 78) u106 106),Z748,Z748⟩,⟨(R u32 Z1623 32),Z7242,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2658,Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4024 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5462 u91 91) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z7579,Z1963,Z1963⟩,Z2901⟩,⟨⟨Z330,(R Z4506 u126 126),Z330,Z330⟩,⟨(R u32 Z1184 32),Z6831,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2141,Z7801,Z2141,Z2141⟩,Z3355⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4785 u14 14) u78 78) u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1502 32),Z7070,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u111 (R u109 Z2442 109) 111),Z3586⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4887 u14 14) u78 78) u126 126),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z7292 u64 64),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,Z2698,Z3793⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4048 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,(R Z5816 u126 126),Z1105,Z1105⟩,⟨(R Z1998 u47 47),Z7655,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z366 68),(R Z4678 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),Z6910,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2220 111),(R Z7845 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3417⟩,⟨⟨Z637,(R (R (R Z4806 u14 14) u78 78) u91 91),Z637,Z637⟩,⟨(R u32 Z1556 32),Z7132,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u111 Z2482 111),Z3641⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z4950 u90 90) u126 126),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1818,(R Z7397 u64 64),Z1818,Z1818⟩,(R u117 Z2741 117),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z5056 u126 126),Z970,Z970⟩,⟨(R u68 Z1864 68),(R Z7460 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u1 Z186 1),Z4226,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1137,Z6541,Z1137,Z1137⟩,⟨Z2030,(R Z7722 u64 64),Z2030,Z2030⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z466 u14 14),(R (R Z4747 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1355,Z6965,Z1355,Z1355⟩,(R u124 Z2287 124),Z3475⟩,⟨⟨(R u111 Z735 111),(R (R (R Z4843 u14 14) u78 78) u114 114),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1599,Z7191,Z1599,Z1599⟩,(R u57 (R u53 Z2525 53) 57),Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4004 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z5272 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1941,Z7508,Z1941,Z1941⟩,(R u117 Z2847 117)⟩,⟨⟨Z277,(R (R Z4330 u91 91) u106 106),Z277,Z277⟩,⟨Z1169,Z6758,Z1169,Z1169⟩,⟨Z2066,Z7772,Z2066,Z2066⟩,Z3317⟩,⟨⟨Z541,(R (R Z4770 u14 14) u78 78),Z541,Z541⟩,⟨Z1470,(R Z7021 u64 64),Z1470,Z1470⟩,(R u111 (R u109 Z2429 109) 111),Z3550⟩,⟨⟨Z752,(R (R (R Z4864 u14 14) u78 78) u106 106),Z752,Z752⟩,⟨Z1659,(R Z7256 u64 64),Z1659,Z1659⟩,Z2666,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4030 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5479 u91 91) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1967,(R Z7587 u64 64),Z1967,Z1967⟩,Z2906⟩,⟨⟨(R u4 Z335 4),Z4538,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1190 32),(R Z6862 u64 64),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2149,(R Z7811 u64 64),Z2149,Z2149⟩,Z3373⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4790 u14 14) u78 78) u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1509,Z7078,Z1509,Z1509⟩,(R u111 Z2447 111),Z3596⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,Z7303,Z1770,Z1770⟩,(R u124 Z2710 124),Z3799⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4126 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,Z6077,Z1115,Z1115⟩,⟨(R Z2003 u47 47),Z7661,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨(R u68 Z373 68),(R Z4702 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1234 u96 96),Z6920,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R Z2239 u105 105) u123 123),Z3424⟩,⟨⟨Z706,(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126),Z706,Z706⟩,⟨(R u32 Z1560 32),Z7141,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u111 Z2486 111),Z3647⟩,⟨⟨Z922,(R Z4959 u91 91),Z922,Z922⟩,⟨(R u4 Z1828 4),Z7425,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3980 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z5158,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z7470,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z207 65),(R Z4246 u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,Z6561,Z1151,Z1151⟩,⟨Z2035,Z7744,Z2035,Z2035⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z4752 u14 14) u78 78) u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1364,(R Z6981 u64 64),Z1364,Z1364⟩,(R u111 (R u109 Z2336 109) 111),Z3495⟩,⟨⟨Z739,(R (R Z4848 u14 14) u78 78),Z739,Z739⟩,⟨(R (R Z1604 u91 91) u96 96),Z7197,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R Z2585 u58 58),Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5361 u90 90) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1951,Z7522,Z1951,Z1951⟩,(R Z2880 u64 64)⟩,⟨⟨Z301,(R Z4366 u91 91),Z301,Z301⟩,⟨Z1176,Z6781,Z1176,Z1176⟩,⟨Z2076,Z7782,Z2076,Z2076⟩,Z3325⟩,⟨⟨Z546,(R (R Z4775 u14 14) u78 78),Z546,Z546⟩,⟨Z1487,(R Z7033 u64 64),Z1487,Z1487⟩,(R u111 Z2433 111),Z3568⟩,⟨⟨(R u32 Z768 32),(R (R (R Z4870 u14 14) u78 78) u114 114),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1712,Z7261,Z1712,Z1712⟩,Z2672,Z3775⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4036 u14 14) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R (R Z5670 u106 106) u126 126),Z1088,Z1088⟩,⟨Z1972,Z7599,Z1972,Z1972⟩,Z2910⟩,⟨⟨(R u4 Z345 4),(R (R Z4567 u106 106) u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1200 32),(R Z6880 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2161 u58 58),Z7821,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3382⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4795 u14 14) u78 78) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1518,Z7107,Z1518,Z1518⟩,Z2467,Z3617⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4899 u14 14) u78 78) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z7342 u64 64),Z1789,Z1789⟩,(R u53 Z2724 53),Z3806⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4162,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1119,Z6309,Z1119,Z1119⟩,⟨Z2009,Z7676,Z2009,Z2009⟩,(R u124 (R u122 Z3094 122) 124)⟩,⟨⟨Z387,(R Z4730 u126 126),Z387,Z387⟩,⟨(R u57 Z1250 57),(R Z6931 u64 64),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2246,Z3430⟩,⟨⟨Z711,(R (R (R Z4816 u14 14) u78 78) u106 106),Z711,Z711⟩,⟨Z1564,(R Z7151 u64 64),Z1564,Z1564⟩,(R u111 Z2490 111),Z3675⟩,⟨⟨Z938,Z4991,Z938,Z938⟩,⟨(R u4 Z1836 4),Z7430,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2756 53),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,Z5005,Z950,Z950⟩,⟨(R u68 Z1853 68),Z7444,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z173 68),(R Z4194 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,Z6425,Z1127,Z1127⟩,⟨(R u111 Z2014 111),Z7688,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R u65 Z415 65),(R (R Z4739 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,Z6940,Z1305,Z1305⟩,(R Z2266 u60 60),Z3460⟩,⟨⟨Z722,(R (R Z4822 u14 14) u78 78),Z722,Z722⟩,⟨Z1569,Z7173,Z1569,Z1569⟩,Z2496,Z3684⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3988 u14 14) u78 78) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R (R Z5220 u91 91) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z7482 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u117 Z2833 117)⟩,⟨⟨(R Z249 u14 14),(R (R Z4274 u90 90) u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1158,Z6719,Z1158,Z1158⟩,⟨Z2052,Z7759,Z2052,Z2052⟩,(R u111 Z3247 111)⟩,⟨⟨Z515,(R (R Z4759 u14 14) u78 78),Z515,Z515⟩,⟨(R u32 Z1399 32),Z7004,(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2362,Z3505⟩,⟨⟨Z745,(R (R Z4855 u14 14) u78 78),Z745,Z745⟩,⟨(R u32 Z1617 32),Z7229,(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2639,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4016 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5452 u91 91) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1959,Z7574,Z1959,Z1959⟩,Z2895⟩,⟨⟨Z327,Z4486,Z327,Z327⟩,⟨Z1181,Z6822,Z1181,Z1181⟩,⟨Z2081,(R Z7793 u64 64),Z2081,Z2081⟩,Z3351⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4782 u14 14) u78 78) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z7052 u64 64),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u111 (R u109 Z2439 109) 111),Z3577⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4883 u14 14) u78 78) u114 114),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1736,Z7279,Z1736,Z1736⟩,(R Z2691 u60 60),Z3787⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4045 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1102,(R (R Z5759 u106 106) u126 126),Z1102,Z1102⟩,⟨Z1977,(R Z7642 u64 64),Z1977,Z1977⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u4 Z353 4),(R Z4650 u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1218,Z6905,Z1218,Z1218⟩,⟨(R Z2212 u47 47),(R Z7836 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3412⟩,⟨⟨Z599,(R (R (R Z4802 u14 14) u78 78) u91 91),Z599,Z599⟩,⟨Z1553,Z7120,Z1553,Z1553⟩,(R (R Z2478 u47 47) u64 64),Z3635⟩,⟨⟨Z887,(R Z4935 u126 126),Z887,Z887⟩,⟨Z1815,Z7384,Z1815,Z1815⟩,(R u53 Z2736 53),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R (R Z5045 u114 114) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),Z7455,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u1 Z180 1),Z4210,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1132,Z6493,Z1132,Z1132⟩,⟨Z2022,(R Z7704 u64 64),Z2022,Z2022⟩,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z461 u14 14),(R (R Z4744 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1347,(R Z6958 u64 64),Z1347,Z1347⟩,(R u124 Z2276 124),Z3470⟩,⟨⟨(R Z731 u47 47),(R (R (R Z4839 u14 14) u78 78) u106 106),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1593,Z7184,Z1593,Z1593⟩,(R u57 (R u53 Z2512 53) 57),Z3692⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3994 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z5261,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1935,Z7495,Z1935,Z1935⟩,(R u117 Z2843 117)⟩,⟨⟨Z270,(R Z4294 u90 90),Z270,Z270⟩,⟨Z1164,Z6733,Z1164,Z1164⟩,⟨Z2058,(R Z7768 u64 64),Z2058,Z2058⟩,(R u124 Z3296 124)⟩,⟨⟨Z523,(R (R Z4767 u14 14) u78 78),Z523,Z523⟩,⟨(R Z1418 u60 60),Z7010,(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u109 Z2376 109),Z3534⟩,⟨⟨(R u111 Z749 111),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7247 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R (R Z2660 u113 113) u123 123),Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4026 u14 14) u78 78) u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5471 u91 91) u106 106) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1964,Z7580,Z1964,Z1964⟩,Z2902⟩,⟨⟨Z332,Z4510,Z332,Z332⟩,⟨Z1186,(R Z6847 u64 64),Z1186,Z1186⟩,⟨Z2143,Z7806,Z2143,Z2143⟩,Z3357⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4787 u14 14) u78 78) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1504 32),Z7071,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u111 (R u109 Z2443 109) 111),Z3589⟩,⟨⟨(R Z809 u96 96),(R (R Z4888 u14 14) u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1763 u106 106) u114 114),Z7295,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,Z2699,Z3794⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4098 u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1108,(R (R Z5862 u114 114) u126 126),Z1108,Z1108⟩,⟨Z2000,Z7656,Z2000,Z2000⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z4686 u114 114) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1230 u96 96),Z6913,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2222 111),(R Z7848 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3418⟩,⟨⟨(R u109 Z641 109),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 Z1557 32),Z7133,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u111 Z2483 111),Z3642⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4952 u91 91),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1822 4),Z7400,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2744 117),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3974 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z5139,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z7462,Z1871,Z1871⟩,(R u53 Z2809 53)⟩,⟨⟨(R u1 Z192 1),(R Z4230 u114 114),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1141,Z6545,Z1141,Z1141⟩,⟨Z2032,(R Z7729 u64 64),Z2032,Z2032⟩,(R Z3183 u58 58)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4749 u14 14) u78 78) u126 126),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1358,(R Z6970 u64 64),Z1358,Z1358⟩,(R Z2290 u106 106),Z3488⟩,⟨⟨Z736,(R (R Z4844 u14 14) u78 78),Z736,Z736⟩,⟨(R (R Z1600 u91 91) u96 96),Z7193,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2576,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4005 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5275 u106 106) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,(R Z7511 u64 64),Z1942,Z1942⟩,(R u117 Z2848 117)⟩,⟨⟨(R Z280 u78 78),(R (R Z4346 u91 91) u114 114),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1172,(R Z6763 u64 64),Z1172,Z1172⟩,⟨Z2068,(R Z7775 u64 64),Z2068,Z2068⟩,Z3319⟩,⟨⟨(R Z543 u91 91),(R (R Z4772 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1475,Z7023,Z1475,Z1475⟩,(R u111 (R u109 Z2430 109) 111),Z3563⟩,⟨⟨Z758,(R (R (R (R Z4866 u14 14) u78 78) u106 106) u126 126),Z758,Z758⟩,⟨(R u1 Z1663 1),Z7257,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2667,Z3761⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4032 u14 14) u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,(R (R (R Z5497 u91 91) u114 114) u126 126),Z1076,Z1076⟩,⟨Z1968,Z7588,Z1968,Z1968⟩,Z2907⟩,⟨⟨(R u4 Z339 4),(R Z4546 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1191 32),Z6865,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2151,(R Z7814 u64 64),Z2151,Z2151⟩,Z3375⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4792 u14 14) u78 78) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1511 32),(R Z7081 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u111 Z2452 111),Z3613⟩,⟨⟨(R u1 Z823 1),(R (R Z4894 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,(R Z7306 u64 64),Z1782,Z1782⟩,(R Z2715 u114 114),Z3800⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4142,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,Z6129,Z1116,Z1116⟩,⟨Z2004,(R Z7666 u64 64),Z2004,Z2004⟩,(R u124 (R u122 Z3091 122) 124)⟩,⟨⟨(R u68 Z377 68),Z4706,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),Z6923,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2242,Z3425⟩,⟨⟨Z707,(R (R (R Z4812 u14 14) u78 78) u91 91),Z707,Z707⟩,⟨(R u32 Z1561 32),(R Z7144 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u111 Z2487 111),Z3649⟩,⟨⟨Z926,(R (R Z4964 u91 91) u126 126),Z926,Z926⟩,⟨(R u4 Z1831 4),Z7426,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2753,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3982 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z5208 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z7473 u64 64),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z208 65),Z4250,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1153,(R Z6565 u64 64),Z1153,Z1153⟩,⟨Z2036,(R Z7747 u64 64),Z2036,Z2036⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z493,(R (R (R Z4753 u14 14) u78 78) u91 91),Z493,Z493⟩,⟨Z1366,Z6983,Z1366,Z1366⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3498⟩,⟨⟨(R u111 Z740 111),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u32 Z1609 32),Z7198,(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2613,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z5366 u90 90),Z1023,Z1023⟩,⟨Z1952,Z7527,Z1952,Z1952⟩,(R Z2881 u64 64)⟩,⟨⟨Z302,(R Z4382 u106 106),Z302,Z302⟩,⟨Z1177,Z6787,Z1177,Z1177⟩,⟨Z2077,Z7783,Z2077,Z2077⟩,Z3331⟩,⟨⟨(R u4 Z548 4),(R (R Z4777 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z7036 u64 64),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u111 Z2434 111),Z3570⟩,⟨⟨(R u32 Z777 32),(R (R Z4871 u14 14) u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1723,(R Z7264 u64 64),Z1723,Z1723⟩,Z2678,Z3778⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4041 u14 14) u78 78) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,(R (R Z5715 u106 106) u126 126),Z1093,Z1093⟩,⟨Z1973,(R Z7604 u64 64),Z1973,Z1973⟩,Z2911⟩,⟨⟨(R u4 Z346 4),(R Z4570 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),(R Z6883 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2189,(R Z7822 u64 64),Z2189,Z2189⟩,Z3384⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z4797 u14 14) u78 78) u90 90) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z7109,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,Z2469,Z3619⟩,⟨⟨Z864,(R (R Z4900 u14 14) u78 78),Z864,Z864⟩,⟨Z1790,(R Z7361 u64 64),Z1790,Z1790⟩,(R u53 Z2725 53),Z3823⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4166 u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,Z6361,Z1123,Z1123⟩,⟨Z2010,(R Z7677 u64 64),Z2010,Z2010⟩,(R u124 Z3095 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z4734 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,Z6934,Z1296,Z1296⟩,Z2247,Z3441⟩,⟨⟨Z713,(R (R Z4817 u14 14) u78 78),Z713,Z713⟩,⟨Z1565,(R Z7162 u64 64),Z1565,Z1565⟩,Z2491,Z3677⟩,⟨⟨Z940,Z4995,Z940,Z940⟩,⟨(R u4 Z1837 4),(R Z7433 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2757 53),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,(R Z5010 u126 126),Z956,Z956⟩,⟨(R u68 Z1854 68),(R Z7452 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z174 68),(R Z4196 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,Z6453,Z1128,Z1128⟩,⟨(R u111 Z2018 111),(R Z7696 u64 64),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4740 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1310 u58 58),Z6942,(R Z1310 u58 58),(R Z1310 u58 58)⟩,(R Z2267 u60 60),Z3465⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4824 u14 14) u78 78) u126 126),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1571,Z7176,Z1571,Z1571⟩,Z2497,Z3686⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z5221 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z7485 u64 64),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u117 Z2834 117)⟩,⟨⟨(R Z250 u14 14),(R Z4286 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1160,Z6721,Z1160,Z1160⟩,⟨Z2053,(R Z7762 u64 64),Z2053,Z2053⟩,(R u111 Z3257 111)⟩,⟨⟨Z517,(R (R Z4761 u14 14) u78 78),Z517,Z517⟩,⟨(R u32 Z1400 32),Z7005,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2365,Z3506⟩,⟨⟨(R u111 Z746 111),(R (R (R Z4857 u14 14) u78 78) u126 126),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 Z1618 32),(R Z7237 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2645,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4022 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5457 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,(R Z7577 u64 64),Z1961,Z1961⟩,Z2897⟩,⟨⟨Z328,(R Z4490 u114 114),Z328,Z328⟩,⟨Z1182,Z6823,Z1182,Z1182⟩,⟨Z2082,Z7797,Z2082,Z2082⟩,Z3352⟩,⟨⟨(R u4 Z560 4),(R (R Z4783 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,(R Z7067 u64 64),Z1500,Z1500⟩,(R u111 (R u109 Z2440 109) 111),Z3579⟩,⟨⟨(R Z806 u78 78),(R (R Z4884 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1738,(R Z7282 u64 64),Z1738,Z1738⟩,(R Z2692 u60 60),Z3789⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4046 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,(R (R Z5781 u106 106) u126 126),Z1103,Z1103⟩,⟨Z1981,(R Z7651 u64 64),Z1981,Z1981⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z361 68),Z4670,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1221,Z6908,Z1221,Z1221⟩,⟨(R Z2214 u47 47),(R Z7839 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3413⟩,⟨⟨(R Z620 u14 14),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1554 32),Z7128,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2479 u47 47) u64 64),Z3637⟩,⟨⟨Z888,Z4936,Z888,Z888⟩,⟨Z1816,(R Z7387 u64 64),Z1816,Z1816⟩,(R u117 Z2737 117),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u91 91),(R Z5049 u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),Z7456,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u1 Z181 1),(R Z4214 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1134,Z6533,Z1134,Z1134⟩,⟨(R u111 Z2023 111),Z7706,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4745 u14 14) u78 78) u114 114),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1349,Z6960,Z1349,Z1349⟩,(R u124 Z2278 124),Z3471⟩,⟨⟨Z732,(R (R Z4840 u14 14) u78 78),Z732,Z732⟩,⟨Z1594,(R Z7187 u64 64),Z1594,Z1594⟩,(R u57 (R u53 Z2518 53) 57),Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3996 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z5266 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z7502,Z1937,Z1937⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z275 u78 78),(R (R Z4306 u90 90) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1165,Z6742,Z1165,Z1165⟩,⟨Z2059,Z7769,Z2059,Z2059⟩,(R u124 Z3307 124)⟩,⟨⟨Z526,(R (R (R Z4768 u14 14) u78 78) u90 90),Z526,Z526⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z7015 u64 64),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,(R (R (R Z2400 u78 78) u106 106) u126 126),Z3540⟩,⟨⟨(R u111 Z750 111),(R (R (R (R Z4862 u14 14) u78 78) u106 106) u114 114),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R (R u32 Z1629 32) u64 64),Z7248,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R (R Z2661 u113 113) u123 123),Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5476 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,Z7582,Z1965,Z1965⟩,Z2904⟩,⟨⟨Z333,Z4526,Z333,Z333⟩,⟨(R u32 Z1187 32),(R Z6855 u64 64),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2145,(R Z7807 u64 64),Z2145,Z2145⟩,Z3359⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4788 u14 14) u78 78) u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,Z7072,Z1505,Z1505⟩,(R u111 Z2444 111),Z3591⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4889 u14 14) u78 78) u114 114),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1764 u106 106) u114 114),Z7298,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,(R u124 Z2701 124),Z3795⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4114 u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1110,Z5989,Z1110,Z1110⟩,⟨(R Z2001 u47 47),Z7658,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z371 68),(R Z4690 u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1232 u96 96),(R Z6916 u64 64),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2224,(R Z7851 u64 64),Z2224,Z2224⟩,Z3420⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4808 u14 14) u78 78) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1558 32),(R Z7136 u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u111 Z2484 111),Z3644⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z4954 u91 91),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u4 Z1825 4),Z7401,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2745 117),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3976 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5141,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z7464,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z202 65),Z4234,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1143,Z6549,Z1143,Z1143⟩,⟨Z2033,(R Z7740 u64 64),Z2033,Z2033⟩,Z3211⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4750 u14 14) u78 78),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1362,Z6973,Z1362,Z1362⟩,(R u111 (R u109 Z2323 109) 111),Z3489⟩,⟨⟨Z737,(R (R Z4845 u14 14) u78 78),Z737,Z737⟩,⟨(R (R Z1601 u91 91) u96 96),Z7195,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R Z2581 u58 58),Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4008 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5276 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,Z7513,Z1945,Z1945⟩,Z2859⟩,⟨⟨Z281,(R Z4350 u91 91),Z281,Z281⟩,⟨Z1174,Z6767,Z1174,Z1174⟩,⟨Z2070,Z7777,Z2070,Z2070⟩,Z3321⟩,⟨⟨(R Z544 u91 91),(R (R Z4773 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1476,(R Z7026 u64 64),Z1476,Z1476⟩,(R u111 (R u109 Z2431 109) 111),Z3564⟩,⟨⟨(R u32 Z764 32),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u65 Z1689 65),Z7259,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2669,Z3762⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4033 u14 14) u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1082,(R (R Z5508 u91 91) u126 126),Z1082,Z1082⟩,⟨Z1970,Z7595,Z1970,Z1970⟩,Z2908⟩,⟨⟨(R u4 Z340 4),Z4550,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1195,(R Z6868 u64 64),Z1195,Z1195⟩,⟨Z2154,(R Z7817 u64 64),Z2154,Z2154⟩,Z3376⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z4793 u14 14) u78 78) u90 90) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1513 32),Z7084,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2454,Z3614⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4896 u14 14) u78 78) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z7321,Z1787,Z1787⟩,(R u53 Z2721 53),Z3801⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4146,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1117,Z6193,Z1117,Z1117⟩,⟨Z2007,Z7671,Z2007,Z2007⟩,(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨(R u68 Z378 68),(R Z4714 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z6925,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2243,Z3427⟩,⟨⟨Z708,(R (R Z4814 u14 14) u78 78),Z708,Z708⟩,⟨(R u32 Z1562 32),Z7146,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u111 Z2488 111),Z3651⟩,⟨⟨Z928,(R Z4965 u91 91),Z928,Z928⟩,⟨(R u4 Z1833 4),Z7427,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2754 53),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3984 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z5210 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z7475,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z212 65),(R (R Z4254 u90 90) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1155,(R Z6567 u64 64),Z1155,Z1155⟩,⟨Z2038,Z7750,Z2038,Z2038⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z505,(R (R Z4754 u14 14) u78 78),Z505,Z505⟩,⟨Z1394,(R Z6991 u64 64),Z1394,Z1394⟩,Z2348,Z3500⟩,⟨⟨(R u111 Z741 111),(R (R Z4850 u14 14) u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u32 Z1611 32),(R Z7201 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2623,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4013 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5380 u90 90) u106 106) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,(R Z7530 u64 64),Z1954,Z1954⟩,(R Z2883 u64 64)⟩,⟨⟨Z303,Z4418,Z303,Z303⟩,⟨Z1178,(R Z6792 u64 64),Z1178,Z1178⟩,⟨Z2078,(R Z7786 u64 64),Z2078,Z2078⟩,Z3337⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1496 u89 89) u125 125),Z7038,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u111 Z2435 111),Z3572⟩,⟨⟨(R Z780 u14 14),(R (R Z4872 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1729,Z7266,Z1729,Z1729⟩,Z2679,Z3780⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4042 u14 14) u78 78) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1097,Z5733,Z1097,Z1097⟩,⟨Z1974,Z7606,Z1974,Z1974⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z347 4),(R Z4574 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1205,(R Z6900 u64 64),Z1205,Z1205⟩,⟨Z2198,(R Z7829 u64 64),Z2198,Z2198⟩,Z3385⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4798 u14 14) u78 78) u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z7112,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,Z2472,Z3620⟩,⟨⟨Z879,(R (R (R Z4903 u14 14) u78 78) u126 126),Z879,Z879⟩,⟨Z1808,Z7366,Z1808,Z1808⟩,(R u53 Z2729 53),Z3826⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4174,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,Z6377,Z1124,Z1124⟩,⟨(R u111 Z2011 111),(R Z7681 u64 64),(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1299,Z6936,Z1299,Z1299⟩,Z2253,Z3443⟩,⟨⟨Z716,(R (R Z4819 u14 14) u78 78),Z716,Z716⟩,⟨Z1566,(R Z7166 u64 64),Z1566,Z1566⟩,Z2493,Z3680⟩,⟨⟨Z941,(R Z4996 u114 114),Z941,Z941⟩,⟨(R u4 Z1838 4),Z7434,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2758 53),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u91 91),Z5025,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),Z7453,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2763 53)⟩,⟨⟨Z175,Z4198,Z175,Z175⟩,⟨Z1129,(R Z6489 u64 64),Z1129,Z1129⟩,⟨(R u111 Z2020 111),Z7699,(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4741 u14 14) u78 78) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1311 u58 58),(R Z6945 u64 64),(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R Z2268 u60 60),Z3467⟩,⟨⟨(R Z729 u47 47),(R (R Z4825 u14 14) u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1572,Z7179,Z1572,Z1572⟩,Z2498,Z3690⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z5234,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R Z7488 u64 64),Z1924,Z1924⟩,(R u117 Z2835 117)⟩,⟨⟨Z251,(R (R Z4290 u90 90) u114 114),Z251,Z251⟩,⟨Z1161,Z6725,Z1161,Z1161⟩,⟨Z2055,Z7764,Z2055,Z2055⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z518,(R (R Z4764 u14 14) u78 78),Z518,Z518⟩,⟨(R u32 Z1405 32),Z7007,(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R (R Z2370 u14 14) u45 45),Z3530⟩,⟨⟨(R u111 Z747 111),(R (R Z4858 u14 14) u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 Z1620 32),Z7238,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2649,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4023 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5460 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,Z7578,Z1962,Z1962⟩,Z2899⟩,⟨⟨Z329,Z4498,Z329,Z329⟩,⟨Z1183,(R Z6828 u64 64),Z1183,Z1183⟩,⟨(R u57 Z2086 57),Z7799,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z4784 u14 14) u78 78) u90 90) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1501 32),Z7068,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u111 (R u109 Z2441 109) 111),Z3585⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4885 u14 14) u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1760 u106 106),(R Z7289 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u124 Z2697 124),Z3792⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4047 u14 14) u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1104,(R (R Z5788 u106 106) u126 126),Z1104,Z1104⟩,⟨Z1984,Z7654,Z1984,Z1984⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z365 68),(R Z4674 u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1224,Z6909,Z1224,Z1224⟩,⟨(R Z2215 u47 47),(R Z7842 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3415⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z4804 u14 14) u78 78) u91 91),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u32 Z1555 32),Z7129,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u111 Z2481 111),Z3639⟩,⟨⟨(R Z911 u90 90),(R Z4940 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1817,(R Z7394 u64 64),Z1817,Z1817⟩,(R u117 Z2740 117),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),Z5053,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),Z7457,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2806⟩,⟨⟨(R u1 Z182 1),Z4218,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1135,Z6537,Z1135,Z1135⟩,⟨Z2026,(R Z7717 u64 64),Z2026,Z2026⟩,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z464,(R (R Z4746 u14 14) u78 78),Z464,Z464⟩,⟨Z1353,Z6962,Z1353,Z1353⟩,(R u124 Z2285 124),Z3472⟩,⟨⟨Z733,(R (R Z4842 u14 14) u78 78),Z733,Z733⟩,⟨Z1595,Z7190,Z1595,Z1595⟩,(R u57 (R u53 Z2524 53) 57),Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4002 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z5271 u106 106) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,Z7506,Z1939,Z1939⟩,(R u117 Z2845 117)⟩,⟨⟨(R Z276 u78 78),(R Z4322 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1167,(R Z6747 u64 64),Z1167,Z1167⟩,⟨Z2064,Z7771,Z2064,Z2064⟩,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4769 u14 14) u78 78) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1469,Z7016,Z1469,Z1469⟩,(R u111 (R u109 Z2428 109) 111),Z3547⟩,⟨⟨(R u111 Z751 111),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R (R u32 Z1630 32) u64 64),Z7253,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R (R Z2665 u113 113) u123 123),Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4029 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5477 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,Z7586,Z1966,Z1966⟩,Z2905⟩,⟨⟨Z334,(R Z4530 u114 114),Z334,Z334⟩,⟨Z1189,Z6856,Z1189,Z1189⟩,⟨Z2147,Z7808,Z2147,Z2147⟩,Z3372⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z4789 u14 14) u78 78) u90 90) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1507,Z7077,Z1507,Z1507⟩,(R u111 Z2446 111),Z3593⟩,⟨⟨Z811,(R (R (R (R Z4892 u14 14) u78 78) u114 114) u126 126),Z811,Z811⟩,⟨Z1765,Z7300,Z1765,Z1765⟩,(R u124 Z2709 124),Z3797⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4122,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,Z6061,Z1114,Z1114⟩,⟨(R Z2002 u47 47),(R Z7659 u64 64),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z372 68),(R Z4692 u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1233 u96 96),Z6917,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u111 Z2233 111),Z3422⟩,⟨⟨Z705,(R (R (R Z4809 u14 14) u78 78) u91 91),Z705,Z705⟩,⟨(R u32 Z1559 32),Z7140,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u111 Z2485 111),Z3645⟩,⟨⟨Z917,(R Z4957 u91 91),Z917,Z917⟩,⟨(R u4 Z1827 4),Z7412,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2751 117),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3978 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z5155 u106 106) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R Z7467 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z206 65),Z4238,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,Z6553,Z1146,Z1146⟩,⟨Z2034,Z7743,Z2034,Z2034⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4751 u14 14) u78 78),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1363,Z6978,Z1363,Z1363⟩,(R u111 (R u109 Z2325 109) 111),Z3493⟩,⟨⟨(R u111 Z738 111),(R (R (R Z4847 u14 14) u78 78) u126 126),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R (R Z1602 u91 91) u96 96),Z7196,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R Z2582 u58 58),Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5312 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1949,Z7514,Z1949,Z1949⟩,Z2878⟩,⟨⟨Z290,(R (R Z4362 u91 91) u126 126),Z290,Z290⟩,⟨Z1175,(R Z6778 u64 64),Z1175,Z1175⟩,⟨Z2073,Z7778,Z2073,Z2073⟩,Z3323⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4774 u14 14) u78 78) u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1481,(R Z7030 u64 64),Z1481,Z1481⟩,(R u111 Z2432 111),Z3566⟩,⟨⟨(R u32 Z766 32),(R (R Z4869 u14 14) u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1698 65),Z7260,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2670,Z3763⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4034 u14 14) u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1084,(R Z5661 u126 126),Z1084,Z1084⟩,⟨Z1971,(R Z7596 u64 64),Z1971,Z1971⟩,Z2909⟩,⟨⟨(R u4 Z341 4),(R (R Z4566 u106 106) u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),(R Z6873 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2157 u58 58),Z7819,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3380⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4794 u14 14) u78 78) u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1515 32),Z7086,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2465,Z3615⟩,⟨⟨(R u65 Z843 65),(R (R Z4897 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z7334,Z1788,Z1788⟩,(R u53 Z2722 53),Z3803⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4150 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1118,Z6253,Z1118,Z1118⟩,⟨(R u111 Z2008 111),(R Z7672 u64 64),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u124 (R u122 Z3093 122) 124)⟩,⟨⟨(R u68 Z379 68),Z4718,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),Z6928,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2244,Z3428⟩,⟨⟨Z710,(R (R Z4815 u14 14) u78 78),Z710,Z710⟩,⟨(R u32 Z1563 32),Z7148,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u111 Z2489 111),Z3671⟩,⟨⟨Z935,Z4978,Z935,Z935⟩,⟨(R u4 Z1834 4),Z7428,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2755 53),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3985 u14 14) u78 78) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z5215 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z7478 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z213 65),(R Z4258 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1156,Z6581,Z1156,Z1156⟩,⟨Z2044,(R Z7753 u64 64),Z2044,Z2044⟩,(R Z3237 u47 47)⟩,⟨⟨Z512,(R (R Z4756 u14 14) u78 78),Z512,Z512⟩,⟨(R u32 Z1395 32),(R Z7000 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2359,Z3501⟩,⟨⟨Z743,(R (R Z4852 u14 14) u78 78),Z743,Z743⟩,⟨(R u32 Z1612 32),Z7217,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2634,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4014 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5406 u90 90) u114 114) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1955,Z7533,Z1955,Z1955⟩,Z2892⟩,⟨⟨Z304,Z4470,Z304,Z304⟩,⟨Z1179,Z6800,Z1179,Z1179⟩,⟨Z2079,Z7787,Z2079,Z2079⟩,Z3339⟩,⟨⟨(R u4 Z554 4),(R (R Z4779 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1497 u125 125),Z7042,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u111 Z2437 111),Z3574⟩,⟨⟨Z791,(R (R (R Z4874 u14 14) u78 78) u126 126),Z791,Z791⟩,⟨Z1734,Z7274,Z1734,Z1734⟩,Z2689,Z3782⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4043 u14 14) u78 78) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1098,(R Z5745 u126 126),Z1098,Z1098⟩,⟨Z1975,Z7637,Z1975,Z1975⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4582 u106 106) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1212,Z6901,Z1212,Z1212⟩,⟨Z2209,(R Z7832 u64 64),Z2209,Z2209⟩,Z3386⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z7117 u64 64),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,(R (R Z2475 u47 47) u64 64),Z3632⟩,⟨⟨Z882,(R Z4921 u90 90),Z882,Z882⟩,⟨Z1813,(R Z7369 u64 64),Z1813,Z1813⟩,(R u53 Z2732 53),Z3827⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4182 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,Z6379,Z1125,Z1125⟩,⟨(R u111 Z2012 111),(R Z7684 u64 64),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1300,Z6937,Z1300,Z1300⟩,Z2255,Z3445⟩,⟨⟨Z717,(R (R (R Z4820 u14 14) u78 78) u114 114),Z717,Z717⟩,⟨Z1567,(R Z7169 u64 64),Z1567,Z1567⟩,Z2494,Z3682⟩,⟨⟨Z942,(R Z5000 u126 126),Z942,Z942⟩,⟨(R u68 Z1848 68),Z7438,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2759 53),Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25987 ok25987)
