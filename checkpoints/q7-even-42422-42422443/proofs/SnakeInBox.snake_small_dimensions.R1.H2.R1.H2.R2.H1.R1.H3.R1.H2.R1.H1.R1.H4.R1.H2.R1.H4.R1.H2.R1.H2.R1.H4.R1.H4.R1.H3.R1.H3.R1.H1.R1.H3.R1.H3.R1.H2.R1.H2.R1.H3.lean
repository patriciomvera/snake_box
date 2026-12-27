import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s31166 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457383) (lf 90119) (lf 90119)) (node (lf 15369281699) (lf 6443188252) (lf 15369281699) (lf 15369281699)) (node (lf 7047028807) (lf 1144039658134208602) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 7674584201973245181964) (lf 8389501029) (lf 8389501029))) (node (node (lf 5033385995) (lf 1144001175697211422) (lf 5033385995) (lf 5033385995)) (node (lf 95119232770189) (lf 1035914782559698974) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 1022424877485293588) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 1153006176934510612) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 1135019265209892940) (lf 1204243) (lf 1204243)) (node (lf 12617973908) (lf 1116988373153300526) (lf 12617973908) (lf 12617973908)) (node (lf 1108004270018969750) (lf 1130517866685792292) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089087) (lf 936845490254381104) (lf 2089087) (lf 2089087))) (node (node (lf 837756402512576650) (lf 1116979577059786780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244527) (lf 1144039658134208576) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876195) (lf 1022431477910601798) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 8117504242315940200504) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 7600833264370896437278) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 9372081023002843512934) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 7969840193544191967244) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136196747268) (lf 1144008872278605868) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 94564040310828) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 1022431474689376278) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800663) (lf 1153040261795479572) (lf 8523800663) (lf 8523800663))) (node (node (lf 1243008891927830532) (lf 1144031962157006934) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 135252279607446) (lf 1144016568389730362) (lf 135252279607446) (lf 135252279607446)) (node (lf 16711884953) (lf 140754334040102) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 140750106132540) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606868) (lf 927837185984806940) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325167) (lf 1144026463994593356) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 1022438076188426328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 1153040265150922822) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 837756398552432670) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688581) (lf 1022420478901846028) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 1153042460281896972) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723245044522893318) (lf 102263641604154) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015105872015) (lf 1035922479141044268) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 124805576917028) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164312) (lf 1153024868766679062) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14429708439) (lf 138547391594592) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 1135009369000984634) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406604316) (lf 1022424879901212728) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3260687) (lf 1153018272636338212) (lf 3260687) (lf 3260687))) (node (node (lf 88521357615247) (lf 112155286831132) (lf 88521357615247) (lf 88521357615247)) (node (lf 13356277955) (lf 9371909873022863589454) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 6789068428839538032652) (lf 15638257893) (lf 15638257893)) (lf 3375437))) (node (node (node (lf 1646727) (lf 783713205506916382) (lf 1646727) (lf 1646727)) (node (lf 11745452171) (lf 927828390697353246) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 124805308334094) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153052362330144976) (lf 6936768483318561112078) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 3288473615) (lf 125353251864640) (lf 3288473615) (lf 3288473615)) (node (lf 11215908654132681342992) (lf 95663954591790) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 138002669240400) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 1153024869035114522) (lf 1040507) (lf 1040507))) (node (node (lf 12416458905) (lf 1135043454465704056) (lf 12416458905) (lf 12416458905)) (node (lf 35738222026797) (lf 113255738097728) (lf 35738222026797) (lf 35738222026797)) (node (lf 8523571279) (lf 140752723607612) (lf 8523571279) (lf 8523571279)) (node (lf 3244315) (lf 7674692308155511570480) (lf 3244315) (lf 3244315))) (node (node (lf 10805821592) (lf 1117004865827602460) (lf 10805821592) (lf 10805821592)) (node (lf 56630687899719) (lf 1144031961552732246) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133264657432618) (lf 1153003977374351372) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 8412490009117514285188) (lf 138546787336220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 1144052852273938522) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 6789194529629104635916) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 837764097751072812) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 9371972897029367824414) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405532684431) (lf 1022431474555158548) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023635) (lf 936836693356052500) (lf 2023635) (lf 2023635))) (node (node (lf 3422740499) (lf 113258758094926) (lf 3422740499) (lf 3422740499)) (node (lf 12819308695) (lf 1116988373153349678) (lf 12819308695) (lf 12819308695)) (node (lf 66526963769369) (lf 140752723410980) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099734106302) (lf 140749300826160) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 102264984453258) (lf 94562295316508) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823350956079) (lf 927853679464792140) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731139018789) (lf 1022438074980466758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 8117423179721670639676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 9297933719155262193694) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1022398488668962828) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 7969849200743446724620) (lf 8523735119) (lf 8523735119))) (node (node (lf 112711552868493) (lf 927837189676056622) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 1144008871808335916) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 1044959918186889238) (lf 114912858316945) (lf 114912858316945)) (node (lf 16712130775) (lf 792721505414152214) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 125353386082394) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 927843783860142138) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 1022424879364341808) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 140750643003460) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1026916379263352860) (lf 1302559) (lf 1302559)) (node (lf 35738356260921) (lf 1135019264605683788) (lf 35738356260921) (lf 35738356260921)) (node (lf 128108608413863) (lf 1044959922884509788) (lf 128108608413863) (lf 128108608413863)) (lf 3408193))) (node (node (node (lf 1368199) (lf 95666571690012) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 9371783745845017919518) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 1022425976460066828) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248936145) (lf 1153003977508569102) (lf 17248936145) (lf 17248936145))) (node (node (lf 113810124972175) (lf 1026922978548154426) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781442908838841073806) (lf 1116987273641721900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832787653) (lf 101165807984696) (lf 14832787653) (lf 14832787653)) (node (lf 141303956299961) (lf 792721505682587674) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3825410071) (lf 1117018060839911524) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 1116994970223116346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510305359) (lf 140752723574840) (lf 6510305359) (lf 6510305359)) (node (lf 3195157) (lf 6789194543922755797030) (lf 3195157) (lf 3195157))) (node (node (lf 105014166282383) (lf 6442975260) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161633475) (lf 1026933971449806926) (lf 14161633475) (lf 14161633475)) (node (lf 136904835915945) (lf 8117234002149041668108) (lf 136904835915945) (lf 136904835915945)) (lf 3211601))) (node (node (node (lf 1646725) (lf 86870478815262) (lf 1646725) (lf 1646725)) (node (lf 1417261) (lf 9371873817837565493278) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1022424877082640398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153052362061512880) (lf 8117414147233648443406) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 5436219409) (lf 136348368306240) (lf 5436219409) (lf 5436219409)) (node (lf 11879702697) (lf 9371864819434403758126) (lf 11879702697) (lf 11879702697)) (node (lf 5839052823) (lf 138003474546780) (lf 5839052823) (lf 5839052823)) (node (lf 2089211) (lf 8117540254620284813338) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 1144050653854679160) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 117654187327552) (lf 68723570860077) (lf 68723570860077)) (node (lf 5839118367) (lf 1130517868430622782) (lf 5839118367) (lf 5839118367)) (node (lf 3522845) (lf 1153025970023153712) (lf 3522845) (lf 3522845))) (node (node (lf 2617548835) (lf 113255738097692) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 1144031961552781398) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941707) (lf 8117261023746805940236) (lf 1941707) (lf 1941707)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 138546787385372) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 1144040757645852768) (lf 14027399367) (lf 14027399367)) (node (lf 1941709) (lf 1153018271025725452) (lf 1941709) (lf 1941709))) (node (node (lf 11476885643) (lf 927836090164428844) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 9372080983420424912926) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416656526) (lf 1044959918052671508) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 137455464104146) (lf 8117360107336654782484) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 14161191059) (lf 1117005966212005966) (lf 14161191059) (lf 14161191059)) (node (lf 16577405079) (lf 9372062977818008420398) (lf 16577405079) (lf 16577405079)) (node (lf 12691900403601495359512) (lf 1130506871703568422) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304359002361) (lf 990893083829436472) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 51129237069845) (lf 94564040146972) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823216607263) (lf 963882476886474828) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108474179749) (lf 1022435876628267088) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211577) (lf 1153035866433257532) (lf 3211577) (lf 3211577)))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 7046766629) (lf 783713202621235230) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 1022401787203895308) (lf 13893214411) (lf 13893214411)) (node (lf 2089199) (lf 1153029266142167052) (lf 2089199) (lf 2089199))) (node (node (lf 918828891447050372) (lf 95666437881902) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122137102) (lf 7896134299634698403884) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432081) (lf 1022424877887946778) (lf 14027432081) (lf 14027432081)) (node (lf 2089207) (lf 972865490509299734) (lf 2089207) (lf 2089207))) (node (node (lf 10256777031044749778950) (lf 138547391594586) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11511308769138242289688) (lf 963872581281824826) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725718605901) (lf 1022435874480783408) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178765) (lf 1044949473497514064) (lf 3178765) (lf 3178765))) (node (node (lf 34636696870927) (lf 1144009971319816220) (lf 34636696870927) (lf 34636696870927)) (node (lf 11806208975238779568176) (lf 9372062994310682837068) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9076870067985174806694) (lf 140754334580840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567))) (node (node (node (lf 598023) (lf 9060433948) (lf 598023) (lf 598023)) (node (lf 3959791659) (lf 86867861569566) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 1022438071088152588) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906709713) (lf 846764700405825550) (lf 15906709713) (lf 15906709713))) (node (node (lf 113811198828687) (lf 1135009369739460666) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 9371972904725949218860) (lf 1450033) (lf 1450033)) (node (lf 14832836757) (lf 138001327063100) (lf 14832836757) (lf 14832836757)) (node (lf 141303956185273) (lf 936836693758705690) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5973155865) (lf 1144039658604183652) (lf 5973155865) (lf 5973155865)) (node (lf 103916399583387) (lf 9371972912422530613306) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523620439) (lf 1130512370738184252) (lf 8523620439) (lf 8523620439)) (node (lf 3162391) (lf 8560118003799113007142) (lf 3162391) (lf 3162391))) (node (node (lf 105014031999119) (lf 138546787123228) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940561512800755716) (lf 9371972923417646891086) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16712016041) (lf 6051207673089068548108) (lf 16712016041) (lf 16712016041)) (lf 3178841))) (node (node (node (lf 1384601) (lf 86870344810526) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 9298122870339612098590) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 1022438071222370318) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 1153040261392826382) (lf 958563) (lf 958563))) (node (node (lf 14026940559) (lf 139646903238720) (lf 14026940559) (lf 14026940559)) (node (lf 797232803100295312) (lf 8486430111093989425198) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441649815) (lf 17181925536) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347516) (lf 140748495519780) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738724379) (lf 1144052852877934716) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311901) (lf 6443188288) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321753) (lf 1022425980218163268) (lf 6510321753) (lf 6510321753)) (node (lf 3309861) (lf 1153035865627951152) (lf 3309861) (lf 3309861))) (node (node (lf 1017906985415508131) (lf 1117005965339246620) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8486430125394151096454) (lf 9298276023513268551766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 846764700271607820) (lf 1958091) (lf 1958091)) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 1144040757645852700) (lf 15503532199) (lf 15503532199)) (node (lf 14564270277) (lf 9371981942711529554020) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 8560117989505461846028) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217805837) (lf 1026915281966759980) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 837764095133827116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 137999447932950) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523817079) (lf 8117423157731438084116) (lf 8523817079) (lf 8523817079))) (node (node (lf 945840594210685075) (lf 117656804606038) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16577257623) (lf 102261024358458) (lf 16577257623) (lf 16577257623)) (node (lf 14564384921) (lf 1022435873809694758) (lf 14564384921) (lf 14564384921)) (node (lf 141304291885304) (lf 936852087324147772) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 33537050976269) (lf 1144008871808172060) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911243935) (lf 9371909871923351961676) (lf 105015911243935) (lf 105015911243935)) (node (lf 1044961022799544484) (lf 1044959922079203408) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3326265) (lf 8560280146579838173246) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 11342766245) (lf 837756396404949022) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 792710506875322380) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 1153035863212032012) (lf 16040911055) (lf 16040911055))) (node (node (lf 81604190059559036492267526) (lf 1135002772535476270) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221927) (lf 9150548925446248644652) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761491) (lf 1022435873004388378) (lf 1761491) (lf 1761491)) (node (lf 2039929) (lf 6936768487716607623190) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 125353386082400) (lf 14429659287) (lf 14429659287)) (node (lf 2039993) (lf 102261024571450) (lf 2039993) (lf 2039993)) (node (lf 53332555702301) (lf 1044959919931719728) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326221) (lf 140751985180760) (lf 3326221) (lf 3326221))) (node (node (lf 2080563215) (lf 102260621656092) (lf 2080563215) (lf 2080563215)) (node (lf 1597507) (lf 8412679181188222074958) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 5534689831825006821388) (lf 57731273498665) (lf 57731273498665)) (lf 3211591))) (node (node (node (lf 79791760605869320014184452) (lf 138547391594524) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 918821191442595870) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 140754333827084) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248886993) (lf 1044923084010487822) (lf 17248886993) (lf 17248886993))) (node (node (lf 7600842271574581174406) (lf 8926216256) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 35737416622097) (lf 7896044228741662457902) (lf 35737416622097) (lf 35737416622097)) (node (lf 120960776290452) (lf 138001863934020) (lf 120960776290452) (lf 120960776290452)) (node (lf 1153058410315186360) (lf 8117360110635189665818) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14563877015) (lf 1135033558861054054) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 963882476215304256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523620383) (lf 1130522266342981692) (lf 8523620383) (lf 8523620383)) (node (lf 3293463) (lf 1153042462026727462) (lf 3293463) (lf 3293463))) (node (node (lf 855771900802154638) (lf 112156226453532) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15369576645) (lf 117654187360342) (lf 15369576645) (lf 15369576645)) (node (lf 892971) (lf 7674521151578461880332) (lf 892971) (lf 892971)) (lf 3342681))) (node (node (node (lf 1138699) (lf 1026907585385365534) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1035914782559649822) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465167) (lf 124805308383252) (lf 5436465167) (lf 5436465167)) (node (lf 974947) (lf 8117243013746342936596) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 112159112298572) (lf 11879587985) (lf 11879587985)) (node (lf 12685090965) (lf 9150548926545760272430) (lf 12685090965) (lf 12685090965)) (node (lf 1108004270019068102) (lf 1022420480512458788) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224522429) (lf 140748629737510) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85231410240267290920763402) (lf 86867458637852) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139100906021037) (lf 136347495694400) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401323098192) (lf 1022438074846249028) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227943) (lf 1153042462697816112) (lf 3227943) (lf 3227943))) (node (node (lf 10773348921001831055364) (lf 117654187327516) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 126450683084890) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 990879888347725836) (lf 2056395) (lf 2056395)) (lf 3506533))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 11611218085) (lf 125351037190172) (lf 11611218085) (lf 11611218085)) (node (lf 5436416069) (lf 1117019159478976602) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 8560027917512914272268) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 1144001175831429150) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 1116979577060327454) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 1130511268542185492) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 792721505279934484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 1144026464464650316) (lf 1543675923) (lf 1543675923)) (node (lf 12349374612) (lf 1144009971320176686) (lf 12349374612) (lf 12349374612)) (node (lf 1108003719927611542) (lf 1022438072698765348) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902529086) (lf 972874287273410608) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86871821664394) (lf 1144001175226662940) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244511) (lf 1144040757645852736) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892579) (lf 1130517868967493702) (lf 1892579) (lf 1892579)) (node (lf 3506477) (lf 1153035866164822072) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 7895981169550786134046) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 9372081032898448162936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735143) (lf 8117414146134136815628) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017453136398098436) (lf 837765197128482862) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637904994343) (lf 94564442964012) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396644407632368042000) (lf 1130517865746268182) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986798679) (lf 1153042460818767892) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268876947) (lf 8926265434) (lf 10268876947) (lf 10268876947)) (node (lf 135252682260630) (lf 7896125300132025040954) (lf 135252682260630) (lf 135252682260630)) (node (lf 1117012018962432152) (lf 1022418282294476848) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3383707) (lf 990896382364319806) (lf 3383707) (lf 3383707))) (node (node (lf 10478164998020038606860) (lf 963865983540641820) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325151) (lf 1026932871938179148) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 1044959922616074328) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522875) (lf 1153042464845299792) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 8412553054010376405022) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688525) (lf 1130506869958737932) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248936169) (lf 1153049057351761932) (lf 17248936169) (lf 17248936169))) (node (node (lf 87420906365067) (lf 918836587491065914) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458745999) (lf 1116987273641672748) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832836819) (lf 137999716450340) (lf 14832836819) (lf 14832836819)) (node (lf 13872496543863466164280) (lf 1153030366324899862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7895918115861830975622) (lf 139646903238752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638710399003) (lf 1144016568389943354) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 1022431476971077688) (lf 16980353229) (lf 16980353229)) (node (lf 3293455) (lf 7674692301558441803812) (lf 3293455) (lf 3293455))) (node (node (lf 105014166282395) (lf 113254932676636) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624713411) (lf 113256140849230) (lf 13624713411) (lf 13624713411)) (node (lf 16712016103) (lf 7010429357724455305228) (lf 16712016103) (lf 16712016103)) (lf 3490125))) (node (node (node (lf 1187973) (lf 783713205641134110) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 927828391100006430) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 1022408384407977998) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362330144944) (lf 8117360104038119899150) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 5435957263) (lf 125353386082368) (lf 5435957263) (lf 5435957263)) (node (lf 11215908654132681310224) (lf 1144009971319963694) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5973401671) (lf 124809066578008) (lf 5973401671) (lf 5973401671)) (node (lf 1007707) (lf 8117423161029972967450) (lf 1007707) (lf 1007707))) (node (node (lf 14563942553) (lf 1135043454599921784) (lf 14563942553) (lf 14563942553)) (node (lf 35738222026781) (lf 113256140750912) (lf 35738222026781) (lf 35738222026781)) (node (lf 6107553823) (lf 140754334220348) (lf 6107553823) (lf 6107553823)) (node (lf 3277083) (lf 7969840213335401267248) (lf 3277083) (lf 3277083))) (node (node (lf 10805821584) (lf 1135019264605519900) (lf 10805821584) (lf 10805821584)) (node (lf 56630687948871) (lf 1035945568885276758) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958125) (lf 720660612170072076) (lf 1958125) (lf 1958125)) (lf 3195229)))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 139646433181724) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1117018059967332448) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 6936768482219049484300) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 94566925991980) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 9298194927933650157598) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416656582) (lf 1130517865612050452) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056419) (lf 972865490375082004) (lf 2056419) (lf 2056419))) (node (node (lf 5570224147) (lf 113258623926350) (lf 5570224147) (lf 5570224147)) (node (lf 16577454265) (lf 1144009971320225838) (lf 16577454265) (lf 16577454265)) (node (lf 12691900407449987498056) (lf 140754334023716) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153061709118619838) (lf 846777895753318456) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 837756402512576650) (lf 918828887084204060) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956063) (lf 927853679867445324) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678076773038304280644) (lf 1044959921408114758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178801) (lf 1153025970828460092) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 9371720695450234617886) (lf 7046766631) (lf 7046766631)) (node (lf 5302214723) (lf 1130484879725854732) (lf 5302214723) (lf 5302214723)) (node (lf 8523735087) (lf 8117423153333391573004) (lf 8523735087) (lf 8523735087))) (node (node (lf 774698310208405636) (lf 963865986695086126) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 7896125292435443646508) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027448521) (lf 140754333909014) (lf 14027448521) (lf 14027448521)) (node (lf 2040055) (lf 828750302433181718) (lf 2040055) (lf 2040055))) (node (node (lf 10256524826167014998022) (lf 126452897726554) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1405158271937216536) (lf 8486430117691059191866) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 53332555817037) (lf 1022425978875985968) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260681) (lf 990900780410830918) (lf 3260681) (lf 3260681))) (node (node (lf 17044242358287) (lf 1035923578652311580) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738356260913) (lf 1144026463994642508) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407143297191) (lf 140752723869788) (lf 131407143297191) (lf 131407143297191)) (lf 3440961))) (node (node (node (lf 1630343) (lf 102263507337244) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 927828389891932190) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 1022431474018287628) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248936113) (lf 720660612304289806) (lf 17248936113) (lf 17248936113))) (node (node (lf 96217938911371) (lf 1026922978682372154) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 1135001672419639340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832787605) (lf 124806919094328) (lf 14832787605) (lf 14832787605)) (node (lf 136905775456473) (lf 828750302701617178) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893719) (lf 1135032459349426276) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 1135009369001033786) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523620443) (lf 140754334187576) (lf 8523620443) (lf 8523620443)) (node (lf 3227925) (lf 6936768496512700645414) (lf 3227925) (lf 3227925))) (node (node (lf 87421577519247) (lf 125351036977180) (lf 87421577519247) (lf 87421577519247)) (node (lf 8338874188302428700867) (lf 1117005965339394126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712016101) (lf 8559955859918876213260) (lf 16712016101) (lf 16712016101)) (lf 3244369))) (node (node (node (lf 1253521) (lf 927828393717252126) (lf 1253521) (lf 1253521)) (node (lf 33538393350181) (lf 963857187716382750) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707800064226900869260) (lf 1022425976594284558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153051262549885104) (lf 1153024868229808142) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 9731956877) (lf 136347495432199) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 7896134300734210031662) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 127558583844968) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056379) (lf 1153040262198132762) (lf 2056379) (lf 2056379))) (node (node (lf 32437673631771) (lf 1144052852273938437) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 1117010363385823296) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523538463) (lf 1022438074443595838) (lf 8523538463) (lf 8523538463)) (node (lf 3178789) (lf 1153029268558086192) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 113256140750876) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 9150611998930776129622) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 1153006176397639692) (lf 1941675) (lf 1941675)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253702) (lf 139646433230876) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 1135043453861691488) (lf 14564270279) (lf 14564270279)) (node (lf 1941677) (lf 7674674273965792755724) (lf 1941677) (lf 1941677))) (node (node (lf 13624369291) (lf 963864887183458348) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884133) (lf 783720899605282860) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074416623758) (lf 140754333892628) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389599349) (lf 1153018271562596372) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 1135020364721520718) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 9372080992216517935150) (lf 12819161239) (lf 12819161239)) (node (lf 12691900407449987383320) (lf 1022424878693253158) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17249067261) (lf 1044936279357980728) (lf 17249067261) (lf 17249067261))) (node (node (lf 33537051025421) (lf 94564442800156) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 8412679180088710447180) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040516) (lf 1130522267685158992) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227961) (lf 1153040264479834172) (lf 3227961) (lf 3227961)))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 3825606697) (lf 783713203023888414) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 124805308317708) (lf 13758980291) (lf 13758980291)) (node (lf 1958095) (lf 7969885229540465754124) (lf 1958095) (lf 1958095))) (node (node (lf 918828891648401540) (lf 1026916381478387758) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510351) (lf 9371873825534146887724) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 1022425977399590938) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781975) (lf 990879889018814486) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777031044682629126) (lf 139646903238746) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11511308769138242289688) (lf 9150548933142830039098) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 51133398229021) (lf 1130522265537675312) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195149) (lf 140751448309840) (lf 3195149) (lf 3195149))) (node (node (lf 2080595983) (lf 102258876825628) (lf 2080595983) (lf 2080595983)) (node (lf 1441187619047702584) (lf 9372081008709192351820) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 720654015100207116) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 204817) (lf 9060483100) (lf 204817) (lf 204817)) (node (lf 3959808043) (lf 1035914782559436830) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 1130524462145044492) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248919761) (lf 855771899660582926) (lf 17248919761) (lf 17248919761))) (node (node (lf 6420178585566483398790) (lf 1144016568860000314) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189365801) (lf 9371981911925203976236) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564237461) (lf 124807321747518) (lf 14564237461) (lf 14564237461)) (node (lf 141303956054201) (lf 972865490777735194) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10268893333) (lf 1144039658134208519) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 9371981919621785370682) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510272543) (lf 1022431477239513148) (lf 6510272543) (lf 6510272543)) (node (lf 3211543) (lf 1153022670817132582) (lf 3211543) (lf 3211543))) (node (node (lf 720663361889681550) (lf 139646432968732) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13758931139) (lf 9371981930616901648462) (lf 13758931139) (lf 13758931139)) (node (lf 9150634525732254580904) (lf 6493929530858903093260) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211609))) (node (node (node (lf 1646745) (lf 86867458637831) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 9371909846634584522782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 1044959917650018318) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 1153042460416114702) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 139647037456448) (lf 10805715085) (lf 10805715085)) (node (lf 3959840803) (lf 9371873826633658515502) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415255) (lf 1022408385884373028) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675216444) (lf 828753601639153702) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 50029859659795) (lf 783713199668314140) (lf 50029859659795) (lf 50029859659795)) (node (lf 68723570745373) (lf 136347495645248) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321745) (lf 1022431477776384068) (lf 6510321745) (lf 6510321745)) (node (lf 3326245) (lf 8117540266714912718896) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 1135020364117164060) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9372062999808240975958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 855771899526365196) (lf 1958059) (lf 1958059)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1144050653250650140) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 9372063007504822370404) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 1153022669072302092) (lf 16980484301) (lf 16980484301))) (node (node (lf 80999653353768227677749252) (lf 1035922481221517356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 8412553061706957799468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395921) (lf 1022420479572934678) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147495) (lf 8117504222524730900500) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 117656804655190) (lf 1220629) (lf 1220629)) (node (lf 104465954029718) (lf 1026922976333267002) (lf 104465954029718) (lf 104465954029718)) (node (lf 136903762043081) (lf 1130524463889874982) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162371) (lf 972880884343177276) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 837765192095219740) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551866543) (lf 112156629221452) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062975421309026468) (lf 1130531063778312272) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359035) (lf 1153042463637340222) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 11879653543) (lf 7600896314765679738910) (lf 11879653543) (lf 11879653543)) (node (lf 927853687049044106) (lf 1022413881831981068) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911023) (lf 8117540246923703418892) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370651179753903570950) (lf 1135002772669693998) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 9371909854331165917228) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728707) (lf 1022438072027676698) (lf 1728707) (lf 1728707)) (node (lf 66528440295513) (lf 8117360108436166410262) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10671546515) (lf 126452897726560) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 1026922976333479994) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 140752723509296) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162383) (lf 1044956070567280732) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 102261024309276) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8486466157483194499150) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 720657313635139596) (lf 66527500755017) (lf 66527500755017)) (lf 3227975))) (node (node (node (lf 1187975) (lf 139646903238684) (lf 1187975) (lf 1187975)) (node (lf 11611234443) (lf 918821191845249054) (lf 11611234443) (lf 11611234443)) (node (lf 130306960662733) (lf 1022398488803180558) (lf 130306960662733) (lf 130306960662733)) (node (lf 17248886961) (lf 140748226936846) (lf 17248886961) (lf 17248886961))) (node (node (lf 7600842271574514024582) (lf 9060433984) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416605713) (lf 837765194242801710) (lf 35737416605713) (lf 35737416605713)) (node (lf 118761350267028) (lf 124807858618438) (lf 118761350267028) (lf 118761350267028)) (node (lf 1153058410315055288) (lf 1153018271965249562) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805780629) (lf 1135033558995271782) (lf 10805780629) (lf 10805780629)) (node (lf 1126003273486385306) (lf 112156629106752) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6107619407) (lf 1130524465366270012) (lf 6107619407) (lf 6107619407)) (node (lf 3326231) (lf 8117396151526836600880) (lf 3326231) (lf 3326231))) (node (node (lf 855771350710796430) (lf 112156629106716) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369609413) (lf 1035945568885227606) (lf 15369609413) (lf 15369609413)) (node (lf 909355) (lf 7969669056758351577100) (lf 909355) (lf 909355)) (lf 3359067))) (node (node (node (lf 1006739467) (lf 1116979578067157022) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 1116979577060278302) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302181903) (lf 137999447916564) (lf 5302181903) (lf 5302181903)) (node (lf 974931) (lf 720660612706942996) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 1026932874152804428) (lf 14027071633) (lf 14027071633)) (node (lf 12416491669) (lf 9298122879135705120814) (lf 12416491669) (lf 12416491669)) (node (lf 972895731106496662) (lf 1022424878559035428) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609606910172) (lf 828759099197292592) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85232590831888008332066826) (lf 86867861291036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16980091053) (lf 138546787385408) (lf 16980091053) (lf 16980091053)) (node (lf 1859683) (lf 1044959921273897028) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 7674692312553558081592) (lf 3260711) (lf 3260711))) (node (node (lf 95119098552483) (lf 1117010363385823260) (lf 95119098552483) (lf 95119098552483)) (node (lf 4899528773) (lf 136347495694426) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 140748226920460) (lf 2056363) (lf 2056363)) (lf 3539301))))) (node (node (node (node (node (lf 548871) (lf 3260777) (lf 548871) (lf 548871)) (node (lf 15369314469) (lf 126450683035676) (lf 15369314469) (lf 15369314469)) (node (lf 5973286981) (lf 1144040757645852762) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 1153011673955860492) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403029131) (lf 783720902088310828) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 1134993975838244894) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967695) (lf 1022425976996937748) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056439) (lf 846764700808478740) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 963883579015348302) (lf 1812111379) (lf 1812111379)) (node (lf 12617810068) (lf 1026916379263762478) (lf 12617810068) (lf 12617810068)) (node (lf 1777753) (lf 1130524463755657252) (lf 1777753) (lf 1777753)) (node (lf 141304358953151) (lf 990888685782925360) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 102265185853586) (lf 783720896249823260) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823350956091) (lf 1144050653250650176) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859779) (lf 1022435875957178438) (lf 1859779) (lf 1859779)) (node (lf 3522861) (lf 1153040264211398712) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 774706003366477854) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 15235022971) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 1153024868095590412) (lf 7449927759) (lf 7449927759))) (node (node (lf 95117487743115) (lf 95666437619758) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 1026915279751872556) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858317001) (lf 1022435872735952918) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114800375) (lf 720660612841160726) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220755) (lf 9060483162) (lf 1220755) (lf 1220755)) (node (lf 1515577) (lf 918836585008037946) (lf 1515577) (lf 1515577)) (node (lf 6241869851) (lf 1022420481317765168) (lf 6241869851) (lf 6241869851)) (node (lf 3178761) (lf 140750240350270) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 95663551791132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140200551768223) (lf 1035940071327137868) (lf 140200551768223) (lf 140200551768223)) (node (lf 131407277777063) (lf 140752723837016) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 1153042465382170712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 86870478536732) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 8486340030305348829214) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140421) (lf 1022421578413490188) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040927441) (lf 1153002877996924942) (lf 16040927441) (lf 16040927441))) (node (node (lf 96216999387275) (lf 927843786745823290) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 1144008871808548908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352197) (lf 124805711134758) (lf 14564352197) (lf 14564352197)) (node (lf 13872496543863466033208) (lf 1153040261929697302) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253401) (lf 139646433230855) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 1026922976333529146) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16913244364) (lf 1130517868027969592) (lf 16913244364) (lf 16913244364)) (node (lf 3326223) (lf 1153024869706203172) (lf 3326223) (lf 3326223))) (node (node (lf 88521357582479) (lf 117653516058652) (lf 88521357582479) (lf 88521357582479)) (node (lf 13624729795) (lf 1135020364117262414) (lf 13624729795) (lf 13624729795)) (node (lf 15638257865) (lf 7674512144379207122956) (lf 15638257865) (lf 15638257865)) (lf 3490127))) (node (node (node (lf 1253509) (lf 837756401035460638) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 8486430102297896402974) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 1022413881966198798) (lf 130306960629901) (lf 130306960629901)) (node (lf 1071986469257216176) (lf 1153018271159943182) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 3288473613) (lf 126452763508800) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132547092496) (lf 7896125293534955274286) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5973401623) (lf 138003206111320) (lf 5973401623) (lf 5973401623)) (node (lf 1007675) (lf 8117504225823265783834) (lf 1007675) (lf 1007675))) (node (node (lf 14564139161) (lf 1144050653720461432) (lf 14564139161) (lf 14564139161)) (node (lf 68723839311931) (lf 1144027563506122816) (lf 68723839311931) (lf 68723839311931)) (node (lf 8523571231) (lf 1022424880303865918) (lf 8523571231) (lf 8523571231)) (node (lf 3375389) (lf 8117414165925346115632) (lf 3375389) (lf 3375389))) (node (node (lf 88521290481808) (lf 1144026463994478620) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 1117010363385905238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941731) (lf 6789095450437302304780) (lf 1941731) (lf 1941731)) (lf 3244381)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 125351037239324) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 1144039658134208608) (lf 7047159881) (lf 7047159881)) (node (lf 1941733) (lf 7674638245168773726220) (lf 1941733) (lf 1941733))) (node (node (lf 11476787339) (lf 94567060209708) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 9371981904228622581790) (lf 130304812916909) (lf 130304812916909)) (node (lf 936862535504150670) (lf 1130522263658627092) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056403) (lf 990879888884596756) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 113258758144078) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 9371972905825460846638) (lf 12416508055) (lf 12416508055)) (node (lf 12691792317210438467608) (lf 1022413883576811558) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153061709118554302) (lf 855785095008075832) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 15944730714125) (lf 927836086473162780) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576082975) (lf 9298086866831360507980) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280612) (lf 140752723689542) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 1153029269363392572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 7600842271570151194654) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 1022399588180606988) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 1153025967607234572) (lf 7449731119) (lf 7449731119))) (node (node (lf 918813498284261508) (lf 963865986829303854) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 918828888426643500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448465) (lf 124805308432410) (lf 14027448465) (lf 14027448465)) (node (lf 17114783975) (lf 846764700942696470) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517438318590189256710) (lf 136348368306266) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405189058732695592) (lf 9371873833230728282170) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 68725987057755) (lf 1022431476434206768) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293449) (lf 972891879459455056) (lf 3293449) (lf 3293449))) (node (node (lf 34636696870935) (lf 1116988373152940060) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738356228145) (lf 9371972922318135263308) (lf 35738356228145) (lf 35738356228145)) (node (lf 9076870068535266394310) (lf 140754334482524) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473729))) (node (node (node (lf 204807) (lf 8926003228) (lf 204807) (lf 204807)) (node (lf 1400875) (lf 963857187447767070) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 1022435872064864268) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040730801) (lf 792721504877281294) (lf 16040730801) (lf 16040730801))) (node (node (lf 113810124955787) (lf 1116994971095728186) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715618958) (lf 1144008871808598060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14161584277) (lf 101165808181304) (lf 14161584277) (lf 14161584277)) (node (lf 136905775325369) (lf 846764701211131930) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825410069) (lf 1135032459483644004) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559979) (lf 1144016568389992506) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510305311) (lf 1022421581634715708) (lf 6510305311) (lf 6510305311)) (node (lf 3277077) (lf 8560081975002093977638) (lf 3277077) (lf 3277077))) (node (node (lf 105014032031895) (lf 126450682822684) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 1135020364117311566) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 1153002877862707212) (lf 136904835899593) (lf 136904835899593)) (lf 3260753))) (node (node (node (lf 1384593) (lf 963857187447488517) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 963857188119035934) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1022431474152505358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 1153025967741452302) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 138547391594560) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 927837186790375470) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748119) (lf 138004279853160) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 1153042461221421082) (lf 2072701) (lf 2072701))) (node (node (lf 50029859676187) (lf 1144052852743716988) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738221912093) (lf 1135024762163740736) (lf 35738221912093) (lf 35738221912093)) (node (lf 8523472927) (lf 1044959920871243838) (lf 8523472927) (lf 8523472927)) (node (lf 3195173) (lf 1153030368069730352) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 1026933971449659420) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 9371972927815693402198) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 792721504743063564) (lf 1958115) (lf 1958115)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 1144039658134208540) (lf 11342766243) (lf 11342766243)) (node (lf 15638012103) (lf 1144050653250650208) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 7969822179145682452492) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 94566926204972) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 9371729710346070769708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071970524325265550) (lf 1022401787874983958) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131109) (lf 8117396136133673811988) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 1144027563976278094) (lf 14161207443) (lf 14161207443)) (node (lf 16577454247) (lf 963872580610555962) (lf 16577454247) (lf 16577454247)) (node (lf 14564384969) (lf 1022425978204897318) (lf 14564384969) (lf 14564384969)) (node (lf 17249067257) (lf 140749837697080) (lf 17249067257) (lf 17249067257))) (node (node (lf 51129237069837) (lf 1035922479140667420) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 9150548943038434689100) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040484) (lf 1022438075651555408) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277113) (lf 1153042463503122492) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 7046832169) (lf 8486285987109820284958) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1022407284762116108) (lf 13758980235) (lf 13758980235)) (node (lf 1958063) (lf 7969930265536739541004) (lf 1958063) (lf 1958063))) (node (node (lf 1171471) (lf 1116988374025961518) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 963864884297777196) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1022431474957811738) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 1044923084547358742) (lf 2023655) (lf 2023655))) (node (node (lf 10268893331) (lf 139647037456474) (lf 10268893331) (lf 10268893331)) (node (lf 1515689) (lf 9298122885732774887482) (lf 1515689) (lf 1515689)) (node (lf 68725718605853) (lf 1022438073504071728) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244301) (lf 990910676015480920) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 927843783054671900) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047702576) (lf 963883575995449422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66527500755045) (lf 7969633027961332547596) (lf 66527500755045) (lf 66527500755045)) (lf 3227973))) (node (node (node (lf 598041) (lf 125353251864604) (lf 598041) (lf 598041)) (node (lf 11745468587) (lf 1144001175226941470) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 1044959917515800588) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248919729) (lf 972865489972428814) (lf 17248919729) (lf 17248919729))) (node (node (lf 7600770206283894702214) (lf 112159112134720) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622125) (lf 9372062976718496792620) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832672917) (lf 138001461280830) (lf 14832672917) (lf 14832672917)) (node (lf 136904835801273) (lf 990879889287249946) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805780631) (lf 1144039658738401380) (lf 10805780631) (lf 10805780631)) (node (lf 1126004373065261226) (lf 9372062984415078187066) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8523620431) (lf 1130517868296405052) (lf 8523620431) (lf 8523620431)) (node (lf 3227927) (lf 1153024869840420902) (lf 3227927) (lf 3227927))) (node (node (lf 855771900802187414) (lf 927853678659469340) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15369543875) (lf 9372062995410194464846) (lf 15369543875) (lf 15369543875)) (node (lf 909421) (lf 6789077436038792790028) (lf 909421) (lf 909421)) (lf 3227993))) (node (node (node (lf 1646761) (lf 86870479028254) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 86867861782558) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465223) (lf 140752723230734) (lf 5436465223) (lf 5436465223)) (node (lf 958515) (lf 1153049057485979662) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 963882479503720524) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 963865983809404974) (lf 3959840787) (lf 3959840787)) (node (lf 118211661586583) (lf 1022413883442593828) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050138345532) (lf 990883188224786470) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 50031738740763) (lf 927828389891653660) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 139646433181760) (lf 12685107373) (lf 12685107373)) (node (lf 6510288977) (lf 1130517868833275972) (lf 6510288977) (lf 6510288977)) (node (lf 3162407) (lf 1153040263674527792) (lf 3162407) (lf 3162407))) (node (node (lf 10773096719422698307588) (lf 1144027563506122780) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489772093574) (lf 9372081014206750490710) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 936836692819181580) (lf 1859787) (lf 1859787)) (lf 3424613)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1144052852273938460) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 9372081021903331885156) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 7010609501709550452748) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000833945388945089052676) (lf 1135001673023848492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 9297996777246626889772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 1022424877619511318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 1153035863748902932) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182728842672787832836) (lf 1035945571099918422) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135252682408102) (lf 1116994970222854202) (lf 135252682408102) (lf 135252682408102)) (node (lf 136903762043033) (lf 1044959919260631078) (lf 136903762043033) (lf 136903762043033)) (node (lf 3416479) (lf 990895282852692028) (lf 3416479) (lf 3416479))) (node (node (lf 51131384569877) (lf 95661806960668) (lf 51131384569877) (lf 51131384569877)) (node (lf 140200551866527) (lf 1026932871938129996) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 140752723771472) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 1153035866970128452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 122887) (lf 3441023) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 7896044219945569435678) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 792710508485935116) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 8560262104693537964044) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723237347941498886) (lf 1144009971790233646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 94564443177004) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728659) (lf 1130524463084568602) (lf 1728659) (lf 1728659)) (node (lf 66528306077785) (lf 1153018271696814102) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 118208171532435) (lf 136348368306272) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622809) (lf 1035930175722438714) (lf 16711622809) (lf 16711622809)) (node (lf 68725718491165) (lf 140754334122032) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211535) (lf 140752253616220) (lf 3211535) (lf 3211535))) (node (node (lf 4228112399) (lf 1135009369000722460) (lf 4228112399) (lf 4228112399)) (node (lf 5033730115) (lf 9150548944137946316878) (lf 5033730115) (lf 5033730115)) (node (lf 66527500754985) (lf 6051198665889813790732) (lf 66527500754985) (lf 66527500754985)) (lf 3260743))) (node (node (node (lf 1253511) (lf 139646432673799) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 9298077834343338311710) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 1022399588314824718) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638077617) (lf 6936723447322287325198) (lf 15638077617) (lf 15638077617))) (node (node (lf 1187857) (lf 8926265408) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 837765194645454894) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960373522580) (lf 138001998151750) (lf 120960373522580) (lf 120960373522580)) (node (lf 1121531562716496056) (lf 8117396139432208695322) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416393365) (lf 1144040758115811430) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998013082) (lf 1144026463994478656) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8523571287) (lf 1044959920737026108) (lf 8523571287) (lf 8523571287)) (node (lf 3162395) (lf 8560118009296671146032) (lf 3162395) (lf 3162395))) (node (node (lf 88521290481808) (lf 1026932871938015260) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 1117010363385856086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811051) (lf 8117243009348296425484) (lf 811051) (lf 811051)) (lf 3391835))) (node (node (node (lf 1812045835) (lf 1134993976442454046) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292621) (lf 1134993975838195742) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364581849158054887438) (lf 1130500273425743892) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974899) (lf 6789095454835348815892) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1035940073407561804) (lf 14027202705) (lf 14027202705)) (node (lf 12684927125) (lf 9371909855430677545006) (lf 12684927125) (lf 12684927125)) (node (lf 1108004270019068054) (lf 1022425978070679588) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609606910140) (lf 846773497706807344) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 102815008776339) (lf 1026907583170199580) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198956) (lf 139646433230912) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 140752723673156) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 8117414170323392626744) (lf 3309863) (lf 3309863))) (node (node (lf 11342749859) (lf 1135024762163740700) (lf 11342749859) (lf 11342749859)) (node (lf 5436416071) (lf 138546787385434) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 6493992581253686394892) (lf 1663147) (lf 1663147)) (lf 3359079))))) (node (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 136347495645212) (lf 15369347237) (lf 15369347237)) (node (lf 7047028805) (lf 1144050653250650202) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 1153012773467504652) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 837764097616855084) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 1144001175227203614) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 1130512368053829652) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023651) (lf 855771900063236116) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 113258623877198) (lf 1812127763) (lf 1812127763)) (node (lf 12819308711) (lf 1035923578652721198) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769431) (lf 1044959919126413348) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153061709118619886) (lf 1044931881311469616) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 102265185853578) (lf 837764092583575580) (lf 102265185853578) (lf 102265185853578)) (node (lf 35738356146207) (lf 1144052852273938496) (lf 35738356146207) (lf 35738356146207)) (node (lf 1859747) (lf 1130522267014070342) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 1153042463234687032) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 8412490003615593103390) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1022395190134030348) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 7674701295563557027852) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552835723) (lf 918829990421299246) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994319) (lf 1135001672419377196) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448525) (lf 1022438071759241238) (lf 14027448525) (lf 14027448525)) (node (lf 16712130791) (lf 8117261029244364079126) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253525) (lf 125353251864666) (lf 1253525) (lf 1253525)) (node (lf 66524816023593) (lf 7896134307331279798330) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584816600607743361050) (lf 1130506872374657072) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 990899680899203140) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038557708) (lf 95663954444316) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1144019321196232862) (lf 1117004865827766348) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805324288199) (lf 140754334449752) (lf 135805324288199) (lf 135805324288199)) (lf 3375425))) (node (node (node (lf 1237127) (lf 95666437472284) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 9297996769550045495326) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 1022424876948422668) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927409) (lf 720658413281001486) (lf 16040927409) (lf 16040927409))) (node (node (lf 96217938927759) (lf 102263507599418) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 1026915279752134700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352149) (lf 124806382223408) (lf 14564352149) (lf 14564352149)) (node (lf 141303956299993) (lf 1153042460952985622) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1677910037) (lf 139647037456480) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 1035930175722487866) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305367) (lf 1130522266074546232) (lf 6510305367) (lf 6510305367)) (node (lf 3178773) (lf 1153035864822644772) (lf 3178773) (lf 3178773))) (node (node (lf 105014166282391) (lf 6040322076) (lf 105014166282391) (lf 105014166282391)) (node (lf 14161600707) (lf 1144027563506221134) (lf 14161600707) (lf 14161600707)) (node (lf 15638257833) (lf 7969660049559096819724) (lf 15638257833) (lf 15638257833)) (lf 3178833))) (node (node (node (lf 1384581) (lf 837756401169678366) (lf 1384581) (lf 1384581)) (node (lf 6862972516324592599178) (lf 9298086841542593069086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 1130506870092955662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153052362329948336) (lf 1153022669206519822) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 5435957261) (lf 126452897726528) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 918829987938271278) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 124809335013468) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 1153035864151556122) (lf 2072827) (lf 2072827))) (node (node (lf 7969822190145161576596) (lf 1144050653250650119) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064438813) (lf 117653784674368) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523538511) (lf 1022431477373730878) (lf 8523538511) (lf 8523538511)) (node (lf 3490077) (lf 1153024870511509552) (lf 3490077) (lf 3490077))) (node (node (lf 10805772432) (lf 963883575726948380) (lf 10805772432) (lf 10805772432)) (node (lf 118211393167559) (lf 1135024762163822678) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056429) (lf 7010456379322219577356) (lf 2056429) (lf 2056429)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 136347495694364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1117019159478976608) (lf 13490512069) (lf 13490512069)) (node (lf 2072813) (lf 8117360102938608271372) (lf 2072813) (lf 2072813))) (node (node (lf 13624270987) (lf 918828890909671468) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 9372062969021915398174) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781587041621250719886) (lf 1022438071625023508) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859795) (lf 140748226986004) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1026933973798649934) (lf 10403094675) (lf 10403094675)) (node (lf 16577405095) (lf 9371981913024715604014) (lf 16577405095) (lf 16577405095)) (node (lf 12691900407449987498008) (lf 1022418281623388198) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1148555360443678910) (lf 972878685319921720) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 33537051025429) (lf 963864884028997660) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216705583) (lf 963882476483821644) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 140754334302278) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 1153030368875036732) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 7895990176750040891422) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1130485979237498892) (lf 6107521091) (lf 6107521091)) (node (lf 1958119) (lf 7969876222341210996748) (lf 1958119) (lf 1958119))) (node (node (lf 7527046280383705464964) (lf 95666437832750) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 9371864818334892130348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432137) (lf 137999447965722) (lf 14027432137) (lf 14027432137)) (node (lf 17114783959) (lf 855771900197453846) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777027746147745798) (lf 136347495645191) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405189058262794264) (lf 963872580879171642) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332555816989) (lf 1130517867491098672) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326217) (lf 990906277968969808) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 1135002771930857500) (lf 2080595991) (lf 2080595991)) (node (lf 35738222010417) (lf 9371981929517390020684) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266394278) (lf 140753059471464) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522881))) (node (node (node (lf 335879) (lf 113258757996572) (lf 335879) (lf 335879)) (node (lf 3154485291) (lf 86867458916382) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 1130522263121756172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248919785) (lf 828750301896310798) (lf 17248919785) (lf 17248919785))) (node (node (lf 113811198697611) (lf 1135009369605242938) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 9298185928430976794668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836805) (lf 124807187529788) (lf 14832836805) (lf 14832836805)) (node (lf 141303956185305) (lf 855771900465889306) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5972893717) (lf 1144039658134208517) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 9298185936127558189114) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510272591) (lf 1022424880169648188) (lf 6510272591) (lf 6510272591)) (node (lf 3293461) (lf 1153018272770555942) (lf 3293461) (lf 3293461))) (node (node (lf 105014032031887) (lf 136347495432220) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953832472922519257092) (lf 1144027563506270286) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712016073) (lf 720658413146783756) (lf 16712016073) (lf 16712016073)) (lf 3342673))) (node (node (node (lf 1646737) (lf 963857190736281630) (lf 1646737) (lf 1646737)) (node (lf 33538393350157) (lf 9150548917749667250206) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 1130517865209397262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007733) (lf 1153030365788028942) (lf 1007733) (lf 1007733))) (node (node (lf 11879456911) (lf 138547525812288) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 927837187193028654) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 17181728928) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347548) (lf 990882088713158692) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 32437539397643) (lf 1144052852273938439) (lf 32437539397643) (lf 32437539397643)) (node (lf 68723839311917) (lf 1144031961552699456) (lf 68723839311917) (lf 68723839311917)) (node (lf 12913153246644708950046) (lf 140754334236734) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3260709) (lf 8117504237917893689392) (lf 3260709) (lf 3260709))) (node (node (lf 11476983971) (lf 1035941170838618140) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 9371981935014948159574) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056431) (lf 828750301762093068) (lf 2056431) (lf 2056431)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 1135033558256893980) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 1144052852273938528) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 8117396131735627300876) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 94566926254124) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 837764092986343468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 124805308399638) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 1153024868632461332) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1144027564110495822) (lf 14161240211) (lf 14161240211)) (node (lf 16577454231) (lf 102260621705274) (lf 16577454231) (lf 16577454231)) (node (lf 16711885015) (lf 1022431475763118118) (lf 16711885015) (lf 16711885015)) (node (lf 17249050873) (lf 855787294031331388) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569883) (lf 1135001672419213340) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325179) (lf 9298122895628379537484) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 1130524466708447312) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309881) (lf 1153049060572987452) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 7046897705) (lf 9371729702649489375262) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1022408384273760268) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 8117504218126684389388) (lf 17114718439) (lf 17114718439))) (node (node (lf 43433863667727) (lf 1116988373152940039) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 963864884700430380) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1130517866014703642) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 140748227002390) (lf 2023639) (lf 2023639))) (node (node (lf 10671562903) (lf 125353251864672) (lf 10671562903) (lf 10671562903)) (node (lf 1515673) (lf 9371909862027747311674) (lf 1515673) (lf 1515673)) (node (lf 68725987057741) (lf 1130524464560963632) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260685) (lf 1044953871544025176) (lf 3260685) (lf 3260685))) (node (node (lf 34636696838159) (lf 963872580610506780) (lf 34636696838159) (lf 34636696838159)) (node (lf 1441187618913452080) (lf 963883576398102606) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 57731273498697) (lf 1152999579327774732) (lf 57731273498697) (lf 57731273498697)) (lf 3342661))) (node (node (node (lf 598057) (lf 136347495137287) (lf 598057) (lf 598057)) (node (lf 11611234467) (lf 7896125284738862252062) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 140752723214348) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906513073) (lf 990879888481943566) (lf 15906513073) (lf 15906513073))) (node (node (lf 7600842263877932630150) (lf 117656670355520) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737416622121) (lf 9372080991117006307372) (lf 35737416622121) (lf 35737416622121)) (node (lf 120960776290500) (lf 124807724400708) (lf 120960776290500) (lf 120960776290500)) (node (lf 1153058410315186392) (lf 140748227035162) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12416393367) (lf 1117019160351539302) (lf 12416393367) (lf 12416393367)) (node (lf 1126004373065261210) (lf 9372080998813587701818) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6510207007) (lf 1022435875286089788) (lf 6510207007) (lf 6510207007)) (node (lf 3277079) (lf 1153025969352065062) (lf 3277079) (lf 3277079))) (node (node (lf 855771900802187406) (lf 963882476215304220) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13758963909) (lf 9372081009808703979598) (lf 13758963909) (lf 13758963909)) (node (lf 893003) (lf 7231799293808627335180) (lf 893003) (lf 893003)) (lf 3277145))) (node (node (node (lf 7379454317793767374980) (lf 86870344859678) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 1026907583170691102) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 140754333843470) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007735) (lf 720658413683654676) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 112159112249420) (lf 14026940557) (lf 14026940557)) (node (lf 12685090981) (lf 963865984212058158) (lf 12685090981) (lf 12685090981)) (node (lf 135804116066455) (lf 1022418281489170468) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 1044926383753330726) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 50031738707979) (lf 963857187447488540) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 125351037239360) (lf 16980091067) (lf 16980091067)) (node (lf 53332555800657) (lf 1022435875822960708) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211559) (lf 8560280138883256778800) (lf 3211559) (lf 3211559))) (node (node (lf 88255274378863047984037892) (lf 117653784674332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 125351037239386) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 972865489838211084) (lf 1859755) (lf 1859755)) (lf 3457381)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 6862963501421172195358) (lf 15503581351) (lf 15503581351)) (node (lf 15638077641) (lf 9372063008604333998182) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 7674692288364302270476) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 1135001673158066220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 9371783753541599313964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396576851988690042896) (lf 1022425977131155478) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800679) (lf 8117540251321749930004) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243006692703223812) (lf 1135024762768031830) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135252682408086) (lf 1135009369000771642) (lf 135252682408086) (lf 135252682408086)) (node (lf 16711885001) (lf 140752723427366) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 1044938478381236284) (lf 3514795) (lf 3514795))) (node (node (lf 51131384569869) (lf 918829986595848220) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819226783) (lf 1135019264605634636) (lf 12819226783) (lf 12819226783)) (node (lf 57731273252903) (lf 140754334384208) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 1153042464039993412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 837756398149779486) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140427) (lf 1022418279878557708) (lf 51132727140427) (lf 51132727140427)) (node (lf 17114718383) (lf 1153040261258608652) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044590043142) (lf 102263507386426) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105904783) (lf 1026915279752085548) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 140752723329050) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 8117414151631694954518) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 136348502524000) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 1116994970223067194) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861196) (lf 1022420481854636088) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3244303) (lf 140753058922600) (lf 3244303) (lf 3244303))) (node (node (lf 88521357615255) (lf 1144016568389681180) (lf 88521357615255) (lf 88521357615255)) (node (lf 5033746499) (lf 9298122896727891165262) (lf 5033746499) (lf 5033746499)) (node (lf 13282196222757233557544) (lf 6493920523659648335884) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3342663))) (node (node (node (lf 1384583) (lf 139647037456412) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 7896134291938117009438) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 1022401787338113038) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248690353) (lf 1153012773601722382) (lf 17248690353) (lf 17248690353))) (node (node (lf 1140973581) (lf 6442975239) (lf 1140973581) (lf 1140973581)) (node (lf 11215908654132681343016) (lf 9371783754641110941742) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 120960776175764) (lf 124808529707088) (lf 120960776175764) (lf 120960776175764)) (node (lf 1024123) (lf 7010609509406131847194) (lf 1024123) (lf 1024123))) (node (node (lf 14563877013) (lf 1144040758250029158) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 963883575726948416) (lf 1548349) (lf 1548349)) (node (lf 6107619359) (lf 1130531062436134972) (lf 6107619359) (lf 6107619359)) (node (lf 3195163) (lf 1153022671488221232) (lf 3195163) (lf 3195163))) (node (node (lf 88521290481808) (lf 1035940071326973980) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 1135024762163773526) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 8559964867118130970636) (lf 614443) (lf 614443)) (lf 3490139))) (node (node (node (lf 1812062219) (lf 1134993976576671774) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059301) (lf 1144001175227154462) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 1130504671472320532) (lf 114912858300615) (lf 114912858300615)) (node (lf 811059) (lf 8117261028144852451348) (lf 811059) (lf 811059))) (node (node (lf 7674638256168252850316) (lf 1117004866700378188) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12617973924) (lf 95663954804782) (lf 12617973924) (lf 12617973924)) (node (lf 9076770979996205891734) (lf 1022431475628900388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548160517701820) (lf 855780696961564720) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 102815008776331) (lf 1035914782559158300) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 1135032458745249856) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 140754334285892) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 1153024871048380472) (lf 3375405) (lf 3375405))) (node (node (lf 11611185315) (lf 1144031961552699420) (lf 11611185315) (lf 11611185315)) (node (lf 5973286983) (lf 139646433230938) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023323630321834) (lf 6789140486433576091660) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p31166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15242a58bc0969f2d3c5e7855b17d12d3e2ae8561176d2b3e3748acf17fe2c6e5e1856717b12b3e374894d154b2f842a78bc6929b15442aa8bb492732df43c9cb710aba2da2198c3310f1b1e4c3c64927982e2ff42ae8be6921f0fcc24a4817808e012419146839042205c34147d590321f5239dc8250e751cce413873291cf050419048cb82c6230607c8076913f0dfc18e488d808e012419048898d0a200e19c86d88edb238c34586850bde1bac3b6890f1006172c33186610b261b642ca824701fa00ec03b8fed009616bc44f88891182239c4658369040e2232444c6eb1ac60dbc1b282071111227e2f7868b0d0a16bc02586eb12b6234447788cb06c2081c44f48cb9abe34442cf8d509007238c2f788031196091c2e8866291c71a142f785cf0cc2107436b48cb921e1db4465893916fe1bac6b188e305de249a49cc8cb121e1db42fd85ef0dd6199c5bf8d6311c603dc14d892796360da455248e391c2238c03b48cb921e1db42fd85ef0dd624e433388cb169e252c4a6807701ee0a6c49348cb8dd6358c1b288cb119233c454dc0fb00ed24e6487876d0dd624e46b1836f06ca2a6c46588c91b6124e6487876d0dd62d3c4a5894d00ee0bbc493cacf06c2358a401c90f0eda1a1436c85d10b9e358c6a58927075e33c469e865d1005249e6b189270dd62c6a493cb7f06d6272a487c685067e249c36d476d8d0a1db436d890f124f058c678490f8d0a1db436c85cf0ba241f43748cf1100603ec84289270a9624e2401c5f90bde199c6cf880301f201dc7f580451b1e123c63b8477121d24e65e489389253148436d49279252249c03b4939926e24e403b508f9fbe1c9a5e4c6e9095a2f24606856117ed1db63b686d5211e424284bc161212b03ec0f350938d1a1362848c5ef0cce424417c868d09b6115c2a2472b80b21cac3eb50918d1a0be426c5087a10e1ca2847ccf1211b03e4845c16103cd42263ea908790321f2a6d8c2ef00ed200e6cf85f9007600d42358d7f18b2111c47d476da0fa1ba434285ef0d72198c33086d7048e03f420e8165210a36c4843826905ce0a2c1428c591a1600b411890890b7e200c413876d03ee07a469083071fda35bc47083891165422620084071b1e35fc025803b00ed421e375837ca10b25444aa8076a10703c403b508182ca01da0c3c51709f906160c3801f030941fe145837ca0fb1a2c34285cb0db20bdc2ca507b85ce18d41655079878e0f0426b507786e23c7283ac60906de1bd2356c6e90d5a18dc384507381f207923e2c7ef0f8941c60b2824701fa01da1a5c6e502e214cc1a547a38f621e8a400c815100120de41b879b0e071b84381867d068941be7e98828a0db179c2f183a31f4d3f6e372838302ea41ac1a385df1fb541ae1c18fb2a0d3199416883b4a0cf0f8c2d05065894e123a831c36f20c30b541da505f883601da3aec8250eb9417639580588f2720643c947978fce1e5a391c7230efd416e3088660a0b318d4333480d901a178282bc6310e0d20ae35787068e3b1c74415505582d20d5a829c25f0bfd41460688490a09f09641aa504d897213f23edc8390fb5412e1f681e2a09318c438647ed905620b43d4471f8e3e1fb27ddc6eb1f75411e132817f208b0e541ae43558dd60d521abc6eb072a0d5a821c6eb06ad410625d84bd005540fe375839d0e1d40f606482f0a077092417850398dd60e5c7d350378dd60e5c38750358d6e050419150338d6e0c8a280c14109f7140434484faa06318cc2ff502f887210dc015502d8dc21bbc815d00d20531b8434f86230e05409e2c1863907da1acc2d8502588624052811c3a10e1140862c185870441202639188090bc1407e2f088291072202280ec6131fe60a5c17382208fbf1c7c3ef47dd905a1f7280dc435086600aa80cc0930792045c01547ff8ffe20f280bc5850b0e00aa1aec6eb06b9405630f8feea0271b84381501181a2097c1cc82caa01f1adc0a0831ea01b402441b47ff90421ffa1aac39506a9402e3ed9009907220a23c4c8150f11401e06d80d9003e01ac0a15005875a0caa395c8130e55400e3488115063d16961e083f0857301242d282b90441400607c81e6815700d414580aa822304443484fff8d6e050a0f1c6b503c53cde79b8efb046e3c1a79bc233046a3c4a798cf311e6e102c7964f31881a10247984ffd806e057403b4ffb8b0616ac2ff4ff983d608227fbc04b078a10c41f74ff58b0216141ee4ff3847608e414b4ff1881e10442334fef8dd609642ff4fed809208f403b4feb8096105403b4fe98b061ba435686909fcf0a447f04fe59fc202b430f82969fc703cc0ee4fe1806a02aa7efc8270ed93f760b081e486970d2c7edc6810a4d3f6637386150df93f5e20f80769fab190424a4fd390721e6a7e8c14103b509de30582769f9f081c14c4fcd8b02164a7e5c75510321cfa7e4c6b70d211ebe42183b50e431c843d74fc788321b5a7e2c20300ed3f0e1038fc18b020f6c2cd4fbf8dd60d527dcc3470cea3ee27dec83b0f3b20b43ce4277813209da7ddc25f06a93ee61a485d90de13ede39d88250f8d202e2f0883b105a202a7dac6930c0e1bc27d9c6e302ea0d227d8c2d50c560e241d887030f4e3ebe41c88369f5b0db404c8df09f570db47d4c0990345078e2c1863b043e16c20f0c1e100d6078a7d3c6b10e1d) (ReplayFast.packedGroup 6 0x8cc80248198dd2408a40ac03f16d1204e2bf908e902301246c7480f848e2302406c6a921a5201636f90748ffb011c80343498dca0d222c5c57d0b1516862bf85a083ef00c40fb41f9806207e20fac03103e90f3e01983ce813f00b404f40a1805a028204dc02d01350276016809c814700b4051412f807e04ba096c03f025904ce01f8132826300fc098412b807e04aa08fc02f023d02e601e80b8817b00f405e40bb807a02ea060c03d018102fe01e80be841f0104107421180820842106c04104190486017812087a300cc1e842138082084a08ec02f02390f9602183e48fe720b43f947ef90721ff23bdc8130ef51dbe409876e8e6f204c39b47cd902620123a0c8130e811ef640987cc8f77204c3de47b590321ed23bcc8190ef11d5640c87548e9720643a547b190321eea3c2c7b10f091da63d887688f871fbc3e147678fde1d9a403c81510191fd6410881e8fd320843fa47a58f4a1fa23dbc7a50f6d1f9e3d288068fb31e943ec47cf8f4a1f3a3dfc7a50f7d1e3e3f3878e8efb1f9c3be47718fce1dc23f1c8270fc51ece41387b28ebf209c3af400f904a003a3bac8250ee9178640885e08e5f203c2f040598e5e0162396c72d00b11c9e39380588e4b1c9402c43458dca0d121a3c6e5068d1bbe36f86ee8def1b7c37b46f58dbe1bd27dac6df1f69149e37185268b1b15f42c6458f8afa163a1e2c04b07893f1e3098fc691c71ba447148978b06225a868c4a721a1431e30890c68edb1b9c3b6507b84aa41ea824c6e92091415e374905690571ba44154fff808e3ffa15cc23b057102ae07a80aa8b4b012c2d250118c8240427fcc2391ff10886024822087e7012c1f943f780960fda1f8c04b07e10fbe02583ee87eb012c1fa470b8dd21c2a384c6e90e111c36374870c8e0f1ba4383470f8dd21c3a7d3c6e91f4d082601c8208816300d405840ad806a02b20f8c58703e10f2e2c283ca81af011406b40db808a036a2d8c5830b61050e023814281b3011406c40d3808a034a06ac04501a902be01a80ae816700d405945958b0216522ccc5810b3116be2c185ae8b5b160c2d643dd80760f721acc6eb06b10d6e375835a8b2f16042cb459b8b02166a37fc6e70dfd1bf637386fc8df71b9c37d50e3808a43aa810c6df21c5222630688889feb01248104e0580763fd238dc26f04d63812007c71b001d43e6069808d011e17fa87bc3f30b0a43d61e38690a1e71a4408c90eea1e317dc13282630d22130625f84c1005543be2fb85f5012a405a876c027003e10ea875c0f1090243aa1e2c47f078a0fc236bc6870dad43ae04780d4a1d3097c1c982caa167160c10f90b2a1cf172c36b50e5872a40d2871c6e30dc23022870c04b09f53f1e17790c49eaf39b41528f5686770cf419d45939f8e164a5e6d0db1799437e35485170db5437679385891ddd243e0118439121d436e2aa854b17892f365e6856117f9436621c80cd0129435e0b181e6a1ab05640ab86daa1a7147427f44c989921a42868c6330862124219dc33b00ed433e35585d106761b62866cdf31d0e066c79150cb9daa3acc0d58e56a193006400d8182a18f18cc2538666a18b18cc2568666a1871aac19e8137063d430630088378d2e094c1c7862b0f371b7c41b47238e461e6a85fc6970c021bc636f86f0a17b160c85948e38d4a238a3c0c8150f0142ee63c8c332173063465650b78c66198a85ac03700720c12379c6df0de542ce2e186a7112d42c6032806303cd42be7478dfb031a3b5a804c5c30c5e198a41bc6f1201220da856c8af0ac222a2855c389070a228a854cdf1031a3b32853c835214b1c841d8502b8dbe40ac37844eb89d61a42851c0b718c142861be8304855b0b54156509f8be6199a84ec7890f3d426e01b80391a170ce41814be7844a347247ec05917ce028a47cc63504be0e4c16748f780c6019c17848e38c621c2244bc62f0b5d22567e987a6855b093c15648038d56200a444c5810b96164a3b6c5fb1112238c01c80350eda225401a803b0bf211ac84d89008edb225c4718035007622242e1876d0bf2180434b8d0b08d600d401d86e911ee426c48148f7806a00ec375909b11fa230c47b88f9070a14b48164d0b91c600d401c88890bf6225244bc8e3006a00e444485fb213a225632e8299112d224644885611129225e32e86e91a16228444a854b112d342e01a80391a151fde40a87f69a1734f4685826d18b142764718035007617e423580350076235484dcd9f1afe111c62c50998dd21bac15d83a6a1230e3c6b4508f8c461682394c8190e520162843d08700b141f602c908f03e92f2634b86010afa0c0c18081f306be16343788b7f8fea208441748e38d0a238c44485d10bde2f243338b7f1aa233c26c7c2b50441354646588c10db534863e88751904a1d42460c16111812dfe2f785f9008a012c2478b7f0daa34846a88d9f1b1e11dc63b4d518d1a011c025868509fe24146d384e71b1d34860238caa979322244718d510d0a2f2436d865d0ba2348419e80769a43369c69e868d0d0a17ec2f78047008a01240258cab18ee34841648d8f09fe0a9427388ac9abf1f4c3a4c8270e91354607d8cf09a9714c45d54d118a8a36b25f3c7330e4d2f265e484ad0a2e2b3a5e4c6d50ba2148403b8b7f8092011c342832096d3040c0964acf8dd22b3c5a7cb4f0a8e)) (q (ReplayFast.packedGroup 6 0x26c4338866f1012151c31289a320ce26827ecc695135248944d887131fb148be1d1870ea45b14a42278429134948ae1ed8888a4531ad43484621934a18842a589b08c431a544d48207130a1a4c4d78fd906ee266c12889a52046267c214860b06be19d4338866f24520dfc1a2879f100e18842a3882b134548a634989af0d2a26a47ec82f7040a08043568221244f1ac418e52258a9626927e1c61f1f85488e1e983caa2131fd42c686c303e64422910c3db0c2e166c17e84dca43f0bf426f521d8972148a3f9c7f31039486e0b1901ca4333ebc8095217853e0a6c0ff825b005548563558339063d46f62a891bca28318648a052138ba2426c03b5211832a06ac8e3517987e60fbc7fb9178a41f045434851f3810603ac7f080ad2386034c218864123e5482e3df87449fff054c7ff869088e3482c39244698206047a232c4710bd211a222ac46508aa17fa906c26306b5083e2cf820ea4171d443ba812b041a06a415080d28c8b194432285fe89271b5421085d30b361b5430685d2891b12342495209879e1edc39c520780e2148a902c6b107461c2a901c4e514dd48060358522a3ff04ac006820ca3fb10541fa51fb8d1213628fcc16323de47de03781e6a3eb15d47b851f38c3e4552762c4e91d8947c622b84d8a3df058c29151ed81e6435a8f5c6b50c76087c2d751e98c3a1bfa22fc45308be17fa8f3c14f0206139c09751e58d7e0cba8f1c5230d4e1a428f0c4c50d21477e24180d6a3bb008c05651db820604728ecc48307e9475e08e80070135169e2d385d2a3ab0c4434851d3820a063408e51d19616158457f51cf810a02b28e6c0910305472e10891c98eea1daa8e3c07b01760274399873ca2f704748bd812ca38b01ec05e51b3a3661cfa3b0c10702f604b43aa8760a387020c07580d48e073ebc7e98702a3831ea43d3879d1f5e1c0a8dfc687064146ee37291bb100e1e7c41f8702a37719e433f91b7a02646967de8344a343021c07b80aca32740bc8bc518b8486082287ac6ab0639417e298853513b5413607c8fdc990700ec82f4c2b805e00cc64144c9805e00b4615430b8c66129c30891930cca1b448d08633094e10c430891a50916464c332841509920c2c82690f507e5132631984a70862124430891a50bfe122c8c98665082a092c368804b2316169c26480eb1ffa46dc8dd51bd8a962bd28ddc08d01d63f8412b91b9a082136a8dbc08d057e03ac069861108c60e8c38c86ff05063f828cccb7f0b15132623584c908d9464e31984a7086212448d286110cb646e42ff919308d618cc2538431092203bc2458611061646dc8cc8d8ea3730ce48d0c6e7234146de1858307112d46d603f80baa3671d5409551b1844e084a8d7c6b50b61469621884a70c66160c2c091a50da2092c2e984150915469625386330c2219948d290d103a210c48c58045019a1a3c0e79017235b049408c51a78c56094c3cd51a5886246948d38490a35707a410851a98a8611b28d3c6870b0610c407782bb2332034c6c7808308d54696218848aa13303bc15d909916d1468e2728ca2a3431ba438c519f982a16d4606519d86161a428c9c24723254136184904c9027130427e47ff8d3e40a43ff8812a33704640154d8f881e363a8ccc247009610c48c583e700ee055c826519783d207d28cac2870411464e13e918ea323012c87b518f857603bc178502d8d2e40b28c6c0231fc1462e01d803508d546261b991878c121bd28c2c6eb1f910d6612c8358a30740343795005a00a0b2a8c0c0f3016545fe31c821d0b6145f608e917b8e921d4a8bcc6390bfd45de0428182a2eb022c0c1517381d602ca8b8c6930de545be1c9825f06b945b610f8322a2d7181c37a51698226050a8b3c33906011c2635883970e1145962f9835ca2c70ddc37e51618c3a1bf28aec6ab22b9437e19c90dea2bf18e435983ed0b592066358863f1031457619c86daa2b70ce417f515984aa0a6a8abc2550595455612a85fea2a712e434851518c7e0e6c387514f840e0c128a6c3711e41452e81785fea29343c41ad51158c7244528a3c0830055451630486eea28718241b98272a283081c2ca513f84ca0d62157c0b70c5a0aba89ec7290e7d44ee2fe829aa27303cc235513780da01c40ef513582b6136a899c06f07b944c625c84d8a25f0f4c26b42e58f1a0b92896c34f03090a4e14985fea257081c30c859aa2530d84893c2510691449619286c4a10f421c24f51238c021a5c3775121811a036a88fc2591f7d447613182652081446e0438fe0a23307fc14b51178ece068a88ac3ed0915444e304836f0de144460f08f24a21f4034378510d87820fba885c6f120de0d1a3f7c1131ffd01661e787b700b117363f7881a8b2717342c95109864a0bfa883c08b01a5441638e881ca207059429151018d2a16d436150ff8e5a1e3c17150fd825e43ee3a88724a1f31a9438350eb8c0e1bba869c61707b63f32847c25306d61bdc83bd06f069141d607880d8a0cf18f441550238c36150c37d501d81f6077a803c72d0f1e0b92802c0ed00ed3f9630086f69f73141c3604fb18c7a1c1a246c5f10919363e1e083f291fb00b447e4bc98dbe2f225b4c04521f1243e00c890e869710a41a548c18092407241cc0351fc920b636f8fb8904f1b847d845938b02164a412c6a320cd208629d9076903f) (ReplayFast.packedGroup 6 0x1c5c0fb52b18d1e0f3426d52af828e4ab6081812aa54f1a1c0e481c506454a8e9518d7b080636625f3d2a717ce341a955d05d0e9a0472954c0eb253f020c069529d8bee0a6c72283008fcf417435f8795066507de30e837b0dfe1f9c0fb929b89a20c0294cc07323ed2dde07480e118d91f9e30e837b0dfe1f9c0fb8b769e6318741bd922c9c0b150c1ee4b7789aa0c0258ec68706391f9e0fb861d06f61bf434785f70b02160c134922d09b62ddc6658ccf19c6335c0a88033080a1f9c14d8297198e4a541d782331c8a0d6c6568b1d19d609142e98659082a337c66d80e90086401a58ec6bf253e2dcc0b88b1c8fcf196c176865f05ce1f9a5bbc77302b6400414d4b4581f228360ad81e6935705548df47e78b0e160c11085811996338c66b8ceb19be3cc46628151006608dc35f804105fe465461980e70f6f41743ca832e8ee7056c24dc0f303cd07de30e837b0dfa1a3c2fb85810b0607dc12585d30cb6108420d829705f6136a0fbc61d0bee0dec37f85ed0b02160c2c38e0503ee23047f9919525321994078808307a3117405641f78c3a17dc1bd86ff0dfa4a6c6678e050bda33140fb865f08ba03dc14b8cc7239e02b417d8cad010631e463082c9031e0a944d541f78c3a17dc1bd86ff253633ac11580411c0a00d42f682690cca337c123828705de102c66092a903d2335c2c481f70ed61dcc7ef876f0eea1f9c3db874d042216fc2cf8cdb253a012c66b8031199e17dc2c0835b195a4aac03b841319c60f445068b7706c62d121e8c5090e4e126c1e852ab828a057463c818f02414aa626a8304a54f08c41158cf2a54b00cc0188cfaa547102c2038d72a0fb07a483e529f8b02160c4e789cb0b6a273294ec543239d381630e837b0dfa17dc94d829d05360bec32f929d0b0e18741bd85f7053a090c2c186ff0dfa4a6c14d82e70442197c17d85431c0a0fe420c8ccf19d630cc63c8cdf198a338c016819901ce0104115814f253e1c9a94ec5f508d64a72950c7290e4e1cd48ebc74923ad4a7e3a48120a53b16042c18ccf19d630cc63c8cdf19ae066422389e113bb277c2da89dca53705840f380f901e60a6a94cc5ed0b06161c1109297860e455a94ac01900b602b2949c68f09b54a46020803d18c54a3e04180d6a51b338c2ba8cdea5171d5c096528981063182943c155250b071c0ee4c958bda17d424b848b193e11d42718bb5192a14946535283838606fc18f5281825a3484286527f81be417293ec73b0171421e23a9086a4f71a3c26b527989060fc293bc58919ad49d60ab92738d0e1a3c27e52719b5e35266d286bf1a9149be0648490a4db0bbc333526ba0463812934ccc50b3e336a424c847109201da933c45724cb105c1ee526382d632b2446c6871119391601b8e44a4c31a1c2c18587063e0c841cf8220a4bf14bc5ba525d88b2135a92dc16500ee091c1218298a3cb03dc25950f784420c8273ac56714c539c62b68bb69cdf1a1c2f685f50d1e011c022804b0a06125448d856712192c6e3808b4f163539b617386629ccf05b459c4e498d1e1362722c10f18ef021480b496783ce056c26c492f80da079a475c6f919dd22de0b88bfa90af1c4c82b47998c7a3e9a395c89507691ab62ae854b166113de59785511671013601f804d1c910146395850c809f178c2f582ca809b010c7378c7718ea13d40208e5f008639bc63b8c7500a201340ab815924ba399c73885a90d7e39d2026c051009e01340208e5f008639bc0238c7706320c3487b8e670b5239d435f85231ce10146027804d0082397c0218e6f008e31dc18983191cda43dc10f86ad116e259c1c488ea809f01340208e5f008639bc63b8c7509ea497a026c0411cbe010c7378413009a496c028404d808639bc20a8e75082639c40208e5f000601340278e45023e1d3c3cb830d23ca399a028c0411cbe13dc0218e6f082a39d42098e710082397c0268051009e31dc63a86bf06320cbc42b86910f32132c3ec892f1ce614bc289525f808e0c6418686d90b5243da27bc30d1ccd13d627a84f70d21497603983f3078e0c64348525b86320c3436d525981ea3f827a5c2a91e95495e35a831ea4ab098c7df52538b3609147e6525181ea03f423546c98d921a4289cc0fb2271493e308924d896203cc236524b81da441a924c6570c9a17fa923c047008a076a2e6d2430b99491607c90d6a48718c481c50378c621abc81b52418b061acc8a9523f89b6118c26c47638e821d8a8b1c60f22c548f6355831ea477183c37e466b8c220ddc91646698cd6178c33448258afe209291cc7130e1148de3188708a46b441436052338d56419a918c61b245b150c37f522589724612833c6eb0d213f663d18843202526b612082f09357269c3899225136117364d89225134d168636085cd0b4120ae80985db06891fe635890568f8718c4415444f8b16113c3e187f8893312644d349a988360f7224cd225136212644d78693135a1c5491289b1093226bc34987c11359268e30c8207130b172c2ca44998c1e12644c289ac933f25cc0f0818502ea3b5a4c2d22513621c443e0c6a520ad126691289b1093219be38986fa8c431ba4358869089331a544d492251362150c4cf89a51fb21be41bb837b0c42266c4c2859b0b2a182c12883cd0b8226ac33787c1245a12644d0854720ce268a337c429244a))) (q (q (ReplayFast.packedGroup 6 0x4adc042829ca7bb0de482753db81ea02ca9ecc5e30be2119a9acd35906b54f5e1c98fba87330e647dd53d59d92064c6f653d3884a17fa74ace951dba063470b53d181ee4d529e7c159028545b635a916ca79b0a6c97d9156a797011c02281d8a7933efc2f98fa6a78f1194236803b20354f162eb8526a0a3190482853c3a78205fc0be901721ca1adc10d84c120cd4f0612f839906b94efe218861121a24b4423653bd810a02c29ddc6130ccd446612b911882af055c0a153b9843e1ad48f5831d0b660c9436153b7819212329dac10d02854ece12e821b03e1442e85f88291fa63ebc34b860122160d2433e85db20254ec630086970b194ebe10e81f0a75b07fc0f853ab8c26096414b53a9a70648321a5c36306951c2638485f327354e5e41485db272d4e9e12a86130bfd4e9620a83eea70700840128182a703008412b92b68f0b1e1441a510fa21e404a7ecc3631fb1484e2e79212a3c7160c8f151938b06464a8a4c6eb2291202e370880aa58708bc961534b82924d2a960c22b25814a762f2929ca1e31bac878536f88124e0a99bc40d27014cd606f936e8cef06ac33b42138456084a990c0e326694b767fa9320a423038c99b46ad80fe4b7227bc6ad09ed46a606f92109fff04347ff44938496124a30dc61b23514e4e0a59392a6f710349bd53a3829a048254dc04715354e860a692c6a673038c99c52df81c64b7a964c14b25914b5607192d498ef00d463b51c781be471a9cfc15b2039083e115820ea6b708bc0fa505f8a5a417a880c69b22014c7e122931ea6a70ddc9ad52f582c64bca21ac43526a5004e0928012a5c3054c97a527d88364b828cbc225232d471619c90f4904b1894412517f8d6a45fa8cac0df2389205612091949023051c40a478b84762042171c0e105c649f43c5499b8b9a266a9c8c0eb27214b4604192d0809b00f4026528f81d64a3a3ccc3a30f314436207910c878b10441e2476d8bce1db22d2c40f0b493fe601c8ff8a73b190406882ce901715fc4059028a7370e5c7df539985ce45629b0c6a526c14e5e7e98344a4730dec37e50818c6248e27ecc38502e23f641a4450f8baa17648db450b848e420202ac50b00aa143a9cac0f701654c7e20d931e899b1334348539389ce041c09753918106470c32080d2a71f00fc0a58728a71b3f34104538b88f206e405f53898c6619949c3c5e909214e16082814f032204729c1c57508f212729c0c23726ff0544394537d8c2619929bdc1510d7e144a002c0330f6a1ca400283cea6f303d49aa537781de441a9bacfb709394dce2f985fd09294dc607b845d239d4dbe22591c6a6db178c2f98296a6d703ec86b4fd784923f5a9b4c093012217fa998c0f726614d9e07e84b2a6cb18cc21893638c2217fa54dc15515354d8638a9056a6bf184421890d105670acc9aec0ef16d148062c285830d1e1a1c27c841107e115a62b48a7314d2156c53f45698ad22f042b18be08ad315a42af8bc68cf3056c0ee4677a5b6041c8d942cd80de4802162c2cd0be60b122f0c6790cee17829adcfbf26b317ac37f5351a6a2119a9abc0f326ab02147f05353814e096c04a53518c3e3f84232534f8c5e19929a6c17b0eba1d1a8bec10322f94bde20183bb08ea4bda8edc14723b516563068594a6970cbc956812aa6930fbc2d783f2a68f045c348534580f64d127e0c6171f81084e1548212925f01c4497534581be0272987c3bb261d15be2b985250add4d0e0f4820ca683117c056533f87760fec1e7533d883a01da99dc41300ed4ce603f92dea66f1124908533583624b7a999c41109060fba998c45901594cbe0d481e087a303dc1e842138b3e084a996c6c7241d4cae23c80baa413111c9049310853f10849914295852a17ac14f51b989c204ba009c01f0036004c01291b8a6531d4c993c749023d4c963a9874908d3051c234532382c64b32990c0252452088298fc5910ba54c7620a83f2a6371084291531988c602b298bc0f301594c561888300a6271164259531181ce111c04e530f87fa0f92986c24b00ed4c2e0b1930981da0792956c7970eb145f60a3917d25594c1e06f844708f2471a8b4c1bf22d14c1603d80df01754c0e2e5860d0cc54c069078142a5ff0c5c34848e38e2a238a97ec41307dd4bee04180eb01594be60e592d2a5ef13a41f252f5821a07440a148839106220403b52f3883a148a978c013003601da977c011003201da976c3fd08ea12728ebc73323ad4bae035806f24394ba61e183dca5cf1aa435383f2a5cb092c2e945af8c7216ba971c1170311021e04380890bfd4b862c883dca5bf11dc05d52dd83560a9405c52db835646d2955c02f25554b660e291f2a5af073c88352d580f6111c04f526d8c2649b2969c15922d14b460758fe0a59f12e428152cd806a03cc03b4481890212142ff52cb87f60eec1f283cf0f661ee28f4c6930de112261bd91e8857b121c24485fe85670acc15e85fea593139c09652c7820a0472962c02907d60882961c1e90efa1e5c3b881f5041a0b5419552c1808210042cf872d0efa08426afc14f023a357c28652bf8df21c620fcc22503d207e28bdc147020606bc0c8917aa57b12cc95dc61108dd3f5e07e8fd6a57301fc05c52b7852e0a7407a80ac9fe73fcc408831ea56b029c80b52b38116405a63bd29518ed07de30e837b0dfa) (ReplayFast.packedGroup 6 0x94ca15550d8a9a157c5f2550b84b20dd41aa55098ba619a29b6c61326da199aa83c38516f154161c2910aaa070d94a09906f23d14fd60a094cca607457c32c9114a1cf534430982e7042e198c333841f0ba51cae894836105aa1caa838c3250641164e31886a50b252d1e2458b3d88260fca409c8131679164e30685cb2606439c2c9866120e21b62522d36927e9204e4098a450a9a2d1a7d2c5071f49062e089808b03154c3620f930ca95f1c4c9024b538d561b72409c81316a62cae31894549027204c2b08b3c90272cac3cc8b532a062d1a280c1410d6e1904068839f05ea0764a5795050436085ca8388130a0202441f382cb101e0c7aa83c16300ee104c20e848caa0b0e7c81a54af81a2190407d80f9295d061e25c8186804b00840128188aa07152c59e55018cca19a43078718a9ff1a9438754fd871626fa83ec22520f947fe3aa877923fd53ee03d80b8a9f30a2c9bc535d81de4d7431980d8a9ef106401d804501de142aa7ac4ef091953ce30894f18e32198aa32d465217d503621884a708cd487e3258086a0b7129c319905a96ff4ec45bf9122834714e40b881a29f833f041ed921ea443183c2a192312046434c7e083db2442196410084bd2819531e31a825505ce531c14d54ef82064aaaa76d14117d9414e3759052a9d71b9c348543b86da50ea9fcc36527f14dbe071936ea717038c9c5532180fe4c82356c0e10d59186e2fa861aa8b71844a2d54418bee510291dc713247511c602084708fe71fcc88054e9883a12caa73d2d11b1e516aa24c4a709150ad615a94688c2b1854a2445978b82165aa72c0d11fa9115630786350dce07dc24482e704aa0dec22a54e384a60d12a70c36306ca2872a66c6b329992d865b0854b16c5537e5bf86eea9bb0f041ee4e6d8c2618d473654db8c66123a8a5c63322954a060a59280a9ab135c26c83d729a953662be86030dca18ac1298806a70307fc9c051558dce4552a6bc16903a54fb68b993ed08721242a6ac12700ed4f3612a93cca9a71a54301858ca473187491c54d184aa18d417382c6a99f05c49f0c53327c153361f68502a997095416454c98bd217c43315117a22e1e82a63d2fb05910a2613c82890bfd531612c82f0a9870dac4e454c18a1e443a8aac64122a952fe0b88a74a97b18cca3354bb8c26198aa5cc2471ff952de20f84b2a96b094c40454b3a6d20622a58cff9064119fe35a867ea62f021498b51b7871e18ac12991b6a95f41442fe82ca901318b42138808a85710b4a1554ad81a20762a55c5f3053552a63068fcca94f184c14c54a58c260a6aa51c55d14d941de83b86f29ef71be47bd549fa90e527c4dd54a182d6504aa4fc365142152769ca93db0ccd526e3578690a93338eca4bc6f91c7d19be307866ea92b18c438754939f5e1dfaa48c6311f4d4ed60a993b4a91f0e24a3e548d8c46202aa41c0b1277a09948224fd1a9063f42a45c60f0dfd3f46565837113250bd61cf8fd085e70344162400f85ea0bcc007876b03e952262b58bd8a90f0dc41b18b4aa90b03cc845548386de0db450854818c66129c332547f81a24342a3ec62b202551ee8148be2a33f467c6085479894e4142a3bc6b5112d50fe253943f28b939d611c82209ce339c42b58e749ce339c4536547586e21bcaa39c38915b951bea3794730ada15945e1547397fe158c5e7547183b2075404580d6a30718ac1c483712306404aa37ca8714ea158453150538c6a414aa36c07b01be027a9d3c635274d12fe27e84fb097e0fc2a35c38507022c2aa34c23b05e1519e9af90c6a8cb1fb41d9546387461c32a30ce6b03723b02a2fc3510bfd4efe25393bea8bb184425393f6a8b7129ca2cc43108d5515e3038ba2a8ab0e8c7d35453a1f604b2a02d369280951460cc8de288ab115414d544f82c607928aac61d03ee4552a26c6af0749512e30a859aa89300ec01c859a874b18fc1d2870ea88f016c0154f1f8d7e3c7aa01c60922260b5412794031061511635a831ca88717048f548e78d6e239a5d7c5b5175d51063438395208a05fc40b817d202d43c635b90f0a87f4b44247543d94321fd48808a14a877093c16a93f0a873021c05854379606087c602467f8c7216b22eec5dd0cfe0d12a1ac17502d6282aa19c6ab28630ce436e542f831a37e2a16c6a70b5950ae31688068b63012402585b0a85317f414c477b841a1dec3ab542780ea0882a12cd8f0915508e1b883b2a84307ac190541f83d60882a0ec397223d506e1d68f22a7930e5c9e4539b84b24e6a23ec0b508f950660b89412a82f0e7c8b65415873e403aa09c38104a60d22a08c13702cd503e302858aa81b406c2334fa986c63ea29f9c25307024fcaa05c5270bbe0d22a04c0850311501e0e181dca80b4d1c0c454038f0209d2a00c17114fd4ffe0c28ecc9d6b39640dc8eb4a75b095c9d653fb8c7e0e847d353f382d64fec9f953fd82d605d450453fb8f521e741a453f986c60d844cb53f7886211b29fad34703154fce1c383b4a7e302643058274a7df01c403582f0a7db03d405753eb848e0bc272aceb1037239529f4ce5103723ab29f3c19903363c721e1c3c308754f9672b81b91d65373e75581b91c9d36ce6d981b91b9d4f8e12c837506b5447e1ba911e9db30e5c1ae85f320713a467488ed9031a383a9f0c4290a4d4f7e04380aca56f)) (q (ReplayFast.packedGroup 6 0x16044d885d300de107c20a92d7091e27d463280b70f36260a632cc650cb631d2874c41f08a9439650d8a150b6a286284ec5eb0be6198a841c63521d1419676b81951bf53ece7d98e8ea0c703e49f5503d883a420a816c6932305407e7778f0504da37e2809cef11bf609b47844fb3833637ea7d7c60923d13e0660a944124493d1e7b88f4704da38e27bdc029043a0fc2728c5e3270d305603286eb1ca2305435b91531dcf40046774c1582820e5460a916d002e01a480883f11d3b1adc9674e519ca20e5460a944d0282485438c4e51982a0ddc9eb4c15872a4394807823d1fea4892609d08b03a9303e1b286f49817173c2e8807697f7017403093610a461abc25c880697cb18cc0258045086241925e5ce391dce063474e4ba7a0a240f25bcc413083a122a5a4d0510cf65392584c5c328592b261c49062900f011c0258502889b3dec7c04443889a110c40340ad815a02cc30980869507112423c91c6941f012c99d48b7916e29ec2ac8c06916f152c2a68a8e90830d9c04c91170bb70d9c89342b186f60c02155c2b10bb60aaa415c36904a220661c7880b8c5617823e2c62304a2182c40547c38a6243aa3cdc31d039a0c8233dc41107e519c63898818885b1ac442b424d849a2fea1cdc21d235d09365bc839b1692283c1b18671182a0e140b8842d0fbe1f0c1268c1324622e9ca678681068e1e8c421867b17ca12e42b08bcb0aca1e6c54147c38cf62f943e18c0f0d66160c1268c13097253aa3e1c39b1692283c5bc8671182a093460986230d3e0dec56482511fb11e6e9fa9029181d1cbe41e948e8dcb10e406684948cf719c42ae8c14855f094c157909d1f6519c633d8671150519ee12694af182519c61268c130e261f0a2efc57d0c02407c85f424d8bbe2a0c595824c8bbf0e6c5a48b7906ca10b43ef817526063f6c3d188350de61bd433993c488fb094ca8a44558b0616042e9424d849a181c3008609174e302c7e18ac8849b0e6c5a49513182a0e6c5a49507182a09343148bcb0c46303c3158b0920964862126cc150dda0e6c5a485e1049a177c129825116122b2430982e708aa20a460a8faf20261a845f29029181e18d421687c50e32199c24b81e3043e412c1ef82c908fa2f2a22ac39b1692094422a8ac88c4b0e142f0c79b0bc219d48d245e1a02619b43cd4455941e0e6c5a4836b0bc110b6420839b16922de421686130c4a304c91c837b0e2630541c29029181e19c433e948f1612115410f94c68ce3189460986e716f210b442092390e2630541cd8b49070a283c1b187a10cf620aa312ca0f07362d245bc8365085a20cc85f8c0b0bc23f0c3038ba68bc342fc37a8c0b0a7a3f0c5d3442d959210b456487a107362d241b088410bc22c241c094e3282619f4a478c15240a2a0c0b58a0e8bc31e841cd8b49103230541c29129116e283a216c7a107362d241b0884110660944372902d1612178460a87131826444c30490bf0ce219d46058345288639446078bcb17f61894216872e8bc30e6c5a483850bc240a48098c0f0c52078c5e583ed24332f942ae8bfaa05b0e6c5a4836110821e84419838129c619d433e9113291e304c3898c149ca30e6c5a483830f322a0a49fc245041124f6131835c873724f41cd916e927b486449e8377182524f6584893d182a40b45648b792786418a49ece51073624fc49e839d06ba17dc358911d20cd4866728839b06ad418e31590630fda1e9c33692189ca32a0c50781e107364f0c5fd816d1d9e0e5c2b28c1487372fec5bc950d182a40b456486eb141e0db4a9f8353069e0e741cd8a8303c22c2466782d51dfa4de49bb8df11ca2026405b8ba726ca2f2aa9fd50d29223052a86c93f127a15942ae8a8317ca05f40bf901724494f0ea868b0916f254fc60a838b15062fec49f893d278615745f2553faa1a4fec584553d84da30caa86cb790712305435894c186fe52523e1c7c32a194e5e042802aa05b40b4a0e8c14a05b24fc3098375127a40b45fd93e304b21bac95b81ff0ac215945e58a8302fa05fc80b914aa05b0dd488f82590dd6283c5fd902d182a0e740f08b79272e07dc667837118254e5e54193650ac62f2a816d02d182607dc9cb502da23e2fec507837f0a6a4e5c2c18581181e302c300902ca72f2fec12c86eb26ca15845e553038a6a283a33dc69f0d42303c9208be48bc34c0c3508be50d3e303c8258bcb0c5218ec8f585830e02094433e8b790e3217041c286e70c1e19ec60585ff0f46181421285e0a60717f434f8c0f0d422f949818bcb0ac22fea33dc251068a0d845bc450f8d0219ec3398365070a143ca6093970de154ee41486f0a9c353844df837116ad54e601c8037060554de254926e9ee72dd42a48b64954b2d3c5524f639ec61be47b9506fa0de538aa24c431289154d61ce9494a39707a48e59196aa6716d44125531a0de42fa2d0c69d07c618942d0552f86e251923f6d1130fda418aa96c09728b93ee634e8fb8aa5710541f853998c264e62a5ac6e5296954a62288660aa4f1c64333552586d6274a9b3c66126ce198aa91c06f1fee4942a34c0ef056e51a2a90c557178d441688291e8aa3f0d941c2910e8b4316d42d0551d8c66122aa8dc0991c81546630f8466aa2f0e9c18e5515871a0d22a89c36b141d45fe1f694cd222a45fc09f902eaa2317f424382ceaa1f) (q (ReplayFast.packedGroup 6 0x4ec0f0851b8a362f2450a8b5124c62a2228dc1e1217628721dbc039060204347e2432d85b622342f685e5065a1994aa781590a3e2592196c039111a1a1c2f685810bca161c2e785d1127e1b3c936866700ee4354aa742db85ca146c16d42e58d0e1b7432c86da85b70ab4675865919dd0ab634385830b660b6c1db82ad0d721b7436c85050fd6227c24b865f1a3e0b941968c110a36332c66383af217e20cc38f95470af1146e01c841d111a1a1c07d816300ee08e4981432d8d7216cc34386dd0db2197c17281f30072107424b86970c02141444685b90b6e0cb4134851b06be0bf414890bf106220cc3fb871f0b1e00cc9b58ccb198e31e4619814d01ca0cbc3c8879523ae41740cd857912890cb634385810b0e0cb2172c41d0d0e16042c18587170616e4172832d84123fe40368d3e85cb00e444685830b0e09a410182e5237e498411082a124360b7e6658cc7065a1e3416f42e5883a056454d80771996331c06e82e5065934fe038831d0642254c94292689a3f1a1c2d983b7055a1b7444f87eb06064dac93b4c1f99ea16246944c1d88b20f724aec68f09b9227e3f582ad0d0e16cc1db86dd111a17b42f286652a9e056444f896512ba2f56269830297630dbca0149658b02161c01c82411b6208224aec5ed0bca16cc332888d0b06161c4ae823b04420baca9c807692bb553c343831d129e3fca4a9c5830b0a13c41f9494f81f24a1244fc6870b660edc156851f0db91fb62c185870f16553c44686870b0252bc40a8301021a4ed4970879b21dd1fae15686870b660edc36e851f05b60edc2c082ad0d0e16cc60687ed17021b742f685e50fd61994168954f02b2227c568836f100a20d43908bd50b02160c2c3823b210a0bac110489f85da0bbc84247eb85b60edc2c082ad0d0e16cc60687ed1702254436e8505092e227ca208b5106ca15e43f5871d0dea181c28b8bad17da129c2a78bd08fdb16043f6489f855a0edc34385b30dba16046068a890aa6145c5f642ad8b660ab48f847ed8a7628522ddcd570d7e34fa156c3b70b02257460d85b3055a1c6493842ad8b02257460d85830b660edc5c0954f183216f42dd82db0d0e05643f6894f210a0bac1778ad106de3fd444f82ac929f17b42f2841d0e321982156c5830b023064586862717020b443498953129e2b4417886092226093c06e8c1d10620ca43c087890e5a09cc156877103f11fb62c086930d0e0bb4174823b15a22c3418e837f0fd925761db82db0d0e160c300927505a2259460f8bb112de0bfc1af91e9106a1c844ae823b17ab0c741bf83b492bb160c4b28c1f0b660edc4ae927505b62234aa78bb10bda179438c86610606352407e815326792ec62c18581295e25bc68f87191ac12a3e0aa81dc92cb16d41db92752a9e0b6c2c1871912de2ec4547896502aa33ba5d8c5b30bca17b433085b50b0625742c08585288205045aa8bf306ca3584a578d090b1235f420b83dd1b1e129c6c683e317a925960d4907319dd25764ae85b512c92ebe5d78bb09f8b405c2f28585242e02947e2551384da311a93ac5b323e317942f694f0a14f2b542da8ad292d314a426b43b7867216cc2f285ed29e20ce416d90a7076e160c4b789690b6617942f6866123e249d46b051f181fa1a3c2c08585295e0be468485891afa00ec20b83dd0a1647c293ac5810b06347e1b890e4876f16cc2f285ed214e198419c824705a20b6c2c085830b0e30645c08c1b0d2649d46c6859f1a3e08847368ad1222620d4390836f064a0eda93ac58112aa254407e82470d0e1a2c2c18411210a142c93a9190a14f0ce438c4c238b020dc450a4c1d8b02254416882eb05de2c34568911306de20d439083b107020e1c5a89441151125be5c185b5170925a64af85b512d125ae85390be85b716cc2c08c1d0b0630842da8c23170e16e42db896d12e217b42f283392866146caa886652a264dac181896f12d6331c6658c79029a0cbc3ca905d05b6039456b82911865544e2f685e50b66199417e936b2a2555462d9897112da160460e8583184216d46118b870a3650cc19c94af06064914a89554f8d0e160c2c3831f0f1646faa89c581183a49de2698ff3a4ee330228dd43306721a1c2c085830b0e0c0417f815f2a9e090440a820905ce3fcc1778221021a01dc18e851b25c2544c9da554f8bda1794332936b299d553634385f70bca0a64aa582e705da0c841d3950d02760744877554b8bee179414c82e705da3fd2aa4cd0704da31526a5d5490a5a352aaa4cbff0a6e2e82aa3cc110a5a3012a6fc0cd0921162ea6f858aaa8b03ac03b4d358df234d269dcd091a7609b462b5543847e3fd2aa0c6870d1e1a2c0e381c321e554ae2c185852a5554fe2a38b74aa2b14bc6005513839a43baa86c6870b06161c110831d0f360e9a7f9c6870bee17942c185871fe5541e34382bb056e0c72a67cccf19960ebc66354af8b02161c142942d848208229fad387278b3fd40f093c38bda17dc1cf9261038a0b2a9c3c687063a0c840aa81c70bda17dc1d3930905914cee18982ca9fe73fcc8df530383ba0c740e38320a567340c2c48d78a4331a3c8d2c41909b1460e08992b2a24f13c424550058bda17dc8028ff4a22f31cc6b682a91a3943ae2f685f7042e0b22632c5ed0bea01cc255814307ce123a05bc5830b0e088434385ed0bea) (ReplayFast.packedGroup 6 0xd7c09a8035064a1a1c2f6868f0b0216141ee923f29e6059416880f50a1642144b5837f102d1c7e2c0858304961c7a217d23f07b90cf62f685e50cca1b4433340ff816e0ce407f8177026a02dc8f880f5051653e49f5916f06f905de09a80b70bda16042f2858706720c1440a94f081ff02dc07f86d5252503fe05b824b01fd04d605b858307260cd421782fb026a4c7c07f4135826a02dc0bb8393085e0bdc0f98325055a160c6ae83651846204c19e8b5481ff1a3c2c0858301fe174a09ac5e50bee161c2c080b702ee0e4c19a842f04120bdc14d939905f60cdc156858312e22d5c5898965070204d41b187ed263e1daa3f6cc911ada0c241d38ca9035245f23b5c5870b0202dc19a842f04120bdc2f285f705360cdc4b8896505f61a3c07f41358d1e160c09a8d5c885f02dc0bb8393066a0ab42fa85810bca160c217876b05f21fb42e990e9083611ac3f98ad716ae2ecc1b0889f9882353c2238d528fe717d42f2846b0fe633e46208d4f1aa6111c557826d0af234923f9c36506de2a7a3f6cc551a0e35741388ad706ca2a7a3b5c42f02ee428238fc41b0ba510be05b8393066a1a3c2fb85810bca160c14e82f90e3e17dc2f2829905ce05dc14e80b705f2552c13482ad1a0e34745f38c91232e07a43b587510eea08342178309222e35b41c3838114924a9c675442f8d0e0c8c65483a703524aba1c9c339016d0cf63f993b082ef02dc156868702ee0e4c9eb881705f210bc84580b7055a1a3c2c0858319d6092c19e871f913e174a19ec33d242510be2f685810bca160c03782eb210603b40788ceb0cce1b449724177816e0ab42c0858302ee09a4217806f0e3e0ce4972471f8bda1794675906301f61992217c2690bee4fac217833505ee3fd428d8fdd208a1a1c1a783b68a3730cc663826d198110be2fb83551fba30cc667826f198d06962c3858500c6511a0bbc1a506be05da0d2c1a5016e17dc2f2851b133210bc14d451b855a33ac2fb85e51332146c14d41a5816e17dc2f2817706be0dc456b829d05360bec2178c79033230ca0bbc0b70bee16042f2858702ee10bc0d2824304120bdc14d442f82c21a1c2fb824720e63fd41ca9045076f06fc19141a58bee179414c88a1288207820bbcccf06ea02dc19282ad0b02160c5688ad315ae0ce4300869715aa1a6c88286c2816f17dc2f280b7076e1c7c17f81a502ee0a641be95392882332c66383ad0fda334c4cc8a2b069e32b40b68ac482ef0edc38f81a5016e0bfc01a842f195a05dc134837d288245bc66382d50b9a28dc0b68b02913f106c07f442f911a39141814177816e0edc38f82ff055a17dc0bb837d25a20d748b78a95113e331c6308313054a33120bbc3b7195a02dc4468945016e0c0c8108529076e1c7c0d280b705fe0d7c1568581023613549528a8916a2287450a8b7f06ea26fc0ba81771306160450a90bf10523f4c2c18a1910ba332c66380c3075a334c1cf89b10c4e094ca7185df085e003a5a8c097016e0bfc1af858102e2069c3b4883506ea2d5c85f8b509513160408d8529012e02dc17f835f1802302450590bf10661d9c0d3494599ce0c0c4a28c09141614ec5ff4945806a251450e8533024a4ad45d94945806a14d429889e5024a4ad23f6d53d198106961db82ad034a46fc4a28a550fda49824a2c1a50d0e0c7c4e980b7060623c41db82ff111a0ab444f837d164255340b58e45195906964e980b706060edc38f888d0bee17940d28a551982331c4a28cad1c8a0a64619826d15510696478888d016e0c0c086901713a6046c5c3858117021a5c300871f05fe0d7c2fb85e5208e0df45908299014e025c5ae853d0dee20cc3b381a502e22dd24a7c23f044125160b68b74913f1a1c2c18587063e46fc1c982210fdb08fc67547eba17231e23c8c42108a91e3611d8ff48e3f0edc156858f99d6146e32d8cee876f160c2c383b72a9e03e40aa851b04760884173858f06fa45bc2dbc1bf03b9163e05b82fe8af3196c6b0451b876e553c0aa8687129e0c721dbc3b70d0e146c18f815503c242c40f3944100de01b42c7451b862607844979260876f1a1c18e8321038e0782196c06f00da115216dcd3b0bda1a3c2f2949d08ba4972061c22f046633d205bc0c30072223415686870b02161c16d8301065a0b44aa7824102a604341048965202e0b9c1778ff5063a1fb40a083a7229219e40458c65076e02dc52a8b750ac62d9205bcceb199e0dc405b43b796262a448518bd6865b0b6c06181f3111a0ab42fb85810b0e47c449f8245253a0d6c19693f5299d0cb62c08b81170e2c849d887e9105e549485f42db818617b42c085e50b0e52bc16d893f29e10b6ea5780c3055a080c1ba93f519d6080c17e868f0b06115409ad31f01ff108426d40c380721a1c2c085830b0e0cb436e86db0ba224fc32d80c3018a0bf41ba829101fe4e1c0f093c3044103fe156888d0b02059c09b8135202e03fc045851a81ff17b42fa85f7012a543499d82c8818b049c18040c38d0e0cb436d86dd0cb616042c3893f0ba2173c16d8039111a160c60580c3063e46fc93082210582031418081251f89031614881e101fd030e343832d0dba00e44468c0b0db6196c2c08587127e17442e782db076e0bf41ba82910af2405c2c780ff018603147fa95168b1f22349c38313200915e615685810226))))) (q (q (q (ReplayFast.packedGroup 6 0x163601b85870b0a022c087802a8af350d4a0089828887110c6c043938726336a284c5810b0a499a221cd990b3e345a1c9ccc50b3e33aa19ecff319d505de0be817f202d04d6a708b212a4a2e1a07fc6d104961a1c6a8833c816f161c2c080b703ee03fc38b90cf0412179437d8687026a1b6c2688302826b0ce407fc135088603fc1c9850902ee04d41f185790cb233aa2bcc581142a02dc0fb89990c0a286c34a8583143217b42f285870cca24fc30d83250e3e44042bc88230df2163230dc5ed0bca186c332476b884215ea284c177026a0f8c67580ff026a0f8c1c985090c3733bc05b94cf0df2339c446865903ee16042c3893f0bea179466f8cc70ae62b3428d82d501664b44585830308ce43ac0938c828a1303fc09a83e3072633bc32c80b703ee16042c3893f0b061c7c97292a509260fe420a861b19be33046638cdb19c603a4021857719ce1be43778ccf15aa0eac2848cd320fa0c1c662461b83ee1a3c56684d70a860db437c80b3113e2eaa2c7c24b21d115ee1248454872704d40bb83e30b1d05de0bb83930cbe04d4221c3e319dd0e4e2c1858121ca03fc05b81f70af60db40bb85b3026a17b42f2866107c6110c1c986f9199d15ee2c08583214e2b421c9ccdf0b06160487285f50bca339c2bb8ce30af614e423683928af7339c2fa85e527b64de42338cad0322134c63c44438b02160c8cf43938b02160c5d78bac842f16042c3942c82ef160c05b85b30bca17b43318177042e07dc853813501fe160487283e306da30cc667851b0df20bf4673819b18f1085e2f280b7026a17b42d9866502ee085c37f81f70b02160c87280b326aa11641c983e3a116079c0aa81e100e249821c9cce7195a3fcc0c882fd18f1085e0fb845d016505de07f8135042e05dc2c080b70b6617942f68c0d0cca07dc05984a717a2152460042178b0202dc2d985e50bda198c606813501fe07dc34385830b0e08247fc807104860c741909285299e1be4673951521c905de2c080b70b6617942f68663181a19942fa8177042e150c23742178b0217b42f285b30cca02dc3318c0d02ee129c5e88583095e16141f88c1b1832254422182171a56167c1f18d0d17da0e4c7f68d230d7e2f5469843938d0e1a3c1c94217816e07dc2c08ad10b0630644aa89510d0e1a3c16a826d161a31242cf83e3042e30da221c0b703ee16045688583183225544a886870d1e33d467e82d50b3e0f8c5868cf3042f2fb410b8077072704e428c84fe82ef16042c28bad24ca07dc2c08ad102ee33d461a8cfb04de112c67c86f91a0505de0fb858115a2160c0bb8c3b04d6310437c8c510a7243920bbc26d04e234a4692844b1a6904d607f80b703ee17b42c085e50b06161c037806d0412174c09a81770cca03dc25880fb0726146c56843938b02161403783dd0b0e07dc03682090b06429c5d78c1f072630d404c90e487271624a89417780de160c2c0806d0ba6161c05b81f7041217b42fa85e501ea03f43308177214e0ab49288baf07264acc37c84430b12311c1388d4e888733fc61a844719f50e4e16d8589088a33fa16dcc47089235ca156c5f50b0217942c28e0508da0f720bbc06f0b06160403685d30bca17b407e866105d63fd407780f501f20b442c380b703ee08242bd8c1915a22c341278627184a33046198c61198a09c41548ccf076a1be430d87ad19ce110c5d6413580de160c2c0806d0ba605dc03785830b0201b42e985ed0bca199407d8cea81ff16042c18b81170a25bc07f8135065a0ab416d80b70bda179407f866703ee16042c38b850b062e044b78135127e1a54554860517060e4c2e980730836079c2bc86f905fe0c9488088230b1b1fdc2c686ef998e09ac66745798bea179423380b30a350e4e5be807103ce4a3216dc5ed01fe2df42c08b850b062e044b781350d0e17d421092e508aa01c411f8523064213c42458f72855b02dc0fb85810b0e2e142c18b8112de03fc09a893f0cb243a412580b70bca1bec0fb8aa90606134416d41358b062e0c34d858117021a5405b81f7155218142f685e50cca34e43318b7d026a141436088230fee16341358d5d0df236a492f89d2826b02dc0fb8aa9026a16042c382ad1a0e082403881e719d50ab60fb8aa9026a1a3c135826d1aba315437c925d016504d62c0858700da03dc104954881ff160c2c08b8112de03fc09a817781f233aa09ac0ff0b0616045c0896f19d6079c84581552a9d03fe2c085830492174c32d80731dcd02de05b833901fe2e1c2c08b810d2e18042c18b83016e04d412583250d1e2e142e9871f0842440440e871d12d21bba09ac0ff170e04d407f80b7064a0ab42c0858317022e0c19c8b852202208c40e87f70e3a4ec485f81f306be0c1209ac0b705f20ab46ae80ff016e17dc2f282fb170e341c09a8c55053a09c4554413591e617dc722835b2a4a2c8207fc3930e3203fc1568dae81ff0e4c07f8135016e1a3c2c085830496174c38f842102ee196c26d89711c8a0be42fb835b29c235820bbc24b21d21fb207fc135016e0ab407f83390b02160c3b5824b0ba643a417c806102ee15e43f6c5ed0bca549a3b5c2f91aba0dc442f81778bee39141ad94e081ff04d405b85ed0b02161407f83930e3e05dc3f683dd0ed6091ca7947ed8bda179420b866505160f5c9ed476b816e03fc1c9871f02ee) (ReplayFast.packedGroup 6 0x11ec6c0493b8ec605ea495c92b127614b44ad49ab808a451a4b7c15f25e525960869016876f417c4b283b692d316042c189dc92cb14bc2998ba8876f417c508852b13c50b6e22e9394841b282429b89d880f314e429d8b9e800717d42f280791af20edc65885250006311c2378195140227642b882db1aee4dac66b400380f235e41db8cb10a4a17d43478003190200dc34385e50b06161c2c2820d008a020c96892fb005607dc233810d193a2a243e88503082249e23e8cbd913ee14ec5ef420d80f2000c64086870bda17d434789650922125407b8411041a25a43e884fd02be2aa24b4c68f12a6135a4b2cc6900f21a3c4b284d712d211e423d8d731ae210744a9496980f235e41db8cb10a4a2f0c2b98cd726d635ca4b2c3b7196231a40d980791af2149434786870b06161464e8a890fa229d4535857309fa140c6b9841d07e11f461db800319021dcc0e943b78bea1a3c0018c810d0e17b4087858d076e311c7228085008e012c86488070312327424a903f15122d3c48c43b7800632042c68097076e17d42f2807908de31a46bc85ed1ae6124416d857308f22e2a3bbc0b303ee151203cc3b700f119ee0ad90948b1b01142c6420d8b06161433d409b956e02645c8407999ae08346b9800319021a1c2f685f50d1e160c2c2815b03c2079c0d4806f01da01e46348491196211e41f8809b1ae2140c64e84e9176d08366b98003190215d4106409b9ae6000c64080370bda17d40239183037e31a4248847914c501e60018c811ae600dc0b484d11aee1ddc04d87d10e761d444b48c9d008e04344b29017010601e463480e3265525a60838a89025925960ad8037008e0434877878f838a4c223bbc003190217dc2f281511a820bec17c8cfb1a9e1ddc623829d032609c44c9477780061dcc640420d89a235da04dcd7300063204204850d1512026c0868c9c8137000c64080370bda17d42c1858509c22a242718c9d1ae2011c9da83f729be405a001ccd70006311c07983e28007026c001818d1962335c10681c303c10836106809b00061ddc0c68cb119ae2c7434393c5250644da3bbccd70d5b03e41f1409b841a350408d8233045e34a44a28cfa80070edc6b9820d1a8205340018c9d0206047404d80e92a9e34a204dc103007e35cc1068d41029a00bc2c185850e8e1d343a8905d07f20ff46b891b907e5000e106811b00060c0a006c5870b0a00d49cb4003876e35cc3c7802f0d5a08346a0814d000631a401e87270e661ddc3a68047023617b42c085e50b0e161401c8945023a04040038105005632c40428c47013609a449f866480071ddc3a68047041a35040a6800319f600e48c192c71961000e3bb874d12ca34a41db8d730f1e1ab4023820d1a82053401793a1023a32c4001800d23061c9c01a8fdf188e09b40fa4965841a35049d08cb10396541c9bb478f841a350406e80e901c6039c6948c69188e335c4b48083038a344c15b80d28eef0edc6b9876f0f1e03a407187771a5231a468989558476208e15b8ff48f1f0edc6b986ad041a35040a6802f0bda179482e8043008200f46b88d1318d21e3c03a84151fea0adc332478f805e0edc6b986ad041a35040a6905d008635c43de85830b0a0fc44a984731aee15d425046ad87f210241fe89551aed0ede66b80fb07c508361068cd685c301ec04d420da12e0832163c2bb25ad083666b908b0f1e34a41708d13058e08347ef87770e661a1c07980ed188e31a4411807b0136063465883b703c10b1e08d82c700c6016c07980ed2a820782163c16105c2344c3c78d29044e08347ef877700820b1c017940703ba32c40e381c9193a31a40a3913d0d59208e2c0858704d209b48c58cfa8f1f423466b47779ae616042c380e901c6039c6948c69188e20544118cfb04d2465a170c2c71ae608f47fa82e101d2038c69482b718d10b1e1fc82c685c30b841868c9d028e0c1c6b2896f005e41743ab877685c308f47fa82a1060e35941868c9d0b02161c4b287590eae1e3c3a082e11a520adc63481b729f602fc623847308ee20546b88cfb2a5608c46bd42e1847a3fd415083071aca16042c3822d19f6082417b82691a9e0eac170420d8ea608344b2c30d060e32746b2877783764aba1c8c24b0daa43a2163c5810b0635cc20492a31aee1b54972420d9a261ddc34385ed0b02161c4b283090e1e35f41638d7b04560e4410681e919f60ce4121820903ee1c621c8cd650d0e17b438780b70bee0a8415482a307220e241c78c691a5203bc4d5835d0396441a4d5ca39038a335a163cd650d0e17b46be8d130bea1a3c2fb85810b061b4432c92e50cb635cc20a84211a520b1c6b8848b09f235dc15184e308ea2baa4b2cd1300821ddc3a9802f0d0e1a2c2c18c9d028e040c957812f09c226ac694822715a62abc03780dd12ca46443938c691ae20a941f091b095a7051c081812f09c21a1c345858300e605948c88d7723ce35c24b2c6870d16160c03780dd01e246444b28726955f06a4554c1e519ad2a2627085830b0a13942748d77167a35c24d5c1a9209a335a4ccc04104561c9a4b7c041007e344c1868c9c92d3082c4b480f9064a1a1c9814969864a26aa4b2cd7307fa35c24aac9531ae12516a578300913f0a449684823810649623f9c22904191fb63d790288f5b17b42fb933b2a85186e64b81ab18c1)) (q (ReplayFast.packedGroup 6 0x17942c2849b08da0f744ea8419089231342bb89ea8937000c2948b270935186e2fa85ed016a125c24780e30b021614656861b001a325c4278e4518f219e420c83dd087a476c3a687bd093d19e62948e488c3714a407184970bea16042f2858508da30cc1ee807b0892027420c873919c61f3c2bb849c82e717d41ef85ed016a125c24781730c3614b44f4461b8bea0f7c2f680b5092e123c4f481730a5214ac03f85f507be17b405a8497091e0ff407185e50b0627bc4f981f70df61bfc4c6835f093e1f1c389873b016e270c99080bd05aa1fb2250c23f059105ce2fa807f07be17b405a8497091e0ff407181730892186c96f87450f9e128230dc43d0c3606a42c0858507ba01cc03789f303ee02cc0ee8c328c3714c44f441738bea05a41ef85ed016a125c24783fd01c617dc24e87c70e764ce4990817306be0d6c4da817513d10696079867882e7038c03f849d0f8e1cec3e48733013a4b6c3f187cb0faa1d2c2fa85ed016a125c2478173034a333c6208c9b1a9a03cc94341a58a5217d42f281a508da27520d2c1a90a5206940798541964e07720d2c1a9016a186c671938518f24ed417c84e1199605442864173835214a42fa85810bca1614269841907ba11b42a081730f5a186c6698c79023a0c240d247ad81e6513a0d2c14d1995015605a80030bda17d43d68055195a06944868cdf01c61fac673819118f2134c67185770812277421e8b87091e336c23b849d0f8e1cec99c816d17852e2e300869720552e1e05a8b5d8bda17d42c18a6293bb243466f80b50bda17d42c0858507ba01bc20780b3091e336c0fb89dc8fd724342f685810b0a133c26a8463155e31e41ee818f00de333c059828b26f906966568c330fd6065426a8ce680ab1eb4001805516ba135400180b50bea17dc04a803b0d0e1a3c3458b87023243cc0d28b8980ba079a5c3c0b50076011c877813b03c12d7659391f716b9277623b89dc96bb17d42c085e50b0a0f7423680fb21ae1a3c26c85e50bea16042c283dd0cf611b2593c03b0d1e16042c2807300e20174035816329aa0f7202ac0b5000617b42fa8583121a0154531c4910b4901563d6805493bb27745c6853517112776299853d178901562fa8003121a17b405a848f14c61a1c3478b5d09a6135427c8b87164e10f44ee8b9f000616042c283dd083606cc99c873f0e8a1f543d280551b4214942b98bc280ab16042c184e30aea15bc5dc8bbb00aa16d46d449dd9b0236146c4857513b92c9e347868709f217d42f680b5091e2e2c6c08d85164e3edc9b74b8b97162e7e6c88d9509c614945da4b8b8366038c99c87450f9e4dbc97685731b412e1e347868709f217d42f680b5091e32e46598cb51976138c2b98bb696bb03cc5ae8b81a1ae39225aec0030eef03cc2318776964f038c8da92db03524ed464a4a638b0216145938a63121a32d42318d9503221dcc6444b278b0611cc2d280f308ee32cc59384631b1206445068c8496af422c36e4b278b021614531c3dd00e6126a486c5810b0a105c60e47ad816a000c2f685f50b061eb44868b57010a4cc424885a513b21a1c5ab800d0d1e160c00185ed0bea02d40429331092216942818a6301e64d5c0fb803b164e2d440b18b5d016e501c3874b5d8e022c6c0014b278bda17d405a84910d0e24145da8bbf0a6a323c6ca8ca70372204452f8757038605dc3a0870f1ad62c9c9c5838f016d2d5e00185f50d1e16042f2858516ae48641ee84d926d611b258dc0b70d0e1a3c2c185a50a062d3c4a6c94d16352d5e05a80030bda17d42c18509092216944ec8b558006133c2c185a50d1e1a1c27c8b2116a214242c08bb917762edc5aa8b5d0b6a2ef438a8b57016d2d7600184cf0d1e1a1c2c185a509f216045dc85090a5216145ae841b1c0a2efc2c5c6970b152d766cc85751b452d5e2c18bbb0b022ee40018529007616145ab8bbd0d2a16d42c58bbf253238122c5c6010b152d5e2c18bbb0c461a7c2c08bb9120a1c5c0f08b5f177e05dc30086972a3e2c9a5aacd9d0aea36925a8cb5109c6139464f4b519b0a13a46524b2182aa45a2486c7ad016a000c34385ed0bea1a3c2c18c7915d6124466f85a508f2336c48684cf19c64a3427c84e3176d298e2c08585010a118c8999318921b160c2d28c7915d6337c673819b0ae62434619400d808e0032486c6870d1e298c4868503001b044c0064aeb8b02161420b850907ba339c22c8aea961b31e46738aeb833630ca56bc687049215ec32d8d5100ba41ca569c74b023d2abe34785810b0a106c2174aa98df215123d6c00309aa1eb4673867b151317d426a80b50bda160c24885a513b2134c34786870b06169427c8d951b4215d453147ad821e000c34385ed0bea1a3c3d68e45010a012c86488072662062424589d9207e2414484855d016d1eb60018a8909a6160c3d685a5155211ec33d8cda8f5b105c2c0858507ba134c01e80b500761a1c2f685f50d1e17dc2f28583092a12a40258d8f09c213f40a98077044616dc6718c330ae200b406f819f199e0be417e8ccb02a201442068ceb1fae1eb466382990a360b2466282a515252aa69008aa914c71a1c2f68bb716362f0c2af80b7245e298a554c5710cf6338a544c5f50a52000c26980b50bda17942c1849108da16944ec89dd0ae215cc6c849dd971614cc5e149d988f2) (ReplayFast.packedGroup 6 0x2f94427444388860152250c0ed0d0e1a3c2c18d8f09fa071454744438886000a171c5090cf61362164c2c905c6110e07d868f0a12259a171c2c901f614242a082c90076160c23985a5082e142493584d301f6110c0b181a905c6302c023804518ba45f462d42e38592160c23985a50d0e1a3c97a82e318e9110e0b180fb0d0e17b42f286630942142c36c92f5088631d2250c583008a01246358c7318e2318c2cf892a88871a1c34781e505c7071428142c988e600ec2fa868f0bca161c2c282c909a6133c33c846d18ea01148e18083038a07048cd42c980761a1c94c8055042706dc36d816101fe016c0f341b78bda17942bd866680ab17b42f2866080a7000c0298055000606dc10942ad8d0e1a3c345805b01e643ca109c58308e616944ec41b7800619ec28480fb170105ce03d82e2817f11cc2aa946e80ab160c23985a508f6336a029c0550006014c05f8cdb02e62e1a0d8c5ed0bea12420b9c5810b0a05cc66d40bf800616042c280bf082e142407d890d07ba10f40d88c490f92471a0d8c5810b0a05ce20b83dd0b06129c2d240bf816a000c2f685f50b06298c05a85ed0bea160424789ed0bea17b405a848f0b02000c05f841b0d1e160c0b985d3036205540b1880d0e7106c6001841b0b02213c2c283dd0b6617d464192cd249e0ab4294858a82e702d42f685f7049208fc6958d1505920a944d040bf8bda179405f815b0183400433240bf8eee02d45ae8c851b1616042c2861b189200bc05f840b0bea17b405a848f01c600f42c085e50b0610f42369345099e27bc4f687351b0a16e40a78728817f02d42f685f50b06298c6c0405380aa02d4001803b0d0e17b42fa85810bca160c1ef8173042602fc029848f1b32030426989ef13da213c2da89f10dba199494c880e818302fc02985f507be17b405a848f0bee160c64480c11ace06c40db84431a2e0b3c1548af0836f0c3465081b722f906c66b38c89005e366420080b5007a350c11b814d036234b45bb82a7075a43fa0d8c945060503062fa85ed016a123c2c18587017a1e2c22189ee817b17b42f2866480a71a3c2c08585082e142407d83dd087a014c8e381a9017a513c26c40bd82b6014c2c08585082e0f7421e91c703524072029c90d01f600f405a8c550802014c61d80e1046a02f406081550b6d03064868c2d018230a40a394ee8183243461683df0bda17d42698c4d24e6139c24a89e6817b038420b890d007630c405e8c2d03564b6c39f874b0eaa1cf205ecc3100fe08d4070840101f600f405a8047153605548778101021a30a4955814d187e3fb41218c37186a0a940f480bd041e1df43a14053921a105c05a803b094230c403f81b10182014c05d873f0e961d5439e8c2d008e43bc407810d187e053461440c1921a142462880fb01820a843c68c37055231149438c31036201fc616852509d21d82250c90d07be1a1c2f685f50d1e1f3c0df8c2d0a06125427489e68183243405a803b186206c403f80c10e7e1d2c3aa873d185a011c8778101021a047461441b181f606c40d58c45250e30b205fc3df017e037c07084a1121a197461d40bf8b02161420d83dd087a0f7c39887350e7e4d14250850901f6243432e8c3b0ef202fc3e4c1a90a811de615082a52a8630da250c5810b0a106c1ee80b50bda17d425047318b02161420d83dd087a0f7c05a85ed0bea1cc40d491c70ef212862478c4b08c62c9c42792cd049208fc2508d2d054a345a3bcc90d0cb2315a39ed1db020e30a496487c88e630f7c05a87310ef21cf403d84a10f9f142407d85408e7b02d41ef87790e6216042c2841b07ba10f43438583017a1cf4399809d094203ec32c8fdd03ca01c449485d28f93134c62644a18b02161420d83dd0bda17d42fb848f1896118c4278b27134212849664779883600ec56b4731883600ec15095430e62345c1528ad71a591cc61509543121a1974398802d186e0a9461d47318e6203ec1509543007a34343bc8d0f0466126ca278d188ef303ec7ee473181f600f4152865d0e623f7469147318452126ca278d3089370ffc9bf42138b02161466f84170a1224341ee8c33087a00b403d80df013a1cd4398873b017a0a841099543198a0a9432e8cc684271d2c01e8ceb0802084c67184d318f2476c64b849b1996053411b872889370c3466282a90612334a109c4010ef200f43478505266e136466582fb198208c49c78c9706120c346698213198905ce1ef8055016a17b42fa8497091e05cc24d800319ce133c1ef85810b0a27b43e787c90b66106c702858b8b1627ca3e7cce307be1a1c3478c9709fe139c4f347c98b0627bc2c089ed0d0e33ac1c985b513e20c3436e449b8006126c3bbc0f30eee2c9c0f347bd88c6186e94c83dc8937000c02a81730bea0f7c2f680b5092e123c24d861b099e1a1c34784f916421ce65a889e68c3717d42f2846d151219e224dc5f507be17b405a8497091e000c427803b0bca43bc24d861b08da19e230dc00307be17d42f680b5092e123c427803b21de126c343868f099e186c65c84f913d2279c0d9855d12ea02dcaa0870e8c37000c26783df0d0e1a3c27c84e313cd126e1ef86870d1e134c08684ff13ce13546d084e7194d05ce1ef83fd00aa000c0b9849b0c3519e634785810b0a46941ee449b8a5217d41ef85ed016a125c24780030b02))) (q (q (ReplayFast.packedGroup 6 0x1432001c0030116014c04f8b27014703b40f3409f8116014c04f81b700061a1c26780ed21161b742f685810b0a4a64702871903c2072438740538006014c045809f0182028c2c085850f7a014c001808b0146142463680d318b617b42fa8583184e063462f849116aa169423a8c6a8183028c28480d318b607840d480c102aa45f462e40c18bda179406040a381a6028c5c040d389aa2834051c5810b0a01bc2cf409f8116000c2c0858508360f7404f84d50b6e2832050c1072501027e0018053036e022c04f80a10cb6034c01d86870bda17dc55780a30596550c18e40a383c2071c0e19541055a2e22050c41b01a616142c083dd0b06134c26786cf23de316c2db8c710ba6138411f8541163a071c0e18c5d22f6317a04fc003083616042c283dd011600ec2fa85e501da027c05080a3099e058c236844303c9028e001808b013e1a1c2f685f5024244dc0e481c50e1e028a090c003036e022c04f841b01da011401d85ed0bea115403b871502aa028e250848b16350286022841b0b0216141ee803b0bea17942c384d50145027e32c81b6811706dc02980030d1e318404580a10cb6034c04f850905921362069c6d10e3d027e00181b700a631840508c791996053466f802f0b021614045841b07ba10f466380e90466034c22a86b90d9e338c55784091866084c0908cc500821c9c3998749013e001c08f41219996331c119954305420b0416f83ad19a5034e6658cc719be31e40a685850b02106c1ee8045007617d42f28587047e09146628cc101a6338c267846d010600ac080811f25861d3a069c041198e03a463c802f0a0a1024557821320f902862c085850116106c1ee8045007617d42f2858709aa0284051c46d0106049401540a18cb2022e045865f082e03c4486850902423304347851b014231e426c8aeb0145028648685f70bca048414c851b19d6160c2c584170a12339c078803b09a616340508cad199605747f683930a4a2b02045c0bd0116337c022803b0b0e161406980e71866020c015810d2a9e022c02285850b0e00ec66f80d301ce30cc041802b021a325c2698ce309aa339c2bb895501de1a1c3478583048e3ff42078cdb072613fc2738be281a704846608955198a07a4077808b09a6338c2c68ceb19be102c1188031008a00ec2c3858501a630cc041802b0202043464b814b08e1034e662804109a6338c6758cdf08163304118803101a641743eb813d199613549bd857719cd04f66758cc1198a00c406981e9048e3ff420792c119b5034e2698ce302a2332c1238ffd081e0e4c1eb8cad0b0613546738449032a277a045cceb19be102c63c80d31866039c05e808b029a053c66594f719c5022e0908cc112aa33140f4804119d608c4018803b0e4e1d2404591d31959022e4aa8cc501de01142c385850116460c0158c97020211c2069cc790bda1794069814d029e332c67194f70cc9034e02285850b0e00ec041802b020203ac63c8cdf19d6048466082310d1e0e440748cc712aa33140f480d305420aec09e9183195a10bc08e87470e9a1dd43b7820f03ea336c134840f12a648fc8b9442f83224c64673413d92aa1a1c19140d392aa01142c285870076020c01580eb0d0e1a3c94780d3027a046496b8322827b17b42fa8583027a50921c8cceb02423304118803119be102c1c887270e9201142c285870076020c0158101023e31e21c8c68f0b021614021803f19b6325c2078953085d048667585ed0bca04841c88463128a1992231c46319ce0e446658ceb0242337c34385f50b0217942c384d319c61b7435f80bd102a52bc619846d199e067c22489e088c733ac1c88121017a13544a2439199d6048466f85810b0e090c17d820905ee31e41c88ce3029e39242dc846325f516e60178ccf04d2102c2fb85e518660a6c073819923ae26644118cc48723011401d85f50b0217942c28419099e05941ee954508d90486022803b0d1e16042c284170a1203c41ee8121048601dc0b294d48243160c2c58cdb08022434619802d0b02332c1c88269042e3fe46638cc501ca09bc66782fd18f22bac0a681210e9226621c8cccb046e160c2c58cdb0802010c2c08585082e0f7421e890d186602842698c79128a2bac0a68cc701ca23f2050c5810b0a105c1ee843d121a30cc2848ce70d1e338c26c858d195a065403e80a10e6a1f542b8937a836f014c0db8cee8147134c2c0858507ba10f4619803b07221d3439b876f014602840728009198e4d6ca7b8cca872331e402285f70bca160c8ed93a3192e332c4a9815924b63fb41c9899485c7092c7fe42c9921a105c32e82131866331c07285810b0a0f7421e84d3072231e46658aeb029a028c39a874b0241084e2c0858704d224fc28d41b7800600ec34381b705920b8c02a841b0425167e2db83dc85c7000c34781b70592142426c890d18ea16346d58c57032a32fa164c03b0d0e17b42fb84d3099e19e42db82e3121a167c2a08045038a070416487071636436480b45b78bea179492644438b0e161402280830885167e62d8c710336309a0dbc003036e058c84a82e28b17120c2d242e3899e134c33c803b0bea1794171846c88870b2401542e381e6058c2c3858518ea0114041802b03be0b2634781c5038204620dbc0030592110c34782e30b02161420d83dd00761a1c0db86db01fe) (ReplayFast.packedGroup 6 0x14a439345418afe004438f8037006a00e44b688b90ef624043c58541060a23b41ba889d10b2182c12782d5013250ec61c8c3d0efe202448987990afe1dec4808541006e00e41828375113a216404c871f117223b416a878b00ca018c01a81dd1bd915062bf88cf0afe1c7c45c90b511da54e41af8381064a0ecc2bf909b12c21dec38f88b911da0e0433c894b0d2a24043018541128254e419290b506be094c3d587a90f4e1fd43ce94b522020d1448989590cfa1b0c36285b30a0e457c48f478b8f161c7c47b478b85a215fc3bd89010e3e22e4008896d007644ac4a5857d0c0623b485a835f06ea216446793f3070221f41da87a7296a1e64489477b8afe250401a803b28b6244c2a489308ef339641528ef68edf17f42354739896e149a398c67911c119b63588397063918567b38e1104e23d022bfc42d0afd165e1ce88e28aff165c00888f110b6019403181e70afe1c7c45e8037006a228447b82d506da3a0c6f68efd03361be4782459786f642d22bfc0112472228438f806500c600d401c88f703ce404a2a0c57d0afe252c2cb8958802b063476d40118a821de4476873900221c5c85a86f90e4d00463b786150ef22384302860f0dce1cc4168866d049e09a4315871f006a004400a80391a7642d41bb8267117e0e3c38191bb1036109484d85ff11d254e4317832522022392398c7390ef219b43b7824f0c561dec85a8377109a22fc1c787030efe426c9f8873111a91dee3bc854111d91de639c866d07121dbc3bc8699291e0b543d747798cda1dbc1c48779291e210c39090b506be41823bcc5410ef21a7c84d860f0c2a1b9c33683890ede093c134862b0e3e004400a894912ae18142c1862f216a0ddc1af88cd04ce4f4c8dd477585aa0e243d7948e8edf1dbc85a46e18c1e1b823b7c5410eea1dbc44e4779a13625823b7c5410ede0dd4467476f86be19b43158541071e094c8e095390ede23b23bbd52926cd1dd61af866d0c561c7c1bd8377111642ac4438253238254e43b7c325076519b62a0871f117242d41bd866d11091b8638b86fc8cdb150438f88b9114a0194031806700d20ddc42488a3215619b438f8035007618a4454945b1162229c29c876f108119b638f909b116a1a642a088b906ee228c12888a500c601a4033806510923f6445745e1871e1dda2a0c7750cf2150437682f48a8300dc01c830506be1504370871f0bc2238444588a5049e18ac2ef842911b11786a9c8325006e00e4182835f0e3e19b445985e128c919b6a9c8325006e00e4182835f0a821de444c8855104e026433694028ef30e243159539064a00dc01c830506be1bac2a086070d2e2e2c4b5910f05aa1a8444d924111251dd601b80390eea0dd41824775807644ac2a086070e3e1ce43ba88a3119222fc31583890d2e443c34c909b11991dd601d912b0a82181c38f877511c220dc4524775807644ac2a086070e3e42ac3bb88b3108e442c3b7c171115d1ce61af90b48bc30e2c4308f8111561574457459b8c5e2c222a0c5410e3e00e401d876f0b36178446a88a711f6223c1c486970c0242d41af8375234e230a2f0c03900761dbc2cd8779216a1c7c1af83750bc217642ea860111c222cc464885507121c0c49b88290a76426ca3a86930e71178601a803b28b61c7c3ba85e104a642b23bcc0350076516c448477784a6202a2a0c6790e3e00dc01c830506be54e4192854111aa229c47d82d5071225aa2f0c8190e3e00d401d88a5114e42aca2d85e10c5222a23bac8c50ac2231a39cc03500761ce447f45978c1a00e401d85968edf1844309888e8ec30c944b5474f807200ec30b859a8b17183c2c54743a1523a1239ec03f21f91ce6a2d89110ac224b22a0c0350076516c2a0472780ca00dc01d80690e4d1cc60328037007601a42a1872789be487426e471f80ca018c0338069002d19e601c803b0c3718342cd45b9835e391a2dbc68909b91286746942f1da911c686e8f3a85eb0df485a401788e201dc25085b705ea005a2cfc0d10c820e7c16582c50bfa087c5a4401781a219041cf80170b3e087c1f99373059654e4186900103b1167e068839f002e4e7416285fd1692414432e91ea85eb12842db80d108e201dc97792f10b3e0bd22dbc47100ee1504238807727f624544a18549126515062a089230aaa241a2cfcc150311162e38b86fa8a83152c2b0890a894311c403b93fb094224cc438855912451286238807709424fec440854d128512862b2854b10ed11c69fd80450096128423889171faa142449a839f110615344a34471a7f61284024847111060e7c81a89210ab624d2284c049008a17f42f882ce894312842848541120a157448445418ace158448c45098092011c35b8323073e139e27385650ada2422273c86b0ac221d2250c04b00920114023864126e60b3c1cf8e9d094215ac2b28918894321bc2ae887488e3158c49a446381e2120c2594443881e5372217c07507d20882200c0d700460084046808f1ff6509c1f843d782fa4f021c8c02d007a49fa16fc4c70d210b1e16380028593000c9b882c7879a257215dc0350b0e16144d542ad8cbe33ba109c003079a49ea107d44f09f907d69588002836f0eec1f2415d8ef604aa09ed05d0eae4aba090c40120b9034e07782c681830b9422a409f89ce1432045c04712c9014e204849d2112)) (q (ReplayFast.packedGroup 6 0x1ad42d88848811b1ad431c85b1204e0fb48af821d027e1a342608439222a12540468644827f457c813823f043a0fb435a86390b62221c27c94cd027e056442688910929167e2a4854d0a96151c45386b5115618e42d8859f15fa28dc81383ed0282087437284c10a05167e31c91eb03c6087c82583eb14e60e7c2cf80d10fc6197424848ab8a9215342a58b4f14d22bcc454c39f028245b2453cb0f17de257c546850117a51e2621884a720a22bf486880cd016a18cc24587eb0c22248405b83eb07d21ad43c48abb1fde2cdc4508bf50dce4d9412b802b0276229c2d485c706420cdc03b48a78dce4d9425384310c2218cc332828904fa1654a2e8e0528b522861c083651142082c2d4866505a20aac3c3871d217e53b2450c6ed0d6a248485e88970e3217042e3866717da01dc168896b026e41c23c4c431094e414457e88a117ea1e245f048a184d2434406689210c6610c4253848b0d6a0fa482887eb016e1b9c9b288a104ce087444b85c7114b01dc451c137066e0c82450c6330862129c24583eb21a203343f58263114600aa3c4d0d1019a18cc21884a709161fac12788a1124202dc1b786090a5a201441888350f021e243908275012e516c6c783c10d6a22941c08b370dd6228c9b282630055229605a83b105560c94105832103a20c72451c17d072a1ad409d8c13063d228621882d528f22bf244ec8490795226e2e586608d4b1a9436d4899810a060223ec36b08f9186630c825906ea4f8c1038fc3256d22560d681490dbe4ab440f4893876e01e45fe408b8296053c73c40118022022a448c011207905de0088176911f0044aa040ff802203fa445c011141d221e008917e8b2700442c9488580225352440c011229521f6008922090f30044878487780225102438c0111535142e008850a90d7004490b486580224472430c0112325130600884c090b700448794859802243ba42ac01120310cee008833a909f0044465480f8022203a426c011205d212e008901a90930044820484780223fb241bc0111fd500ae008802a80ef004403b48278dd60612411c0110c26485a305c7970c15206e137826b1c012066712826d1e89203634b8fe490171ba4a4d45018022140231fc63f0c6e088236fc1490255127623c849c800b2c8425c8004893b15cc0dc849d1f6e4c122efc6af2a69003e018800e806f102401b449b8086126a1c6c6df0bbd0abe1c682ae8b431a542d0472b87021caa371c6e32a1d202630994c68f5f18cc3d740c1883e030203cc52f00f102fe38080be8fdb08948e547eb886254da3f1c6412a2106de1fd81b6812b10e404a47d786de3eba3e7c22526851f2606f94fa89ff12e427f47bd8382492a3d7c431287d0276319935e806b506c782400b8022108412488ca800b06fc7ff4001888e001439a809d0002002c01a47ab850e4de233cc1b9028e040c2748679251500de2ba80368f1b3c940de8e5a8f170dac83b411586460c7408a815688fb05ac23e477b9d8e06ac73947618972145c26c474f888e3c9a27fc04b008e145c35484fe8e63416c86384a70c2210c431985850b06000c98e83cd091e516c928929f05ce4b4228ec01120b6431c12484a70c6610c4868848b28ce03bc20a8feb0d1e1a1c22a851d21aa13f2396d05b218e092425386110c6610c4a2e846701ea0f34001902520a60bc2392c3fd081238ca06ad0e301b20354259808d0c6a4d8a38fc473017e51bc2a48a7e8deb0044986467d8d6e454a33cc7410f7602ec00583e48c1700b4073872c842307a40fc85b50421175e01680df0e49168e2b3856d14d515fe2bf8c170a7228722bfc5370a7a284a2a0c023004e06221c3cf25075a3c521a2c0f123bd033e0a5812c812b0984067809485eb0ddc18240698f421e8c3ef88350a4e175c37a40679c9e3bcc1528efa80cb1f6c7e98fda80c7004403b850b04921b6202cc01101fa3f5c28586d8807718344c2403987de4d241f985a3092100de0a784e5037214346908810806b00cc223840300b10046a9c8011006e23c435880390cfa530401a4039a16a0d7c2a080390d2e180401d86f7105e1fd484d8325006e23a400888f10a8200e434b88dd22021b1447285071fd212e446b403ba136182a01ad0b506be00dc01a88bf0e3e22941298541007254c41a240398e6200de01b8541006a1c7c01c88a306ca54e4192867928ca22ca01bc0390e3e00d44518037070621843cc88a9115e15244584039806e00d4318806300720e1ca2a88648073018c01a803b00ca221c89588c90a8200e442540638a82018c01b803b22560e041b29539064a019c42a8b2b10f2508c44a94a080cf54e4192854106ca5192032c26900c700d42bf82f4806f004438f88bd00c6228416a80370cf22542031c5410e9e181c008871f117a00d4469838100ca018c01d806700d244ac842869710b614f4847817112651d3e008871f117a00d446983810a820194031806700d2240c3a7908510b600e6a9c83252a5d00de008871f117a00d446983810a820d943b09538806b150436f80110e3e01940318037006a00e401d806700d20c141af8375248622f4450885b0c12093c49985350ef6240c3a790850afa1a5c37b88312856516c48a477b806e00e418280112486216c2a089330a6a0dd445088f10e3e22f41af8727a8761e04418916a8c17) (q (ReplayFast.packedGroup 6 0x152c4fb48c987a600aa463c84b08d5231679e819f1bf5230e79e81911d1d164e38a8592917f160c91446f582c203ec37a48bd8df23b5a415c609105522e60b88ecc916b043c8bb48b38e2648e2448c0451121028620480a0891f17bc2fc848e916300bc95048af80961054171441b8cfa4ed215cc0f7082e4c4a144c1eb0572012420d85911ff20a2442592e882af044c0ab46418c82122a453c5e50df522962bc8a4891471c0440d87dd8fba2af2450c9f9112f1574500488795ee157457f481b9036152c2a88ab490372b142a38aba90272cdc2a38b428ff703bc03b47e98fd225eca5f8a408fd31fa473389ba8fd305ac0ba8a008f4f1a043d38a8717d2157c5ff47e3a48e076c0ea80ed00ed08fe024823f00ed1cc640d87308fbb157455b47a78f4e522453a47a78aca528a3d0cdf31e2e0664743427184e21e262c485c48f0f1aa40c347319e8609b470f46818d0215642a9854d17c11a063408a7f0a8e29ca340c5510a9629aa0d1c767034519fe73885590aaa154452f44e789ce15a232acb4f0ca902fe05f854b0ab22982339d2ef25e2062232ac94d154a2ffa0d1c09903450afe15f90e30bfd191649f82fe8b8f0ddc9ac451d8a3a1cc4a5e45c58b8a171c5684639a38a3fe468546379ff2456a2e2cac7157e15342e2462584a60e3c1a445c7957e152c56345c59656289a2e0c7132045167e34884d70a4f0f3400144b582fa410a243c6950fd2442223fc36f04a21892231c24504960c0a227c3250605110e2a8854b17bd097610f825c88531adc35a8d8e87db03dc14083eb810e4d02167c03f27260ffc87d409f82960ffc04f4261820e06ac0bd415d8d3e1a840ae8f8117b6152c5f1415d8d3e29e42a58a808013089c8ff873f0172001c004815c84bb18e48d783eb01a20e7c167826104ba00ac09d941686c3090417f43478822118a158c1710bb50926340834684774344954945c82cf05c429a878a8247049c0b3408d897204fa01cc54d0a9200e49fd81230c6e515481c808d145a292c51d842d14ce14b4064817112e9023631b94550b061ac42a68547011a08ec42b8a70847715342a393fb0c6e51542c1808d145e40e451e8a4d0a5a03240b88976824700e49fd86b10a921534091863d1f621e6481c8a3514a6204c3898a8b0a5a03240b8897e82472cac53240398a9600e45c180390a8e152c5f7854d151a3e04409859f0246308429680c902e22862091c54b0072151c5f786e70d6e02dc8a941198472507a01cc59f0072152c2a48b4f0a9a29a45b28f81165a048c5b281191f022cb41c0823b156627d40b8852f28261e847e987670f4e06841d9811b064a0ac211dc9f502e21caa091c36313e904667c08b2d16ca2f5c29680af01930d94a0987a300d220d433986f2815f05c44fa40398b3e152c2a4854d0a8e02dc0468a7300721e245b74039816e023453982ab02460fa435a86390b620d841a58077026e05145cc852b16de046411d8abb05aa032469b8f791d7602bc01c81310d720cec7bb87591eb61e5c11b832e819302dc0468a7316de2aec06482d50c720d2c1248d271ece02bc38b854484932aa4124434b895a49ba124cabb173202cc708809913fd02be05b808d14e62dbc55d80c905aa0aac1f486b50c7216c438c860f0072199424184ad00ee051409b80af06961be47308eb90492382a1a5ce631d76383c124c1311f964c12057c087015d03261b689fe80730aac1f583e90d6a18e42d885a90cb200e406488a48477048c1f4811905561ad431c85b10c2608ec33190c50b52229211dc0b7011a048c5cc852b16de046430983610c723fbc59b823b0e321b9c2ff825704b60922155c2190b8e51da124c6b50c7216c437383ec84770fa435a86390b62170c85e900926fa086438b8483095a2fd403b8607181e0d9409b88291fa650cca09816329ad046635a823b016e02341b0812307d60fa408c821d28ee197401c93ad174d046635a823b06c202dc150808d173214ac09183eb0c7216c415581190056033424884ad0cae0bc412d82d10bfd046615586b5047602dc150808d16de0d845cc852b02460fa431c85b10276092403b82f10c260b447f78119166d0b463738d1084930324214423b849208ec44b41198276007c05b82a1011a2dbc09183e90d6a18e42d8806b27de046430980b509060af4450827b0dfa2fd2155c2d1016e02345b7836117321ad431c865b0cbe195444b8491041602d4a348fef166e094c1c082ab0f0e1f743ce834a86c302dc046812307d21ad431c85b10bf211fc243843906c2225c9c4821d0432213409d8b6f085201dc08cc44303a6056c4248118888702dc9a3442981f20bbc0e98abb02d205f43958b3687db02dc424869086c31ad431c85b1024602dc0468b9907d216a42e185c117da110c451852317e616cc2fe85f9085214ac05b8b6f06c204ec42681f103e6534c3f887db1fa61a4425a852702d2411459b825306970d2c4ff436196de2fcc2d985fd06460c841bf8395064a2cdc009884d03e24eb40f98abb29a60b541b090a50ff5048e05b82a1011a1ad431c85b10cfe0e6c8d7823f07da170c2e085c517e62fb4a248b990a5610a409185f925ba2132091d4491732180c34a85b30dca125424580c9092e01dc2278137079a0f2c015812302324b5c18f816509b50fb631c86e50736) (ReplayFast.packedGroup 6 0x65c0cf8de2929340e41be494386c60dc41b68a9c928317942fa846691ab0eb477e446f8bca17d423748c99096232444e4893a4aa12d446a43b7869e0df2106c3b7041a280229ec42f1ec901e603c88930a7a14d45cd4937831e3b52499c15927f643da31fc1eb0c7d234e74481991be91d0e3a188d328a239ea498c075240d24b66fc81931da906b67598f23035a3b52495cce7199e065c6564923824a2162490c0a701524d4214ec5e50bee0a7248fcdf503263b42147d347069e52ca13ec27d051e17fa48cc5e50bee0a6a48ad4550285244e2f4913a8bc7178ca5549119222244c6dd819f1d19244e0ce93e71bf124466f893e71d0924361ce81d89217104c1fa429384fe0a4a484c08525c511b630f846c85970b2c3a34907872e0c7a482c5e92851227644e802a92071b3c98d48f191e203a40728df4920300bc018802d1b7923fe19e851b0b8914de00182951876349469c827119e914c652d8a750a622a12295c52b0a6e29f21d2d3fb0d620e943cc92a8874b03ac04183a5238510de246843707e509ae2c4826b0b89175e2eb873b232923f601f803d1c8d1d7e11b875e91f7100c90447fb808a1fea3f9c04900ed07a60f487f291ef041c9a548f19bda039c78048e59dae396c0d58eb691af01140758076912b09041238302909f39340dc8ea88c7742fc34b919886630cc479045b18c7616c2198c3af1e290b7619882dc8f1309b43c44847a21a0fbc1e384dc874b0e9406b42e184de0b8241bc14f028e3ac23f3c5870bca4e341814121808604823afc40d0fcd11d69968142885f041c44a440f8a5a14ec50541e58c225032057c0af19c223942b98ce909a231ec2078c99028e040c0f2842f0a9a11d2217c1e5015e33842b98ce911ca134463d840f1932040c0a38cf1085e156423ad329102110be37486e717c2145c38c41e5815e1b9c670857319d215142fc85e711ca133c2358cf10dd217bc37584e10aa2151c1f38acf10263024248836b01060794668440f815e33842b98ce911ca1b9c2678cd90a8a17e42f3846b19e21ba42f786eb081e10bc27085510a8e2b3c3d388131812122c24887eb06d6061c04188d719a21b3c9298fe719da30042c48cc2885f103c0578ce10ae633a447286e7099e33642a2843d0dd217e42f786eb085e152c2a492cb19ba13c45678813092205c497c8cae885f02bc67088e50dd217e42f7842f17c213c42458cdd08ea2f1a217c0af19c215cc67488e50dce133c66c8545087a1ba42fc85ef0dd615549658cdd09e22b3c3d38b2f092241440e88af5071e3352207c0af19c2239437485f90bde0f9c2078a0b13ee1554278848b13d1103e37480af07ce338447285f90bde152c2a489f5224e27fa1f3c5510447151c50541e5815608f20c3c41309e2056429140afa532061c05781e504461ba434685f90bde179c37387190cca170c2e887a70caa122c1a58d8f226a20da111c6e90d0a17e42f786e70e32196c36e880f008a124456741e5815e061c37485f90bde1e9c32a849116f207240e291ef0da604f6342831e815f02bc0f281870dd21a142fc85ef0aea1e9c32a8da70352122c2488b7902c61344267804b01da07148f78c931afe30ac03b80631956100c1118d3d007e051c074813c85971d44957418783c205043468685015e13f416581e5030e435a165c6850d1a13f4922823d8dd217bc2f386e70e321b3c332420fa48a19920f2c5731b59061e2fc85e70dce15142679138815f17e42f780af0aa2152c0f28187028202fc476849083cb1ba42fc85ef0dd61e9c32a84f720a2124457a81c92121061e05785550a96156434686850bf217bc28184fd02c6104c1078187092202fc6cf81e51ad20e145b041e58dce2f3437485ef0bce0dfc1cf8b610e322bb41b286cf0c56094c8e09068830f104c0b180ed030e0792107c5f90bde1bac5948a3f0922061e0e480ed201e211c81a40af8dd21a142fc85ef0dd602bc4098b430a9a15245248b2d0282122c248820f07ce0c7c19180ed11e102be374823d1ad2083c165884f038632dc0c38549015d061e11e8d69041e0b2c42781c719462b3c27081c3196e041c09987530ebe0724637807f0dd21a143738c0902f614ec1b58d971aaa367c0c392be85971ba4455420f8dd217e42f78491039203b434092870d1a1a14107423d8dd21a142fc85ef0bce0dfc165848b092203b447b9051038a0c7c1918161047a211c4458837085e103c1f38d931b3607ac6ba8fcd234634042c48bec91ef17e42f782cb092203b4245837f0dd21a1434083e711da0c7c19188f182c2211a476c0ed151d0b2e37482cb109e22ae2a69520909f1ba447642cb959e1a141bf88170dd21a342fd85ef201e050481a81610a0613f411e84131116213c7bd80ed1a5e0b2c1108c6f054e1674455943691db1c7c53448e98bca17d423548e58aea3392471c4772672482c0db48e19bee064c76948dd91ba238411a82271ea1238646e8f4904563d7246ec229046e08cc7a648d99ea6089c7af48d782b2222a195d2ad0655235689f802a91a7063c0c98dba80130a9400445b991a606cc2dc48d39c9606e4752467987fa11d433c4819829619da38dc71b103239042228e309033111c2248f9e8e373e7471c844b1f45000620180008c2b185438d8818802b005470848cf938a23362a389c69197)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc75645558aaa3b3c0dd8ea4983320dc7454c15845208cc7a74c13981648ca474c003079a23a2607c84909b1302e432835c97fb24643484bf584860c6a2cfc68f0b3d2fbe1e0927c97db085c18247638ec63ce25f3c6870db92f560f6942c8c9b01f403f8db68567438c32b864d05652b2e5ea8acb27112f5e2f485f10cc92f5631984912712170c21b4bd3a21a3fdc95d494f8b86253a5b2c6ab0d2123562f585f30cc91d8e2ba8f328aab06bc0da8eae87530ea478b88d51e150986130876325b507ee2aa8b6f0a9e2d920f8c1fb03e12f46542853514e92d2e4438b0a959710542464a9995960dcc1b58a9895972b2c1b38b4a979b1804a2b4aff95fe305a5e2cdf1032a3b325dfc1ff05fd2eee34e8be88aff15fc5d54bb9a266473a5d9c14b1765117e07b845f27292ece0a88eaa84fb09f4968445fa236117a5d7c4ab095a3ff2409c4f710252eb634286dc9333266479e475f82a21d7a5d3c1491d612e7e90f9258971b105c20883ca96bf1a4c7dc49a9935249943324439842610e258fc36d145928de2218a3695471544a9f4a978672456c35594b093671aaca754439a91610e22bbc5771e79232e4658f3c9343188c23fc60908fd26261838b52930f26244a1c943130d26264c489a1152e0dcc58f4989936626241b489d0946f3cd42ba8f2e93170dbc4c544b1896212bc03b45558aaa15445af481b84ae00aa1d4c81b07560ea477d481b9e1a0ebc77f45779e7215dc79944438ae215cc7964439971a3c7422184390fa33f445bd8aa306e6272221cc6550fa209643758b79087209641ad904f2752060c42a810f09b1110e5c68f1d146e1f4422186550d021bac450837310364f8c12c861302fa4adc0ff8880971b083451bc7d1146e4efc32a4a378dd609644c0d3650ca91f463e889810887110c5fa8547146d232e2b88f388fa326043e88f1d11962e1e27b813491971f4446583651e39232e3e88f1d06d6274c1b588cb138d2e0e2e1943291970dac46547d18a7614b4505852d0aa21f424c0cb831e3a249c57f8981170d2bfe5c68bfe930326045c18b9f041a1e9c32a90d1245603445fb90c115fd2e7e29a855d13f12e3629a8a129707527c58c94c316f526064c08b82970f2ce429a89ba97071c647904981a93e24e24bfc4f7169925f64be89810b6a25fa5c0c0f129d12c763248b1c96f3184c8184b778bd217c43334b63a5a202c49ca808909212d862a28b5525a243425aec20d19d12d562a284cf28b52d3e05388c896932eac2998bfe968f2eac04c8acc965f18bc5974a5da9ea297259bc0351e212cbe578950881af00849d980d6965b000c225844518952c9e1cf831a81ab03c406a4b1d8ca617fa58dc9050532096c44e4b0f982e18ec6064b09884210743324af79e0a03946fc4af1884210743344aef8b6a2dfa576c04500961232175c8890c710ba617482eb00ed2bae1be8ad785da0bbc03b4ad183b20d3c0e940c78c6a031c8ab4ac7a18e1b3c560c61129012afe7e98ab38702538a1a5c34b0bd24312557c04703a505ce153817280c701140314aa78bf2501254ecf3d0ae63cca54dc1b31ca52a3e5258aee951b3d5c15182a71cbd28ee0a081e0802b005474949eb8bce17e42354983947e152451d471f8e3e260a2b1ca8d13d6158c5004a8d8a9a155c4f4471f8e3e2a2e509856514011c7e2a68559141502fe38f946f017e29a2000c0e70001223e0e4888e8c77180431d4093812606221a5c6330695168e2b085a2844b08948d54a8986ca54120e5c1cb0315241e3588906950318cca24463f847218fa02cc41d00b108ae31a90e6842308ac108498392f2260c2a5897a915751bc05f88aa930b021c4c24383870653f2535c0ed2115299e0ec93cb022600aa532d2d105061202531cb7d16c615845b84387870e3c2252ec48d036213aa52dc6eb02ee1a42529ca530a9215545ba4a4b949615542a58aec94972c0c2a48af293eb292c52d89f50a9627a252dc5490aaa282a529cb6116c9292e50989eb0ac22802004cf091cb60384004426180fe09824c2c9851fc128de2218c08946b17f40f8884c945b228c40d8acc944f0a447f3806d0411283e8e192a925f64b44218915493e316142c185f50bda2d1a4f7cbab173626562ae8b90919715744e24317862e074a450c8a107cf284c1f389fe914322841f388ca926f27bc49b8e8d032e39ea49bc9ef132a24da4f7ce85132a3c7241cc94105be179c2fc84668e9f1d3c6fc44a1894220e46f1819b1cf520e60ca81911b7507be01081ef107127b676a81af1d65277e76b81af1d6d27768328f3c93ab0df414883029333266474749c381c603a473249bd9f663cf20dcceb70372396a386d1650e1926ae7768ea3031a39024d0c36706d64fe45534999833a3c82004cf091cb63adc0048ef8932b06740c88ecc930f4fe44c3836f1379261630f82830bfd25d64b784d308c9230e4618ed688db187c23684cf08d525b60c6818f1c49254e07089528ef71dec776433186623c224b5d1610a8924b64968f1c92cf018402e852292cb01e4250496185f21b624afc20d1b5514c614593da8a5714c42958a5d0a5a2962031c0ef00c525761ae837c92b33a6c71b818d1dc9083603c820c92af40e40c249559dfa37b40cc8e8292a705240044951839a4b4a3b7c5eb0edd25360f790f49297) (ReplayFast.packedGroup 6 0x25d404845db8e3242bc26889dc851f1c641be90af11864eec14884cf0c362cba012c6991775002602c82cd12620024012828f06aa0bb612f94c4851f00940bf817d00b2259c004893118520a3c176860f0dfe133c26889550caa18cc8088b090a4605640b285db06a60a6c49c8a2d05aa2d2a2edd25500562bac61042ed8e3224e4578910306610a3e02c82cd209e4d52012c00912ca183c37e865505da197c32d8025039e0a3a012c96500b2183c00486ff099e1bf4176865b059a48c48e784d11852009449887a10c8e0b9c9c6830485db01644b2860f00121bfc26886550c662c24291816506010026396837700110a3e2a0848d154e1ad459e4009851e1cb402c8009059a24c41cf837b05e10a3e39680090bb6183c37d864b0cbe0bb432a8541004a183c373805918520a3c4f886472966043c86645db8a820094396805918521be432a8633169a0a3e0688a67295a061c37240098e5a183c02c835f02d22c741bf81cf0012195431990d11612148c0b2815f12fe27bc2448303145a07cc12882770e46176a004c0590e5a2c740e789510c1e1b9c4988c2903521be45788523028a195431986670cc643a4147831500112c76396860f0dce01641668b1d16b62bb416386550c665174218898496b71cb43078059163a0b3461491cf0caa18cc584852302b2057c86694ad0c8d2c76396860f00b20b3461485430df22bc42918159163a52b45a6c6471e492c76a74905928e1191e3238b4c8e5b016461489650e320d3c49c8a9929f219545aa872d18612a665789103070d2a262288b1c92cb01646148a990e3202445b087190c2625944cc896f09a6057c544931b164b309423349658c261c644988a8912ca3f0c48494f915da137422c8b1b965e199a544c71902d20b348e789bd12de134c38d912b17562d6c5928ba915122e8a576c96f09a6057c5eb8466953330a45768b1b15322d861be8f2096372bb46148b1b01223c8258dc0590a8a2bb4267893122562c6ca2d8654963753e49b88b2f27752bb602c871895d74b1418d4aaf979a17821eec4d10df20f743a14975a7c61f424b2c9751379018e49c897f16960e04493897f16961a4c03147fb8d8e2772323cc2728d651ca2d7c63505ce4eea175c6a10d3e2f8a0bbc4a10df21d0a048d48716f60dac58c4059a6c20162031c2530f1501664508177012230a4290851f0e2e1b842c5860f204614c426184d100b242ec32a863300c61b2c33080fd112a16bc03b40638dce018c17545af8ff62aba02cc1770b16134426187170a3e148404886550b5e1a1c05b8e6f00b227c22d7c6330c1e1c5c2d786cb0cc203f444a92330ce516be30787170dce419ca02864710050f763738543098602cc97d81f705d50bb6a7c80f52462473a0bbc177012230a4290851f0caa0bb41ee89dd01ea16bc9098ad720b64f6a2d7cbe525290f762a283dd16c10bb6319851f0a421b1c32f89f115da2b5c5b093bf041a4fb4496896515d61bac16f417782ee024461485210a3e195458d8b5528ba083449c892706e227bc7ca82ed2a3628b2176c2ed05de16bc56b4b1ba6f203d48e783dd97ca2b5a0bbc0910cbe1b1c61485210a3e19545768ad70fa24de40bb8b6128ba0f72481c37d03fe0c0a312d47d1f7a1892048cc290a42024448186e70e2e162c30784c30caa33bc319834b0cc6484c02282ea92072284481876d1852024432a8cef0c660d2c5638545015a2772481c8a1185202443638655158e15141068ce7120633a416f4903841a1514319896525f62d8c5658613095a33a49ef42eb83ae4bfc0e940919142147c2908c2901221c5c370858b09860bac2e886550696484c2d7c673069e4f2a175c60f0e2e1b9c33185ed16c908f638b9238812302442d787d1120608f417583dc920716bc0488c2c8b5f024461486130b5e2c6c36a909d12060a6a58dc3311271240e042876d213a52ec2f68b6506aa4b8a2d7c0910c2640242d784d3021e0bf41ba80250a82062459e8019010a2c6a2d7c0910b5e30a416382eb0c261db410689030d961b5449c8655166e18cc1474903a99242745bc86548b5f1514175d0c70ca902462908c2912061b1c04887d102ee0bac2688c3907bb08349de85af1c450bae11e891125a24ef48688654847b2d8432a4177876e0df49e586eb02ee478416f82ea81231b1c3698c2901220f7411e86eb06020b7c05b8e6f02ed08f62a0823d021e062400c8085104508f648882c7010a24240c484dd268e4cc411e43dd8da64a6a048c61306ea0f7408782fd03120244042829887bb148448186d30a3e15044d18c2b186e0f7461ccac10ca930de16380250c261374181868d25c6045c13f8019186b220432a4c2b8d8e1b4c29084c318561514685879b186a080c02484b1047930d65b28d0b111a23a410184b0985b30a41be8c2d0986131c26289bd18624f449aa93d90fd61952618c20d1e7930b61a793cb02ee48ca615c2911a152f5e5bb890317ad10de21b90508baf00f42eb4c29a6d630a22d7c9ef013228b210cc2190b5d30a692290d701da0b3456593610ca9309e58c8b7d071e2b82612c5e90be21982553c48d082627c42a09349167a16ac24885e9154d308e2f785f90921013e0279058969b2c2c5be838116993086426889c983f2ffc0b88b4c983b3e6c7638f871ef210bc7764c1b9d9a)) (q (ReplayFast.packedGroup 6 0xf6c58740ab95fe305c1b98275101a02aa13acbff182e0dcc30480b7128e1bac41887f70f0209d48a1855b012e07cc5e7945b00764d94a2e83cd181a09941318697281e212426a85b306061b2482d42eb8196009400481cf016e251c0be817f0dd619549b290d104c64b4401583d328b5073e0658c17001202dc5f4802527c618640b48c0d17fe2bfc5be86010d2e0dc437b88290fb61ce42ad8425179e18cc80a400981962fa40128bab00122df40e78acd06ee0e64585943b0efe2ffc3ed84b720aa4f820e7c02527ba00260658bab17d2009460b857f00122b341b98b7d17fe12dc0e793c10e4e2c2a0e7cc17159a0dcc2bf8bab02d24f843ef883322d500260658947004a00242a293e3223e0dd40e1843881970094065866b039d0ac625d912e839f032c012865528fe434449c8349223e073c9f140cb80120ac401282eb06ee0e643c993dd114627bc5a580cb28750bae0048025041a151417587d1069a4f040b48927114624e44f7918710661d9c7d5434d8f260d2649388a315922d2a175d11f27c60dd40e184391236157449242b18d320bac5c1824c851f0e24830415981c64dd48da40cba926523a063c39510ee304c355881680c73e4c2728ec0804b25fc0318009004a2fa460f8bff096e2df406392310a863cc45668fc1181a15f430280cb051e19540f28d8f0f5d032e1288b7d06c6191c58582b105aa1e7c3c086e304ea54b45e740c786c62ffc05b86e717562d249f087e10ed21e8c7d49413159a2c2c06380ca804b00941b18792804b0564126802500c60d242a1923100123f041bd9023069a10f430786ed0dce0e7c14783bf070a1e4a1dfc025069a0f641df8a2d05621e8c2ae884328f50efe5ec8abd17ee2fe429f82510c0a1a5431185b50fca523438187ff0f6a1fc41df83e1079e503a1ecc6351ad60f640b88ee3280a52cc08791fa87b32f6455e8bf717f2094430285b5291a3e642b387ff084a19645e183df0c810d363238939110e18ac12991c11fb2418455e434980c6183c0ac824d004a1b9c004834d09120f6431a839f051e1e4c1c287dd07ba0d242998994869309445cd8bf9013240a43e2883b088210fc3ce8003069250e40c88e271be619ec6e143dd9ad6109ca1c8e2a87b3191c443862b04a61e4c3818fd90fba1dfca1d8b9a869b018c3078159049a1b9c1ec8635073e031c3c983850fba109c23386f907ba0d32233d49d1c59109e04d80990aba2e6a1eecd4d0aba50e404d8e1c87b300943738647110e24e43158253291e3f64381883f107a24945cd877f28761f740fb837b06f22fdca6c8603084a109c2438bc30b6a2de45fc825b04ae212445f4379a25613548a7434d96e22e6c55e838501323534a1c8e1c81970e7c9d394d120f6142410d80cb01a221241e184d6818f183c31a839f05ce41ec9e680c701a21be49dd94b71cd90a3e35a81e323d616c412e841520f20fba0acc06300121c5c8ae40958b66416a048c61121a2539c54040898d0e167a031c97f124e018c1bf8095073e2c2c129809106d602244148fd3183e0d22044d0bf181a48ac2bf916b1755018e04a806318222fa41b58159049a022431a834d181a1834147883110021c641bc80d120f60df4a3f8b47293a38921bcc60d179e20942d990d329520f649b3434d8d46180485f85b5106220bc24388012a662f3c068907b06f9022604a8159049a1a4c58582530c8e0222147c24d15fe45c20acc095128e00245be921522ba50cc09b85b30b96196c9098c1f17fe2bfc60680c916fe2c2c0f980c706fa456a055d22b1819018e04a836b00122e0c1268025183e2bfc1bc8062812b056404a839f05d60dfc0558b4a82b30254004837f073e0a3c85e85c3131102560ac834d049a00941ee85d90baa1824303860112723f6404a43dd86d6093401283790d260f74311951f12710f765f1855d17f10de63499443043e4ee4a68881d0e3a42fc37886090b890d360ac8009242a47148ae9433008e04dc2e592130cb6031c1be863681570dac2f091b71056094c30386010cea02aa0acc36b069a0bac1bc824d0d260564583862307ba191c88743dd8c12181c3008a9315ce3f0c58241598d260dac2f0882b071e05621bcc36b001248548e2915d28660ce402381370b96484c4a7864f0cb625340f5915b06fa0a640548aaf110d0d360048b83051e0e3c443428f849a1a4c1b588870bc220ac0acc2530c0e1804055c167012b2af45cd8fc317ed024612686930113059c5ff40598e264122004cb2b001227e444b8a12801301641668c2900120224048860f0dfa0f7437f40918112002402c8c290121022661480590012056414780890caa0b344b3893106f60bc404a872d09a6057c17e812511164ecc61040898c1e1b9c29880ab0516150c81180890cbe2e7c2938466851f176c166893105160df49e082f082b3002402c8c29051e1bac372860f06f21c8c32a86331612148c0ac815f217605dc33381d5069a12040e947238c1e0b344b387228dcb0a3c02c8c2912721c641ca8a98851f002402c8c29051e183c37286550c662c24291815f0e5b05dc85746e5851e183c37382cd12ce1b94391c0b31fc2446c2a18021003e2bb41638c348dcb0a3c37382cd03ee0a0c4c080ad0c661952147c9310bb61c64578852302be0a3c461861b88ba1512048c7191e42) (ReplayFast.packedGroup 6 0x2ff49c6805f00da00ac48792bc8cff003416484f7092a134440b44f7800600341648531092a0bf41e685e50bee160467786cf0cbe0a6447f44958592003428b85830b0a2cf49b085ed0bea195424a812505750b2629884f7103a0b2448f44f7858e160c2c2800d0a2e2cf41af85ed0bea19fc85d81690fbe1be487c80b70f4e00241bb85510a96195427b8bdb29ca1a7c0128af48fbf19fc85d800d0a2e1a1c2f687df245e2d5432a47dfa25a53fc3d3467f8b0616140068517167a14c42c383d105b6006400f81f70fbd14c633f800d00060f342fa85e50a6211ac41c84d10dfe08346734839801a19fc2988003079a17d42f2846b11d21a1c4b084d119ce1c5c03c4531801a19fc41c853109a224aa41cc003079a043c26889388a6317942f688e9001a19fc3328003079a1a1c29884d1107119fe006851700060f342fa85e50cfe2074586871188d62aa4493467f801a16042c3867f010a252c493467f801a27c433f86870bda247c49386550da640fc38889d492971b4c1808a27060524e64a08c768cff003428b867f0e2a1e9a33fc00d0bda43e433f80b6924f0154474c00d00060f342f286cf11d2134437d894112bd19fe4f8867e91d3003436786d50bda179418189450ccd03fe148893e801b07d4006867b0d0e50c400183cd0d0e17d434585e501fe1b6c474846b0112151448dc5810b0e249a474c00d0ee607d207fc00d211601bc02d80fe801b07d4006858d06722f9c17286870d1e4a340d8952b09f200249da8b51176e276463047799982333c619827119d5003600681f50ef2237448d86f90a8a23a417c82e4923707d434382f90db500360fa86870bda17d4347868b12721634722800d00c2012c4038b51092a022448d87ff251924e60fa868706721b6c5f386590d0e1a3c94680cd9272002427c84fd2a56004406681b092731a1c347893900224ed404184f9036254aa49cd28d0d0e17b42fa868f0b06161427e931d09162d448e185b914d924b612282fe924f07dc37c8644911f223c387492582a2332a490c0c31a45247e6678cad031e31e246ecccf1866064c65647799866339c0ca8cac8ebf0a1c4d6406780ce3c1c3af8efa80cf237487f87790ebe019a485c6e70e3233c2471cce9195e065c66848e18996467246cc31f05fe0c6c35a8e7491a706148e68fbe918b24bc10448c380060f342fa85e508d61512249c49303e9163e2f685e50b1e198a44dc06100be11522c7c58f0ccd143e71f850f1d41221e18f88870635225e0b6816b162d224e69982331a8d221e35a941f0605156e71d855b1dd121dea4281e702b627523a8c7510dbd16c62a2861f0b61210e2288544907f1c646774837982a2362416c699205920969ea8efc903b30cc667819918f1205e4628f208fe31fc418d40218042006400f825b110120360f08f1c900305c452746f7a3421bda3cfcf210f3e3a3a3ffc45d23c91fc692b82208fcb199c334862f0ba51f865d98ba71e1d1f7e5a785448ef7238478d47238ef61c8a3eec61f09524fdc26a945887e33fc41f847c5a8b61354a2e45d597a214bc29d8a7c82ff224c0bf802a85470a8c2ea47b589724b3c44584fc8f0315d47c1419d8f6a1e040cb819d1d011ed67708e9703223e523d1d3710f251e7e0c78ed68f273c846fd81991d1d1e067518eed031e3e5239cc7391ee11da65468f691e9e0aa473247399eda39947b588e31db51cb62f5909e8e4f18cc72886668e473b1c7ac8f871ef2254c73946f78c1e1b9c37b44dd8972137212cc259294905ce7b28f7d075a05ca381ca8f149647420b9cf7d1eca39a4711823302e51bde32483eb81ee0faa372cf7d1dba064c70b4053888e014a31bc4790ced0a8e15186368bb7176c78d46478dd6517a2bfc6470afd17762ba85dc8dc7119442589208d933a54364819503223702364cde5033639f2353c92d12962f12275c4ef09d51a8e41b8c19029639da301c6031e311a5678186bf1e0d19ae0a087868c8f110c2ba8df703323a2a320ca5314c515fe469857e8c6f0a9c72e4625923e15fa0f7c1eb03dd17660fb85d88c0b095c26046039da2063c74445dd881201422edc5751e31176612c861d0bc6244c2ff42cb859611a22eacf4b1cc117260aa81da8b631354235459f8cf6056c800866687c717942fa800307c60f3489c44438b3e110c2bf459f892e28dc37c85751e3515fe79786f91e3115f602d8b888ab7063474f453fa7de400229cd05d0eae1b7a299cab501322e3a293c5390a5e2e3a287c18d1dd50f3e48583ce8a1314e42978ba0896f1be471b44878132119e71d94971c4111063499234887f183444d43d987b22b12213c53b0a5e30221f0cec91e0a06546f643df9e223b2c0ca8dee87bb40ec33043db8c664b448688b6287b302645d043cfa0f20fda127c2d5049e09ca1dfc36306ce2a821cec1951dbd0dce0ec81d7027650221a6c1c3037e48f210cc6a70b92086212ec6b50b620972034c50f070a01a4416900b01550d26806917085d71a64a3e427586c65062124c6ab22ba0b7c8b341cf9fa60e042ee94b481970e74a48400996560022055c2492815002600488a0804b0e3c3124009804a02ac1bb9231001102ae00480cb17d2009460b81cf159a0dcc5ff82eb27822c2c1278b7d05aa02ac12687190d26156c5d88bcf012e416ca2d85b3079a))) (q (q (ReplayFast.packedGroup 6 0x1064b4800113c100f6109800d807a003402d908b111900f600680011136012c02480470d0e1a3c2c1880712ce2d441c9891c801b003402a8b45001a019c0fb8217008200f4199406799de003432f8cef008200f4066800d00aa0004946824d00ce02243e885bb1ab90226677800d0082033402a80670bea16042c38089102a16c2044c04105fd019e94680010d0e17b438c870f0612019c3e88cce80cf0bec044829c8083003402a8b45001a0ab4000805505f200f406685ed251a093493886f90e322524000800d00aa0be401e80cd251a093493886f90bea0a2c2d8403d819a003400086870bda17d4347865b0cba15ec38384150185003602a800d0cf617940208271001b030401e81f700aa1a1c2c080cd017a0b6c00686f910ae02dc16482fb1ff2533c03380ff0a96271a07fc1b10005019ea6780031392237c671840500cd0036060800c817b030405e40cd89a20152060c05509a2015401e85e501821bf432c868710ae0cb42f685f50d1e246c45780c389f2122c32a40c191d600f602a803d0cf60304461403d818217dc2f280cd0536030c00680550a52000400185810e32134407f81f305f63fe4a67803d03632374671858d080a4a4403340ff8bee179414d85810a6e1a7c9e48986819b000402a80c3001a1c6417e85ed018217942fb82991291030e06082bb19dd030602a877300aa134430d85ed0bca199494680551c8a1a1c34780cc80ab015435680c301fe06c40fb80c081ff030c2fb85e503ea0a6c07f80c181820c1207fc1f501fe0aee32c88c281ff179400080550bda03fc33341f58bda179430d866500aa030c16e8300818717b42f280c30df2198c06186f903ee00042c08587127e163c18140c380aa000434385ed018606c400692bf111e07820d8c27100a903fe49790e8818717b42f2861b04e2199202ac0ff036201540fb8bec80ab03fc1f181b100aa197c4614055857601540fa82e5128a030a0d8c0ff295e0c0c07f83f707c60aec2f685e503621be4185866083630aec00086870bda06c41db870f107d0fde07f83e3055a07dc46143e381fe16042c38815060a03fc07a85810b0e205400086870bda179414582db0576198437c871906fa0c0c8a893ea857700043b581f481ff17dc2f280ff07c60aec14d80c105910aee1f180ff0bda17941fb80c103ee0aea1fbc3e301fe17b42fb85e5052e0b6c33243e381fe33bc37c85e50bda199430d80010d0e16042c18719292a0f8c1be83b7207e42ec2a28ac119d6158c4be43e387c6080c67786f900021c6407f83e305ee17942f686650d0e160c2c3854503ea24cc25843e399de1be42f285ed01fe199430d85f70532000c1e6858111fd03fe00085810b0603fc12285d3084207d207fc30519de1be432c80ff11850cb6000832c81ff0f8c2c0858701fd0f8e1818003079a160c249433d9f024c6a199c3330e210b9607e82e4866748c49ed430b81fa07d4172c41d0a1506c600183cd0bee257444a81b10fcd019e24a94cf0cfe000c01988dd00ce338a16ec0010b02160c845806f25c909c6000827080cf163403342c98bee179414b8003079a160419e42bb8c361992138d299125e11520d8c2470d0e1a3c3458309231e216a060c5310601022607a85810b0e20542c1865b0d1e1a1c27e8003079a17dc2c294b908460fdc46081b106460c2c97d403d800216042c189cd13a2272c57789ce800300f42be8000807b0004060936b0182000492280890182000401e85f70b0217942c391ed125e0a6c10482fe8183084c04486e100020f8c2a24089800203049b58088818302240608001041f17b42f2820e8183022400085ed0bca1b3c005866681130004343808901f62d5c00080890dea24bc060408980021a1c0448271211a1b72138c0890d0e09c432d86da84e30004846808980021a1c34582710dba1b5c04486f9290a230a138c68b0112000434382710db61a3c2fb85e50df207840fa815b0ee60bf4909829901da0df452d892284e31b448ae40c3853a000c2c08d611b5e315c1388d08808317b4332400d8bca17b4331400199de000438a8517001a228201ec6d50da60152000c001007a0ce45f3892d018100f619c8be70d0e1b6c32d800106722f9c2c085870c8a0ce400094cf007a332c1198cc6807b09a427b82c9067212545f386b9000600cc6658cc706660b743ca82a120ba550c0208cc480030ce4172868706721b6c5f3865b067207d417e8495001a000c061803d1866000466f403d867207d415d82fd018613dc16484950d72000c01992d100790aee0fa833905fa030c27b82c9092a1ae400180330bee179414c8125057600f6630803d20ba1e541978cca867b330419e86ef0b891c4614e80030b021de234fc0030b02310467c87891ab919fe66380e5186514c600183cd0bca161c121938c89ef337c0748cc681872484061822d19ed12564928ce28593000c20184051b21003600682c926d613dc164800d0b02161c49386d3248a0bfc24a8919118913de16484f70cf613dc24a82c9001a249c86b86d303c2016c0768125069a216227bc53109ee0b1a298c2c926d6003227bc49500060f342fa85e50e21125616491ed00190b260068003079a1a1c2f685f50d1e1a2c2f285830b0e1614298841d059213dc24a88dd021e163426885170cfe1b4c367865f05fe) (ReplayFast.packedGroup 6 0x4ce40db8e111ee202b47b54057806e3dd40b181591d7a0ae40e08e6500ae3dc423c81311d2613447bc84d3089215cc7b580090806138428a8003259638447b6804b259904c60e08e6500ae3dc423c89c3006e3dd40ac8ebd057206a40a381030cf23db40258413264638448d9930480af070c7b481c11cca00dc7ba816302b23af415c80fb083a222c3f980771eda3d3c16284e9055240d4456403782b23af40d484e502623b6c0e081c31cca015c0ad81611d26204401b87571ee21d041a285191c210d1615c81a90f920a844434057a53215f40988edb02b23af4272814b007e0ae41a2805703ce4b3433d80dd1c223dc401685dc8263056475e84e5035202847b881591d7a041c06787530e9205a494c867b07a217a2050c4e50aea028202bc05702b23af4272814b03520d14098875b0fb219ec8fa850c868b070c7b481c11cca056475e84e50a0a0ae47498103006e3dc407d83f900ee1fcc2de8f4f058a0aa445640838106114c1e683448c37056475e81a90dbd0ae64978f08815b0ae431980ac8bff134474943d19db63a4c69e8191002a0f447bc43f99d260fe420e841708223dd47b58f6d029e0eec23d84e307ca4c9c3dc41598bea39940aa81e103ce056474981bf1db606a406e80f301f6384400a8f7108f22a0c98391b51ef23dac39f84cf0e963dd40a791d28beb05543c74447838a106a0accd3d000a3b6c0aa85f51ef2134426a8f7508363dac0d481c5080a39940f3867b01e63dc47088479088e15d40ac45f59a7a11bc20d80090cf615cc7b840bb927602ea11fc41f047d112621e84490be9048611b81208bef1cd43ea850c8beb4c5c70845ed821e07048ba45e9a3b63a4a115c207045511660828d5e815b34f407b8459015914660398d3d07a214647bc43d187a20b6c3ff80218c26008228cd32f02aa046c2948ebd0a0a15c42729131001229b209cc1390d6e146427e40bf915602fa2f2c0f50ebd173601192588b8b4354249432986520eca2b6d325102109ce304856d0f0a09ca220c4410fad16f602390e0889712e42254205840a00ea2b1c5630b7a2e622b1c42d0c6240e49fd85628b7b2e442a58b8e8b27070c9f1456396462e5c2b18b9315ca2d642c98b950c020d942f093611731164e300836504a647a42f0882917323f4c318945514ae41ac5c74563972e2c8c2b18b950d262d64572838104a6275c0b38b8e8ac72b942e58563173220ac8a08aaa8ac723d42c940dba242158c06d45bb8a8e15445d045b18d520b2224cc9a5093226c42a589a6893316c424c8713135d12664d289a713361264296899d06ca1bcc4148065165625ca2d8c5cd13362694902899e8b471b9c237458f89960c022c6c2ff03d623622c3c15b0601161629d88048b07239c004456d8c121bc2061c0c30ad615b45584581833e36ca2bcc25b103503fe2bc89bf01fe2d0a2bdc633092110de12e80d1086d159e2b38b750ad62d9a2b4d1c50232456a2b3c5650abe2dba08ac569022a15a42d1855d0aca297a2b1c08f041114de1af86fc8a631e8c3cf451b85da0b7208ac5a302290b0e83a82c3057d142e0b68171148d000600088e08a07000437b4021800200821f5c00107d513e60008a8889ef000432344eb800213aa124c00104910ace00082b289eb00045b244cd800226ca22fc00108bd09f6000827c893b0004532449580022612249c00126010a4e000829289170004a024475800211d215fc001057d0a2600082888837000420d4481800252ca1f6c00107d911be000867c800b000400240d58002035222ac00123a9112e000880a85bf000416f40ad800202b2222c0011f91108e000935c87ef000452243f1800222021f1c00120a50f560009368879b00049d34393800213321b3c00126c90276000809c810f0004043433380021202196c00125b10c9e0009346857b000415e430b8002467216ec00124910b3e00084f4859300048a942c78002483a15dc00120cd0ab600091f2853b00048bc427980021882138c001230909160009098842f00045b4411180020442109c0012005083e0009014841300042ff41f780021a420facf81001107960009224836b17ac2f9866083630f5410441a382da4ff45a0417f912e200451c401fa77a007a059d25502fd02c634d83270b7a1b0a00fd2fb016202cc2dc801f00d6050a08acbb50ad62982055c171015503fe0b688a4819b05c403440c39446159c51040c1818206d40de8e4a81832a6c76740bd80024bfa05bc001246501a61b28068811351745e9406786ce068a001c4490005015605487dc80831a2408a403d84f22f52008c5e90eed00360a582ce8007039c24e4001807a000c9b580008007000c01e820f0001000e01e8001065a435a000c003079a0034020846f128210f401e80010bea17942c18585058e07944b783f109c2336c9658cdb0d0e1a3c281847b25120042020c00d011201541638003079a160405e80b71866112c03380410a5e067c66782fd1fe62e7205ec055011202f459680670ae6337a05ec5b30bda179410681f727b6199202ac05519d502de05b939480ab003402a80890cb2229c106405599d600f402a82450002000c0448cdf088a1dac2fb85e5017a146c14c8573155902f619680b3016f07dc1064089801a339a033c001049a16042c18ba30b6a2e9202ac0010f21)) (q (ReplayFast.packedGroup 6 0x17bca794537965601a2279c54509bd0f462a389e8878f1c7c28089f4868b0b1450842af8c8e3e04450425d917e47ac0f188a904ba0f1c9d2426189e61aac979417580ca0d140994065877a27fc032936113f501960ba89fd136e27141b283bd13fe27e44fb852d22e220a41b2852d00ca09841e84175877a27fc4e289b70a6e126415789e70f32191c459898f0e5605d44fb4537877a19c44ff41b78b161c5c0db43bd8e022282157c6310e26183c459898f0a6e0abca3183d0855f271416a82af13ed02ce25a80b284c31e644fb854913cd02c61bb8398810342fc4148fd3282620bc3fa88310fee1a5c1c0860104c2094c31385b501620e3431d93b101020ef400743d387a615e21eec4a70c6618441ee90c685cf0b9c12a94a68a3b147405f468b86ee0d5a343c6f9002915962a5856500d10bd6a2584d505e910ee4c1854d0aae2ca21e1c3c308760f2426b467f8a8e01a210acadb042a2b7433f844b15bd19fe2a58ada842b2b742a38ad883e308540f8408d811a1e9a33ec327113119e60b08fdd20e603b494b94ca847308e45fa4493a76a4c542494673866a080c17f453582aa4072139c36904a209ca066c5350199191639686452139198e2f985eb01e2085a137c51704dd198619c858e8c8f0f4438f461b8c360aea1e8c97900d209e42a384b912ed005e00b83d08af3005c2bc40b3802e02ca172c01705c9191600b86f48c53005c6074621802e1b8a30dc0171815181600b8bae8bff005c5a74439802e10e2258c01709610ba600b82e88bd3005c56b45dd802e4f1a2e0c017146916f600b889c8afb005c4644531802e208a005c01700150b8e00b82e28a33005c9094501802e140227fc01711090fc600b83f08983005c43e447f802e21e223dc01725990a7e00b829e88eb005c43543a1802e219219dc01710c1062600b84c08307005c42a4181802e0cea055c017101d01de00b884c80c3005c425405f802e212202ec0171ff900ae00b802a80b7005c03b4049802e135409288c6808f25bc2db40458d5e0b22012c7db1fa602aa00dc5311331005e2be801680330b7c1804017804a1bb402e805b0036006402f8061002e06240c18673009206045f2854508ea01140238ad11042152c46d4181804a016c02e805f002e11d403086730032006c0c181810dda01140238ad10742453438c84ff0ca90e860c086408313005c86480250dda062423a854500b6017402f801700c219cc0c08947008a011c568882111e506260c0894717ca245c2a489348093005c0248009003600647c081888093432400bc045008e074c0228047002e14642dc8045009223e40c0802508ea017402d805f00c2220c431887b10d220b429a8874802f011402385190b720604012805d00b6017c030888310ce21ec34983a1002e218a1d0c475071e094c0b388748303017402d81e717f616f402280470302074c2dc85c100d2151c43a418180ba016c00d8019008a011c02f806103062434339404b801201a2012c045008e012c2be802508fe21fa012c4750afa012c4778045008e4f2c0e98169165625c41ca847b073e1464468895b1176258c1b1869b0049012e2ee84750036012c00c83a10302016c02e81dd008a011c2dc886910ce21d41b18171117a3b322eec4750036012c00c83a10302016c02e81dd008a011c2dc886700d221d40b8852f1da90e86022805b00ba017c02580610ce6011c1d044e78c6208221d0c57d03a5012e025857d072a4f2a025c5dd06ee48ec1bb86e70096006c00c804503060d6c9b983a109cd17761bb90c92085170602280470b8107e60fc91c90f9d17060e985b910dd14660248047099b1aac19c832088eb11d442f88530a96214223fd0c90b7111ee02580490c5e46ba23acb2b00ba016c0f388452192011402385b884cf18a423f409b8c12178424c402392620b34178401d803a008c013802904ce026a229c4b9099e13f2224c5b522020c945e4440182361d821fcc4310c3e08221e8c61f0412096c30243cd821e12021d0c6b7097202f496743458abe2802162c5a3057328044fc855f02650aa630786fa84eb11bc004426f8a4211d204dc6e70c1e0fc200fc8b321021fa40c281e10b82112c034801f1bc6026c2af8b9b01322af2130d06f0de106de26684c322b901a60348a870d6229d44bd81b7049a29440348a870c62215c3878a850baa0dc48b888291fa601a4543863112f60e8481c8a3304ea29020dbc06926c22a1a0ccc6e702b101a60348a410dd61c040acc46f0f4d01a64bd8159150a0d042ea87e914ea01a452841598dce11bca518a74826700244bd4131859e40ca05ac009034902b6137819911610056784801503c1015e0af87ef05bd005600a8f08806f03c41a384830c22100200ac1591d7a0ae40d480371eea058c02b8edb020e0054732804501da224444580771ee23db420c84e91ed64bdc3df875b0265005602b8edb006e3dd40b181591d7a0ae405684e109d23db4025841311164c8c06e80fb00123dc42b985470a9e3de413084d1002902b605a8057006e3dd40d480ad083a10642098738815b056475e80571db600dc7ba8163057206a4056807726464dac06e8e111ee211e48da92110e7e3de43aa88110bfd02b602b81591d7a3b6c08381a90096016c7b6847b015a1d5c30d908b1ebd02b63a087bb260a) (q (ReplayFast.packedGroup 6 0x3b40ad81c903b9000e04585f500c6014404582f905fa00740018ce9016a3bbc1ef803105723cd40a880df059e16c479580bb00860ffc1f08af7166e407c80340df8572106c0a98319072607dc25d8009146e03c411f93330b3211c479d8b531e561afc2718bea817702ec2449468816b028c17c83de8117014403182f9003a014401a8ce91d663c8c04583e1085e0f7a045c2b728d20a340458422814708bc17e8eee806b00d4031407f8d0a1a3427e405180c61a9c03f844700a101fe62981931ab5014603f801d00a20adc2c6407f94d61a9a028c6e500fe01440c9853d1f110076031801d006b056c051401d806a018c35382f90006022c75990f5201e018c0a9810d0d4e0be417e9227063a1a2435a865501a21c6432a848906ee024405a801d25e6196418684d68177054c086864b0e3252543578914816b002432a8a370b82061ca8e408b8252075201ac0630d4e0be41ef82fd1dde08bc77a8ce90006106c0d68eb3020e1b7c9a5808b0eb200d43be87710422196c79d400380c627746d68e410326000c17c84471d8e056c0949001183901fe03f8ddc8117041c0a4832b0dbd01fe0c98ebe80fb142c53e40638942078425085f501da26ac03e806321ae156c0458e79020e06a409587590f2e072474c908b01421b244ac881f0cbe3a42031c4a10bea01f4076818d21ae156c6ee806303c2128203ec4a101da39fc03e81dd038a3a9c03190d70ab501f673f84a102aa058c753855b00f70784031c1a900a713942b640519bba383c6f48e2b085e385a002c051000a018c0028ec100063a5c0818147264a04ba028c0031d2e0014760805103520b2a028cf21261601447c880051d82000c74b8103028e39aca3084791e42058c7f18e2500f64c12028d36b1e41000e79080b500a23c840028ec100063b8402980dd01f203b407980151cd638940d5807f1f26052c20480bb08e611dc7c7910d1f1a01f43a987570e661d041c892d505a64ae203ec0031dc2014c79080ed1cd601fc7c980051d82052c03e40bb800a2064760407f80063b84790805301da03cc3268e251cd6125c02880051d82134c2688f8d0e363e548d4819508e611dc47d8f8f07724bf203ec107035604aa029ca0d1e41000e0298f951e4201440ad80050ae601f4001806314da077c076946080073c8403e88b51c4a014c7ca80051d82134c7c68403000617b4735407d80a63e542b980510011014e02884d11f26050c268800500c63c840ad81df01da39ac26a8f8d034a38940028ec109a23e4c0a580df0aea11e402940519ac611ba026c1af014100167908d6301763e44026800508f2111c73540059ac6013420d8d63009a001477080bb1f2201fc27081a9038a39ac07191b50e7e1d143d887a50ade3e5426a8f8d261e0b3c7c7404d80fa3e4c05d8f911d2e053c0268e6b01c611e402881a9037e3b8408291b500f72b4c39f405181763e440268e6b08f201ea026c04d1d2e358c196805112da3b8203dc07d1f263a5c0a780bb1f2210240aa81dd20e603b407980151cd6389403d8f8b054e175c1198227058a3dfa03dc01506120c4c7aa8837054a175a026c07d00fe13847c980bb1f2210242ba8e97009a1164770404d80fa02ec7c98e97029e3e44204857500fe13840df81130c8e45dc71280510bee0132028c1bf0f7a4f5c0c5404d81763e44073807d1f26053c01784090aea01fc270804d1cd601ec0de93111f163e34184822900a102ee29a814100ff01fc5908ee100fa3e4c05d8f910aea01a40d985f51cd502ee29a807f96423b8403e8f9303520714735807f01763a5c08081431f2204744b6845d12d60b6a08ece97020a3e4c0a7807f035204743a3875d02f20d040bd41438aea0022080cee11d2e04147ca819d270a14949a640bb80fa3e4c0048575016b19ec7c8407d947605545908ee100fa050c0d481c5240a39ac05d8e9709a613447c68f95016a38940ca933508e6195205ac07d164205540a181c501763a5c2688f951ac602d416f857304c23e4205dd1ed1dc20414735807f06ae06a4712896d017501f60aa8d6309262c8477082891c4a01f40868e9712da04040d481c5038e12d473580bb81be05d4032854f0a8e02ea144c13b0f5905ee0bd81750a8e0192114cf7f045e3d147bf8d63045208cc11b8f551ece0a247cb430d8b2a4992162c30d1ea90a2614481250601072e2f381cb00de01ac162848f0952363ca918ac70a450b160e583c7094e11cc21e80dd0dd61b9c1be89871ab235546218409093e33443e380ed03c21cec1628c66878f1bac37380f3078d072e0e583db0f890f1e1be898719a1072e1e384a70d1a10c491f80910d1a136426d8685015e15ec22981750dd6072c373837d0bea1d0a1e3c4a70bde179c24784a908260f1c6c783f30cca1734a2d44a9891e129c34285e709e20f6c9df845328b1123e25386e7091e1ebc9688b54878f363c98e918d28b50d1620f84a900b50bae0f6827f127d06c601481b0858b06a498242b986320b7a0bac2c5057205d481b89ba82eb05d422582c5951604ca0bac34102e904ce09980691f020b1424c8537078e04ca162c2c5049a04cc3358068858b14dc50989bb071e28040998069058a0d1435c86930d320bac25c882b0d6e04e40a0883d1076264c27e87f50e3a141428a86c10f8617a42d989db088a) (ReplayFast.packedGroup 6 0x377c3e686bf0b1216fa074c14b265e0554074818b009a03a60b181551bb6058470a842f1c5203a40a281e1039218dc6da402f82964cbc0aa816102b6058c0a2807302a203a40c38e151bb6371c119803f020e00bc29c8c4f0806102c3928e2f1c7a16445f783c105d611840bd829c831b041c01f8538830f05440a5932f02aa061c0c5cc2f1bc2078437c85750096020c2d88718830f01340a8417f801205ee270856c82a34cbc0aa815b02c605440bccdd91c6a014c6e24151829601c40aa8de102b637340b1807b1c7d01c60b0816300e21be42a2865902a22eb437492be82a31924228845b08ae13e414981ed2719033e083932f02b613942b680cf0d7e0542067c145019e1d6c3ec8511081a15b40a8c6591b95052e0ad814b1b9204140aa8ddd02c2385c9978145023e1d443a3414b83c2056c0b1814b226200220a5c571265e05540ad81631c76376c6e3819122f905260ca81911b99051e3c08f84828706e4323413f872a191a09ec545087104e69f2858127d104be6e793e9075e213a096c1f7098e1b72095c6110832108459241299e3e3c6a090c61108d5047632381850b71044637484e6821b2c0c2a38afc8207078426e82a90b6e137c9b5810304d247b486b84650e3603b41068e731d4626ac720946d037e1cd4763874b08d1040e081810d00f1040e0048103021b47b42324103a3021c6c4d5856303861c2c2dd40e781364efc07380e381364efc4fa809b0dd219bc50480e308de27da071c175138e2644376836f01c6001438a8a070d261f5c34e8507105e11043fa85b30d8a434c1928a0305fe16d47fc94771409038e921837c8137038c0ba85431412026c50589910206281c2948693228a20bc3fa86e908de09e492189f709960df434e8507224a0c02081c0e30136282c374854309ea0ce4265858f06060df41cb8ed90cda18e431f81eb0c2e060c27b410188de27fa075c6af0575038e07189f502ea1534595864681cf26342a4817481c7026c0ba854d0c8e1e6411189ff097204fc0e5846e81bf1534323409b813605d4380854b13721564157409b82ea150c04d854b1411026e06f809b0a9605d204dc1750e0226444f483690136156432385011141037e2b0899104ce271a053c2b10c3e4464053825b0af2049431440a78c3e446414b829b0406029c054805f09fd03663cc864681af01bc03680fb01f21f9200fc083003d035600180bb8382078205ac30b0601028e06c8633042d023604680be8143140421b40178d1a005a02bc1cd00ad027e37585d88117131c15d40898866488a041c44b001101f62fd866280c7095c0f8405d897204e2023c4430ec500462f88010806f0fb422f4035953a01a2019c51f0a42016a018d25527ae1fc2006c699071e0d24a3e400380060034156801d83c233a2006c00d0bea33a400192fb001a4b4400e85f50912227c30f8031006600241d28d0b0caa1c6424e8a9c8067050400640318282043496885f525f600240188a370572134c9d686208063227c96892fb0c3e03ac24e808301ae17fa006c00d03aa000c968801d223e12240758876805b24bc0ad8886803b000c075802d003a3b52016c00325a200341ac802d0bea3c8c4718f1d055a0d0c0a08489074a2e1a016c00d00064b4401682ad25524e444718679027900b6001800d01d6075400ec1e72116161a006c00325a24bec30f80eb005a00cc0e481d1006a00dc9478eb3001a19cc49b801d0062129424283ed00ba0bfa018c6730862187ca8c951d08523fc402e8320801b041c97d843125a2187c075889f05060a2c24a849d1dde0af478293d91e5e00c41168f2b01d213a400683fd1e6a1cf420c81450292235c19a8f10803b4b44339928f25f6187c0758315060e00740f782ff04420444140833a806f000c016839f006500d6001802d00660724674403386fe4b4413482ad2552283c37586e905420b0407f80331a3605fc1b88d5b113e34143f68b8b03f100ce0d1807c805b000c65e82ad03923b5200ed2fb055a0e7c94784310c6609f2001c003006a3b52001c063003a1a9c17c809f003a0f7c0198f3502a2018c0018ce901163acc08386a713da011c272812d1e5e1d5c01b804b011200b479540898822022201bcce9011613ec2088483006d022e0e8841a806f138479a815119d203540d481d105fa3acc27d84bf1dde041c096859d0eb21df40458225006e3bd204fc01d00663cd467480030d1202f4023809f1e5e028427d86b3090616941e292ba81430074344800319d202f40198f3513da027c0238f2f0096232c38284a70ca9027e00e8689000633a405e8eb3020e0f7c0198f3502a227b402384e5025a3cbc3ab875b068e1f64795809f005b05444658df90cbe19640168f3b15ee0482023ceb313da0282019c01d07be33a40018063098e0b7c26980bd1d66041c0a48f270066028c79583bb07f6011c27089ed025a1d4c3ab87b30f764cfc1f2843d08e62e02023c01d00c6134c67482df0ff6011a051c41d09de022604483468067018c2638003003a33a416f815f00663cac277841323c602d41fa4033803a018c263800319d202f475983df1e5e1a9c2698f27080600cc0a4803f1bf21d3c07380a3210d02d64ee87050d8e1c6498d89310c665404244918e81170a8416081e91de9014624282bf0cc60cca00ec00300c6))))) (q (q (q (ReplayFast.packedGroup 6 0x235ca52807c806b001c00086690092057c375872d06b63efc02b84d1006e0cf401a405380b60b8c4964035806a050c45a8138809300045788037000e1cb47df86690dd60c04231816500b64bac1854037800e000433486eb22ba1b2c36a801880031bac12480370002134401b800102be458c0038049000a2a7428a85e90fa1012602480370002057c00382cd0a4604ac8e78a9d00a501f640b8465000a1c6c4f1898b138101260008037000e1bac1ad920d0bfa09940da815f263613ac08f400180021bac91b846f08710006003803722c601249eb807d27d603d4375800109aa3efc3b7854480fb1bac000911e8093001c8b1803705fe01f430981ff050e01242a2407d800e458c01fc0050ec61f4201ec09b0a8900de91b8305060200dc82193e306b6041412f85e50e860c24472813e806f0c148b18007006e447c7df8fbb27de17cc0da803d0bca10fc2c8876f08fe4c6c09e4037800e00fc180830901a61d8c01b803f000e1d8c18281a9073204cc2f28792807f00fc375800701a629747c080be807f0e543d34037837201a2003c6eb011607949e4800722c6064401b80fd020e146c4218438806f064401b800727920794045833100fa42747df835b007e0bec9d585950146001400a8f3f1de209ac79440a389aa10e201fc33106121a8c21c8005002a4dc479f8f391d1e3adc6fd8235081a00fc07280ac80fb001c0c88037066201f420f8651014602e417d8331000a005400d83ab1d1e396c79283091d6e476c3a68737018637ec07b80e88187038417040b980fa19440518007032200dc198824b083e4f240f2830527564ed4171860501ee06e430a80c3031900de01b807d8732001c9e481e501160d541ca8357208e098c0c584b500fa10e432281bf11b101f60c58007213a107c131916303ca1bac2a283a1094e15f445f83f4806f001c0f2802f006e4f5c03e878d0372027e18493b5060101f6078910700fa0d6a01bc0fb1fba4e7c18040078322194c32c865f27920794062808b013e0c0401b93b501460514097812902fa1f8447e8f371e1e3aac6648e4f199a3c4c20684e501c221b45378a7328a61ca435e86bb000e042c084873f0d061cbc05c417d811603140f2865f0cb2064404f803706024ed49e48653014605140978efb025304a47818ea90d2a480a094c3af1e363ab40949202828b00bc6e78e551d6a1afc5c2856b16d5028e37590e301e20f8c0514037a792031438c868b279206440f28037095612b404f82ff0602194c32f86eb02fa0024093805b03fa0fc41a983a902cd00de04f82ff0ca6196432f864903ca1bac1ab83d5006e09641aa839504c602cc0c3805f00ea01b415583f5011212ca04fc1912792079404586eb0872027c0a284cb024a0c2c4699042828b05141ab417b833a28b20a2c09f2792022c0c881e508721bac087817b099613541aa8353028a0d1c22a81d8813f4f2406287190ca6196432f86490dd60c141218037013e065434583d502fa00ac0f68354834728b40b3819d85aa04320bdd3c9011606440f28439018a1c64375817b09f106569e481e50f4d064607d867b21160c02015c1870055063630a8a2a831703f408382ec830f06c49c6417b8bd648b20a9cfbf0612054c18041618e2a1a92062c161067e03120bcd15d0cb22d4a0b0c08b02c21744a19416795462d9c2a58b6e821b46f408641618dd616c49b084b10dc2022c0b080fb0279058604585192865022e0459167083a022c18081650dd611bc291415183620f2a045c6eb0116052e237896e828b17f413282630b79047e09284d30b79022e355808a820f091c1b041058482463a074c335066e016a067c719130e001203dc21d00bd01c61be800480a705d45a28816808b00bc022804d8dce09d2022c02f049a020c0fa8b7116f62df458c804515c200242808640808b1a4c1c7825302ce05d2017c069149e00bc2b28a54805f1ba40178045149900be2a38a4e802300440b08586802300bc997815502b601ec0088dd300a636fa008c155002201346ec865f1bc101360ad8155002236e4082807b265e051420485750096138428693270fa5004603d8161002201c40268e1280e3056c0b0932f029601ec038801101d223dc0f086b9257e020c32d85070ada370435f8dca8023197c32e8e430b6600440b080cf041607840aa8b270a7d033e2d9814b02d2004406781071c0d00460a5807304f6197c62c82dd002210c491c8544820f07840aa806b023d01c6017814b02c201c40838e08823f0ad4a3481da820f05a470d80cf050a37fc118865b1c3101c6017814b02d2055411780711ba2374c14280cf1bc101c611b807b005e01c400a8e430cba03a60268e3880e308bc03d802f029603a46fe8071009a3832074c14b045e08dc0b480cf050a196c70140cf8df2078429f93c106f901ee0b181611c2a056c6e3932f02aa376c08393250dbd00be0a58529265e05540b0815b02c60514017890101d201ec70a8ddb1c6a08cc2178e2903c207246da80e1031a526471f854508ae38bc32c84071c7901ee0b080cf02b6370403d811e819f047c0ad932f019e014c6e640cf823e058c0ad8155265e03a40678178823f058c0ad816102aa4cbc0748179005e37546e882331bc205840aa8dd502b636e4082814b028a1be42a28457023e375c32c874d080a) (ReplayFast.packedGroup 6 0xe7c0ec81d702261202018c013004a2a941ed8167145a00440188543003e004c5d083d91f5a1be46fd40318062007c00983db00224efc1ec8df88063009400f80130a524efc28440258b4600243d340118dce078413a8011003e4a6401b86b90c1e004c37380250a5214bc28482a9277e11bc2608bc723f22f8460082b10a0e16841f78c050c5e1ad445f839b0b5a12f402f8659010e1772012c0250b46059a012c6e708de013401b86b90022004c00f81e10062041c012892f23f2195431983db08ce0f64a3f87eb011a05ec1788f62809b00dc35c80110026007c0188107004a152401c85470b3a168c8fc8bc1145a02441ed84870ac5009601b85070a0a004c00f80310022041c026892f253215d4080805703e6009419b908d211611ec07d812301423d1c13684b70e61028600986e708de2aea012c01f02e20c0c08d815b0cf60684800812301421d941d6802482031b9c2378be080af00dc2838013003e00c40088107007216742a4801f009a004400986e708de2f04516809104a2015c2b140a1889a051a008c011009b013401886e708de204a026c04d03c1004608081e1009a04ac2a88011003e1b9c2378526802300dc00f81e1009a154400983bf0256460434c92990b46228c0b386550ac614cc1c287751082004457a81e7095a0282095c0130a864efc094c5a30ca904060f086e70a9609d2018c377006100de373846f006e06dc2168c07049a151c5f94037836e00da046c633002651fc3f583dc806f093401b854b16e500de1268559003e04041b68701025200dc0958b3f01622c043ba86a102ba02345ee412b806e1c0400f810106da04a4373812b160204bc311825d180504be01b8101049a007c1b6812b16020e141288701025247041d98325282a15445ee412b870a094431591c1051d04a645b824c82031b9c0948101049904a600986e70252040456141298026152c0db842d15a904062c58717004d00de2a5824c803f007c01b86e7020200dc2d1908100c9007e380801e82473dbc3438f608217050454b40f1919a05d202cc0530aa6036201bc4e1114200dc02c405180a20b0a01bc0370aa205d201bc03714160e8c0ba85530c8d00de2a381748047004c0114027a2ba130c27a4013847a22cc009801f8b462282009c5a30026002400f87a680273cc42d186e709120dec91c8129002647e426884c3004e05dc0858037064e0c041858279061e1e840b3880901e100de2a0923906f6187437384810c9611d2013c4891e62004c26185a309a20b348fc812306f61b9c97d91cf016a075a009c12902463cc401b8013004e4bec1b9402789123cc409784d52256132c0928027002604a491c837b0c3a04ac03e865f12262e3423a412f804e004c0948f31091214a491c81770afe105c895812a804f004c01b812906f6168c01387a1021622cc0b3939901e30e04086402789123cc426a912b024e004c01b812902460dec339805b0256075c078807c802700dc09481231e6212241bd85a30c3a1b9c94c892f004e004c33d815b024a1354265900103ce44ac5fe85e301da04c4240891503b5009e97d93170b9211ea009c0371e620dec30e81330bc60a540978207004e26a4009413386f64234180412f86f6048c49792990252187437384750a8212ec0fb8301066e0c443f140379e6218741bd9381091204bc25e84bb0b1e017c2bc80372116423405294a4806f12241bd8f31025e0de42658129247200dc0958176806f3cc4244812f06f6132c09492391212140c01b412f8252048c798848924720dec373837903ee1c1409781c3038e06448d680b5026324bc94c848906f618745a2877309aa244c23a85e32a02169c1e5412fa47204ac0988177024a04ba098d2fb062d04be91c837b0912168c30e86e702ee01f426a865f117e02f4489847503a602e41e5412b891214a491c837b0c3a1b9c2a0812b0902502432585e28257004c0878bb924ca15fa094d3dd0247168c4598680823f18f41fc410ba476204a084c54917b9041e1b68363153d0416846866881fb03440fb839f03b20c6409b82e905e503d61b2879d0e3a2acc33a86f2811b3e0404640e5870a0e2410a40e183521e9a020c25d117e078c10f8131008101c64c3807081a706ec75b409b82aa17d40e38871091a308c06986ab027647148c8821d0b56026a069c2cf0919031683c83f28187106c18140bb8006395a05cc41123b102ce0b286d5263502b6276844481472cac38c409b843201dc02d80ed092100de2ed8603006e063c2ba8ed28117198427a40858d6e1e9a03eca370a521d8c3bd85750c4901d636386d3003101b677e806b963e059a018c1e100624d4c0e185c6806306440f09299125e1b9c9e4904f1f020e541ab8355164202cc05d85f30bfa00c490a8491015654041d088bf23fa174c0a882f480cf023453c405780ce1e0c13b40538a9e0f42024c0491dc638ac0c98f888093012470e81971bcd01260cf839c807f00fc59d816b14ed00fe0b68171148500de2ba8e8a806b190c32782088003001c01a803700d601cc000872d02a603a40914037800e00043348049006a00dc8b1803f000e1cb41ad866916ee186430993bb26da178c88c862f263e02142e98013082a16f2024c07500da014c2314035800e00043348af10092057c029806d09a61cb42689163006a)) (q (ReplayFast.packedGroup 6 0x2f8432a80951f71004e0458269002600da045c06316ea0dbc134876d03c2001401b85b1072a031c085835c803f00d479e40138dd6018c5ff853b004e3cf2003c0c5000e00d4915801303c20354045801f072a042e59092148117031413480b9032202bc04540d584d212e435482bb0172042a009c0c516ea018c1b78269002612e404dc6a9057602e466884f4802703140038269006a1e9c32a863301222a041ed87eb0b860fa4089818116a5001e06280630a76001c00e8012800f03145ba80630b0a20cc3b3853b06de09a4098809b0dd60e5400380c706ba05a47d58ba106ce2a92063c351018d001e06280630a762dd4410800707323e247df925501aa2c0c29f82a30267253c46a409b80c614ec5ba80c502620dbc13480b91042356c32a892f2532026c355833906022a5c1c988888263018c5ba836f04d212e435482bb0172356c0fb40f38aea143a037ca0d00de0b3436380fb03c2002405782de80df2834037815b0a46134450680f301f6134c23286ab05be03f46d6412f818a001204ccae901322a52026c04d1355038e0ba852d01c504b6210816500b504ae0d4841b219504a601a84bd0976187c2bc8208814f48fc01a403180620dc41b180a6814702e402b85da80230044051403d802200f2067c011019d049e00884f28247004483f411d8022175208dc011084d045e0088902822700445aa411180222752083c01112b90406008894281fb004410640f7802214aa072c011076d01e6008807881bb004409a40db80224ff2068c01121b503160088718817300441be40b5802229c2058c01115f502a60088bf0814f004459a40a580222822050c011132d023e00889d0811b004450b4087802227ca03ec01114f901ce0088bde80e30044548406d80222872035c0111625018e0088c0880ab00445144043926e19f4488403580221512019c0110e320002012c6e904f218c4a0e80330d62507431882790dd207fc30981e1006a4e640124035810e017a012c0110c621ba430984bb097a017c245857907e2021c08880db0536018482b865f0a8a1a9c0ba811d004a28da019c01103fe081c30982fd05220a1414981e10792060c25e805f00c2023c2a289a90942137c9e7811c804700cc03980550672008c1808285052209fc0ff89a30d56148449481790dba170c01a804311e207840aa90c3073e01aa01ac01106721aac01a86dc8067004402a833900460c04142829104fe07fc4d186ab006605e48ae86dd0b86173c28c80dd008600d627a8035097a018497484f28087004419c868d0992424c26d85451b1e10f40218c8d18fe31f46438c8b081208cc24d87cb00c5010e35c806d1b2635146978d83029e08cc02183ff0f6d01b635c806d1b0e351c627889300860ff40a6860b065d01b635c814f0812018c3e587d5015e144a031c0af094500ce02a82030066018c3678fc70f821952031c055040600cc19c802306020a1413f81ff0d56184c36c871500c613d425e83f10ca9018e2f78665095a2b3a011c05504061aac30982fd024e008c16f851f006617bc2fd876d0bd21b3ca5280f70cc9008e008805505fa018c09381ff04060ce4355861322ba1b740b084390b86173c32d851903c20d3423d9159294a029c4a785690bf6083401140638022049c19c86ab0b1e134426a854503ee05e436e89eb0152146202ac3390d560c0c03186dd00da00442e191fd0b9e049c062851900aa1512036c3390d56018c36e85d10b9e457432d81790606049c03685f90bf6529c46b94db159d01b619c86ab00c61b7418181270a3204948ae86430ba2173c32d81790c2613d425d84cb0af2529c10488d70152029456583c280c70ce4181815f00c6147c2f4406380220ce4181815f0d560b7c2f785fb09a21db4367806d0c264df4a538b0926d603dc02d812500c617fc5ae406d882617a49be94a701ee222c15583cf07e602e486891dc80d71aac19c83210406508408c894f0c5e166c5a9806b06020a149be80110826148401984b1095a1514423406b8826080c17e815f0bd2222c9be812d01ee17eca5240578022261a026c1491d02066c6f54045a23e4f8c1ba81c3000100de00880708063004458a836b16d9009616393ce804707240e385b101f603e4011919125ce41e436686c70e45008e9db8654803f031c37580138b621e9a008c42d0c1e007c0098011009a1bfc094863307b600940118031006e0114268807c808b007c0cc860f009a1bfc094801307b618cc0118031006e004437e865f104a12ac01284cb008a1b9c23780fd02f500de37383cc8063008c022801f002604a41ed86330c1e066402686fd0062004437381770902044c08b8057016a1e82011c025003e004c0cc804d008a004401b86b90dce02c4003846f0045015e1bf94ad01c90136373846f009a150c37c80310332004400f80130012152c2a886550a660f6c6fd404d833200c4008801f0026168c004854b0aa219541ed93bf0a4e14cc6fc4045833206a401b86b90dce01142378166808f11bc55a40318b46009400880370d7200c41bb80070f4e02c4023804d0a8e2dba026c3770d72007c009802380d6007c00985db02f6008a023c01f00262dd45628b0306da0b540238023804601b2018c011004a1e9c307801f00261b9c4098167154a28b4319803102e2151c3958afd01a2) (ReplayFast.packedGroup 6 0x22625d8088813712e42708141088a32ac6d6856d09a2324a047c6ab242a457405685c4811b221c11c830281171914a524081803245c203bc08b01de1cb2020c25f07ae1bac1f8901100ee195c828400ba6d6010400581048083058c02081e68017023c059800b08de179c2f7866680e303ec0464055810201c2023c04700a9023e12580410259023607c80ed0e4d021e304801904e6093c33a8abf0efd02163038019039e54ea040c6e908de02d4034854700f901be0378a5f00d2151c530406f80de112c534406f80d2152c530406381a63c92029c6ab0189011e023805300c6156403180530a9a000a031c04700c6078425c80190136006409782710171018e0238acd00a615ac55b40478896014c0318ab70abe011a031c0530a9a011a029c0631446014c515867f008d018e029844b1455014e5128647019a287c2ae81e51445011e5958abd144a1ba42a9804680330064029836f06e2018c0ba80fd006a02044c88547131e01bc2ef80de80df014c00c806306e205d407e803501020dbc4c88547131e03147c0806e81030d7c88f939b018a0e54037c1e11e79018e029806300db490c036950b010901b6921911f072a0aec032c4b90f4d018e1b7837101cd0066029837106be006432380598dd60d541d084f48033014c375835f03524ea49eb86ab0672459c00c8b530836253c190405386e20082013c02700c9010636992eb04f20312013c0f10043007c010808702ea152405240218042036400f81750a9a0292010c175003e01b42a580a4803f05d40468021003e01ba010c08d00a6007e01380c50042126400f839f007b07846788158803f036c1b2802700421264062803d00b2191c02083850446103c0329171282a22a400f882f064a50f2020c027018a008424c803d1ade0104115806280b306a41c19110804f112c02c80648043036c1b2803d04d20084047885d142a02040138a18811f0d942f0854b0c02280a010c0211f8603f4006406f9436152c50340539656191c2a68a06807b023c03780530079023e05c80db06ca0234097406f817201bc04680ce80df00dc382808e807b036c24c838101720d940ba803d00de3e22029c0b901b60d940ba803d00de2034a26879900ca014c0ba408f8202023405c812f0dd205d404786470aa60b24032408f965604ba046c0e30e2a03fc05c808d0672456c0818ff9238a0e9c47388a0811b038c07f80b900ae1c5406d808d02ea459c8ad8103152e3fe48e2839f007a01bc6ad841a811b42cc047806d014202341c290291076456c3ce912902063fe48e2839f018d040e8b383391112134c00340ff81c605d438a80d50cd6191c2a685590005038e01b80e1a1be008a06dc17501b626fc07087990c8e15344dc40e1936a15244dc40db8a9626e2063c0db0c8d00563868009223e4f0429f81a3002902a64fd824d01522fcc2a58bdc815302a43cc8109177902a612680a901c22be2054ca6f0152031c4148fd308fa2ccc2ac924317e5031e07180c71665038e054853b01c5038653780e127f62fca070c70101c1038e891918917d6186455c40c7815214ec1b59189224645ac55c8beb1f86158a04bc2210ed1022e396903b036901be29d80e301f9018e31a861304aa16bc1f582e6804f282c2ce803902e90086010801f13fd008650d806d0d263f0c30c914113ca03742d98fb5105e1fd47dc8174803f01b40628fc308de352c168401381fe4ffa003c5cb16a5000e5058013000e040c0014013800e04ac0014007800e000c037806300262f8400480211e7233c42838027180d004e0378cf108dd001e037800700262b1404b852916ea018c1b8801f09a233c47e184c3180242fc4178027117e1fd40458c06800f03145ff80070a2e042a04bc003012e031c095c009000e042e06a8ac4818f025c28b80c4812f01bc0318bff004314ec79e40038f4e031c062806317fe14ec5ba8a7f00de0dc4354810b174200d48b588330ece155c5e38003012e10040d34003806a33a453f8df907b200840019383031207da001c00302561282085c0c517fe02fc21886330d5201bc00384b9158a083c0c280ff195e07da063c06317fe14ec063806f003e1d8c25380be818f01bc0318bff021600d40638cf10a39042e29d8f3d018f031428b87a680df01bc5ff408b88923012037c08b00de078406381038cd60312063c08b00de12e4031853b018e36b4222408b958a022c5f084b9000e09c401b408b958a4a64031853b09c2001c063808b020501be0378c0100c614ec5ba8be106e203540638dad228216cc103912b00c63f0c5d0916b105e1fd40858b5f180d042e35583931a1502562c9911e80df01bc5628007021602548c0410b80de2b14031853b000e031c04a83d91c8101be94c80630a762f8406a80c700de040e60391ef1f4901be401915d067216cc0378bc881ab008c062409596ea018c1b890bf105e1fd429d80c7012a36b460384f522ba13140378102818f24bc01a80c701aa437c35580271006457419c89290bf22b3c14f834508d903565ba806306e22ffc01a81e1018e3f0c60090bf105e1fd44978c07012a11bc35b814100ba02bc07d87b4812b018c34b809517fd031e01a806317fe2dd456280370116161437580c7180d004e5ba806317fe004c29d8585180e33c400f80c7905e1a4c3fa846f012b))) (q (q (ReplayFast.packedGroup 6 0x172c10981eb0055004e0058b2b03ea3e040048375018a004a008cb2b0012002c0fa8011018a3e041ba8013802e004c01a94831379005e0628f8106ea1bac01e814b119600d4009c0910ca900461ca83750dd61aac05b863905be132c05a8a368017002405c800b0cd6008a005c00901722cac062802500160bf4485803d0296232c26a846f024a132c45f8035002e1144a2d84af00220fd404485788023184c16e82988017009459580c5001202e4005801115e2004c0888303137a3ecc101801b00b601740898654803706a404d82cc8027031457881a9066e03a4291834b013614ec068811a8023002c59580c5001202e4142812305de0c0c4de80a105ca133c61281210069002e0128b2b018a002405c8cf10ec6002c142812305de09ec18190af01d20b7425584af21da024a005c009004a2cac0628763119602e40058111060642bc1018e8f282212c40088417024d004667881a900b611bc1a581fb070e0b2c0e68eb680170cdc19a84b10069002600491670016004459580c50002004c012401180120c048b39299015600441aa80cb018a1912008c00906020cdc1828243253211ec05591670022022c01b4013803615dc3cf87931212029a005c0090602002c182824322ce2cac062812f0f3e1e4c000801b00ae1eac3098207163500260048b2b00260164019401380122cac018890b22b60ce40098009165600c4485876d22b60ce434286cf09a2238c3cd84d30cd652a40118ff8806300fc09780dd004a15442378030807f0024355833922b60b7c009cb53016a001c009833900462efca0a894f11cd004e0518ff90b05002600485e70bd60d54309805720da04bc12480750c9e50ca004c67b02b6010c01f8141001202bc0e381bf208604ec94c892f00b603b4800847b0352011c009839303ee132c25d8465009214c407e805702e5010e0ad9001253224bc23d867b00961cb41aa804280970ce400840478e5a3efc021403f85fe4a64497805b01da400423d803f28420804355801301ad00fe17f803f07460e7c1ca8043018a004c1908119129e4d3a021c6670bc600da01fc31f11b2004c0274025807e01e4012804b000a010c237814100fe031404d40258352009201fc03f0087020c012403f8c22009400480c508de05042f78cab018e324c2cf8cf0807b1d8c2688a9c804f02b4969402180420ef401e89c702ea152c010c02102ea233c22589d300430084013871e8043008406580211f020f9a01ec1e50041003e0078ec309ca3e82017c03701ca0002013c0270c7a40e40124027804e0d040124027a9220e5c21d86e9000a490c59c846f0abe2cc2012c1850033006400e841b03c2009401782c7004e00f401a803f00860ab43a180b9089607dc9fd84bb0ffa15e40594043807a00d4017802503c2006400e80050182010c25c80bc80870c2420d81f7013e02e408b843500bd00fe017801d05921e9a01ec027004a007400c802f03c2106c002804309420ab406083090221009e012801d08de009a017c6b70d621e9a012c01d0032009401780bd0c3500be01286b104e21e9a012c6890c360e5c032401d8dd202fc01284a70039009637486eb003202bc3f480bf184623b4657401d806a03f400e4019807a029400281e1003216e4012802f0dd20ab43188611048a014401f80b900ae306a01fc03f00c207fc482403f88d60f4c104402f800a16e400c83a7005e0b04266403d800a078401e8ed90f4d009601a8024807b12e43c380eb005f03144ef402581fa27b200fc6130fc900662aa81d50009005e22e8034801f138c7624005801e07940348005002e29242a58a3e802f112c007c00f24861e9a007c069000a28f42a38a3e800b003c00f80c5000a01a400b80bf015e12ac25686590302145c5d640178d0201a2002c01f001e03140178005008e16c406a400f80a600bc01e93fb14620e04129827900aa007c38a8a7b0d2618c4002804710e61ba41a080190c8e078408e878b02de020407a88290f523f4c1da94e305ae019c037862d001e0e347e1803e801f09e431886e9084a10ac0948017001e00947774067886204a411d4053805e00f49fd8a3107020d0400280470c261ac431886e907ee015400f871514f61a4c00c80f714b203d430380850f52540c1948fa70c8e078401a83b501760b6433b82a51d660c4c77a403d80d2015429686e9005e191c0b880c90a8e4fec2378a2e803f1fe401e40138d62014a002c02f00aa01a400c834104d2001400f87a708de0174057901d0172004a00fc005005e0154034854b1342019a002c27900aa00bc00287d700d201dc3188341003e07840c28fa727f6208403e837f1462132c035407d8682006400f81e11171001602a802f003201a403b80050e2a1ba423780a90a8e29ea03bc269068202e2035c01905aa021c0f988350e42113c1d8405580fa01542a58068808b07d402285971f020432022c06b093202c40658b0b018a14ec022839500ee1c0c1ed84a7006a02647204077893201ac05880cb161614ec588869315c651d44198767003204bc06286eb223e2a54581807706ba05a47d5854915d20d9c57940778bd617cc33380770a7e0d440eb40b18e023e0408681f480d73e0406580b100d6154400440c7835205fa061c6eb018502d619c817881671ba408f40a5897a46b2050c24b0259) (ReplayFast.packedGroup 4 0x106c413801c801700240818a96801301b400181850032000e004800b002202e400b83a30006031433580d48007000c0058009002202e400b81c301c202e44979299001a056c800847b0025003601280b9125e4a640069485022100360098bcb248a03ca001c00b0012004405c801703860e7c1d18015125e4a641af80fb0cf64dac84580b50606044401280c5050a081c02685290036167431786b5007252ec19085a909f6003c0548813021a000c00680728037184c08c85d311ce42dc32a4017802a24bc94c92151656031400b80fb0cf6422c18f808d06061ad41154017a42a16bc00b80132002423401640138c26004a00bd485005a11ea00ac613125e4a640a0887102aa008c800847b16560354009c72d1f9e007a008c00b125e4a640048095072a004419c923d238a430c1a688712002041c9e0893d026500460059047072a490c7c080c5002a06fc008800b1f020e5492180c5002a070404a892f0026005c022853f012d005e02086548027002c7c083952486031400a81bf2532025401483f300260c6c0f5821b060614fc33d8b772a3a1952009c0e900e21952008c6eb0d6a22fc03d83228017002400586eb072a411c00888bf00be0e8410e93af05ee5112008c00b072a411c00483750dd6004430680130d560ce48e282050076)) (q (ReplayFast.packedGroup 2 0xe2c159809d0ec62d1a003c0b90dd60ce400c80e5242a023c31c826f000d002e0048003001602e417e82f90186003c91e834f0031003e004800b05f202e400182fd0186241c0f08005018a006407280628017000c00c800b021e003400181e1001206148e6802f1f7d003600180c50c62255a005c0030016) (q (ReplayFast.packedGroup 1 0x34002800303c20024097800100ad0016005800303c2002400280b90dd6001c00c800d01ca48dc031878d004e4b442378f2502ae04542b38dfb070e) (ReplayFast.packedGroup 0 0x4200140059167000600640028009001a000438480368003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31166 : (runProg 6 (evenMask 217) (s31166,get4 s31166 0) p31166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h47 h64 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s31166 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z899 90),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1828 4),(R Z5827 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),Z6800,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z193 1),Z4118,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1108,(R Z5037 u112 112),Z1108,Z1108⟩,⟨Z2007,Z6138,Z2007,Z2007⟩,⟨(R u57 Z2928 57),(R Z7067 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z5289 u109 109),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨(R Z2240 u111 111),Z6380,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3211,(R Z7428 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z646 u78 78),(R Z4748 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1555,(R Z5642 u96 96),Z1555,Z1555⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6630,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,Z7719,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z966,Z4910,Z966,Z966⟩,⟨(R u68 Z1864 68),Z5868,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,Z6843,Z2806,Z2806⟩⟩,⟨⟨Z253,Z4186,Z253,Z253⟩,⟨Z1129,(R (R Z5119 u96 96) u109 109),Z1129,Z1129⟩,⟨(R Z2055 u56 56),Z6210,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3011 57),(R Z7166 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4620,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5520 u96 96),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u106 Z2284 106),(R Z6448 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3339,(R (R Z7452 u16 16) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z675 u16 16),(R Z4773 u78 78),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u91 Z1597 91),(R Z5686 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2634,Z6674,Z2634,Z2634⟩,⟨Z3595,(R Z7826 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4972 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1929,Z5990,Z1929,Z1929⟩,⟨(R u117 Z2848 117),(R Z6880 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z307,(R Z4372 u96 96),Z307,Z307⟩,⟨Z1172,(R Z5167 u109 109),Z1172,Z1172⟩,⟨(R u121 Z2125 121),(R Z6294 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3073 u64 64),(R Z7256 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4666 u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1447,(R Z5564 u109 109),Z1447,Z1447⟩,⟨(R Z2370 u42 42),Z6502,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3386,(R Z7511 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z733,(R (R Z4826 u78 78) u96 96),Z733,Z733⟩,⟨(R u65 Z1689 65),Z5724,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2693 120),Z6737,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4054,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z5004 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1967,(R Z6042 u16 16),Z1967,Z1967⟩,⟨(R u120 Z2906 120),Z6972,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4446 u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1206 u56 56),(R (R Z5240 u96 96) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2189,(R Z6328 u16 16),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7361 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4722,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1502,(R (R Z5600 u96 96) u109 109),Z1502,Z1502⟩,⟨(R u47 Z2415 47),(R Z6566 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3445,Z7646,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4846 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1773,(R Z5795 u109 109),Z1773,Z1773⟩,⟨(R u53 Z2736 53),(R Z6763 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z913,(R (R Z4881 u78 78) u109 109),Z913,Z913⟩,⟨(R u4 Z1836 4),(R Z5837 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z6818,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4136,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,Z5046,Z1115,Z1115⟩,⟨Z2022,Z6146,Z2022,Z2022⟩,⟨(R u121 Z2937 121),(R Z7076 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4524 u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1373 91),(R Z5295 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2261,(R Z6398 u64 64),Z2261,Z2261⟩,⟨Z3259,(R (R Z7433 u16 16) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4755 u78 78) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1562,(R Z5655 u109 109),Z1562,Z1562⟩,⟨Z2576,Z6638,Z2576,Z2576⟩,⟨Z3540,Z7737,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),Z4919,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z5958,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),Z6851,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z270,Z4210,Z270,Z270⟩,⟨Z1146,(R Z5126 u96 96),Z1146,Z1146⟩,⟨Z2060,Z6226,Z2060,Z2060⟩,⟨(R u121 Z3028 121),(R Z7190 u16 16),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z493,(R Z4628 u109 109),Z493,Z493⟩,⟨Z1413,(R Z5534 u109 109),Z1413,Z1413⟩,⟨Z2348,Z6462,Z2348,Z2348⟩,⟨Z3353,(R (R Z7467 u16 16) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4778 u78 78),Z705,Z705⟩,⟨Z1607,(R Z5691 u112 112),Z1607,Z1607⟩,⟨Z2649,Z6694,Z2649,Z2649⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3984 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z4978,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,Z6002,Z1939,Z1939⟩,⟨(R u120 Z2893 120),(R Z6916 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z316,Z4398,Z316,Z316⟩,⟨Z1178,(R Z5175 u112 112),Z1178,Z1178⟩,⟨(R u106 Z2167 106),(R Z6305 u16 16),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3085,(R Z7295 u16 16),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z554 4),Z4682,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,(R Z5569 u112 112),Z1471,Z1471⟩,⟨(R u47 Z2403 47),(R Z6530 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3413,Z7567,Z3413,Z3413⟩⟩,⟨⟨Z739,(R (R (R Z4831 u78 78) u96 96) u112 112),Z739,Z739⟩,⟨(R u65 Z1703 65),(R Z5732 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2701,Z6744,Z2701,Z2701⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4072 u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1076,Z5011,Z1076,Z1076⟩,⟨Z1972,Z6070,Z1972,Z1972⟩,⟨(R u120 Z2910 120),Z6997,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4458 u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1215 120),Z5257,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u47 Z2207 47),(R Z6336 u16 16),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7388,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z599,Z4728,Z599,Z599⟩,⟨Z1509,(R (R Z5618 u96 96) u112 112),Z1509,Z1509⟩,⟨(R u47 Z2419 47),Z6580,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3458,(R Z7659 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4851 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z5801 u112 112),Z1797,Z1797⟩,⟨(R u117 Z2740 117),Z6775,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R (R Z4887 u78 78) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),(R Z5846 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6828 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4146,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1119,Z5056,Z1119,Z1119⟩,⟨(R Z2027 u111 111),Z6162,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u122 122),Z7114,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4542,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1377 91),Z5311,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2266 u42 42),Z6412,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3291,(R Z7440 u16 16),Z3291,Z3291⟩⟩,⟨⟨Z659,(R (R Z4760 u78 78) u109 109),Z659,Z659⟩,⟨Z1573,(R Z5673 u112 112),Z1573,Z1573⟩,⟨Z2602,Z6654,Z2602,Z2602⟩,⟨Z3582,(R Z7758 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z4929 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),Z5966,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6862 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4226 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1154,Z5139,Z1154,Z1154⟩,⟨(R u120 Z2072 120),Z6262,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7197 u16 16),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4642 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1419 u27 27),(R Z5552 u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2356,Z6474,Z2356,Z2356⟩,⟨Z3372,(R Z7477 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z719,(R Z4783 u78 78),Z719,Z719⟩,⟨(R Z1628 u64 64),Z5706,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2665,(R Z6712 u64 64),Z2665,Z2665⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4020 u78 78) u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R (R Z4984 u96 96) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,Z6014,Z1952,Z1952⟩,⟨(R u120 Z2897 120),(R Z6936 u16 16),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z327,Z4416,Z327,Z327⟩,⟨Z1182,Z5182,Z1182,Z1182⟩,⟨(R u106 Z2175 106),(R Z6312 u16 16),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3096,(R Z7301 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u4 Z566 4),Z4690,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1481,Z5576,Z1481,Z1481⟩,⟨(R u47 Z2407 47),Z6544,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3422,Z7586,Z3422,Z3422⟩⟩,⟨⟨Z748,(R (R Z4836 u78 78) u96 96),Z748,Z748⟩,⟨(R Z1738 u42 42),Z5742,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2710 120),Z6750,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4090 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,Z5027,Z1093,Z1093⟩,⟨Z1976,Z6086,Z1976,Z1976⟩,⟨(R u57 Z2916 57),(R Z7030 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4466 u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),Z5263,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2224,(R (R Z6348 u16 16) u64 64),Z2224,Z2224⟩,⟨(R Z3180 u64 64),(R (R Z7410 u16 16) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z609,Z4732,Z609,Z609⟩,⟨Z1516,(R (R (R Z5625 u96 96) u109 109) u112 112),Z1516,Z1516⟩,⟨(R u47 Z2455 47),Z6602,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3495,(R Z7677 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z859 u89 89),(R Z4856 u78 78),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1814,Z5814,Z1814,Z1814⟩,⟨(R u117 Z2744 117),(R Z6783 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z952 91),(R Z4897 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1859 68),Z5856,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),Z6837,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z248,Z4166,Z248,Z248⟩,⟨Z1125,(R Z5108 u112 112),Z1125,Z1125⟩,⟨Z2032,(R Z6176 u16 16),Z2032,Z2032⟩,⟨(R u57 Z3000 57),Z7141,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4592 u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1387 91),(R (R Z5514 u96 96) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2272 106),Z6430,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7447 u16 16),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z669,(R Z4767 u78 78),Z669,Z669⟩,⟨Z1593,Z5679,Z1593,Z1593⟩,⟨(R Z2610 u122 122),Z6666,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3587,Z7792,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z4966 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),Z5981,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),(R Z6873 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z302,Z4246,Z302,Z302⟩,⟨Z1162,Z5162,Z1162,Z1162⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6274,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3052,Z7228,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z529 91),(R Z4652 u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R (R Z5559 u109 109) u112 112),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2363,Z6486,Z2363,Z2363⟩,⟨Z3380,(R (R Z7482 u16 16) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4818 u78 78) u109 109),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1659,Z5719,Z1659,Z1659⟩,⟨Z2670,Z6731,Z2670,Z2670⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4042 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z4994 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,(R Z6028 u64 64),Z1963,Z1963⟩,⟨(R u120 Z2902 120),(R Z6944 u16 16),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z332,(R (R Z4438 u96 96) u109 109),Z332,Z332⟩,⟨Z1190,Z5226,Z1190,Z1190⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6320 u16 16),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R Z3100 u122 122),Z7339,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u68 Z581 68),Z4702,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1497,(R Z5589 u96 96),Z1497,Z1497⟩,⟨(R u47 Z2411 47),Z6552,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3428,(R Z7629 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4841 u78 78) u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u106 Z1752 106),(R (R Z5789 u109 109) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2725 53),Z6758,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3732⟩⟩,⟨⟨⟨Z175,Z4098,Z175,Z175⟩,⟨Z1103,(R Z5031 u109 109),Z1103,Z1103⟩,⟨(R u47 Z1986 47),(R Z6110 u16 16),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2920 57),Z7049,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4486 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1326 90),Z5282,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2236 u111 111),Z6362,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3200,(R (R Z7422 u16 16) u64 64),Z3200,Z3200⟩⟩,⟨⟨Z620,(R (R Z4743 u78 78) u109 109),Z620,Z620⟩,⟨Z1535,(R (R Z5635 u96 96) u112 112),Z1535,Z1535⟩,⟨(R (R Z2480 u16 16) u64 64),Z6614,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3501,(R Z7684 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4869 u78 78) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1818,(R (R Z5818 u109 109) u112 112),Z1818,Z1818⟩,⟨(R u117 Z2749 117),(R Z6789 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z901 90),(R (R Z4877 u78 78) u109 109),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1831 4),(R Z5829 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z6804,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4120,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,(R Z5039 u112 112),Z1110,Z1110⟩,⟨Z2010,Z6140,Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R Z7070 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4510,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5291 u109 109),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R Z2241 u111 111),Z6386,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3233 u64 64),(R Z7429 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4750 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1556,(R Z5646 u96 96),Z1556,Z1556⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6632,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3533,(R Z7722 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z4912,Z970,Z970⟩,⟨Z1865,Z5872,Z1865,Z1865⟩,⟨(R u53 Z2817 53),Z6844,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z254,Z4198,Z254,Z254⟩,⟨Z1134,(R (R Z5120 u96 96) u112 112),Z1134,Z1134⟩,⟨(R Z2056 u56 56),Z6212,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3013 57),(R Z7169 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4622 u109 109) u112 112),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5523,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R Z2293 u112 112),Z6450,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3341,(R Z7457 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R Z676 u16 16),(R Z4775 u78 78),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u91 Z1598 91),(R Z5687 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2645,Z6682,Z2645,Z2645⟩,⟨Z3596,(R Z7839 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z4973,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1933,Z5992,Z1933,Z1933⟩,⟨(R u120 Z2890 120),(R Z6883 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z309,Z4374,Z309,Z309⟩,⟨Z1175,(R Z5169 u109 109),Z1175,Z1175⟩,⟨(R u106 Z2163 106),(R Z6296 u16 16),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3074 u64 64),(R Z7277 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z541,(R Z4670 u112 112),Z541,Z541⟩,⟨Z1450,(R Z5565 u109 109),Z1450,Z1450⟩,⟨(R u106 Z2391 106),Z6510,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3388,Z7525,Z3388,Z3388⟩⟩,⟨⟨Z734,(R (R Z4827 u78 78) u96 96),Z734,Z734⟩,⟨(R u65 Z1692 65),(R (R Z5725 u109 109) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2697 120),Z6739,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4056,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z5005 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,Z6050,Z1968,Z1968⟩,⟨(R u120 Z2907 120),Z6978,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4448 u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1207 u56 56),(R Z5246 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u47 Z2194 47),(R Z6330 u16 16),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7366,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4724,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1503,(R (R Z5601 u96 96) u112 112),Z1503,Z1503⟩,⟨(R u47 Z2416 47),(R Z6568 u64 64),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3446,Z7647,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4847 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1782,(R Z5797 u112 112),Z1782,Z1782⟩,⟨(R u117 Z2737 117),(R Z6764 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z4882 u78 78) u109 109),Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z5840 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z6819,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4138 u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,Z5049,Z1116,Z1116⟩,⟨(R Z2024 u111 111),Z6148,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2939 121),(R Z7077 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4526 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1374 91),(R Z5297 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2263 u42 42),(R Z6400 u64 64),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3260 u111 111),(R Z7434 u16 16),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4756 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1563,(R Z5656 u112 112),Z1563,Z1563⟩,⟨Z2581,Z6646,Z2581,Z2581⟩,⟨Z3545,(R Z7740 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),Z4920,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1883 53),Z5960,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2821 53),Z6852,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4218,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1150,Z5129,Z1150,Z1150⟩,⟨(R u120 Z2062 120),(R Z6232 u64 64),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7191 u16 16),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4632 u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1415 u26 26) u27 27),Z5537,(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨Z2350,Z6466,Z2350,Z2350⟩,⟨Z3355,(R Z7470 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z716,(R Z4779 u78 78),Z716,Z716⟩,⟨Z1608,(R Z5692 u112 112),Z1608,Z1608⟩,⟨Z2658,(R Z6698 u64 64),Z2658,Z2658⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4980 u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,Z6006,Z1942,Z1942⟩,⟨(R u120 Z2894 120),(R Z6917 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z321,Z4400,Z321,Z321⟩,⟨Z1179,(R Z5176 u112 112),Z1179,Z1179⟩,⟨(R u106 Z2169 106),(R Z6306 u16 16),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3086,(R Z7296 u16 16),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z555 4),Z4686,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,(R Z5570 u112 112),Z1472,Z1472⟩,⟨(R u47 Z2404 47),(R Z6532 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3415,Z7568,Z3415,Z3415⟩⟩,⟨⟨Z742,(R (R Z4832 u78 78) u96 96),Z742,Z742⟩,⟨Z1706,(R Z5735 u112 112),Z1706,Z1706⟩,⟨(R u120 Z2703 120),Z6746,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4080,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1087,(R Z5021 u109 109),Z1087,Z1087⟩,⟨Z1973,Z6074,Z1973,Z1973⟩,⟨(R u120 Z2911 120),(R Z7000 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4459 u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1218 120),Z5259,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2217,(R Z6342 u16 16),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7391 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z602,Z4729,Z602,Z602⟩,⟨Z1510,(R Z5622 u96 96),Z1510,Z1510⟩,⟨(R u47 Z2420 47),Z6586,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3488,(R Z7666 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4852 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z5804,Z1803,Z1803⟩,⟨(R u117 Z2741 117),(R Z6778 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R (R Z4888 u78 78) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),(R Z5850 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6833,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4154,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1120,(R Z5066 u112 112),Z1120,Z1120⟩,⟨(R Z2028 u111 111),(R Z6168 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2947 57),(R Z7117 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4546,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),Z5312,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2268 u42 42),Z6418,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u120 Z3292 120),(R Z7442 u16 16),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z660,(R (R Z4761 u78 78) u112 112),Z660,Z660⟩,⟨(R u91 Z1590 91),Z5674,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2607 u122 122),Z6656,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3583,(R Z7762 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z4930 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),(R Z5970 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6864,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4230,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1158,Z5147,Z1158,Z1158⟩,⟨(R Z2078 u112 112),Z6266,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3039 121),(R Z7198 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4646 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1420 u26 26),Z5556,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2357,Z6476,Z2357,Z2357⟩,⟨Z3373,(R (R Z7478 u16 16) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4813 u78 78) u96 96),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5707,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2666,(R Z6716 u16 16),Z2666,Z2666⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4024 u78 78) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R Z4986 u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z6016,Z1954,Z1954⟩,⟨(R u120 Z2899 120),(R Z6937 u16 16),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z328,Z4418,Z328,Z328⟩,⟨Z1183,Z5186,Z1183,Z1183⟩,⟨(R u106 Z2177 106),(R Z6314 u16 16),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3097,(R Z7302 u16 16),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z574 68),Z4691,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1487,Z5580,Z1487,Z1487⟩,⟨(R u47 Z2408 47),Z6546,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3424,(R Z7587 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4837 u78 78) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u106 Z1743 106),Z5746,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2716,Z6752,Z2716,Z2716⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4091 u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1098,Z5028,Z1098,Z1098⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R u57 Z2917 57),(R Z7033 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4468 u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1253 57),Z5267,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2225,Z6350,Z2225,Z2225⟩,⟨(R Z3181 u64 64),(R Z7412 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z612,(R Z4734 u78 78),Z612,Z612⟩,⟨Z1520,(R (R Z5629 u96 96) u109 109),Z1520,Z1520⟩,⟨(R u47 Z2456 47),Z6606,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3496,Z7678,Z3496,Z3496⟩⟩,⟨⟨Z864,(R Z4857 u78 78),Z864,Z864⟩,⟨Z1815,Z5815,Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R Z6784 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R Z4902 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1860 68),Z5861,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),(R Z6838 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z249,Z4170,Z249,Z249⟩,⟨Z1126,Z5109,Z1126,Z1126⟩,⟨Z2045,Z6194,Z2045,Z2045⟩,⟨(R u57 Z3001 57),Z7159,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,(R Z4596 u112 112),Z440,Z440⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5515 u96 96),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2276,Z6436,Z2276,Z2276⟩,⟨Z3317,(R Z7448 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z670,(R Z4770 u78 78),Z670,Z670⟩,⟨Z1594,(R (R Z5680 u109 109) u112 112),Z1594,Z1594⟩,⟨(R Z2611 u122 122),Z6668,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3589,(R Z7793 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4968,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1919 u109 109),Z5982,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2845 117),Z6874,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z303,Z4248,Z303,Z303⟩,⟨Z1163,Z5164,Z1163,Z1163⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6278,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3060,Z7234,Z3060,Z3060⟩⟩,⟨⟨(R u91 Z531 91),(R Z4656 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1429 91),(R Z5560 u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2364,(R Z6490 u64 64),Z2364,Z2364⟩,⟨Z3382,(R Z7484 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4819 u78 78) u112 112),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u1 Z1663 1),Z5720,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,(R Z6733 u16 16),Z2674,Z2674⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4046 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z4995 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1964,Z6030,Z1964,Z1964⟩,⟨(R u120 Z2903 120),(R (R Z6945 u16 16) u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z333,(R (R Z4440 u96 96) u109 109),Z333,Z333⟩,⟨Z1196,(R Z5227 u109 109),Z1196,Z1196⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6322 u16 16),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3101 u122 122),(R Z7342 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u68 Z583 68),Z4704,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1498 u89 89),(R (R Z5591 u96 96) u112 112),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u47 Z2412 47),Z6556,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3430,Z7639,Z3430,Z3430⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4842 u78 78) u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u106 Z1755 106),(R Z5791 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2729 53),Z6759,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4112,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1104,(R Z5033 u109 109),Z1104,Z1104⟩,⟨(R u47 Z1995 47),(R Z6112 u16 16),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2921 57),(R Z7053 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4490,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 Z1328 90),Z5283,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2237 u111 111),Z6370,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3205 u122 122),(R Z7423 u16 16),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z621,(R (R Z4744 u78 78) u112 112),Z621,Z621⟩,⟨(R u90 Z1544 90),(R (R Z5636 u96 96) u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2507,Z6622,Z2507,Z2507⟩,⟨Z3503,Z7691,Z3503,Z3503⟩⟩,⟨⟨Z891,(R Z4873 u78 78),Z891,Z891⟩,⟨(R u4 Z1822 4),(R (R Z5820 u109 109) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3797,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z905 90),(R (R Z4878 u78 78) u109 109),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u4 Z1833 4),(R Z5831 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R Z6805 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4122,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1113,(R Z5040 u112 112),Z1113,Z1113⟩,⟨Z2013,Z6142,Z2013,Z2013⟩,⟨(R u121 Z2935 121),(R Z7072 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4520,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z5292 u112 112),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2242,Z6388,Z2242,Z2242⟩,⟨Z3244,(R Z7430 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4751 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1557,(R Z5651 u96 96),Z1557,Z1557⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6634,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3534,(R Z7726 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z4913 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R Z5895 u16 16),Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R Z6847 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z257,(R Z4202 u96 96),Z257,Z257⟩,⟨Z1135,(R Z5121 u96 96),Z1135,Z1135⟩,⟨Z2057,Z6214,Z2057,Z2057⟩,⟨(R u121 Z3026 121),(R Z7173 u16 16),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R Z4624 u109 109) u112 112),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1394,(R Z5525 u112 112),Z1394,Z1394⟩,⟨(R u47 Z2299 47),Z6454,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3351,(R (R Z7460 u16 16) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z677,(R (R Z4776 u78 78) u109 109),Z677,Z677⟩,⟨Z1599,(R Z5688 u112 112),Z1599,Z1599⟩,⟨Z2646,(R Z6686 u64 64),Z2646,Z2646⟩,⟨Z3613,(R Z7845 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3976 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z4974,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1935,Z5994,Z1935,Z1935⟩,⟨(R u120 Z2891 120),(R Z6900 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z310,Z4378,Z310,Z310⟩,⟨Z1176,(R Z5171 u109 109),Z1176,Z1176⟩,⟨(R u106 Z2164 106),(R Z6298 u16 16),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3075 u64 64),(R Z7286 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z546,(R Z4671 u112 112),Z546,Z546⟩,⟨Z1469,(R Z5566 u112 112),Z1469,Z1469⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6512,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3390,(R Z7530 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z736,(R (R Z4829 u78 78) u96 96),Z736,Z736⟩,⟨(R u65 Z1698 65),(R Z5730 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2698 120),Z6742,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4066,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),Z5007,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,Z6054,Z1970,Z1970⟩,⟨(R u120 Z2908 120),(R Z6981 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4450 u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1208 u56 56),Z5249,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u47 Z2196 47),(R Z6332 u16 16),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7384,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4726,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1504,(R Z5607 u96 96),Z1504,Z1504⟩,⟨(R u47 Z2417 47),Z6570,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3451,Z7648,Z3451,Z3451⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4848 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1787,(R Z5799 u112 112),Z1787,Z1787⟩,⟨(R u117 Z2738 117),Z6768,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u27 27),(R (R Z4883 u78 78) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),(R Z5842 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6823,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4140 u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1117,Z5050,Z1117,Z1117⟩,⟨(R Z2025 u111 111),Z6152,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2940 121),(R Z7078 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4528 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),Z5302,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2264 u42 42),Z6402,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3261 u111 111),(R Z7435 u16 16),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z657,(R Z4757 u78 78),Z657,Z657⟩,⟨Z1567,Z5661,Z1567,Z1567⟩,⟨Z2582,(R Z6650 u64 64),Z2582,Z2582⟩,⟨Z3547,(R Z7747 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z4926,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),Z5962,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),(R Z6855 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4220,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1151,(R Z5131 u112 112),Z1151,Z1151⟩,⟨(R u120 Z2066 120),(R Z6234 u16 16),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z3036 121),(R Z7192 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z515,(R Z4638 u109 109),Z515,Z515⟩,⟨(R (R Z1416 u26 26) u27 27),Z5541,(R (R Z1416 u26 26) u27 27),(R (R Z1416 u26 26) u27 27)⟩,⟨Z2351,Z6470,Z2351,Z2351⟩,⟨Z3357,(R Z7474 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z717,(R Z4781 u78 78),Z717,Z717⟩,⟨Z1611,Z5697,Z1611,Z1611⟩,⟨Z2660,(R Z6700 u64 64),Z2660,Z2660⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3998 u78 78) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1023,(R Z4982 u96 96),Z1023,Z1023⟩,⟨Z1944,Z6010,Z1944,Z1944⟩,⟨(R u120 Z2895 120),(R Z6934 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z322,Z4410,Z322,Z322⟩,⟨Z1180,(R Z5177 u112 112),Z1180,Z1180⟩,⟨(R u106 Z2171 106),(R Z6307 u16 16),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3088,(R Z7297 u16 16),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z560 4),Z4688,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1475,(R Z5571 u112 112),Z1475,Z1475⟩,⟨(R u47 Z2405 47),Z6534,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3417,Z7576,Z3417,Z3417⟩⟩,⟨⟨Z743,(R (R Z4833 u78 78) u96 96),Z743,Z743⟩,⟨Z1712,(R Z5736 u112 112),Z1712,Z1712⟩,⟨Z2706,(R Z6747 u64 64),Z2706,Z2706⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4085,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,(R Z5022 u112 112),Z1088,Z1088⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R u57 Z2914 57),(R Z7008 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4462 u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1221 120),(R Z5260 u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2219,(R Z6344 u16 16),Z2219,Z2219⟩,⟨Z3158,(R Z7394 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z603,Z4730,Z603,Z603⟩,⟨Z1514,(R Z5623 u96 96),Z1514,Z1514⟩,⟨(R u47 Z2421 47),Z6594,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3489,(R Z7672 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R Z4853 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5806,Z1808,Z1808⟩,⟨(R u117 Z2742 117),(R Z6781 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z945 91),(R Z4893 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1854 68),(R Z5851 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),Z6834,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,(R Z4158 u109 109),Z225,Z225⟩,⟨Z1123,Z5072,Z1123,Z1123⟩,⟨(R Z2029 u111 111),Z6170,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2948 57),Z7124,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4550,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1385 91),(R Z5512 u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2270 106),Z6422,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u120 Z3295 120),(R (R Z7443 u16 16) u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z661,(R Z4763 u78 78),Z661,Z661⟩,⟨(R u91 Z1591 91),Z5677,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2608 u122 122),Z6658,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3585,(R Z7765 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),Z4932,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z5974,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6869,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z281,Z4242,Z281,Z281⟩,⟨Z1160,(R Z5157 u109 109),Z1160,Z1160⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7200 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4648 u109 109),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 (R u90 Z1422 90) 91),Z5557,(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨Z2358,Z6478,Z2358,Z2358⟩,⟨Z3375,(R Z7479 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u47 Z721 47),(R Z4815 u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5717 u109 109),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2668,Z6726,Z2668,Z2668⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4026 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R Z4990 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,Z6022,Z1959,Z1959⟩,⟨(R u120 Z2900 120),(R Z6941 u16 16),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z329,(R Z4422 u96 96),Z329,Z329⟩,⟨Z1184,Z5191,Z1184,Z1184⟩,⟨(R u106 Z2180 106),(R Z6316 u16 16),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3098,(R Z7303 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z577 68),Z4692,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1495 u89 89),Z5585,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u47 Z2409 47),Z6548,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3425,(R Z7596 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R Z754 u111 111),(R Z4838 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u106 Z1746 106),Z5751,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2721 53),Z6753,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4092 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1100,(R (R Z5029 u109 109) u112 112),Z1100,Z1100⟩,⟨(R u47 Z1982 47),(R Z6098 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2918 57),(R Z7036 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4480,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1254 57),(R Z5277 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2230,Z6354,Z2230,Z2230⟩,⟨(R Z3182 u64 64),(R Z7419 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z615,(R Z4740 u78 78),Z615,Z615⟩,⟨(R u90 Z1531 90),(R (R Z5631 u96 96) u109 109),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u47 Z2459 47),Z6608,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3498,(R Z7681 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z885 u26 26),(R Z4858 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1816,Z5816,Z1816,Z1816⟩,⟨(R u117 Z2747 117),(R Z6787 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z958 91),(R Z4903 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1862 68),Z5862,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),Z6839,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z250,Z4182,Z250,Z250⟩,⟨Z1127,Z5113,Z1127,Z1127⟩,⟨Z2052,Z6202,Z2052,Z2052⟩,⟨(R u57 Z3002 57),(R Z7162 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4604,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5518 u96 96),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2278,Z6442,Z2278,Z2278⟩,⟨Z3331,(R Z7449 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z671,(R (R Z4771 u78 78) u96 96),Z671,Z671⟩,⟨Z1595,(R Z5681 u109 109),Z1595,Z1595⟩,⟨Z2613,(R Z6670 u64 64),Z2613,Z2613⟩,⟨Z3591,(R Z7807 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z4970,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z5983,Z1924,Z1924⟩,⟨(R u117 Z2846 117),Z6876,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z304,Z4250,Z304,Z304⟩,⟨Z1165,(R (R Z5165 u109 109) u112 112),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6280,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3066,(R Z7237 u64 64),Z3066,Z3066⟩⟩,⟨⟨Z532,(R Z4662 u112 112),Z532,Z532⟩,⟨(R u91 Z1430 91),(R Z5561 u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,(R Z6492 u64 64),Z2368,Z2368⟩,⟨Z3384,(R (R Z7485 u16 16) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u47 Z725 47),(R Z4824 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u1 Z1666 1),Z5722,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2675,Z6734,Z2675,Z2675⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4047 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z5000,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,Z6034,Z1965,Z1965⟩,⟨(R u120 Z2904 120),Z6961,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z334,(R (R Z4442 u96 96) u112 112),Z334,Z334⟩,⟨Z1203,(R Z5228 u112 112),Z1203,Z1203⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6324 u16 16),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3102 u122 122),Z7349,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u68 Z586 68),Z4706,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1499 u89 89),(R Z5597 u96 96),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u47 Z2413 47),Z6562,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3441,Z7641,Z3441,Z3441⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4843 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1761,(R Z5793 u109 109),Z1761,Z1761⟩,⟨(R u53 Z2732 53),Z6760,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4114,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1105,(R Z5034 u109 109),Z1105,Z1105⟩,⟨Z2000,Z6124,Z2000,Z2000⟩,⟨(R u57 Z2922 57),Z7057,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4494,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1331 90),Z5284,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2238 u111 111),Z6374,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3206 u122 122),(R Z7424 u16 16),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z637,(R Z4745 u78 78),Z637,Z637⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5637 u96 96) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6626 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,Z7693,Z3505,Z3505⟩⟩,⟨⟨(R u90 Z892 90),(R Z4874 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u4 Z1825 4),(R (R Z5821 u109 109) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),Z6794,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z908 90),(R (R Z4880 u78 78) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1834 4),(R Z5836 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R Z6817 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4134,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,(R Z5041 u112 112),Z1114,Z1114⟩,⟨Z2016,Z6144,Z2016,Z2016⟩,⟨(R u121 Z2936 121),(R Z7073 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4522 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1372 91),(R Z5293 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2248,Z6394,Z2248,Z2248⟩,⟨(R Z3258 u111 111),(R Z7432 u16 16),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4754 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1561,(R Z5652 u96 96),Z1561,Z1561⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6636,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,(R Z7729 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4915,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z5954,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),Z6850,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z264,Z4206,Z264,Z264⟩,⟨Z1137,(R Z5125 u96 96),Z1137,Z1137⟩,⟨(R u120 Z2059 120),Z6218,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3027 121),Z7184,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z4626 u109 109),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1412,Z5533,Z1412,Z1412⟩,⟨Z2320,Z6456,Z2320,Z2320⟩,⟨Z3352,(R Z7464 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z678 u16 16),(R (R Z4777 u78 78) u112 112),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R Z1603 u96 96),(R Z5690 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2647,(R Z6688 u64 64),Z2647,Z2647⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z4977,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R u120 Z2892 120),(R Z6902 u16 16),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z315,(R Z4390 u109 109),Z315,Z315⟩,⟨Z1177,(R Z5172 u112 112),Z1177,Z1177⟩,⟨(R u106 Z2166 106),(R Z6302 u16 16),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3084,(R Z7289 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z548 4),(R Z4672 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R Z5567 u112 112),Z1470,Z1470⟩,⟨(R u47 Z2402 47),Z6516,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3412,(R Z7556 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z737,(R (R (R Z4830 u78 78) u96 96) u109 109),Z737,Z737⟩,⟨(R u65 Z1700 65),(R Z5731 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2699 120),Z6743,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4068,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1070,Z5010,Z1070,Z1070⟩,⟨Z1971,Z6064,Z1971,Z1971⟩,⟨(R u120 Z2909 120),(R Z6991 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4452 u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1212 120),(R Z5251 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2198,(R Z6334 u16 16),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7387 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z595,Z4727,Z595,Z595⟩,⟨Z1508,(R (R Z5617 u96 96) u109 109),Z1508,Z1508⟩,⟨(R u47 Z2418 47),Z6578,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3456,(R Z7651 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4850 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1796,(R Z5800 u112 112),Z1796,Z1796⟩,⟨(R u117 Z2739 117),Z6770,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4886 u78 78) u112 112),Z940,Z940⟩,⟨(R u68 Z1848 68),(R Z5844 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6825,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4142,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1118,Z5055,Z1118,Z1118⟩,⟨Z2026,Z6154,Z2026,Z2026⟩,⟨(R u121 Z2942 121),(R (R Z7081 u16 16) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4532,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1376 91),Z5306,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2265 u42 42),Z6406,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3263 u111 111),(R Z7439 u16 16),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z658,(R Z4759 u78 78),Z658,Z658⟩,⟨Z1568,(R Z5672 u109 109),Z1568,Z1568⟩,⟨Z2585,(R Z6652 u64 64),Z2585,Z2585⟩,⟨Z3550,(R Z7753 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z4928,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z5964,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6858,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z277,(R Z4222 u109 109),Z277,Z277⟩,⟨Z1153,Z5137,Z1153,Z1153⟩,⟨(R u120 Z2068 120),(R Z6236 u16 16),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3037 121),(R Z7193 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4639 u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5551 u109 109),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2352,Z6472,Z2352,Z2352⟩,⟨Z3359,(R Z7475 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u47 Z718 47),(R Z4782 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1617,Z5701,Z1617,Z1617⟩,⟨Z2661,(R Z6710 u64 64),Z2661,Z2661⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4008 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),(R (R Z4983 u96 96) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,Z6012,Z1945,Z1945⟩,⟨(R u120 Z2896 120),(R Z6935 u16 16),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z323,Z4414,Z323,Z323⟩,⟨Z1181,Z5181,Z1181,Z1181⟩,⟨(R u106 Z2173 106),(R Z6310 u16 16),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3095,(R Z7298 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z561 4),Z4689,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,Z5575,Z1476,Z1476⟩,⟨(R u47 Z2406 47),Z6538,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3418,(R Z7577 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z745,(R (R Z4835 u78 78) u96 96),Z745,Z745⟩,⟨(R Z1734 u42 42),(R Z5737 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2709 120),(R Z6749 u16 16),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4088,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1090,Z5026,Z1090,Z1090⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨(R u57 Z2915 57),(R Z7021 u64 64),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4464 u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1224 120),(R Z5261 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2223,(R (R Z6346 u16 16) u64 64),Z2223,Z2223⟩,⟨(R Z3179 u64 64),(R Z7407 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z607,Z4731,Z607,Z607⟩,⟨Z1515,(R Z5624 u96 96),Z1515,Z1515⟩,⟨(R u47 Z2423 47),(R Z6600 u64 64),(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3493,Z7674,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z849 65),(R Z4854 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5810,Z1813,Z1813⟩,⟨(R u117 Z2743 117),(R Z6782 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z948 91),(R Z4896 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1857 68),(R Z5852 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),Z6835,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,(R Z4162 u112 112),Z228,Z228⟩,⟨Z1124,(R Z5102 u96 96),Z1124,Z1124⟩,⟨Z2030,(R Z6174 u16 16),Z2030,Z2030⟩,⟨(R u57 Z2951 57),(R Z7136 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4552,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1386 91),(R (R Z5513 u96 96) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2271 106),Z6426,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u120 Z3301 120),(R Z7444 u16 16),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z662,(R Z4766 u78 78),Z662,Z662⟩,⟨(R u91 Z1592 91),Z5678,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2609,Z6660,Z2609,Z2609⟩,⟨Z3586,(R Z7768 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),Z4936,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),Z5978,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),Z6870,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z301,Z4243,Z301,Z301⟩,⟨Z1161,(R Z5158 u112 112),Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z6272,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7201 u16 16) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4650 u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 (R u90 Z1423 90) 91),Z5558,(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨Z2362,Z6480,Z2362,Z2362⟩,⟨Z3376,(R Z7481 u16 16),Z3376,Z3376⟩⟩,⟨⟨Z722,(R Z4817 u78 78),Z722,Z722⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5718 u112 112),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2669,(R Z6730 u64 64),Z2669,Z2669⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4039 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),Z4993,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R Z6026 u64 64),Z1961,Z1961⟩,⟨(R u120 Z2901 120),(R Z6942 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z330,(R Z4434 u96 96),Z330,Z330⟩,⟨Z1187,Z5192,Z1187,Z1187⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6318 u16 16),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3099 u122 122),(R (R Z7306 u16 16) u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u68 Z580 68),Z4698,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1496 u89 89),Z5586,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u47 Z2410 47),Z6550,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3427,(R Z7604 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z755 u111 111),(R Z4840 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u106 Z1749 106),Z5752,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2724 53),Z6756,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4094 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1101,(R Z5030 u109 109),Z1101,Z1101⟩,⟨Z1984,(R Z6100 u64 64),Z1984,Z1984⟩,⟨(R u57 Z2919 57),(R Z7038 u16 16),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4482 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1325 90),(R Z5278 u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2235,Z6358,Z2235,Z2235⟩,⟨Z3183,(R Z7421 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z619,(R Z4742 u78 78),Z619,Z619⟩,⟨(R u90 Z1533 90),(R (R Z5632 u96 96) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2465,Z6610,Z2465,Z2465⟩,⟨Z3500,Z7683,Z3500,Z3500⟩⟩,⟨⟨Z887,(R (R Z4868 u78 78) u109 109),Z887,Z887⟩,⟨Z1817,(R (R Z5817 u109 109) u112 112),Z1817,Z1817⟩,⟨(R u117 Z2748 117),(R Z6788 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z961 91),Z4907,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1863 68),Z5867,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),Z6842,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z251,Z4184,Z251,Z251⟩,⟨Z1128,Z5114,Z1128,Z1128⟩,⟨(R Z2053 u56 56),Z6206,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3010 57),Z7163,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4614,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5519 u96 96),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u106 Z2282 106),(R Z6446 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3337,(R Z7451 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z672,(R Z4772 u78 78),Z672,Z672⟩,⟨(R u91 Z1596 91),(R Z5685 u109 109),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,(R Z6672 u64 64),Z2623,Z2623⟩,⟨Z3594,(R Z7814 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4971 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1926,Z5986,Z1926,Z1926⟩,⟨(R u117 Z2847 117),(R Z6877 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z306,(R Z4370 u96 96),Z306,Z306⟩,⟨Z1169,(R Z5166 u109 109),Z1169,Z1169⟩,⟨(R u121 Z2123 121),(R Z6290 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3072,Z7253,Z3072,Z3072⟩⟩,⟨⟨(R u91 Z535 91),(R Z4664 u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u90 Z1436 90),(R Z5563 u109 109),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2369 u42 42),Z6494,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3385,(R (R Z7488 u16 16) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z732,(R Z4825 u78 78),Z732,Z732⟩,⟨(R u1 Z1672 1),Z5723,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2692 u56 56),Z6736,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4048 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),Z5003,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,Z6038,Z1966,Z1966⟩,⟨(R u120 Z2905 120),(R Z6970 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4443 u96 96) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1204 u56 56),Z5234,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6326 u16 16),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7353,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4708,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1500,(R Z5599 u96 96),Z1500,Z1500⟩,⟨(R u47 Z2414 47),Z6564,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3443,(R Z7642 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4844 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1765,(R Z5794 u109 109),Z1765,Z1765⟩,⟨(R u53 Z2735 53),Z6762,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4116,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1107,(R Z5035 u109 109),Z1107,Z1107⟩,⟨Z2004,Z6128,Z2004,Z2004⟩,⟨(R u57 Z2927 57),Z7064,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z384,Z4502,Z384,Z384⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R Z5285 u109 109) u112 112),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2239,Z6378,Z2239,Z2239⟩,⟨(R Z3209 u122 122),(R Z7425 u16 16),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z639,(R Z4746 u78 78),Z639,Z639⟩,⟨Z1553,(R Z5641 u96 96),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6628 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,(R Z7696 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u90 Z895 90),(R Z4875 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1827 4),(R (R Z5822 u109 109) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2752 117),Z6795,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31166 ok31166)
